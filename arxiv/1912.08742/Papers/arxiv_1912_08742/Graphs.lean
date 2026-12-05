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

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Data.Fin.Tuple.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Configuration Spaces and Symplectic Kontsevich Graphs

Formalization of the upper half-plane and complex configuration spaces, affine gauge-fixing
bijections, admissible Kontsevich graphs, and the classification of top-form symplectic graphs into
the three canonical families $\Gamma_n$, $\Upsilon_n$, and $\Lambda_n$ from Moshayedi and Musio
(`arXiv:1912.08742v2`).

## Main declarations

- **Upper half-plane configuration spaces**: `configSpaceDim`, `complexConfigSpaceDim`,
  `ConfUpperHalf`, `AffinePosGroup`, `affinePosGroup_free_action`, `ConfigSpace`, and gauge-fixing
  bijections `configSpaceZeroTwoEquivUnit`, `configSpaceOneOneEquivIoo`,
  `configSpaceTwoZeroEquiv`, `configSpaceBulkEquiv`, `configSpaceOneBdryEquiv`,
  `configSpaceTwoBdryEquiv`.
- **Complex configuration spaces**: `ConfComplex`, `ComplexAffinePosGroup`,
  `complexAffinePosGroup_free_action`, `ComplexConfigSpace`.
- **Admissible graphs & symplectic classification**: `AdmissibleGraph`,
  `AdmissibleGraph.IsTopForm`, `AdmissibleGraph.outDegree`, `AdmissibleGraph.inDegree`,
  `AdmissibleGraph.IsSymplectic`, `symplectic_edge_count`, `symplectic_topForm_iff`,
  `symplectic_three_cases`, `gammaGraph`, `upsilonGraph`, `lambdaGraph`, `gammaGraph_edges`,
  `upsilonGraph_edges`, `lambdaGraph_edges`, `gammaGraph_isSymplectic`, `gammaGraph_isTopForm`,
  `upsilonGraph_isSymplectic`, `upsilonGraph_isTopForm`, `lambdaGraph_isSymplectic`,
  `lambdaGraph_isTopForm`, `symplectic_case1_edges_eq`, `symplectic_case2_edges_eq`,
  `symplectic_case3_edges_eq`.

## Source correspondence

From `Kontsevich_weights.tex` (`arXiv:1912.08742v2`):
- Section 2, Eqs. `(11)`–`(18)` (`\label{angle function}`, `\label{Kontsevich weight}`,
  `\label{eq:conf}`).
- Section 2.2 Step 2 (Eq. `(57)`, line `1266`) and Remark 2.8 `\label{rmk: conf spaces}`
  (line `1437`).
- Graph families $\Gamma_n$, $\Upsilon_n$, $\Lambda_n$: Eqs. `(19)`, `(51)`, `(71)`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1912_08742

/-! ### Dimensions and Upper Half-Plane Configuration Spaces -/

/-- Dimension `2n + m - 2` of the upper half-plane configuration space `C_{n,m}`. -/
@[expose] def configSpaceDim (n m : ℕ) : ℕ := 2 * n + m - 2

/-- Dimension `2n - 3` of the complex configuration space `C_n`. -/
@[expose] def complexConfigSpaceDim (n : ℕ) : ℕ := 2 * n - 3

/-- Open configuration space `Conf_{n,m}` of `n` distinct points in `ℍ` and `m` strictly
increasing points on `ℝ`. -/
@[expose] def ConfUpperHalf (n m : ℕ) : Set ((Fin n → UpperHalfPlane) × (Fin m → ℝ)) :=
  {p | Function.Injective p.1 ∧ StrictMono p.2}

@[simp] theorem mem_confUpperHalf {n m : ℕ} {p : (Fin n → UpperHalfPlane) × (Fin m → ℝ)} :
    p ∈ ConfUpperHalf n m ↔ Function.Injective p.1 ∧ StrictMono p.2 := Iff.rfl

/-- Group `G^(1)` of orientation-preserving affine transformations `z ↦ a * z + b` with `a > 0`. -/
@[ext]
structure AffinePosGroup where
  /-- Positive real scaling factor `a`. -/
  scale : ℝ
  /-- Real translation parameter `b`. -/
  shift : ℝ
  /-- Positivity of the scaling factor. -/
  scale_pos : 0 < scale

noncomputable instance : Group AffinePosGroup where
  one := ⟨1, 0, one_pos⟩
  mul g h := ⟨g.scale * h.scale, g.scale * h.shift + g.shift, mul_pos g.scale_pos h.scale_pos⟩
  inv g := ⟨g.scale⁻¹, -(g.scale⁻¹ * g.shift), inv_pos.mpr g.scale_pos⟩
  one_mul g := AffinePosGroup.ext (one_mul _) (by change 1 * g.shift + 0 = g.shift; ring)
  mul_one g := AffinePosGroup.ext (mul_one _) (by change g.scale * 0 + g.shift = g.shift; ring)
  mul_assoc a b c := AffinePosGroup.ext (mul_assoc _ _ _) (by
    change (a.scale * b.scale) * c.shift + (a.scale * b.shift + a.shift) =
      a.scale * (b.scale * c.shift + b.shift) + a.shift; ring)
  inv_mul_cancel g := AffinePosGroup.ext (inv_mul_cancel₀ g.scale_pos.ne') (by
    change g.scale⁻¹ * g.shift + -(g.scale⁻¹ * g.shift) = 0; ring)

@[simp] theorem affinePosGroup_one_scale : (1 : AffinePosGroup).scale = 1 := rfl
@[simp] theorem affinePosGroup_one_shift : (1 : AffinePosGroup).shift = 0 := rfl
@[simp] theorem affinePosGroup_mul_scale (g h : AffinePosGroup) :
    (g * h).scale = g.scale * h.scale := rfl
@[simp] theorem affinePosGroup_mul_shift (g h : AffinePosGroup) :
    (g * h).shift = g.scale * h.shift + g.shift := rfl
@[simp] theorem affinePosGroup_inv_scale (g : AffinePosGroup) : g⁻¹.scale = g.scale⁻¹ := rfl
@[simp] theorem affinePosGroup_inv_shift (g : AffinePosGroup) :
    g⁻¹.shift = -(g.scale⁻¹ * g.shift) := rfl

noncomputable instance : MulAction AffinePosGroup UpperHalfPlane where
  smul g z := ⟨(g.scale : ℂ) * z + g.shift, by
    simpa [Complex.add_im, Complex.mul_im] using mul_pos g.scale_pos z.im_pos⟩
  one_smul z := by ext; change ((1 : ℝ) : ℂ) * z + (0 : ℝ) = z; simp
  mul_smul g h z := by
    ext; change ((g.scale * h.scale : ℝ) : ℂ) * z + ((g.scale * h.shift + g.shift : ℝ) : ℂ) =
      (g.scale : ℂ) * ((h.scale : ℂ) * z + h.shift) + g.shift; push_cast; ring

@[simp] theorem coe_affinePosGroup_smul_uhp (g : AffinePosGroup) (z : UpperHalfPlane) :
    ((g • z : UpperHalfPlane) : ℂ) = (g.scale : ℂ) * z + g.shift := rfl
@[simp] theorem affinePosGroup_smul_uhp_re (g : AffinePosGroup) (z : UpperHalfPlane) :
    (g • z).re = g.scale * z.re + g.shift := by
  rw [← UpperHalfPlane.coe_re, coe_affinePosGroup_smul_uhp]; simp
@[simp] theorem affinePosGroup_smul_uhp_im (g : AffinePosGroup) (z : UpperHalfPlane) :
    (g • z).im = g.scale * z.im := by
  rw [← UpperHalfPlane.coe_im, coe_affinePosGroup_smul_uhp]; simp

noncomputable instance : MulAction AffinePosGroup ℝ where
  smul g q := g.scale * q + g.shift
  one_smul q := by change 1 * q + 0 = q; ring
  mul_smul g h q := by
    change (g.scale * h.scale) * q + (g.scale * h.shift + g.shift) =
      g.scale * (h.scale * q + h.shift) + g.shift; ring

@[simp] theorem affinePosGroup_smul_real (g : AffinePosGroup) (q : ℝ) :
    g • q = g.scale * q + g.shift := rfl

noncomputable instance (n m : ℕ) : MulAction AffinePosGroup (ConfUpperHalf n m) where
  smul g p := ⟨(fun i ↦ g • p.1.1 i, fun j ↦ g • p.1.2 j),
    ⟨fun _ _ h ↦ p.2.1 (MulAction.injective g h), fun _ _ hlt ↦ by
      simp only [affinePosGroup_smul_real, add_lt_add_iff_right]
      exact mul_lt_mul_of_pos_left (p.2.2 hlt) g.scale_pos⟩⟩
  one_smul p := Subtype.ext (Prod.ext (funext fun i ↦ one_smul AffinePosGroup (p.1.1 i))
    (funext fun j ↦ one_smul AffinePosGroup (p.1.2 j)))
  mul_smul g h p := Subtype.ext (Prod.ext (funext fun i ↦ mul_smul g h (p.1.1 i))
    (funext fun j ↦ mul_smul g h (p.1.2 j)))

@[simp] theorem affinePosGroup_smul_conf_fst {n m : ℕ} (g : AffinePosGroup)
    (p : ConfUpperHalf n m) (i : Fin n) : (g • p).1.1 i = g • p.1.1 i := rfl
@[simp] theorem affinePosGroup_smul_conf_snd {n m : ℕ} (g : AffinePosGroup)
    (p : ConfUpperHalf n m) (j : Fin m) : (g • p).1.2 j = g • p.1.2 j := rfl

/-- `G^(1)` acts freely on `Conf_{n,m}` whenever `n ≥ 1` or `m ≥ 2`. -/
theorem affinePosGroup_free_action {n m : ℕ} (h : 1 ≤ n ∨ 2 ≤ m) {g : AffinePosGroup}
    {p : ConfUpperHalf n m} (hp : g • p = p) : g = 1 := by
  rcases h with hn | hm
  · let i₀ : Fin n := ⟨0, hn⟩
    have hpt := congrFun (congrArg (fun x ↦ x.1.1) hp) i₀
    have hsc : g.scale = 1 := mul_right_cancel₀ (p.1.1 i₀).im_pos.ne' (by
      simpa [affinePosGroup_smul_uhp_im] using congrArg UpperHalfPlane.im hpt)
    have hre : g.scale * (p.1.1 i₀).re + g.shift = (p.1.1 i₀).re := by
      simpa [affinePosGroup_smul_uhp_re] using congrArg UpperHalfPlane.re hpt
    exact AffinePosGroup.ext hsc (by simpa [hsc] using hre)
  · let j₀ : Fin m := ⟨0, by omega⟩; let j₁ : Fin m := ⟨1, by omega⟩
    have hq₀ : g.scale * p.1.2 j₀ + g.shift = p.1.2 j₀ := congrFun (congrArg (fun x ↦ x.1.2) hp) j₀
    have hq₁ : g.scale * p.1.2 j₁ + g.shift = p.1.2 j₁ := congrFun (congrArg (fun x ↦ x.1.2) hp) j₁
    have hsc : g.scale = 1 := mul_right_cancel₀
      (sub_ne_zero.mpr (p.2.2 (show j₀ < j₁ by simp [j₀, j₁])).ne') (by linarith)
    exact AffinePosGroup.ext hsc (by simpa [hsc] using hq₀)

/-- Quotient configuration space `C_{n,m} := Conf_{n,m} / G^(1)`. -/
@[expose] def ConfigSpace (n m : ℕ) : Type :=
  MulAction.orbitRel.Quotient AffinePosGroup (ConfUpperHalf n m)

/-! ### Canonical Gauge-Fixing Bijections -/

private noncomputable def affineGauge (a b : ℝ) (ha : 0 < a) : AffinePosGroup :=
  ⟨a⁻¹, -(a⁻¹ * b), inv_pos.mpr ha⟩

private lemma affineGauge_equivariant {a a' b b' : ℝ} (ha : 0 < a) (ha' : 0 < a')
    (h : AffinePosGroup) (hsa : a' = h.scale * a) (hsb : b' = h.scale * b + h.shift) :
    affineGauge a' b' ha' * h = affineGauge a b ha := by
  subst hsa; subst hsb; have hs := h.scale_pos.ne'; have ha0 := ha.ne'
  apply AffinePosGroup.ext
  · change (h.scale * a)⁻¹ * h.scale = a⁻¹; field_simp [hs, ha0]
  · change (h.scale * a)⁻¹ * h.shift + -((h.scale * a)⁻¹ * (h.scale * b + h.shift)) = -(a⁻¹ * b)
    field_simp [hs, ha0]; ring

private lemma arg_mem_Ioo_of_im_pos {z : ℂ} (hz : 0 < z.im) : Complex.arg z ∈ Set.Ioo 0 Real.pi :=
  ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz.le)
      (Ne.symm fun h ↦ hz.ne' (Complex.arg_eq_zero_iff.mp h).2),
   lt_of_le_of_ne (Complex.arg_le_pi z) (fun h ↦ hz.ne' (Complex.arg_eq_pi_iff.mp h).2)⟩

private lemma im_exp_I_mul_pos {α : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) :
    0 < (Complex.exp (Complex.I * α)).im := by
  rw [mul_comm]; simpa [Complex.exp_ofReal_mul_I_im] using Real.sin_pos_of_mem_Ioo hα

private lemma arg_exp_I_mul {α : ℝ} (hα : α ∈ Set.Ioo 0 Real.pi) :
    Complex.arg (Complex.exp (Complex.I * α)) = α := by
  rw [mul_comm, Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos, hα.1], hα.2.le⟩

private noncomputable def bulkGauge (n : ℕ) (c : ConfUpperHalf (n + 2) 0) : AffinePosGroup :=
  let x := c.1.1 (Fin.natAdd n 0); affineGauge x.im x.re x.im_pos

private lemma bulkGauge_smul_x (n : ℕ) (c : ConfUpperHalf (n + 2) 0) :
    bulkGauge n c • c.1.1 (Fin.natAdd n 0) = UpperHalfPlane.I := by
  apply UpperHalfPlane.ext_re_im
  · simp [bulkGauge, affineGauge]
  · simp [bulkGauge, affineGauge, inv_mul_cancel₀ (c.1.1 (Fin.natAdd n 0)).im_pos.ne']

private lemma bulkGauge_cond (n : ℕ) (c : ConfUpperHalf (n + 2) 0) :
    (bulkGauge n c • c.1.1 (Fin.natAdd n 1) ≠ UpperHalfPlane.I) ∧
      (∀ k : Fin n, bulkGauge n c • c.1.1 (Fin.castAdd 2 k) ≠ UpperHalfPlane.I) ∧
      (∀ k : Fin n, bulkGauge n c • c.1.1 (Fin.castAdd 2 k) ≠
        bulkGauge n c • c.1.1 (Fin.natAdd n 1)) ∧
      Function.Injective (fun k : Fin n ↦ bulkGauge n c • c.1.1 (Fin.castAdd 2 k)) := by
  have hinj := c.2.1
  have hact : Function.Injective (fun z : UpperHalfPlane ↦ bulkGauge n c • z) :=
    MulAction.injective _
  refine ⟨?_, ?_, ?_, fun _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using hinj (hact h))⟩
  · rw [← bulkGauge_smul_x n c]; exact fun h ↦ by simpa [Fin.ext_iff] using hinj (hact h)
  · intro k h; rw [← bulkGauge_smul_x n c] at h
    have hk := congrArg Fin.val (hinj (hact h)); simp at hk; omega
  · intro k h; have hk := congrArg Fin.val (hinj (hact h)); simp at hk; omega

private noncomputable def bulkMk (n : ℕ)
    (p : {p : UpperHalfPlane × (Fin n → UpperHalfPlane) //
      p.1 ≠ UpperHalfPlane.I ∧ (∀ k, p.2 k ≠ UpperHalfPlane.I) ∧
      (∀ k, p.2 k ≠ p.1) ∧ Function.Injective p.2}) : ConfUpperHalf (n + 2) 0 :=
  ⟨(Fin.append p.1.2 ![UpperHalfPlane.I, p.1.1], Fin.elim0),
    ⟨Fin.append_injective_iff.mpr ⟨p.2.2.2.2,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [p.2.1, p.2.1.symm],
      fun k j ↦ by fin_cases j <;> [exact p.2.2.1 k; exact p.2.2.2.1 k]⟩, fun j ↦ j.elim0⟩⟩

/-- Canonical gauge-fixing bijection for `C_{n+2,0}` fixing the first `R`-vertex to `i`. -/
noncomputable def configSpaceBulkEquiv (n : ℕ) :
    ConfigSpace (n + 2) 0 ≃
      {p : UpperHalfPlane × (Fin n → UpperHalfPlane) //
        p.1 ≠ UpperHalfPlane.I ∧ (∀ k, p.2 k ≠ UpperHalfPlane.I) ∧
        (∀ k, p.2 k ≠ p.1) ∧ Function.Injective p.2} where
  toFun := Quotient.lift
    (fun c ↦ ⟨(bulkGauge n c • c.1.1 (Fin.natAdd n 1),
      fun k ↦ bulkGauge n c • c.1.1 (Fin.castAdd 2 k)), bulkGauge_cond n c⟩)
    (by
      rintro a b ⟨h, rfl⟩
      have heq : bulkGauge n (h • b) * h = bulkGauge n b := by
        unfold bulkGauge; exact affineGauge_equivariant _ _ h (by simp) (by simp)
      refine Subtype.ext (Prod.ext ?_ (funext fun k ↦ ?_)) <;> dsimp only
      · rw [affinePosGroup_smul_conf_fst, ← mul_smul, heq]
      · rw [affinePosGroup_smul_conf_fst, ← mul_smul, heq])
  invFun p := ⟦bulkMk n p⟧
  left_inv q := by
    induction q using Quotient.inductionOn' with | h c =>
    refine Quotient.sound' ⟨bulkGauge n c, ?_⟩
    ext i
    · cases i using Fin.addCases with
      | left k => simp [bulkMk, Fin.append_left]
      | right j => fin_cases j <;> simp [bulkMk, Fin.append_right, bulkGauge_smul_x]
    · exact i.elim0
  right_inv p := by
    have hbg : bulkGauge n (bulkMk n p) = 1 := by
      apply AffinePosGroup.ext <;> simp [bulkGauge, affineGauge, bulkMk, Fin.append_right]
    refine Subtype.ext (Prod.ext ?_ (funext fun k ↦ ?_)) <;> simp only [Quotient.lift_mk]
    · rw [hbg]; simp [bulkMk, Fin.append_right]
    · rw [hbg]; simp [bulkMk, Fin.append_left]

private noncomputable def oneBdryGauge (n : ℕ) (c : ConfUpperHalf (n + 1) 1) : AffinePosGroup :=
  let x := c.1.1 (Fin.natAdd n 0); let q := c.1.2 0
  affineGauge ‖(x : ℂ) - q‖ q (norm_pos_iff.mpr fun h0 ↦ x.im_pos.ne' <| by
    simpa using congrArg Complex.im h0)

private lemma oneBdryGauge_smul_x (n : ℕ) (c : ConfUpperHalf (n + 1) 1) :
    ((oneBdryGauge n c • c.1.1 (Fin.natAdd n 0) : UpperHalfPlane) : ℂ) =
      Complex.exp (Complex.I * Complex.arg ((c.1.1 (Fin.natAdd n 0) : ℂ) - c.1.2 0)) := by
  let x := c.1.1 (Fin.natAdd n 0); let w : ℂ := (x : ℂ) - c.1.2 0
  have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr fun h0 ↦ x.im_pos.ne' <| by
    simpa [w] using congrArg Complex.im h0
  calc ((oneBdryGauge n c • x : UpperHalfPlane) : ℂ) = ((‖w‖⁻¹ : ℝ) : ℂ) * w := by
        simp only [oneBdryGauge, affineGauge, coe_affinePosGroup_smul_uhp, Complex.ofReal_neg,
          Complex.ofReal_mul, Complex.ofReal_inv, w, x]; ring
    _ = ((‖w‖⁻¹ : ℝ) : ℂ) * (‖w‖ * Complex.exp (Complex.arg w * Complex.I)) := by
        rw [Complex.norm_mul_exp_arg_mul_I]
    _ = Complex.exp (Complex.I * Complex.arg w) := by
        rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hnw, Complex.ofReal_one, one_mul,
          mul_comm]

private lemma oneBdryGauge_cond (n : ℕ) (c : ConfUpperHalf (n + 1) 1) :
    (∀ k : Fin n, ((oneBdryGauge n c • c.1.1 (Fin.castAdd 1 k) : UpperHalfPlane) : ℂ) ≠
      Complex.exp (Complex.I * Complex.arg ((c.1.1 (Fin.natAdd n 0) : ℂ) - c.1.2 0))) ∧
      Function.Injective (fun k : Fin n ↦ oneBdryGauge n c • c.1.1 (Fin.castAdd 1 k)) := by
  have hinj := c.2.1
  have hact : Function.Injective (fun z : UpperHalfPlane ↦ oneBdryGauge n c • z) :=
    MulAction.injective _
  refine ⟨fun k h ↦ ?_, fun _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using hinj (hact h))⟩
  rw [← oneBdryGauge_smul_x n c, UpperHalfPlane.coe_inj] at h
  have hk := congrArg Fin.val (hinj (hact h)); simp at hk; omega

private noncomputable def oneBdryMk (n : ℕ)
    (p : {p : Set.Ioo (0 : ℝ) Real.pi × (Fin n → UpperHalfPlane) //
      (∀ k, (p.2 k : ℂ) ≠ Complex.exp (Complex.I * p.1.1)) ∧ Function.Injective p.2}) :
    ConfUpperHalf (n + 1) 1 :=
  ⟨(Fin.append p.1.2 ![⟨Complex.exp (Complex.I * p.1.1.1), im_exp_I_mul_pos p.1.1.2⟩], fun _ ↦ 0),
    ⟨Fin.append_injective_iff.mpr ⟨p.2.2, fun i j _ ↦ Subsingleton.elim i j,
        fun k j h ↦ p.2.1 k (congrArg UpperHalfPlane.coe (Fin.eq_zero j ▸ h))⟩,
      fun j₁ j₂ h ↦ absurd h (by simp [Fin.eq_zero j₁, Fin.eq_zero j₂])⟩⟩

/-- Canonical gauge-fixing bijection for `C_{n+1,1}` fixing `q = 0` and the `R`-vertex to
`e^{i α}` for `α ∈ (0, π)`. -/
noncomputable def configSpaceOneBdryEquiv (n : ℕ) :
    ConfigSpace (n + 1) 1 ≃
      {p : Set.Ioo (0 : ℝ) Real.pi × (Fin n → UpperHalfPlane) //
        (∀ k, (p.2 k : ℂ) ≠ Complex.exp (Complex.I * p.1.1)) ∧ Function.Injective p.2} where
  toFun := Quotient.lift
    (fun c ↦ ⟨(⟨Complex.arg ((c.1.1 (Fin.natAdd n 0) : ℂ) - c.1.2 0),
        arg_mem_Ioo_of_im_pos (by simpa using (c.1.1 (Fin.natAdd n 0)).im_pos)⟩,
      fun k ↦ oneBdryGauge n c • c.1.1 (Fin.castAdd 1 k)), oneBdryGauge_cond n c⟩)
    (by
      rintro a b ⟨h, rfl⟩
      have hdiff : ((h • b.1.1 (Fin.natAdd n 0) : UpperHalfPlane) : ℂ) - (h • b.1.2 0 : ℝ) =
          (h.scale : ℂ) * ((b.1.1 (Fin.natAdd n 0) : ℂ) - b.1.2 0) := by
        simp only [coe_affinePosGroup_smul_uhp, affinePosGroup_smul_real, Complex.ofReal_add,
          Complex.ofReal_mul]; ring
      have heq : oneBdryGauge n (h • b) * h = oneBdryGauge n b := by
        unfold oneBdryGauge
        exact affineGauge_equivariant _ _ h (by
          rw [affinePosGroup_smul_conf_fst, affinePosGroup_smul_conf_snd, hdiff, norm_mul,
            Complex.norm_of_nonneg h.scale_pos.le]) (by simp)
      refine Subtype.ext (Prod.ext (Subtype.ext ?_) (funext fun k ↦ ?_)) <;> dsimp only
      · rw [affinePosGroup_smul_conf_fst, affinePosGroup_smul_conf_snd, hdiff,
          Complex.arg_real_mul _ h.scale_pos]
      · rw [affinePosGroup_smul_conf_fst, ← mul_smul, heq])
  invFun p := ⟦oneBdryMk n p⟧
  left_inv q := by
    induction q using Quotient.inductionOn' with | h c =>
    refine Quotient.sound' ⟨oneBdryGauge n c, ?_⟩
    ext i
    · cases i using Fin.addCases with
      | left k => simp [oneBdryMk, Fin.append_left]
      | right j =>
        rw [Fin.eq_zero j]
        simpa [affinePosGroup_smul_conf_fst, oneBdryMk, Fin.append_right] using
          oneBdryGauge_smul_x n c
    · rw [Fin.eq_zero i]; simp [oneBdryMk, oneBdryGauge, affineGauge]
  right_inv p := by
    have hbg : oneBdryGauge n (oneBdryMk n p) = 1 := by
      apply AffinePosGroup.ext <;> simp [oneBdryGauge, affineGauge, oneBdryMk, Fin.append_right]
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) (funext fun k ↦ ?_)) <;>
      simp only [Quotient.lift_mk]
    · simp only [oneBdryMk, Fin.append_right, Matrix.cons_val_fin_one, Complex.ofReal_zero,
        sub_zero]; exact arg_exp_I_mul p.1.1.2
    · rw [hbg]; simp [oneBdryMk, Fin.append_left]

private noncomputable def twoBdryGauge (n : ℕ) (c : ConfUpperHalf n 2) : AffinePosGroup :=
  affineGauge (c.1.2 1 - c.1.2 0) (c.1.2 0) (sub_pos.mpr (c.2.2 (by decide)))

private noncomputable def twoBdryMk (n : ℕ)
    (z : {z : Fin n → UpperHalfPlane // Function.Injective z}) : ConfUpperHalf n 2 :=
  ⟨(z.1, ![0, 1]), z.2, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢⟩

/-- Canonical gauge-fixing bijection for `C_{n,2}` fixing the two boundary points to `0` and `1`. -/
noncomputable def configSpaceTwoBdryEquiv (n : ℕ) :
    ConfigSpace n 2 ≃ {z : Fin n → UpperHalfPlane // Function.Injective z} where
  toFun := Quotient.lift
    (fun c ↦ ⟨fun k ↦ twoBdryGauge n c • c.1.1 k,
      fun _ _ h ↦ c.2.1 (MulAction.injective (twoBdryGauge n c) h)⟩)
    (by
      rintro a b ⟨h, rfl⟩
      have heq : twoBdryGauge n (h • b) * h = twoBdryGauge n b := by
        unfold twoBdryGauge; exact affineGauge_equivariant _ _ h (by simp; ring) (by simp)
      refine Subtype.ext (funext fun k ↦ ?_)
      dsimp only; rw [affinePosGroup_smul_conf_fst, ← mul_smul, heq])
  invFun z := ⟦twoBdryMk n z⟧
  left_inv q := by
    induction q using Quotient.inductionOn' with | h c =>
    refine Quotient.sound' ⟨twoBdryGauge n c, ?_⟩
    have hq : c.1.2 1 - c.1.2 0 ≠ 0 := (sub_pos.mpr (c.2.2 (by decide))).ne'
    ext j
    · rfl
    · fin_cases j <;> simp [twoBdryMk, twoBdryGauge, affineGauge]
      field_simp [hq]; ring
  right_inv z := by
    have hbg : twoBdryGauge n (twoBdryMk n z) = 1 := by
      apply AffinePosGroup.ext <;> simp [twoBdryGauge, affineGauge, twoBdryMk]
    exact Subtype.ext (funext fun k ↦ by simp only [Quotient.lift_mk]; rw [hbg]; simp [twoBdryMk])

/-- `C_{0,2}` consists of a single point. -/
noncomputable def configSpaceZeroTwoEquivUnit : ConfigSpace 0 2 ≃ Unit :=
  (configSpaceTwoBdryEquiv 0).trans
    { toFun := fun _ ↦ (), invFun := fun _ ↦ ⟨Fin.elim0, fun i j _ ↦ Subsingleton.elim i j⟩,
      left_inv := fun _ ↦ Subtype.ext (funext fun k ↦ k.elim0), right_inv := fun _ ↦ rfl }

/-- `C_{1,1}` is canonically in bijection with `(0, π)` via `q ↦ 0` and `x ↦ e^{i α}`. -/
noncomputable def configSpaceOneOneEquivIoo : ConfigSpace 1 1 ≃ Set.Ioo (0 : ℝ) Real.pi :=
  (configSpaceOneBdryEquiv 0).trans
    { toFun := fun p ↦ p.1.1,
      invFun := fun α ↦ ⟨(α, Fin.elim0), fun k ↦ k.elim0, fun i j _ ↦ Subsingleton.elim i j⟩,
      left_inv := fun _ ↦ Subtype.ext (Prod.ext rfl (funext fun k ↦ k.elim0)),
      right_inv := fun _ ↦ rfl }

/-- `C_{2,0}` is canonically in bijection with `ℍ \ {i}` via `x ↦ i`. -/
noncomputable def configSpaceTwoZeroEquiv :
    ConfigSpace 2 0 ≃ {y : UpperHalfPlane // y ≠ UpperHalfPlane.I} :=
  (configSpaceBulkEquiv 0).trans
    { toFun := fun p ↦ ⟨p.1.1, p.2.1⟩,
      invFun := fun y ↦ ⟨(y.1, Fin.elim0), y.2, fun k ↦ k.elim0, fun k ↦ k.elim0,
        fun i j _ ↦ Subsingleton.elim i j⟩,
      left_inv := fun _ ↦ Subtype.ext (Prod.ext rfl (funext fun k ↦ k.elim0)),
      right_inv := fun _ ↦ rfl }

/-! ### Complex Configuration Spaces `Conf_n`, `G^(2)`, and `C_n` -/

/-- Open complex configuration space `Conf_n` of `n` distinct points in `ℂ`. -/
@[expose] def ConfComplex (n : ℕ) : Set (Fin n → ℂ) := {x | Function.Injective x}

@[simp] theorem mem_confComplex {n : ℕ} {x : Fin n → ℂ} :
    x ∈ ConfComplex n ↔ Function.Injective x := Iff.rfl

/-- Group `G^(2)` of complex affine transformations `z ↦ a * z + b` with `a ∈ ℝ`, `a > 0`,
and `b ∈ ℂ`. -/
@[ext]
structure ComplexAffinePosGroup where
  /-- Positive real scaling factor `a`. -/
  scale : ℝ
  /-- Complex translation parameter `b`. -/
  shift : ℂ
  /-- Positivity of the scaling factor. -/
  scale_pos : 0 < scale

noncomputable instance : Group ComplexAffinePosGroup where
  one := ⟨1, 0, one_pos⟩
  mul g h :=
    ⟨g.scale * h.scale, (g.scale : ℂ) * h.shift + g.shift, mul_pos g.scale_pos h.scale_pos⟩
  inv g := ⟨g.scale⁻¹, -((g.scale⁻¹ : ℝ) : ℂ) * g.shift, inv_pos.mpr g.scale_pos⟩
  one_mul g := ComplexAffinePosGroup.ext (one_mul _) (by
    change ((1 : ℝ) : ℂ) * g.shift + 0 = g.shift; simp)
  mul_one g := ComplexAffinePosGroup.ext (mul_one _) (by
    change (g.scale : ℂ) * 0 + g.shift = g.shift; simp)
  mul_assoc a b c := ComplexAffinePosGroup.ext (mul_assoc _ _ _) (by
    change ((a.scale * b.scale : ℝ) : ℂ) * c.shift + ((a.scale : ℂ) * b.shift + a.shift) =
      (a.scale : ℂ) * ((b.scale : ℂ) * c.shift + b.shift) + a.shift; push_cast; ring)
  inv_mul_cancel g := ComplexAffinePosGroup.ext (inv_mul_cancel₀ g.scale_pos.ne') (by
    change ((g.scale⁻¹ : ℝ) : ℂ) * g.shift + -((g.scale⁻¹ : ℝ) : ℂ) * g.shift = 0; ring)

noncomputable instance : MulAction ComplexAffinePosGroup ℂ where
  smul g z := (g.scale : ℂ) * z + g.shift
  one_smul z := by change ((1 : ℝ) : ℂ) * z + 0 = z; simp
  mul_smul g h z := by
    change ((g.scale * h.scale : ℝ) : ℂ) * z + ((g.scale : ℂ) * h.shift + g.shift) =
      (g.scale : ℂ) * ((h.scale : ℂ) * z + h.shift) + g.shift; push_cast; ring

@[simp] theorem complexAffinePosGroup_smul_complex (g : ComplexAffinePosGroup) (z : ℂ) :
    g • z = (g.scale : ℂ) * z + g.shift := rfl

noncomputable instance (n : ℕ) : MulAction ComplexAffinePosGroup (ConfComplex n) where
  smul g x := ⟨fun i ↦ g • x.1 i, fun _ _ h ↦ x.2 (MulAction.injective g h)⟩
  one_smul x := Subtype.ext (funext fun i ↦ one_smul ComplexAffinePosGroup (x.1 i))
  mul_smul g h x := Subtype.ext (funext fun i ↦ mul_smul g h (x.1 i))

/-- `G^(2)` acts freely on `Conf_n` whenever `2 ≤ n`. -/
theorem complexAffinePosGroup_free_action {n : ℕ} (hn : 2 ≤ n) {g : ComplexAffinePosGroup}
    {x : ConfComplex n} (hx : g • x = x) : g = 1 := by
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hx₀ : (g.scale : ℂ) * x.1 i₀ + g.shift = x.1 i₀ := congrFun (congrArg Subtype.val hx) i₀
  have hx₁ : (g.scale : ℂ) * x.1 i₁ + g.shift = x.1 i₁ := congrFun (congrArg Subtype.val hx) i₁
  have hne : x.1 i₁ - x.1 i₀ ≠ 0 := sub_ne_zero.mpr (fun h ↦ by simpa [i₀, i₁] using x.2 h.symm)
  have hsc : g.scale = 1 := Complex.ofReal_inj.mp (mul_right_cancel₀ hne (by
    calc (g.scale : ℂ) * (x.1 i₁ - x.1 i₀)
        = ((g.scale : ℂ) * x.1 i₁ + g.shift) - ((g.scale : ℂ) * x.1 i₀ + g.shift) := by ring
      _ = 1 * (x.1 i₁ - x.1 i₀) := by rw [hx₁, hx₀, one_mul]))
  exact ComplexAffinePosGroup.ext hsc (by change g.shift = 0; simpa [hsc] using hx₀)

/-- Quotient complex configuration space `C_n := Conf_n / G^(2)`. -/
@[expose] def ComplexConfigSpace (n : ℕ) : Type :=
  MulAction.orbitRel.Quotient ComplexAffinePosGroup (ConfComplex n)

/-! ### Admissible Graphs and Symplectic Top-Form Classification -/

/-- Admissible Kontsevich graph `G_{n,m}` with `n` bulk vertices, `m` boundary vertices, and an
ordered list of distinct directed edges starting at bulk vertices without self-loops. -/
@[ext]
structure AdmissibleGraph (n m : ℕ) where
  /-- Ordered list of directed edges `(source, target)`. -/
  edges : List (Fin n × (Fin n ⊕ Fin m))
  /-- Absence of tadpole self-loops. -/
  no_loops : ∀ e ∈ edges, e.2 ≠ Sum.inl e.1
  /-- No parallel (repeated) edges. -/
  nodup_edges : edges.Nodup

/-- Top-form condition: the number of edges equals `dim C_{n,m} = 2n + m - 2`. -/
@[expose] def AdmissibleGraph.IsTopForm {n m : ℕ} (G : AdmissibleGraph n m) : Prop :=
  G.edges.length = configSpaceDim n m

/-- Number of outgoing edges from bulk vertex `v`. -/
@[expose] def AdmissibleGraph.outDegree {n m : ℕ} (G : AdmissibleGraph n m) (v : Fin n) : ℕ :=
  (G.edges.filter (fun e ↦ decide (e.1 = v))).length

/-- Number of incoming edges into vertex `w` (bulk or boundary). -/
@[expose] def AdmissibleGraph.inDegree {n m : ℕ} (G : AdmissibleGraph n m)
    (w : Fin n ⊕ Fin m) : ℕ :=
  (G.edges.filter (fun e ↦ decide (e.2 = w))).length

/-- Symplectic graph condition with `p` Poisson bivector vertices (out-degree `2`, in-degree `0`)
and `r` connection `1`-form vertices (out-degree `1`). -/
@[expose] def AdmissibleGraph.IsSymplectic (p r m : ℕ) (G : AdmissibleGraph (p + r) m) : Prop :=
  (∀ i : Fin p, G.outDegree (Fin.castAdd r i) = 2 ∧
    G.inDegree (Sum.inl (Fin.castAdd r i)) = 0) ∧
  (∀ j : Fin r, G.outDegree (Fin.natAdd p j) = 1)

private lemma list_length_eq_sum_filter {n : ℕ} {β : Type*} (l : List (Fin n × β)) :
    l.length = ∑ v : Fin n, (l.filter (fun e ↦ decide (e.1 = v))).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.length_cons, List.filter_cons, ih]
    have hsum : ∀ v : Fin n, (if decide (a.1 = v) = true then
        a :: t.filter (fun e ↦ decide (e.1 = v))
        else t.filter (fun e ↦ decide (e.1 = v))).length =
        (t.filter (fun e ↦ decide (e.1 = v))).length + (if a.1 = v then 1 else 0) :=
      fun v ↦ by by_cases hv : a.1 = v <;> simp [hv]
    simp_rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Every symplectic graph with `p` Poisson vertices and `r` `R`-vertices has `2p + r` edges. -/
theorem symplectic_edge_count {p r m : ℕ} {G : AdmissibleGraph (p + r) m}
    (hG : G.IsSymplectic p r m) : G.edges.length = 2 * p + r := by
  rw [list_length_eq_sum_filter]; change ∑ v : Fin (p + r), G.outDegree v = _
  rw [Fin.sum_univ_add]
  have hp : ∀ i : Fin p, G.outDegree (Fin.castAdd r i) = 2 := fun i ↦ (hG.1 i).1
  simp [hp, hG.2, mul_comm]

/-- A symplectic graph yields a top-degree form on `C_{p+r, m}` if and only if `r + m = 2`. -/
theorem symplectic_topForm_iff {p r m : ℕ} (hdim : 2 ≤ 2 * (p + r) + m)
    {G : AdmissibleGraph (p + r) m} (hG : G.IsSymplectic p r m) : G.IsTopForm ↔ r + m = 2 := by
  rw [AdmissibleGraph.IsTopForm, configSpaceDim, symplectic_edge_count hG]; omega

/-- Exhaustive case split for `r + m = 2`. -/
theorem symplectic_three_cases {r m : ℕ} :
    r + m = 2 ↔ (r = 2 ∧ m = 0) ∨ (r = 1 ∧ m = 1) ∨ (r = 0 ∧ m = 2) := by omega

private lemma nodup_wedge_flatMap {n r m : ℕ} {w₁ w₂ : Fin (n + r) ⊕ Fin m} (hw : w₁ ≠ w₂) :
    ((List.finRange n).flatMap (fun i ↦ [(Fin.castAdd r i, w₁), (Fin.castAdd r i, w₂)])).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun i _ ↦ by simp [hw], (List.nodup_finRange n).imp fun {i j} hij ↦
    List.disjoint_left.mpr fun e he₁ he₂ ↦ ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he₁ he₂
  rcases he₁ with rfl | rfl <;> rcases he₂ with he₂ | he₂ <;>
    exact hij (Fin.ext (by simpa [Fin.ext_iff] using congrArg (fun x ↦ x.1.1) he₂))

private lemma filter_src_wedge_castAdd {n r m : ℕ} (w₁ w₂ : Fin (n + r) ⊕ Fin m) (i : Fin n) :
    (((List.finRange n).flatMap (fun k ↦ [(Fin.castAdd r k, w₁), (Fin.castAdd r k, w₂)])).filter
      (fun e ↦ decide (e.1 = Fin.castAdd r i))).length = 2 := by
  rw [List.filter_flatMap, List.length_flatMap]
  have hmap : ((List.finRange n).map fun j ↦ ([(Fin.castAdd r j, w₁),
      (Fin.castAdd r j, w₂)].filter (fun e ↦ decide (e.1 = Fin.castAdd r i))).length).sum =
      ∑ j : Fin n, if j = i then 2 else 0 := by
    rw [← Fin.sum_univ_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, show Fin.castAdd r j ≠ Fin.castAdd r i from
        fun h ↦ hji (Fin.ext (by simpa [Fin.ext_iff] using h))]
  rw [hmap]; simp

private lemma filter_src_wedge_natAdd {n r m : ℕ} (w₁ w₂ : Fin (n + r) ⊕ Fin m) (j : Fin r) :
    (((List.finRange n).flatMap (fun k ↦ [(Fin.castAdd r k, w₁), (Fin.castAdd r k, w₂)])).filter
      (fun e ↦ decide (e.1 = Fin.natAdd n j))).length = 0 := by
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro e he
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil,
    or_false] at he
  rcases he with ⟨i, rfl | rfl⟩ <;> simp [Fin.ext_iff, (show (i : ℕ) < n + j.1 by omega).ne]

private lemma filter_tgt_wedge_castAdd {n r m : ℕ} {w₁ w₂ : Fin (n + r) ⊕ Fin m} (i : Fin n)
    (hw₁ : w₁ ≠ Sum.inl (Fin.castAdd r i)) (hw₂ : w₂ ≠ Sum.inl (Fin.castAdd r i)) :
    (((List.finRange n).flatMap (fun k ↦ [(Fin.castAdd r k, w₁), (Fin.castAdd r k, w₂)])).filter
      (fun e ↦ decide (e.2 = Sum.inl (Fin.castAdd r i)))).length = 0 := by
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]; intro e he
  simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil,
    or_false] at he
  rcases he with ⟨k, rfl | rfl⟩ <;> simp [hw₁, hw₂]

/-- Canonical family `Γ_n ∈ G_{n+2,0}` for the no-boundary case `(r, m) = (2, 0)`. -/
def gammaGraph (n : ℕ) : AdmissibleGraph (n + 2) 0 where
  edges :=
    [(Fin.natAdd n 0, Sum.inl (Fin.natAdd n 1)), (Fin.natAdd n 1, Sum.inl (Fin.natAdd n 0))] ++
      (List.finRange n).flatMap fun i ↦
        [(Fin.castAdd 2 i, Sum.inl (Fin.natAdd n 0)), (Fin.castAdd 2 i, Sum.inl (Fin.natAdd n 1))]
  no_loops e he := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
      List.mem_finRange, true_and] at he
    rcases he with (rfl | rfl) | ⟨i, rfl | rfl⟩ <;> simp [Fin.ext_iff] <;> omega
  nodup_edges := by
    refine List.nodup_append.mpr ⟨by simp [Fin.ext_iff],
      nodup_wedge_flatMap (by simp [Fin.ext_iff]), fun a ha b hb hab ↦ ?_⟩
    subst hab; simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
      List.mem_finRange, true_and] at ha hb
    rcases hb with ⟨i, rfl | rfl⟩ <;> rcases ha with ha | ha <;>
      have hfst := congrArg (fun x ↦ x.1.1) ha <;> simp at hfst <;> omega

/-- Edge-list specification for `Γ_n`. -/
theorem gammaGraph_edges (n : ℕ) :
    (gammaGraph n).edges =
      [(Fin.natAdd n 0, Sum.inl (Fin.natAdd n 1)), (Fin.natAdd n 1, Sum.inl (Fin.natAdd n 0))] ++
        (List.finRange n).flatMap fun i ↦ [(Fin.castAdd 2 i, Sum.inl (Fin.natAdd n 0)),
          (Fin.castAdd 2 i, Sum.inl (Fin.natAdd n 1))] := by unfold gammaGraph; rfl

/-- Every `Γ_n` is symplectic of type `(n, 2, 0)`. -/
theorem gammaGraph_isSymplectic (n : ℕ) : (gammaGraph n).IsSymplectic n 2 0 := by
  refine ⟨fun i ↦ ⟨?_, ?_⟩, fun j ↦ ?_⟩
  · simp only [AdmissibleGraph.outDegree, gammaGraph_edges, List.filter_append]
    rw [List.length_append, filter_src_wedge_castAdd]
    simp [Fin.ext_iff, i.isLt.ne', (show n + 1 ≠ (i : ℕ) by omega)]
  · simp only [AdmissibleGraph.inDegree, gammaGraph_edges, List.filter_append]
    rw [List.length_append, filter_tgt_wedge_castAdd i
      (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
    simp [Fin.ext_iff, i.isLt.ne', (show n + 1 ≠ (i : ℕ) by omega)]
  · simp only [AdmissibleGraph.outDegree, gammaGraph_edges, List.filter_append]
    rw [List.length_append, filter_src_wedge_natAdd]; fin_cases j <;> simp [Fin.ext_iff]

/-- Every `Γ_n` defines a top-degree form on `C_{n+2,0}`. -/
theorem gammaGraph_isTopForm (n : ℕ) : (gammaGraph n).IsTopForm := by
  rw [AdmissibleGraph.IsTopForm, gammaGraph_edges, List.length_append, List.length_flatMap]
  simp [configSpaceDim]; omega

/-- Canonical family `Υ_n ∈ G_{n+1,1}` for the one-boundary case `(r, m) = (1, 1)`. -/
def upsilonGraph (n : ℕ) : AdmissibleGraph (n + 1) 1 where
  edges := [(Fin.natAdd n 0, Sum.inr 0)] ++ (List.finRange n).flatMap fun i ↦
    [(Fin.castAdd 1 i, Sum.inl (Fin.natAdd n 0)), (Fin.castAdd 1 i, Sum.inr 0)]
  no_loops e he := by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
      List.mem_finRange, true_and] at he
    rcases he with rfl | ⟨i, rfl | rfl⟩
    · simp
    · simpa [Fin.ext_iff] using i.isLt.ne'
    · simp
  nodup_edges := by
    refine List.nodup_append.mpr ⟨by simp, nodup_wedge_flatMap (by simp), fun a ha b hb hab ↦ ?_⟩
    subst hab; simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap,
      List.mem_finRange, true_and] at ha hb
    rcases hb with ⟨i, rfl | rfl⟩ <;> simp [Fin.ext_iff] at ha; omega

/-- Edge-list specification for `Υ_n`. -/
theorem upsilonGraph_edges (n : ℕ) :
    (upsilonGraph n).edges =
      [(Fin.natAdd n 0, Sum.inr 0)] ++ (List.finRange n).flatMap fun i ↦
        [(Fin.castAdd 1 i, Sum.inl (Fin.natAdd n 0)), (Fin.castAdd 1 i, Sum.inr 0)] := by
  unfold upsilonGraph; rfl

/-- Every `Υ_n` is symplectic of type `(n, 1, 1)`. -/
theorem upsilonGraph_isSymplectic (n : ℕ) : (upsilonGraph n).IsSymplectic n 1 1 := by
  refine ⟨fun i ↦ ⟨?_, ?_⟩, fun j ↦ ?_⟩
  · simp only [AdmissibleGraph.outDegree, upsilonGraph_edges, List.filter_append]
    rw [List.length_append, filter_src_wedge_castAdd]
    simp [Fin.ext_iff, i.isLt.ne']
  · simp only [AdmissibleGraph.inDegree, upsilonGraph_edges, List.filter_append]
    rw [List.length_append, filter_tgt_wedge_castAdd i (by simp [Fin.ext_iff]; omega) (by simp)]
    simp
  · simp only [AdmissibleGraph.outDegree, upsilonGraph_edges, List.filter_append]
    rw [List.length_append, filter_src_wedge_natAdd]; fin_cases j; simp

/-- Every `Υ_n` defines a top-degree form on `C_{n+1,1}`. -/
theorem upsilonGraph_isTopForm (n : ℕ) : (upsilonGraph n).IsTopForm := by
  rw [AdmissibleGraph.IsTopForm, upsilonGraph_edges, List.length_append, List.length_flatMap]
  simp [configSpaceDim]; omega

/-- Canonical family `Λ_n ∈ G_{n,2}` for the two-boundary case `(r, m) = (0, 2)`. -/
def lambdaGraph (n : ℕ) : AdmissibleGraph n 2 where
  edges := (List.finRange n).flatMap fun i ↦ [(i, Sum.inr 0), (i, Sum.inr 1)]
  no_loops e he := by
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil,
      or_false] at he
    rcases he with ⟨i, rfl | rfl⟩ <;> simp
  nodup_edges := nodup_wedge_flatMap (r := 0) (by simp)

/-- Edge-list specification for `Λ_n`. -/
theorem lambdaGraph_edges (n : ℕ) :
    (lambdaGraph n).edges =
      (List.finRange n).flatMap fun i ↦ [(i, Sum.inr 0), (i, Sum.inr 1)] := by
  unfold lambdaGraph; rfl

/-- Every `Λ_n` is symplectic of type `(n, 0, 2)`. -/
theorem lambdaGraph_isSymplectic (n : ℕ) : (lambdaGraph n).IsSymplectic n 0 2 := by
  refine ⟨fun i ↦ ⟨?_, ?_⟩, fun j ↦ j.elim0⟩
  · simpa [AdmissibleGraph.outDegree, lambdaGraph_edges] using
      filter_src_wedge_castAdd (r := 0) (Sum.inr 0) (Sum.inr 1) i
  · simp [AdmissibleGraph.inDegree, lambdaGraph_edges]

/-- Every `Λ_n` defines a top-degree form on `C_{n,2}`. -/
theorem lambdaGraph_isTopForm (n : ℕ) : (lambdaGraph n).IsTopForm := by
  rw [AdmissibleGraph.IsTopForm, lambdaGraph_edges, List.length_flatMap]
  simp [configSpaceDim]; omega

private lemma ne_target_of_inDegree_zero {p r m : ℕ} {G : AdmissibleGraph (p + r) m}
    (hG : G.IsSymplectic p r m) {e : Fin (p + r) × (Fin (p + r) ⊕ Fin m)}
    (he : e ∈ G.edges) (i : Fin p) : e.2 ≠ Sum.inl (Fin.castAdd r i) := by
  intro htarget
  have hzero := (hG.1 i).2; change (G.edges.filter _).length = 0 at hzero
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at hzero
  have := hzero e he; simp [htarget] at this

private lemma forall_mem_edges_of_outDegree_eq_card {n m : ℕ} (G : AdmissibleGraph n m)
    (v : Fin n) (S : Finset (Fin n ⊕ Fin m))
    (hsub : ∀ e ∈ G.edges, e.1 = v → e.2 ∈ S) (hcard : G.outDegree v = S.card) :
    ∀ w ∈ S, (v, w) ∈ G.edges := by
  let L := G.edges.filter (fun e ↦ decide (e.1 = v))
  have himg_eq : L.toFinset.image Prod.snd = S :=
    Finset.eq_of_subset_of_card_le
      (fun w hw ↦ by
        rcases Finset.mem_image.mp hw with ⟨e, he, rfl⟩
        rw [List.mem_toFinset, List.mem_filter] at he; exact hsub e he.1 (of_decide_eq_true he.2))
      (by
        rw [Finset.card_image_of_injOn (fun e₁ he₁ e₂ he₂ heq ↦ by
          rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at he₁ he₂
          exact Prod.ext ((of_decide_eq_true he₁.2).trans (of_decide_eq_true he₂.2).symm) heq),
          List.toFinset_card_of_nodup (G.nodup_edges.filter _)]
        exact hcard.ge)
  intro w hw; rw [← himg_eq, Finset.mem_image] at hw
  rcases hw with ⟨e, he, rfl⟩; rw [List.mem_toFinset, List.mem_filter] at he
  have hp : (e.1, e.2) = e := rfl; rw [of_decide_eq_true he.2] at hp; rw [hp]; exact he.1

private lemma mem_pair_of_outDegree_two {n m : ℕ} (G : AdmissibleGraph n m) (v : Fin n)
    {w₁ w₂ : Fin n ⊕ Fin m} (hw : w₁ ≠ w₂)
    (hsub : ∀ e ∈ G.edges, e.1 = v → e.2 = w₁ ∨ e.2 = w₂) (hdeg : G.outDegree v = 2) :
    (v, w₁) ∈ G.edges ∧ (v, w₂) ∈ G.edges :=
  have h := forall_mem_edges_of_outDegree_eq_card G v {w₁, w₂}
    (fun e he hsrc ↦ by rcases hsub e he hsrc with rfl | rfl <;> simp)
    (by rw [hdeg, Finset.card_pair hw])
  ⟨h w₁ (by simp), h w₂ (by simp)⟩

private lemma mem_of_outDegree_one {n m : ℕ} (G : AdmissibleGraph n m) (v : Fin n)
    {w : Fin n ⊕ Fin m} (hsub : ∀ e ∈ G.edges, e.1 = v → e.2 = w)
    (hdeg : G.outDegree v = 1) : (v, w) ∈ G.edges :=
  forall_mem_edges_of_outDegree_eq_card G v {w}
    (fun e he hs ↦ Finset.mem_singleton.mpr (hsub e he hs)) (by simpa using hdeg) w (by simp)

private lemma split_fin_add {p r : ℕ} (v : Fin (p + r)) :
    (∃ i : Fin p, v = Fin.castAdd r i) ∨ ∃ j : Fin r, v = Fin.natAdd p j :=
  if hv : v.val < p then Or.inl ⟨⟨v.val, hv⟩, Fin.ext rfl⟩
  else Or.inr ⟨⟨v.val - p, by omega⟩, Fin.ext (by simp; omega)⟩

/-- Uniqueness in Case 1 (`r = 2, m = 0`): every symplectic graph has the same edge set as `Γ_p`. -/
theorem symplectic_case1_edges_eq {p : ℕ} {G : AdmissibleGraph (p + 2) 0}
    (hG : G.IsSymplectic p 2 0) : G.edges.toFinset = (gammaGraph p).edges.toFinset := by
  have htarget : ∀ e ∈ G.edges,
      e.2 = Sum.inl (Fin.natAdd p 0) ∨ e.2 = Sum.inl (Fin.natAdd p 1) := by
    intro e he; rcases he2 : e.2 with w | b
    · rcases split_fin_add w with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact False.elim (ne_target_of_inDegree_zero hG he i he2)
      · fin_cases j <;> simp
    · exact b.elim0
  ext e; simp only [List.mem_toFinset, gammaGraph_edges, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · intro he; rcases split_fin_add e.1 with ⟨i, hi⟩ | ⟨j, hj⟩
    · rcases htarget e he with h0 | h1
      · exact Or.inr ⟨i, Or.inl (Prod.ext hi h0)⟩
      · exact Or.inr ⟨i, Or.inr (Prod.ext hi h1)⟩
    · fin_cases j <;> rcases htarget e he with h0 | h1
      · exact absurd (hj ▸ h0) (G.no_loops e he)
      · exact Or.inl (Or.inl (Prod.ext hj h1))
      · exact Or.inl (Or.inr (Prod.ext hj h0))
      · exact absurd (hj ▸ h1) (G.no_loops e he)
  · intro he
    have hpair := fun i : Fin p ↦ mem_pair_of_outDegree_two G (Fin.castAdd 2 i)
      (by simp [Fin.ext_iff]) (fun e he _ ↦ htarget e he) (hG.1 i).1
    rcases he with (rfl | rfl) | ⟨i, rfl | rfl⟩
    · exact mem_of_outDegree_one G _ (fun e he hs ↦ by
        rcases htarget e he with h0 | h1
        · exact absurd (hs ▸ h0) (G.no_loops e he)
        · exact h1) (hG.2 0)
    · exact mem_of_outDegree_one G _ (fun e he hs ↦ by
        rcases htarget e he with h0 | h1
        · exact h0
        · exact absurd (hs ▸ h1) (G.no_loops e he)) (hG.2 1)
    · exact (hpair i).1
    · exact (hpair i).2

/-- Uniqueness in Case 2 (`r = 1, m = 1`): every symplectic graph has the same edge set as `Υ_p`. -/
theorem symplectic_case2_edges_eq {p : ℕ} {G : AdmissibleGraph (p + 1) 1}
    (hG : G.IsSymplectic p 1 1) : G.edges.toFinset = (upsilonGraph p).edges.toFinset := by
  have htarget : ∀ e ∈ G.edges, e.2 = Sum.inl (Fin.natAdd p 0) ∨ e.2 = Sum.inr 0 := by
    intro e he; rcases he2 : e.2 with w | b
    · rcases split_fin_add w with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact False.elim (ne_target_of_inDegree_zero hG he i he2)
      · fin_cases j; simp
    · fin_cases b; simp
  ext e; simp only [List.mem_toFinset, upsilonGraph_edges, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · intro he; rcases split_fin_add e.1 with ⟨i, hi⟩ | ⟨j, hj⟩
    · rcases htarget e he with h0 | h1
      · exact Or.inr ⟨i, Or.inl (Prod.ext hi h0)⟩
      · exact Or.inr ⟨i, Or.inr (Prod.ext hi h1)⟩
    · fin_cases j; rcases htarget e he with h0 | h1
      · exact absurd (hj ▸ h0) (G.no_loops e he)
      · exact Or.inl (Prod.ext hj h1)
  · intro he
    have hpair := fun i : Fin p ↦ mem_pair_of_outDegree_two G (Fin.castAdd 1 i) (by simp)
      (fun e he _ ↦ htarget e he) (hG.1 i).1
    rcases he with rfl | ⟨i, rfl | rfl⟩
    · exact mem_of_outDegree_one G _ (fun e he hs ↦ by
        rcases htarget e he with h0 | h1
        · exact absurd (hs ▸ h0) (G.no_loops e he)
        · exact h1) (hG.2 0)
    · exact (hpair i).1
    · exact (hpair i).2

/-- Uniqueness in Case 3 (`r = 0, m = 2`): every symplectic graph has the same edge set as `Λ_p`. -/
theorem symplectic_case3_edges_eq {p : ℕ} {G : AdmissibleGraph p 2}
    (hG : G.IsSymplectic p 0 2) : G.edges.toFinset = (lambdaGraph p).edges.toFinset := by
  have htarget : ∀ e ∈ G.edges, e.2 = Sum.inr 0 ∨ e.2 = Sum.inr 1 := by
    intro e he; rcases he2 : e.2 with w | b
    · exact False.elim (ne_target_of_inDegree_zero hG he w (by simpa [Fin.ext_iff] using he2))
    · fin_cases b <;> simp
  ext e; simp only [List.mem_toFinset, lambdaGraph_edges, List.mem_flatMap, List.mem_finRange,
    true_and, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro he; rcases htarget e he with h0 | h1
    · exact ⟨e.1, Or.inl (Prod.ext rfl h0)⟩
    · exact ⟨e.1, Or.inr (Prod.ext rfl h1)⟩
  · intro he
    have hpair := fun i : Fin p ↦ mem_pair_of_outDegree_two G (Fin.castAdd 0 i) (by simp)
      (fun e he _ ↦ htarget e he) (hG.1 i).1
    rcases he with ⟨i, rfl | rfl⟩ <;> [exact (hpair i).1; exact (hpair i).2]

end Papers.arxiv_1912_08742

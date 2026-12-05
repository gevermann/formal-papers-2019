module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Dubrovin, "Topological linear
   spaces of formal linear sums and continuous linear operators", arXiv:1907.00404 (v1),
   https://arxiv.org/abs/1907.00404. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1907_00404.OperatorRing

/-!
# Continuous Operator Ring and Strong Convergence

Continuation of Section 9 ("The ring of continuous operators", `main.tex:1875-2044`) from
Nikolay Dubrovin (`arXiv:1907.00404v1`):

- `Proposition \ref{prop:Assoc}` (`pairing_vecMulMat_eq_pairing_matMulVec`).
- `M(𝔊)` and `Theorem \ref{thm:Ring}` (`ContinuousOpMatrix`, its `Ring` structure without
  discrete-topology assumptions on `K`, and `continuousOpRingEquiv`).
- `L(ℌ, 𝔊)` and `Proposition \ref{cc}` repaired (`tendsto_leftMul_of_tendsto_dekFilter` in
  `T(ℌ)`, `tendsto_rightMul_of_tendsto_dekFilter` in `T(𝔊⊥*)`, and `CLM` corollaries).
- Density of `M₀(𝔊)` in `M(𝔊)` (`Remark`, `main.tex:2035-2043`,
  `denseRange_finitaryToContinuousHom`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1907_00404

open Filter TopologicalSpace
open scoped Topology

/-! ### Pairing associativity (`Proposition \ref{prop:Assoc}`) -/

section PairingAssociativity

/-- `Proposition \ref{prop:Assoc}`: for balanced filters `𝔊, ℌ` and `Φ` with
`zeroSet (Function.uncurry Φ) ∈ dekFilter ℌ (filterAdjoint 𝔊)`, all products `(γ · Φ) · a` and
`γ · (Φ · a)` are defined and equal. -/
theorem pairing_vecMulMat_eq_pairing_matMulVec {G H K : Type*} [InvolutiveStar G]
    [InvolutiveStar H] [DivisionRing K] [TopologicalSpace K] [DiscreteTopology K]
    {𝔊 : Filter G} {ℌ : Filter H} (h𝔊 : IsBalanced 𝔊) (hℌ : IsBalanced ℌ)
    (γ : FunctSpace H K (filterAdjoint ℌ)) (a : FunctSpace G K 𝔊) {Φ : Matrix H G K}
    (hΦ : zeroSet (Function.uncurry Φ) ∈ dekFilter ℌ (filterAdjoint 𝔊)) :
    VecMulMatDefined (γ : H → K) Φ ∧ zeroSet (vecMulMat (γ : H → K) Φ) ∈ filterAdjoint 𝔊 ∧
      MatMulVecDefined Φ (a : G → K) ∧ zeroSet (matMulVec Φ (a : G → K)) ∈ ℌ ∧
      HasFinitePairing (vecMulMat (γ : H → K) Φ) (a : G → K) ∧
      HasFinitePairing (γ : H → K) (matMulVec Φ (a : G → K)) ∧
      pairing (vecMulMat (γ : H → K) Φ) (a : G → K) =
        pairing (γ : H → K) (matMulVec Φ (a : G → K)) := by
  rcases satisfiesM1_and_m2_of_mem_dekFilter hΦ with ⟨hm1, hm2⟩
  have hΦ_adj : zeroSet (Function.uncurry Φ) ∈
      dekFilter (filterAdjoint (filterAdjoint ℌ)) (filterAdjoint 𝔊) := by
    rwa [filterAdjoint_filterAdjoint_eq_filterPerp_filterPerp, isBalanced_iff.mp hℌ]
  rcases satisfiesM1Right_and_m2Right_of_mem_dekFilter hΦ_adj with ⟨hm1R, hm2R⟩
  have hvec_mem := vecMulMat_mem_funct_of_satisfiesM2Right hm2R γ
  have hmat_mem := matMulVec_mem_funct_of_satisfiesM2 hm2 a
  refine ⟨vecMulMatDefined_of_satisfiesM1Right hm1R γ, hvec_mem,
    matMulVecDefined_of_satisfiesM1 hm1 a, hmat_mem,
    hasFinitePairing_of_mem_funct_adjoint hvec_mem a.zeroSet_mem,
    hasFinitePairing_of_mem_funct_adjoint γ.zeroSet_mem hmat_mem, ?_⟩
  let γΦ : FunctSpace G K (filterAdjoint 𝔊) := ⟨vecMulMat (γ : H → K) Φ, hvec_mem⟩
  let ψ₁ : FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] K := pairingForm γΦ
  let ψ₂ : FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] K := (pairingForm γ).comp (leftMulCLM hm1 hm2)
  have hcol : HasSum (fun g : G ↦ MulOpposite.op (a g) • colDeltaFunct h𝔊.le_cofinite g) a := by
    have hfun : (fun g : G ↦ MulOpposite.op (a g) • colDeltaFunct h𝔊.le_cofinite g) =
        fun g ↦ ⟨MulOpposite.op (a g) • colDelta (K := K) g,
          (col_filterHasSum a).zeroSet_mem_term g⟩ :=
      funext fun g ↦ FunctSpace.ext fun x ↦ by simp [FunctSpace.op_smul_apply, colDeltaFunct_apply]
    simpa only [hfun] using col_hasSum_functSpace a
  have hsum₁ : HasSum (fun g : G ↦ ψ₁ (MulOpposite.op (a g) • colDeltaFunct h𝔊.le_cofinite g))
      (ψ₁ a) := hcol.map ψ₁.toAddMonoidHom ψ₁.continuous
  have hsum₂ : HasSum (fun g : G ↦ ψ₂ (MulOpposite.op (a g) • colDeltaFunct h𝔊.le_cofinite g))
      (ψ₂ a) := hcol.map ψ₂.toAddMonoidHom ψ₂.continuous
  have hterm : (fun g : G ↦ ψ₁ (MulOpposite.op (a g) • colDeltaFunct h𝔊.le_cofinite g)) =
      fun g : G ↦ ψ₂ (MulOpposite.op (a g) • colDeltaFunct h𝔊.le_cofinite g) := funext fun g ↦ by
    rw [ψ₁.map_smul, ψ₂.map_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op]; congr 1
    change pairingForm γΦ (colDeltaFunct h𝔊.le_cofinite g) =
      pairingForm γ (leftMulCLM hm1 hm2 (colDeltaFunct h𝔊.le_cofinite g))
    rw [pairingForm_apply, pairingForm_apply, coe_leftMulCLM, matMulVec_colDeltaFunct]
    have hL : pairing (γΦ : G → K) (colDeltaFunct h𝔊.le_cofinite g : G → K) =
        vecMulMat (γ : H → K) Φ (Star.star g) := by
      rw [pairing_apply, finsum_eq_single _ (Star.star g)]
      · rw [star_star, colDeltaFunct_apply_self, mul_one]; rfl
      · intro x hx
        rw [colDeltaFunct_apply_ne h𝔊.le_cofinite fun heq ↦ hx (by rw [← heq, star_star]),
          mul_zero]
    rw [hL, vecMulMat_apply, pairing_eq_star_left]
    exact finsum_congr fun h ↦ by rw [matCol_apply]
  rw [← hterm] at hsum₂
  simpa [ψ₁, ψ₂, γΦ, pairingForm_apply, coe_leftMulCLM] using hsum₁.unique hsum₂

end PairingAssociativity

/-! ### Continuous operator ring `M(𝔊)` (`Theorem \ref{thm:Ring}`) -/

section ContinuousOperatorRing

/-- The ring `M(𝔊)` of continuous operator matrices `Φ : Matrix G G K` with
`zeroSet (Function.uncurry Φ) ∈ dekFilter 𝔊 (filterAdjoint 𝔊)` (`Theorem \ref{thm:Ring}`). -/
@[ext] structure ContinuousOpMatrix (G K : Type*) [Star G] [Zero K] {𝔊 : Filter G}
    (h𝔊 : IsBalanced 𝔊) where
  /-- Underlying `G × G` matrix. -/
  toMatrix : Matrix G G K
  /-- Membership of the zero set in `dekFilter 𝔊 (filterAdjoint 𝔊)`. -/
  zeroSet_mem' : zeroSet (Function.uncurry toMatrix) ∈ dekFilter 𝔊 (filterAdjoint 𝔊)

theorem ContinuousOpMatrix.toMatrix_injective {G K : Type*} [Star G] [Zero K] {𝔊 : Filter G}
    {h𝔊 : IsBalanced 𝔊} :
    Function.Injective
      (ContinuousOpMatrix.toMatrix : ContinuousOpMatrix G K h𝔊 → Matrix G G K) :=
  fun _ _ h ↦ ContinuousOpMatrix.ext h

theorem ContinuousOpMatrix.zeroSet_mem {G K : Type*} [Star G] [Zero K] {𝔊 : Filter G}
    {h𝔊 : IsBalanced 𝔊} (Φ : ContinuousOpMatrix G K h𝔊) :
    zeroSet (Function.uncurry Φ.toMatrix) ∈ dekFilter 𝔊 (filterAdjoint 𝔊) :=
  Φ.zeroSet_mem'

/-- The `*`-twisted identity matrix `matUnit G K` belongs to `dekFilter 𝔊 (filterAdjoint 𝔊)`
for any balanced filter `𝔊`. -/
theorem matUnit_mem_dekFilter {G K : Type*} [InvolutiveStar G] [Zero K] [One K]
    {𝔊 : Filter G} (h𝔊 : IsBalanced 𝔊) :
    zeroSet (Function.uncurry (matUnit G K)) ∈ dekFilter 𝔊 (filterAdjoint 𝔊) := by
  rw [mem_dekFilter_iff_satisfiesM1_and_m2_of_isBalanced_right h𝔊, satisfiesM1_iff, satisfiesM2_iff]
  refine ⟨fun B hB ↦ ?_, fun A hA ↦ ?_⟩
  · have hB' : Star.star '' B ∈ filterAdjoint 𝔊 := by
      rw [filterAdjoint_apply, mem_filterStar_iff]
      simpa only [Set.image_image, star_star, Set.image_id'] using hB
    refine Filter.mem_of_superset hB' ?_; rintro _ ⟨b, hb, rfl⟩
    refine Set.mem_iInter₂.mpr fun s hs ↦ mem_zeroSet_iff.mpr ?_
    rw [matRow_apply, matUnit_apply_ne_star fun hsb ↦ hs (by rw [star_star] at hsb; exact hsb ▸ hb)]
  · refine Filter.mem_of_superset hA fun g hg ↦ Set.mem_iInter₂.mpr fun t ht ↦ ?_
    rw [mem_zeroSet_iff, matCol_apply,
      matUnit_apply_ne_star fun hgt ↦ ht (by rw [star_star] at hgt; exact hgt ▸ hg)]

/-- The `*`-twisted product of two `dekFilter`-bounded matrices is everywhere defined. -/
theorem matMulDefined_of_mem_dekFilter {J H G K : Type*} [InvolutiveStar H] [InvolutiveStar G]
    [MulZeroClass K] {𝔍 : Filter J} {ℌ : Filter H} {𝔊 : Filter G} (h𝔊 : 𝔊 ≤ Filter.cofinite)
    {Φ : Matrix J H K} {Ψ : Matrix H G K}
    (hΦ : zeroSet (Function.uncurry Φ) ∈ dekFilter 𝔍 (filterAdjoint ℌ))
    (hΨ : zeroSet (Function.uncurry Ψ) ∈ dekFilter ℌ (filterAdjoint 𝔊)) :
    MatMulDefined Φ Ψ := by
  have hm1Φ := (satisfiesM1_and_m2_of_mem_dekFilter hΦ).1
  have hm2Ψ := (satisfiesM1_and_m2_of_mem_dekFilter hΨ).2
  rw [matMulDefined_iff]; intro j g
  have hrow : zeroSet (Φ j) ∈ filterAdjoint ℌ := by
    have hr := zeroSet_matRow_mem_filterAdjoint_of_satisfiesM1 hm1Φ j
    rwa [show matRow Φ j = Φ j from funext fun h ↦ matRow_apply Φ j h] at hr
  have hcol : zeroSet (fun h : H ↦ Ψ h g) ∈ ℌ := by
    have hm := (satisfiesM2_iff.mp hm2Ψ) ({Star.star g}ᶜ)
      (h𝔊 (by simp [Filter.mem_cofinite]))
    rw [_root_.compl_compl, Set.biInter_singleton, star_star] at hm
    rwa [show (fun h : H ↦ Ψ h g) = matCol Ψ g from funext fun h ↦ (matCol_apply Ψ g h).symm]
  exact hasFiniteSupport_mul_star (hasFinitePairing_of_mem_funct_adjoint hrow hcol)

/-- Associativity `(Φ · Ψ) · a = Φ · (Ψ · a)` for `dekFilter`-bounded matrices (without external
topological assumptions on `K`). -/
theorem matMul_matMulVec_eq {J H G K : Type*} [InvolutiveStar G] [InvolutiveStar H]
    [DivisionRing K] {𝔊 : Filter G} {ℌ : Filter H} {𝔍 : Filter J}
    (h𝔊 : IsBalanced 𝔊) (hℌ : IsBalanced ℌ)
    {Φ : Matrix J H K} {Ψ : Matrix H G K}
    (hΦ : zeroSet (Function.uncurry Φ) ∈ dekFilter 𝔍 (filterAdjoint ℌ))
    (hΨ : zeroSet (Function.uncurry Ψ) ∈ dekFilter ℌ (filterAdjoint 𝔊))
    (a : FunctSpace G K 𝔊) :
    MatMulVecDefined (matMul Φ Ψ) (a : G → K) ∧
      matMulVec (matMul Φ Ψ) (a : G → K) = matMulVec Φ (matMulVec Ψ (a : G → K)) := by
  let _ : TopologicalSpace K := ⊥; let _ : DiscreteTopology K := ⟨rfl⟩
  have hm1Φ := (satisfiesM1_and_m2_of_mem_dekFilter hΦ).1
  have hassoc : ∀ j : J, HasFinitePairing (matRow (matMul Φ Ψ) j) (a : G → K) ∧
      matMulVec (matMul Φ Ψ) (a : G → K) j = matMulVec Φ (matMulVec Ψ (a : G → K)) j := fun j ↦ by
    let γ : FunctSpace H K (filterAdjoint ℌ) :=
      ⟨matRow Φ j, zeroSet_matRow_mem_filterAdjoint_of_satisfiesM1 hm1Φ j⟩
    have hP := pairing_vecMulMat_eq_pairing_matMulVec h𝔊 hℌ γ a hΨ
    refine ⟨?_, ?_⟩
    · have hfp := hP.2.2.2.2.1
      change HasFinitePairing (vecMulMat (matRow Φ j) Ψ) (a : G → K) at hfp; rwa [matRow_matMul]
    · rw [matMulVec_apply_eq_pairing, matMulVec_apply_eq_pairing]
      have heq := hP.2.2.2.2.2.2
      change pairing (vecMulMat (matRow Φ j) Ψ) (a : G → K) =
        pairing (matRow Φ j) (matMulVec Ψ (a : G → K)) at heq; rwa [matRow_matMul]
  exact ⟨matMulVecDefined_of_forall_hasFinitePairing fun j ↦ (hassoc j).1,
    funext fun j ↦ (hassoc j).2⟩

/-- The `*`-twisted product of two `dekFilter`-bounded matrices lies in `dekFilter` (without
external topological assumptions on `K`). -/
theorem matMul_mem_dekFilter {J H G K : Type*} [InvolutiveStar G] [InvolutiveStar H]
    [DivisionRing K] {𝔊 : Filter G} {ℌ : Filter H} {𝔍 : Filter J}
    (h𝔊 : IsBalanced 𝔊) (hℌ : IsBalanced ℌ) (h𝔍 : IsBalanced 𝔍)
    {Φ : Matrix J H K} {Ψ : Matrix H G K}
    (hΦ : zeroSet (Function.uncurry Φ) ∈ dekFilter 𝔍 (filterAdjoint ℌ))
    (hΨ : zeroSet (Function.uncurry Ψ) ∈ dekFilter ℌ (filterAdjoint 𝔊)) :
    zeroSet (Function.uncurry (matMul Φ Ψ)) ∈ dekFilter 𝔍 (filterAdjoint 𝔊) := by
  rcases satisfiesM1_and_m2_of_mem_dekFilter hΦ with ⟨hm1Φ, hm2Φ⟩
  rcases satisfiesM1_and_m2_of_mem_dekFilter hΨ with ⟨hm1Ψ, hm2Ψ⟩
  refine (isLeftMulContinuous_iff_mem_dekFilter h𝔊 h𝔍 (matMul Φ Ψ)).mp ?_
  rw [isLeftMulContinuous_iff]
  refine ⟨(leftMulCLM hm1Φ hm2Φ).comp (leftMulCLM hm1Ψ hm2Ψ), fun a ↦ ?_⟩
  have hm := matMul_matMulVec_eq h𝔊 hℌ hΦ hΨ a
  refine ⟨hm.1, ?_⟩
  change ((leftMulCLM hm1Φ hm2Φ) ((leftMulCLM hm1Ψ hm2Ψ) a) : J → K) =
    matMulVec (matMul Φ Ψ) (a : G → K)
  rw [coe_leftMulCLM, coe_leftMulCLM, hm.2]

private theorem zeroSet_uncurry_zero_mem {G K : Type*} [Zero K] (𝔉 : Filter (G × G)) :
    zeroSet (Function.uncurry (0 : Matrix G G K)) ∈ 𝔉 :=
  Filter.mem_of_superset Filter.univ_mem fun ⟨_, _⟩ _ ↦ mem_zeroSet_iff.mpr rfl

private theorem zeroSet_uncurry_comp_mem {G K : Type*} [Zero K] {𝔉 : Filter (G × G)}
    {Φ Ψ : Matrix G G K} (hΦ : zeroSet (Function.uncurry Φ) ∈ 𝔉)
    (hzero : ∀ h g, Φ h g = 0 → Ψ h g = 0) : zeroSet (Function.uncurry Ψ) ∈ 𝔉 :=
  Filter.mem_of_superset hΦ fun ⟨h, g⟩ hg ↦ by
    have h0 : Function.uncurry Φ (h, g) = 0 := mem_zeroSet_iff.mp hg
    rw [mem_zeroSet_iff]; exact hzero h g h0

instance instZeroContinuousOpMatrix {G K : Type*} [Star G] [Zero K] {𝔊 : Filter G}
    (h𝔊 : IsBalanced 𝔊) : Zero (ContinuousOpMatrix G K h𝔊) :=
  ⟨⟨0, by exact zeroSet_uncurry_zero_mem _⟩⟩
instance instInhabitedContinuousOpMatrix {G K : Type*} [Star G] [Zero K] {𝔊 : Filter G}
    (h𝔊 : IsBalanced 𝔊) : Inhabited (ContinuousOpMatrix G K h𝔊) := ⟨0⟩
noncomputable instance instOneContinuousOpMatrix {G K : Type*} [InvolutiveStar G] [Zero K] [One K]
    {𝔊 : Filter G} (h𝔊 : IsBalanced 𝔊) : One (ContinuousOpMatrix G K h𝔊) :=
  ⟨⟨matUnit G K, matUnit_mem_dekFilter h𝔊⟩⟩
instance instAddContinuousOpMatrix {G K : Type*} [Star G] [AddZeroClass K] {𝔊 : Filter G}
    (h𝔊 : IsBalanced 𝔊) : Add (ContinuousOpMatrix G K h𝔊) :=
  ⟨fun Φ Ψ ↦ ⟨Φ.toMatrix + Ψ.toMatrix,
    Filter.mem_of_superset (Filter.inter_mem Φ.zeroSet_mem Ψ.zeroSet_mem)
      (zeroSet_add_superset (Function.uncurry Φ.toMatrix) (Function.uncurry Ψ.toMatrix))⟩⟩
instance instNegContinuousOpMatrix {G K : Type*} [Star G] [AddGroup K] {𝔊 : Filter G}
    (h𝔊 : IsBalanced 𝔊) : Neg (ContinuousOpMatrix G K h𝔊) :=
  ⟨fun Φ ↦ ⟨-Φ.toMatrix, by
    exact zeroSet_uncurry_comp_mem Φ.zeroSet_mem fun _ _ h0 ↦ neg_eq_zero.mpr h0⟩⟩
instance instSubContinuousOpMatrix {G K : Type*} [Star G] [AddGroup K] {𝔊 : Filter G}
    (h𝔊 : IsBalanced 𝔊) : Sub (ContinuousOpMatrix G K h𝔊) :=
  ⟨fun Φ Ψ ↦ ⟨Φ.toMatrix - Ψ.toMatrix, by
    refine Filter.mem_of_superset (Filter.inter_mem Φ.zeroSet_mem Ψ.zeroSet_mem)
      fun ⟨h, g⟩ ⟨h1, h2⟩ ↦ ?_
    have h1' : Function.uncurry Φ.toMatrix (h, g) = 0 := mem_zeroSet_iff.mp h1
    have h2' : Function.uncurry Ψ.toMatrix (h, g) = 0 := mem_zeroSet_iff.mp h2
    rw [mem_zeroSet_iff]
    change Function.uncurry Φ.toMatrix (h, g) - Function.uncurry Ψ.toMatrix (h, g) = 0
    rw [h1', h2', sub_zero]⟩⟩
noncomputable instance instMulContinuousOpMatrix {G K : Type*} [InvolutiveStar G]
    [DivisionRing K] {𝔊 : Filter G} (h𝔊 : IsBalanced 𝔊) : Mul (ContinuousOpMatrix G K h𝔊) :=
  ⟨fun Φ Ψ ↦ ⟨matMul Φ.toMatrix Ψ.toMatrix,
    matMul_mem_dekFilter h𝔊 h𝔊 h𝔊 Φ.zeroSet_mem Ψ.zeroSet_mem⟩⟩
instance instSMulNatContinuousOpMatrix {G K : Type*} [Star G] [AddMonoid K] {𝔊 : Filter G}
    (h𝔊 : IsBalanced 𝔊) : SMul ℕ (ContinuousOpMatrix G K h𝔊) :=
  ⟨fun n Φ ↦ ⟨n • Φ.toMatrix, by
    exact zeroSet_uncurry_comp_mem Φ.zeroSet_mem fun h g h0 ↦ by
      change n • Φ.toMatrix h g = 0; rw [h0, smul_zero]⟩⟩
instance instSMulIntContinuousOpMatrix {G K : Type*} [Star G] [AddGroup K] {𝔊 : Filter G}
    (h𝔊 : IsBalanced 𝔊) : SMul ℤ (ContinuousOpMatrix G K h𝔊) :=
  ⟨fun z Φ ↦ ⟨z • Φ.toMatrix, by
    exact zeroSet_uncurry_comp_mem Φ.zeroSet_mem fun h g h0 ↦ by
      change z • Φ.toMatrix h g = 0; rw [h0, smul_zero]⟩⟩

@[simp] theorem ContinuousOpMatrix.toMatrix_zero {G K : Type*} [Star G] [Zero K] {𝔊 : Filter G}
    {h𝔊 : IsBalanced 𝔊} : (0 : ContinuousOpMatrix G K h𝔊).toMatrix = 0 := by rfl
@[simp] theorem ContinuousOpMatrix.toMatrix_one {G K : Type*} [InvolutiveStar G] [Zero K]
    [One K] {𝔊 : Filter G} {h𝔊 : IsBalanced 𝔊} :
    (1 : ContinuousOpMatrix G K h𝔊).toMatrix = matUnit G K := by rfl
@[simp] theorem ContinuousOpMatrix.toMatrix_add {G K : Type*} [Star G] [AddZeroClass K]
    {𝔊 : Filter G} {h𝔊 : IsBalanced 𝔊} (Φ Ψ : ContinuousOpMatrix G K h𝔊) :
    (Φ + Ψ).toMatrix = Φ.toMatrix + Ψ.toMatrix := by rfl
@[simp] theorem ContinuousOpMatrix.toMatrix_neg {G K : Type*} [Star G] [AddGroup K]
    {𝔊 : Filter G} {h𝔊 : IsBalanced 𝔊} (Φ : ContinuousOpMatrix G K h𝔊) :
    (-Φ).toMatrix = -Φ.toMatrix := by rfl
@[simp] theorem ContinuousOpMatrix.toMatrix_sub {G K : Type*} [Star G] [AddGroup K]
    {𝔊 : Filter G} {h𝔊 : IsBalanced 𝔊} (Φ Ψ : ContinuousOpMatrix G K h𝔊) :
    (Φ - Ψ).toMatrix = Φ.toMatrix - Ψ.toMatrix := by rfl
@[simp] theorem ContinuousOpMatrix.toMatrix_mul {G K : Type*} [InvolutiveStar G]
    [DivisionRing K] {𝔊 : Filter G} {h𝔊 : IsBalanced 𝔊} (Φ Ψ : ContinuousOpMatrix G K h𝔊) :
    (Φ * Ψ).toMatrix = matMul Φ.toMatrix Ψ.toMatrix := by rfl

instance instAddCommGroupContinuousOpMatrix {G K : Type*} [Star G] [AddCommGroup K]
    {𝔊 : Filter G} (h𝔊 : IsBalanced 𝔊) : AddCommGroup (ContinuousOpMatrix G K h𝔊) :=
  ContinuousOpMatrix.toMatrix_injective.addCommGroup _ ContinuousOpMatrix.toMatrix_zero
    ContinuousOpMatrix.toMatrix_add ContinuousOpMatrix.toMatrix_neg
    ContinuousOpMatrix.toMatrix_sub (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)

private noncomputable def continuousOpToEnd {G K : Type*} [InvolutiveStar G] [DivisionRing K]
    {𝔊 : Filter G} {h𝔊 : IsBalanced 𝔊} (Φ : ContinuousOpMatrix G K h𝔊) :
    FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] FunctSpace G K 𝔊 :=
  leftMulCLM (satisfiesM1_and_m2_of_mem_dekFilter Φ.zeroSet_mem).1
    (satisfiesM1_and_m2_of_mem_dekFilter Φ.zeroSet_mem).2

private theorem continuousOpToEnd_injective {G K : Type*} [InvolutiveStar G] [DivisionRing K]
    {𝔊 : Filter G} (h𝔊 : IsBalanced 𝔊) :
    Function.Injective (continuousOpToEnd (G := G) (K := K) (h𝔊 := h𝔊)) := by
  intro Φ Ψ h; refine ContinuousOpMatrix.ext ?_
  have hL := matrixOfMap_leftMulCLM h𝔊.le_cofinite
    (satisfiesM1_and_m2_of_mem_dekFilter Φ.zeroSet_mem).1
    (satisfiesM1_and_m2_of_mem_dekFilter Φ.zeroSet_mem).2
  have hR := matrixOfMap_leftMulCLM h𝔊.le_cofinite
    (satisfiesM1_and_m2_of_mem_dekFilter Ψ.zeroSet_mem).1
    (satisfiesM1_and_m2_of_mem_dekFilter Ψ.zeroSet_mem).2
  change leftMulCLM _ _ = leftMulCLM _ _ at h; rw [← hL, ← hR, h]

private theorem continuousOpToEnd_zero {G K : Type*} [InvolutiveStar G] [DivisionRing K]
    {𝔊 : Filter G} {h𝔊 : IsBalanced 𝔊} :
    continuousOpToEnd (0 : ContinuousOpMatrix G K h𝔊) = 0 := by
  ext a g; change leftMulCLM _ _ a g = 0
  rw [leftMulCLM_apply, ContinuousOpMatrix.toMatrix_zero]; simp [matMulVec_apply]

private theorem continuousOpToEnd_one {G K : Type*} [InvolutiveStar G] [DivisionRing K]
    {𝔊 : Filter G} {h𝔊 : IsBalanced 𝔊} :
    continuousOpToEnd (1 : ContinuousOpMatrix G K h𝔊) = 1 := by
  ext a g; change leftMulCLM _ _ a g = a g
  rw [leftMulCLM_apply, ContinuousOpMatrix.toMatrix_one, matMulVec_apply, finsum_eq_single _ g]
  · rw [matUnit_apply_star (star_star g).symm, one_mul]
  · intro x hx; rw [matUnit_apply_ne_star (fun hgx ↦ hx (by rw [hgx, star_star])), zero_mul]

private theorem continuousOpToEnd_add {G K : Type*} [InvolutiveStar G] [DivisionRing K]
    {𝔊 : Filter G} {h𝔊 : IsBalanced 𝔊} (Φ Ψ : ContinuousOpMatrix G K h𝔊) :
    continuousOpToEnd (Φ + Ψ) = continuousOpToEnd Φ + continuousOpToEnd Ψ := by
  ext a g
  have hmΦ := (matMulVecDefined_iff.mp (matMulVecDefined_of_satisfiesM1
    (satisfiesM1_and_m2_of_mem_dekFilter Φ.zeroSet_mem).1 a)) g
  have hmΨ := (matMulVecDefined_iff.mp (matMulVecDefined_of_satisfiesM1
    (satisfiesM1_and_m2_of_mem_dekFilter Ψ.zeroSet_mem).1 a)) g
  change leftMulCLM _ _ a g = leftMulCLM _ _ a g + leftMulCLM _ _ a g
  simp only [leftMulCLM_apply, ContinuousOpMatrix.toMatrix_add, matMulVec_apply,
    Matrix.add_apply, add_mul]
  exact finsum_add_distrib hmΦ hmΨ

private theorem continuousOpToEnd_mul {G K : Type*} [InvolutiveStar G] [DivisionRing K]
    {𝔊 : Filter G} {h𝔊 : IsBalanced 𝔊} (Φ Ψ : ContinuousOpMatrix G K h𝔊) :
    continuousOpToEnd (Φ * Ψ) = continuousOpToEnd Φ * continuousOpToEnd Ψ := by
  ext a g; change leftMulCLM _ _ a g = leftMulCLM _ _ (leftMulCLM _ _ a) g
  rw [leftMulCLM_apply, leftMulCLM_apply, coe_leftMulCLM, ContinuousOpMatrix.toMatrix_mul,
    (matMul_matMulVec_eq h𝔊 h𝔊 Φ.zeroSet_mem Ψ.zeroSet_mem a).2]

/-- `Theorem \ref{thm:Ring}` (part a): `ContinuousOpMatrix G K h𝔊` is an associative unital ring
(with no topological assumption on `K`). -/
noncomputable instance instRingContinuousOpMatrix {G K : Type*} [InvolutiveStar G]
    [DivisionRing K] {𝔊 : Filter G} (h𝔊 : IsBalanced 𝔊) :
    Ring (ContinuousOpMatrix G K h𝔊) where
  mul_assoc _ _ _ := by
    exact continuousOpToEnd_injective h𝔊 (by simp [continuousOpToEnd_mul, _root_.mul_assoc])
  zero_mul _ := by
    exact continuousOpToEnd_injective h𝔊 (by simp [continuousOpToEnd_mul, continuousOpToEnd_zero])
  mul_zero _ := by
    exact continuousOpToEnd_injective h𝔊 (by simp [continuousOpToEnd_mul, continuousOpToEnd_zero])
  one_mul _ := by
    exact continuousOpToEnd_injective h𝔊 (by simp [continuousOpToEnd_mul, continuousOpToEnd_one])
  mul_one _ := by
    exact continuousOpToEnd_injective h𝔊 (by simp [continuousOpToEnd_mul, continuousOpToEnd_one])
  left_distrib _ _ _ := by
    exact continuousOpToEnd_injective h𝔊
      (by simp [continuousOpToEnd_mul, continuousOpToEnd_add, mul_add])
  right_distrib _ _ _ := by
    exact continuousOpToEnd_injective h𝔊
      (by simp [continuousOpToEnd_mul, continuousOpToEnd_add, add_mul])
  natCast n := n • (1 : ContinuousOpMatrix G K h𝔊)
  natCast_zero := zero_nsmul _
  natCast_succ n := succ_nsmul _ n
  intCast z := z • (1 : ContinuousOpMatrix G K h𝔊)
  intCast_ofNat n := natCast_zsmul _ n
  intCast_negSucc n := by
    change Int.negSucc n • (1 : ContinuousOpMatrix G K h𝔊) =
      -((n + 1 : ℕ) • (1 : ContinuousOpMatrix G K h𝔊))
    rw [← natCast_zsmul, ← neg_zsmul, Int.negSucc_eq, Nat.cast_succ]

/-- `Theorem \ref{thm:Ring}` (parts b–c): ring isomorphism between `ContinuousOpMatrix G K h𝔊`
and the endomorphism ring `FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] FunctSpace G K 𝔊`. -/
noncomputable def continuousOpRingEquiv {G K : Type*} [InvolutiveStar G] [DivisionRing K]
    [TopologicalSpace K] [DiscreteTopology K] {𝔊 : Filter G} (h𝔊 : IsBalanced 𝔊) :
    ContinuousOpMatrix G K h𝔊 ≃+* (FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] FunctSpace G K 𝔊) where
  toFun := continuousOpToEnd
  invFun φ := ⟨matrixOfMap h𝔊.le_cofinite φ, matrixOfMap_mem_dekFilter_of_continuous h𝔊 h𝔊 φ⟩
  left_inv Φ := ContinuousOpMatrix.ext (matrixOfMap_leftMulCLM h𝔊.le_cofinite _ _)
  right_inv φ := (continuousLinearMap_eq_leftMulCLM h𝔊.le_cofinite φ _ _).symm
  map_mul' := by exact continuousOpToEnd_mul
  map_add' := by exact continuousOpToEnd_add

theorem continuousOpRingEquiv_def {G K : Type*} [InvolutiveStar G] [DivisionRing K]
    [TopologicalSpace K] [DiscreteTopology K] {𝔊 : Filter G} (h𝔊 : IsBalanced 𝔊) :
    (continuousOpRingEquiv (G := G) (K := K) h𝔊 :
      ContinuousOpMatrix G K h𝔊 → (FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] FunctSpace G K 𝔊)) =
      fun Φ ↦ leftMulCLM (satisfiesM1_and_m2_of_mem_dekFilter Φ.zeroSet_mem).1
        (satisfiesM1_and_m2_of_mem_dekFilter Φ.zeroSet_mem).2 := by rfl

@[simp] theorem continuousOpRingEquiv_apply {G K : Type*} [InvolutiveStar G] [DivisionRing K]
    [TopologicalSpace K] [DiscreteTopology K] {𝔊 : Filter G} (h𝔊 : IsBalanced 𝔊)
    (Φ : ContinuousOpMatrix G K h𝔊) (a : FunctSpace G K 𝔊) (g : G) :
    continuousOpRingEquiv h𝔊 Φ a g = matMulVec Φ.toMatrix a g := by
  change continuousOpToEnd Φ a g = _; exact leftMulCLM_apply _ _ a g

@[simp] theorem continuousOpRingEquiv_symm_apply {G K : Type*} [InvolutiveStar G]
    [DivisionRing K] [TopologicalSpace K] [DiscreteTopology K] {𝔊 : Filter G}
    (h𝔊 : IsBalanced 𝔊) (φ : FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] FunctSpace G K 𝔊) (h g : G) :
    ((continuousOpRingEquiv h𝔊).symm φ).toMatrix h g =
      φ (colDeltaFunct h𝔊.le_cofinite (Star.star g)) h :=
  matrixOfMap_apply h𝔊.le_cofinite φ h g

theorem coe_continuousOpRingEquiv {G K : Type*} [InvolutiveStar G] [DivisionRing K]
    [TopologicalSpace K] [DiscreteTopology K] {𝔊 : Filter G} (h𝔊 : IsBalanced 𝔊)
    (Φ : ContinuousOpMatrix G K h𝔊) (a : FunctSpace G K 𝔊) :
    (continuousOpRingEquiv h𝔊 Φ a : G → K) = matMulVec Φ.toMatrix a := by
  ext g; exact continuousOpRingEquiv_apply h𝔊 Φ a g

end ContinuousOperatorRing

/-! ### Strong convergence in `L(ℌ, 𝔊)` (`Proposition \ref{cc}` repaired) -/

section OperatorSpaceConvergence

/-- Matrix view of a function on `H × G`. -/
def curryMat {H G K : Type*} (f : (H × G) → K) : Matrix H G K :=
  Matrix.of (Function.curry f)

theorem curryMat_def {H G K : Type*} :
    (curryMat : ((H × G) → K) → Matrix H G K) = fun f ↦ Matrix.of (Function.curry f) := by rfl

@[simp] theorem curryMat_apply {H G K : Type*} (f : (H × G) → K) (h : H) (g : G) :
    curryMat f h g = f (h, g) := by rfl

theorem uncurry_curryMat {H G K : Type*} (f : (H × G) → K) :
    Function.uncurry (curryMat f) = f := by rfl

theorem satisfiesM1_curryMat {G H K : Type*} [InvolutiveStar G] [Zero K]
    {𝔊 : Filter G} {ℌ : Filter H}
    (Φ : FunctSpace (H × G) K (dekFilter ℌ (filterAdjoint 𝔊))) :
    SatisfiesM1 𝔊 ℌ (curryMat (Φ : (H × G) → K)) :=
  (satisfiesM1_and_m2_of_mem_dekFilter (Φ := curryMat (Φ : (H × G) → K)) Φ.zeroSet_mem).1

theorem satisfiesM2_curryMat {G H K : Type*} [InvolutiveStar G] [Zero K]
    {𝔊 : Filter G} {ℌ : Filter H}
    (Φ : FunctSpace (H × G) K (dekFilter ℌ (filterAdjoint 𝔊))) :
    SatisfiesM2 𝔊 ℌ (curryMat (Φ : (H × G) → K)) :=
  (satisfiesM1_and_m2_of_mem_dekFilter (Φ := curryMat (Φ : (H × G) → K)) Φ.zeroSet_mem).2

private theorem mem_dekFilter_adjoint_of_isBalanced {G H K : Type*} [Star G] [InvolutiveStar H]
    [Zero K] {𝔊 : Filter G} {ℌ : Filter H} (hℌ : IsBalanced ℌ)
    (Φ : FunctSpace (H × G) K (dekFilter ℌ (filterAdjoint 𝔊))) :
    zeroSet (Function.uncurry (curryMat (Φ : (H × G) → K))) ∈
      dekFilter (filterAdjoint (filterAdjoint ℌ)) (filterAdjoint 𝔊) := by
  rw [filterAdjoint_filterAdjoint_eq_filterPerp_filterPerp, isBalanced_iff.mp hℌ]
  exact Φ.zeroSet_mem

theorem satisfiesM1Right_curryMat_of_isBalanced {G H K : Type*} [Star G] [InvolutiveStar H]
    [Zero K] {𝔊 : Filter G} {ℌ : Filter H} (hℌ : IsBalanced ℌ)
    (Φ : FunctSpace (H × G) K (dekFilter ℌ (filterAdjoint 𝔊))) :
    SatisfiesM1Right (filterAdjoint ℌ) (filterAdjoint 𝔊) (curryMat (Φ : (H × G) → K)) :=
  (satisfiesM1Right_and_m2Right_of_mem_dekFilter
    (Ψ := curryMat (Φ : (H × G) → K)) (mem_dekFilter_adjoint_of_isBalanced hℌ Φ)).1

theorem satisfiesM2Right_curryMat_of_isBalanced {G H K : Type*} [Star G] [InvolutiveStar H]
    [Zero K] {𝔊 : Filter G} {ℌ : Filter H} (hℌ : IsBalanced ℌ)
    (Φ : FunctSpace (H × G) K (dekFilter ℌ (filterAdjoint 𝔊))) :
    SatisfiesM2Right (filterAdjoint ℌ) (filterAdjoint 𝔊) (curryMat (Φ : (H × G) → K)) :=
  (satisfiesM1Right_and_m2Right_of_mem_dekFilter
    (Ψ := curryMat (Φ : (H × G) → K)) (mem_dekFilter_adjoint_of_isBalanced hℌ Φ)).2

/-- Well-definedness and range membership for `matMulVec (curryMat Φ) a` without assuming
balancedness. -/
theorem matMulVec_curryMat_mem {G H K : Type*} [InvolutiveStar G] [NonUnitalNonAssocSemiring K]
    {𝔊 : Filter G} {ℌ : Filter H}
    (Φ : FunctSpace (H × G) K (dekFilter ℌ (filterAdjoint 𝔊))) (a : FunctSpace G K 𝔊) :
    MatMulVecDefined (curryMat (Φ : (H × G) → K)) (a : G → K) ∧
      zeroSet (matMulVec (curryMat (Φ : (H × G) → K)) (a : G → K)) ∈ ℌ :=
  ⟨matMulVecDefined_of_satisfiesM1 (satisfiesM1_curryMat Φ) a,
    matMulVec_mem_funct_of_satisfiesM2 (satisfiesM2_curryMat Φ) a⟩

/-- Well-definedness and range membership for `vecMulMat γ (curryMat Φ)` without assuming
balancedness. -/
theorem vecMulMat_curryMat_mem {G H K : Type*} [Star G] [InvolutiveStar H]
    [NonUnitalNonAssocSemiring K] {𝔊 : Filter G} {ℌ : Filter H}
    (γ : FunctSpace H K (filterAdjoint ℌ))
    (Φ : FunctSpace (H × G) K (dekFilter ℌ (filterAdjoint 𝔊))) :
    VecMulMatDefined (γ : H → K) (curryMat (Φ : (H × G) → K)) ∧
      zeroSet (vecMulMat (γ : H → K) (curryMat (Φ : (H × G) → K))) ∈ filterAdjoint 𝔊 := by
  have hΦ := mem_dekFilter_iff.mp Φ.zeroSet_mem
  refine ⟨vecMulMatDefined_of_forall_hasFinitePairing fun g ↦ ?_, ?_⟩
  · rcases hΦ.1 ({g}ᶜ) (filterPerp_le_cofinite _ (by simp [Filter.mem_cofinite])) with
      ⟨B', hB', hsub⟩
    refine hasFinitePairing_of_mem_funct_adjoint γ.zeroSet_mem
      (Filter.mem_of_superset hB' fun h hh ↦ ?_)
    rw [mem_zeroSet_iff, matCol_apply, curryMat_apply]
    exact mem_zeroSet_iff.mp (hsub (show (h, g) ∈ B' ×ˢ ({g}ᶜ)ᶜ from ⟨hh, by simp⟩))
  · have hB : Star.star '' zeroSet (γ : H → K) ∈ filterPerp ℌ := by
      rw [← mem_filterStar_iff, ← filterAdjoint_apply]; exact γ.zeroSet_mem
    rcases hΦ.2 (Star.star '' zeroSet (γ : H → K)) hB with ⟨A', hA', hsub⟩
    refine Filter.mem_of_superset hA' fun g hg ↦ ?_
    rw [mem_zeroSet_iff, vecMulMat_apply]
    have hzero : (fun h : H ↦ γ (Star.star h) * curryMat (Φ : (H × G) → K) h g) = fun _ ↦ 0 :=
      funext fun h ↦ by
        by_cases hh : h ∈ Star.star '' zeroSet (γ : H → K)
        · rcases hh with ⟨h₀, hh₀, rfl⟩; rw [star_star, mem_zeroSet_iff.mp hh₀, zero_mul]
        · have hfg := mem_zeroSet_iff.mp
            (hsub (show (h, g) ∈ (Star.star '' zeroSet (γ : H → K))ᶜ ×ˢ A' from ⟨hh, hg⟩))
          rw [curryMat_apply, hfg, mul_zero]
    rw [hzero, finsum_zero]

private theorem star_image_zeroSet_mem_filterPerp_adjoint {G K : Type*} [InvolutiveStar G]
    [Zero K] {𝔊 : Filter G} (a : FunctSpace G K 𝔊) :
    Star.star '' zeroSet (a : G → K) ∈ filterPerp (filterAdjoint 𝔊) := by
  rw [filterAdjoint_apply, ← filterStar_filterPerp, mem_filterStar_iff]
  simpa only [Set.image_image, star_star, Set.image_id'] using
    filterPerp_filterPerp_le 𝔊 a.zeroSet_mem

/-- `Proposition \ref{cc}` (repaired left multiplication): convergence of `Φ i → Φ₀` in
`T(⟨ℌ, 𝔊⊥*⟩)` implies `Φ i · a → Φ₀ · a` in **`T(ℌ)`** (without requiring `IsBalanced`). -/
theorem tendsto_leftMul_of_tendsto_dekFilter {ι G H K : Type*} [InvolutiveStar G] [Ring K]
    {𝔊 : Filter G} {ℌ : Filter H} {ℱ : Filter ι}
    {Φ : ι → FunctSpace (H × G) K (dekFilter ℌ (filterAdjoint 𝔊))}
    {Φ₀ : FunctSpace (H × G) K (dekFilter ℌ (filterAdjoint 𝔊))}
    (hΦ : Filter.Tendsto Φ ℱ (𝓝 Φ₀)) (a : FunctSpace G K 𝔊) :
    Filter.Tendsto
      (fun i ↦ (⟨matMulVec (curryMat (Φ i : (H × G) → K)) (a : G → K),
        (matMulVec_curryMat_mem (Φ i) a).2⟩ : FunctSpace H K ℌ))
      ℱ
      (𝓝 ⟨matMulVec (curryMat (Φ₀ : (H × G) → K)) (a : G → K),
        (matMulVec_curryMat_mem Φ₀ a).2⟩) := by
  let L : FunctSpace (H × G) K (dekFilter ℌ (filterAdjoint 𝔊)) →+ FunctSpace H K ℌ :=
    { toFun := fun f ↦
        ⟨matMulVec (curryMat (f : (H × G) → K)) (a : G → K), (matMulVec_curryMat_mem f a).2⟩
      map_zero' := by ext h; simp [matMulVec_apply]
      map_add' := fun f₁ f₂ ↦ by
        ext h; simp only [FunctSpace.coe_mk, FunctSpace.add_apply, matMulVec_apply,
          curryMat_apply, add_mul]
        exact finsum_add_distrib ((matMulVecDefined_iff.mp (matMulVec_curryMat_mem f₁ a).1) h)
          ((matMulVecDefined_iff.mp (matMulVec_curryMat_mem f₂ a).1) h) }
  refine (continuous_of_tendsto_nhds_zero L ?_).continuousAt.tendsto.comp hΦ
  rw [nhds_zero_hasBasis_functSpace.tendsto_iff nhds_zero_hasBasis_functSpace]; intro B hB
  let A : Set G := Star.star '' zeroSet (a : G → K)
  refine ⟨(Bᶜ ×ˢ Aᶜ)ᶜ, filterPerp_dekFilter_le_coprod_filterPerp ℌ (filterAdjoint 𝔊)
    (compl_prod_compl_mem_coprod hB (star_image_zeroSet_mem_filterPerp_adjoint a)), fun f hf ↦ ?_⟩
  rw [SetLike.mem_coe, mem_uSubspace_iff] at hf ⊢; intro h hhB; rw [mem_zeroSet_iff]
  change matMulVec (curryMat (f : (H × G) → K)) (a : G → K) h = 0; rw [matMulVec_apply]
  have hzero : (fun g : G ↦ curryMat (f : (H × G) → K) h (Star.star g) * a g) = fun _ ↦ 0 :=
    funext fun g ↦ by
      by_cases hg : g ∈ zeroSet (a : G → K)
      · rw [mem_zeroSet_iff.mp hg, mul_zero]
      · have hsg : Star.star g ∈ Aᶜ := fun ⟨y, hy, hyg⟩ ↦ hg (star_injective hyg ▸ hy)
        have hfg := mem_zeroSet_iff.mp (hf (show (h, Star.star g) ∈ ((Bᶜ ×ˢ Aᶜ)ᶜ)ᶜ from by
          rw [_root_.compl_compl]; exact ⟨hhB, hsg⟩))
        rw [curryMat_apply, hfg, zero_mul]
  rw [hzero, finsum_zero]

/-- `Proposition \ref{cc}` (repaired right multiplication): convergence of `Φ i → Φ₀` in
`T(⟨ℌ, 𝔊⊥*⟩)` implies `γ · Φ i → γ · Φ₀` in **`T(𝔊⊥*)`** (without requiring `IsBalanced`). -/
theorem tendsto_rightMul_of_tendsto_dekFilter {ι G H K : Type*} [Star G] [InvolutiveStar H]
    [Ring K] {𝔊 : Filter G} {ℌ : Filter H} {ℱ : Filter ι}
    {Φ : ι → FunctSpace (H × G) K (dekFilter ℌ (filterAdjoint 𝔊))}
    {Φ₀ : FunctSpace (H × G) K (dekFilter ℌ (filterAdjoint 𝔊))}
    (hΦ : Filter.Tendsto Φ ℱ (𝓝 Φ₀)) (γ : FunctSpace H K (filterAdjoint ℌ)) :
    Filter.Tendsto
      (fun i ↦ (⟨vecMulMat (γ : H → K) (curryMat (Φ i : (H × G) → K)),
        (vecMulMat_curryMat_mem γ (Φ i)).2⟩ : FunctSpace G K (filterAdjoint 𝔊)))
      ℱ
      (𝓝 ⟨vecMulMat (γ : H → K) (curryMat (Φ₀ : (H × G) → K)),
        (vecMulMat_curryMat_mem γ Φ₀).2⟩) := by
  let R : FunctSpace (H × G) K (dekFilter ℌ (filterAdjoint 𝔊)) →+
      FunctSpace G K (filterAdjoint 𝔊) :=
    { toFun := fun f ↦
        ⟨vecMulMat (γ : H → K) (curryMat (f : (H × G) → K)), (vecMulMat_curryMat_mem γ f).2⟩
      map_zero' := by ext g; simp [vecMulMat_apply]
      map_add' := fun f₁ f₂ ↦ by
        ext g; simp only [FunctSpace.coe_mk, FunctSpace.add_apply, vecMulMat_apply,
          curryMat_apply, mul_add]
        exact finsum_add_distrib ((vecMulMatDefined_iff.mp (vecMulMat_curryMat_mem γ f₁).1) g)
          ((vecMulMatDefined_iff.mp (vecMulMat_curryMat_mem γ f₂).1) g) }
  refine (continuous_of_tendsto_nhds_zero R ?_).continuousAt.tendsto.comp hΦ
  rw [nhds_zero_hasBasis_functSpace.tendsto_iff nhds_zero_hasBasis_functSpace]; intro A hA
  let B : Set H := Star.star '' zeroSet (γ : H → K)
  have hB : B ∈ filterPerp ℌ := by
    rw [← mem_filterStar_iff, ← filterAdjoint_apply]; exact γ.zeroSet_mem
  refine ⟨(Bᶜ ×ˢ Aᶜ)ᶜ, filterPerp_dekFilter_le_coprod_filterPerp ℌ (filterAdjoint 𝔊)
    (compl_prod_compl_mem_coprod hB hA), fun f hf ↦ ?_⟩
  rw [SetLike.mem_coe, mem_uSubspace_iff] at hf ⊢; intro g hgA; rw [mem_zeroSet_iff]
  change vecMulMat (γ : H → K) (curryMat (f : (H × G) → K)) g = 0; rw [vecMulMat_apply]
  have hzero : (fun h : H ↦ γ (Star.star h) * curryMat (f : (H × G) → K) h g) = fun _ ↦ 0 :=
    funext fun h ↦ by
      by_cases hh : h ∈ B
      · rcases hh with ⟨h₀, hh₀, rfl⟩; rw [star_star, mem_zeroSet_iff.mp hh₀, zero_mul]
      · have hfg := mem_zeroSet_iff.mp (hf (show (h, g) ∈ ((Bᶜ ×ˢ Aᶜ)ᶜ)ᶜ from by
          rw [_root_.compl_compl]; exact ⟨hh, hgA⟩))
        rw [curryMat_apply, hfg, mul_zero]
  rw [hzero, finsum_zero]

/-- `leftMulCLM` form of `Proposition \ref{cc}`: convergence in `T(⟨ℌ, 𝔊⊥*⟩)` gives strong
convergence in **`T(ℌ)`**. -/
theorem tendsto_leftMulCLM_of_tendsto_dekFilter {ι G H K : Type*} [InvolutiveStar G] [Ring K]
    {𝔊 : Filter G} {ℌ : Filter H} {ℱ : Filter ι}
    {Φ : ι → FunctSpace (H × G) K (dekFilter ℌ (filterAdjoint 𝔊))}
    {Φ₀ : FunctSpace (H × G) K (dekFilter ℌ (filterAdjoint 𝔊))}
    (hΦ : Filter.Tendsto Φ ℱ (𝓝 Φ₀)) (a : FunctSpace G K 𝔊) :
    Filter.Tendsto
      (fun i ↦ leftMulCLM (satisfiesM1_curryMat (Φ i)) (satisfiesM2_curryMat (Φ i)) a)
      ℱ (𝓝 (leftMulCLM (satisfiesM1_curryMat Φ₀) (satisfiesM2_curryMat Φ₀) a)) := by
  have heq : ∀ f : FunctSpace (H × G) K (dekFilter ℌ (filterAdjoint 𝔊)),
      leftMulCLM (satisfiesM1_curryMat f) (satisfiesM2_curryMat f) a =
        ⟨matMulVec (curryMat (f : (H × G) → K)) (a : G → K),
          (matMulVec_curryMat_mem f a).2⟩ := fun f ↦ FunctSpace.ext fun h ↦ by
    simp [leftMulCLM_apply]
  simpa only [heq] using tendsto_leftMul_of_tendsto_dekFilter hΦ a

/-- Balanced `rightMulCLM` form of `Proposition \ref{cc}`: convergence in `T(⟨ℌ, 𝔊⊥*⟩)` gives
strong convergence in **`T(𝔊⊥*)`**. -/
theorem tendsto_rightMulCLM_of_tendsto_dekFilter {ι G H K : Type*} [Star G] [InvolutiveStar H]
    [Ring K] {𝔊 : Filter G} {ℌ : Filter H} (hℌ : IsBalanced ℌ) {ℱ : Filter ι}
    {Φ : ι → FunctSpace (H × G) K (dekFilter ℌ (filterAdjoint 𝔊))}
    {Φ₀ : FunctSpace (H × G) K (dekFilter ℌ (filterAdjoint 𝔊))}
    (hΦ : Filter.Tendsto Φ ℱ (𝓝 Φ₀)) (γ : FunctSpace H K (filterAdjoint ℌ)) :
    Filter.Tendsto
      (fun i ↦ rightMulCLM (satisfiesM1Right_curryMat_of_isBalanced hℌ (Φ i))
        (satisfiesM2Right_curryMat_of_isBalanced hℌ (Φ i)) γ)
      ℱ (𝓝 (rightMulCLM (satisfiesM1Right_curryMat_of_isBalanced hℌ Φ₀)
        (satisfiesM2Right_curryMat_of_isBalanced hℌ Φ₀) γ)) := by
  have heq : ∀ f : FunctSpace (H × G) K (dekFilter ℌ (filterAdjoint 𝔊)),
      rightMulCLM (satisfiesM1Right_curryMat_of_isBalanced hℌ f)
        (satisfiesM2Right_curryMat_of_isBalanced hℌ f) γ =
        ⟨vecMulMat (γ : H → K) (curryMat (f : (H × G) → K)),
          (vecMulMat_curryMat_mem γ f).2⟩ := fun f ↦ FunctSpace.ext fun g ↦ by
    simp [rightMulCLM_apply]
  simpa only [heq] using tendsto_rightMul_of_tendsto_dekFilter hΦ γ

end OperatorSpaceConvergence

/-! ### Density of `M₀(𝔊)` in `M(𝔊)` (`Remark`, `main.tex:2031-2043`) -/

section Density

/-- Every finitary matrix in `M₀(𝔊)` has zero set in `dekFilter 𝔊 (filterAdjoint 𝔊)`. -/
theorem finitaryOpAddSubmonoid_subset_dekFilter {G K : Type*} [Star G] [Ring K] {𝔊 : Filter G}
    {Φ : Matrix G G K} (hΦ : Φ ∈ finitaryOpAddSubmonoid G K 𝔊) :
    zeroSet (Function.uncurry Φ) ∈ dekFilter 𝔊 (filterAdjoint 𝔊) := by
  rw [finitaryOpAddSubmonoid_def] at hΦ
  refine AddSubmonoid.closure_induction
    (motive := fun Φ _ ↦ zeroSet (Function.uncurry Φ) ∈ dekFilter 𝔊 (filterAdjoint 𝔊))
    ?_ (zeroSet_uncurry_zero_mem _) ?_ hΦ
  · rintro _ ⟨a, γ, rfl⟩; exact colMulRow_mem_dekFilter a γ
  · rintro Φ₁ Φ₂ _ _ h₁ h₂
    exact Filter.mem_of_superset (Filter.inter_mem h₁ h₂)
      (zeroSet_add_superset (Function.uncurry Φ₁) (Function.uncurry Φ₂))

/-- Canonical non-unital ring embedding `M₀(𝔊) →ₙ+* M(𝔊)`. -/
def finitaryToContinuousHom {G K : Type*} [InvolutiveStar G] [DivisionRing K] {𝔊 : Filter G}
    (h𝔊 : IsBalanced 𝔊) : FinitaryOpMatrix G K 𝔊 →ₙ+* ContinuousOpMatrix G K h𝔊 where
  toFun Φ := ⟨Φ.toMatrix, finitaryOpAddSubmonoid_subset_dekFilter Φ.mem_addSubmonoid⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem finitaryToContinuousHom_def {G K : Type*} [InvolutiveStar G] [DivisionRing K]
    {𝔊 : Filter G} (h𝔊 : IsBalanced 𝔊) :
    (finitaryToContinuousHom h𝔊 : FinitaryOpMatrix G K 𝔊 → ContinuousOpMatrix G K h𝔊) =
      fun Φ ↦ ⟨Φ.toMatrix, finitaryOpAddSubmonoid_subset_dekFilter Φ.mem_addSubmonoid⟩ := by rfl

@[simp] theorem toMatrix_finitaryToContinuousHom {G K : Type*} [InvolutiveStar G]
    [DivisionRing K] {𝔊 : Filter G} (h𝔊 : IsBalanced 𝔊) (Φ : FinitaryOpMatrix G K 𝔊) :
    (finitaryToContinuousHom h𝔊 Φ).toMatrix = Φ.toMatrix := by rfl

/-- `finitaryToContinuousHom h𝔊` is injective. -/
theorem finitaryToContinuousHom_injective {G K : Type*} [InvolutiveStar G] [DivisionRing K]
    {𝔊 : Filter G} (h𝔊 : IsBalanced 𝔊) :
    Function.Injective (finitaryToContinuousHom (G := G) (K := K) h𝔊) :=
  fun _ _ h ↦ FinitaryOpMatrix.ext (congrArg ContinuousOpMatrix.toMatrix h)

/-- View of `ContinuousOpMatrix G K h𝔊` inside `FunctSpace (G × G) K (dekFilter 𝔊 𝔊⊥*)`. -/
def ContinuousOpMatrix.toFunctSpace {G K : Type*} [Star G] [Zero K] {𝔊 : Filter G}
    {h𝔊 : IsBalanced 𝔊} (Φ : ContinuousOpMatrix G K h𝔊) :
    FunctSpace (G × G) K (dekFilter 𝔊 (filterAdjoint 𝔊)) :=
  ⟨Function.uncurry Φ.toMatrix, Φ.zeroSet_mem⟩

theorem ContinuousOpMatrix.toFunctSpace_def {G K : Type*} [Star G] [Zero K] {𝔊 : Filter G}
    (h𝔊 : IsBalanced 𝔊) :
    (ContinuousOpMatrix.toFunctSpace (G := G) (K := K) (h𝔊 := h𝔊)) =
      fun Φ ↦ ⟨Function.uncurry Φ.toMatrix, Φ.zeroSet_mem⟩ := by rfl

@[simp] theorem ContinuousOpMatrix.toFunctSpace_apply {G K : Type*} [Star G] [Zero K]
    {𝔊 : Filter G} {h𝔊 : IsBalanced 𝔊} (Φ : ContinuousOpMatrix G K h𝔊) (p : G × G) :
    Φ.toFunctSpace p = Φ.toMatrix p.1 p.2 := by rfl

instance instTopologicalSpaceContinuousOpMatrix {G K : Type*} [Star G] [Ring K] {𝔊 : Filter G}
    (h𝔊 : IsBalanced 𝔊) : TopologicalSpace (ContinuousOpMatrix G K h𝔊) :=
  TopologicalSpace.induced ContinuousOpMatrix.toFunctSpace inferInstance

/-- Homeomorphism identifying `ContinuousOpMatrix G K h𝔊` with
`FunctSpace (G × G) K (dekFilter 𝔊 (filterAdjoint 𝔊))` under `T(⟨𝔊, 𝔊⊥*⟩)`. -/
def continuousOpHomeomorphFunctSpace {G K : Type*} [Star G] [Ring K] {𝔊 : Filter G}
    (h𝔊 : IsBalanced 𝔊) :
    ContinuousOpMatrix G K h𝔊 ≃ₜ FunctSpace (G × G) K (dekFilter 𝔊 (filterAdjoint 𝔊)) where
  toFun := ContinuousOpMatrix.toFunctSpace
  invFun f := ⟨curryMat (f : (G × G) → K), f.zeroSet_mem⟩
  left_inv _ := ContinuousOpMatrix.ext (by ext _ _; rfl)
  right_inv _ := FunctSpace.ext fun ⟨_, _⟩ ↦ rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

theorem continuousOpHomeomorphFunctSpace_def {G K : Type*} [Star G] [Ring K] {𝔊 : Filter G}
    (h𝔊 : IsBalanced 𝔊) :
    (continuousOpHomeomorphFunctSpace (G := G) (K := K) h𝔊 :
        ContinuousOpMatrix G K h𝔊 → FunctSpace (G × G) K (dekFilter 𝔊 (filterAdjoint 𝔊))) =
      ContinuousOpMatrix.toFunctSpace := by rfl

@[simp] theorem continuousOpHomeomorphFunctSpace_apply {G K : Type*} [Star G] [Ring K]
    {𝔊 : Filter G} (h𝔊 : IsBalanced 𝔊) (Φ : ContinuousOpMatrix G K h𝔊) (p : G × G) :
    continuousOpHomeomorphFunctSpace h𝔊 Φ p = Φ.toMatrix p.1 p.2 := by rfl

@[simp] theorem continuousOpHomeomorphFunctSpace_symm_apply {G K : Type*} [Star G] [Ring K]
    {𝔊 : Filter G} (h𝔊 : IsBalanced 𝔊)
    (f : FunctSpace (G × G) K (dekFilter 𝔊 (filterAdjoint 𝔊))) :
    ((continuousOpHomeomorphFunctSpace h𝔊).symm f).toMatrix =
      curryMat (f : (G × G) → K) := by rfl

private theorem filterAdjoint_le_cofinite {G : Type*} [InvolutiveStar G] (𝔊 : Filter G) :
    filterAdjoint 𝔊 ≤ Filter.cofinite := by
  rw [filterAdjoint_eq_filterPerp_filterStar]; exact filterPerp_le_cofinite _

private theorem finsupp_mem_finitaryOpAddSubmonoid {G K : Type*} [InvolutiveStar G] [Ring K]
    {𝔊 : Filter G} (h𝔊 : 𝔊 ≤ Filter.cofinite) (Ψ : (G × G) →₀ K) :
    curryMat (Ψ : (G × G) → K) ∈ finitaryOpAddSubmonoid G K 𝔊 := by
  classical
  have hAdj := filterAdjoint_le_cofinite 𝔊
  let term : G × G → Matrix G G K := fun p ↦
    colMulRow ((Ψ p • colDeltaFunct h𝔊 p.1 : FunctSpace G K 𝔊) : G → K)
      ((rowDeltaFunct hAdj p.2 : FunctSpace G K (filterAdjoint 𝔊)) : G → K)
  have hsum : curryMat (Ψ : (G × G) → K) = ∑ p ∈ Ψ.support, term p := by
    ext h g; rw [curryMat_apply, Matrix.sum_apply, Finset.sum_eq_single (h, g)]
    · simp [term, colMulRow_apply]
    · intro p _ hp; dsimp only [term]; rw [colMulRow_apply, FunctSpace.smul_apply]
      by_cases hp1 : h = p.1
      · rw [rowDeltaFunct_apply_ne hAdj fun h2 ↦ hp (Prod.ext hp1.symm h2.symm), mul_zero]
      · rw [colDeltaFunct_apply_ne h𝔊 hp1, mul_zero, zero_mul]
    · intro hnot; simp [term, colMulRow_apply, Finsupp.notMem_support_iff.mp hnot]
  rw [hsum]
  exact sum_mem fun p _ ↦
    colMulRow_mem_finitaryOpAddSubmonoid (Ψ p • colDeltaFunct h𝔊 p.1) (rowDeltaFunct hAdj p.2)

/-- Final `Remark` (`main.tex:2035-2043`): `M₀(𝔊)` is dense in `M(𝔊)` with respect to the
operator-space topology `T(⟨𝔊, 𝔊⊥*⟩)`. -/
theorem denseRange_finitaryToContinuousHom {G K : Type*} [InvolutiveStar G] [DivisionRing K]
    {𝔊 : Filter G} (h𝔊 : IsBalanced 𝔊) :
    DenseRange (finitaryToContinuousHom (G := G) (K := K) h𝔊) := by
  have hdek := dekFilter_le_cofinite_of_le_cofinite h𝔊.le_cofinite (filterAdjoint_le_cofinite 𝔊)
  have hdense_symm : DenseRange
      ((continuousOpHomeomorphFunctSpace h𝔊).symm ∘ ofFinsupp (K := K) hdek) :=
    (continuousOpHomeomorphFunctSpace h𝔊).symm.surjective.denseRange.comp
      (denseRange_ofFinsupp (K := K) hdek) (continuousOpHomeomorphFunctSpace h𝔊).symm.continuous
  refine hdense_symm.mono ?_
  rintro _ ⟨Ψ, rfl⟩
  refine ⟨⟨curryMat (Ψ : (G × G) → K), finsupp_mem_finitaryOpAddSubmonoid h𝔊.le_cofinite Ψ⟩, ?_⟩
  ext h g
  change curryMat (Ψ : (G × G) → K) h g = curryMat (ofFinsupp (K := K) hdek Ψ : (G × G) → K) h g
  rw [curryMat_apply, curryMat_apply, ofFinsupp_apply]

end Density

end Papers.arxiv_1907_00404

end

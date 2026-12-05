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

public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Papers.arxiv_1907_00404.DecompositionsAndPairing
public import Papers.arxiv_1907_00404.FilterSumsAndMatrices
public import Papers.arxiv_1907_00404.ProductFilters

/-!
# Continuous Linear Maps and Matrix Conditions

Formalization of the first half of Section 8 ("Continuous linear maps", `main.tex:1229-1462`)
from Nikolay Dubrovin (`arXiv:1907.00404v1`): group-ring identification (`FunctGroupRing`,
`functGroupRingEquivMonoidAlgebra`), delta elements and matrices (`colDeltaFunct`,
`rowDeltaFunct`, `matrixOfMap`, `rightMatrixOfMap`), `Definition \ref{defn:Glin}`
(`IsFilterLinear`, `IsFilterLinearLeft`), `Lemma \ref{lin}` (`matMulVec_of_isFilterLinear`,
`matMulVec_of_continuous`), matrix conditions `SatisfiesM1` / `SatisfiesM2`,
`Remark \ref{prop:ex}`, `Proposition \ref{prop:cont}` (`leftMulCLM`), and `Lemma \ref{prop:MM}`.
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1907_00404

open Filter TopologicalSpace
open scoped Topology

/-! ### Group-ring identification for `K[G] = FunctSpace G K Filter.cofinite` -/

section GroupRing

variable {G K : Type*}

/-- Linear equivalence between `FunctSpace G K Filter.cofinite` and `G →₀ K`. -/
noncomputable def functCofiniteEquivFinsupp [Ring K] :
    FunctSpace G K Filter.cofinite ≃ₗ[K] (G →₀ K) where
  toFun f := Finsupp.ofSupportFinite (f : G → K)
    (by rw [← zeroSet_compl_eq_support, ← Filter.mem_cofinite]; exact f.zeroSet_mem)
  invFun φ := ofFinsupp le_rfl φ
  left_inv f := by ext g; simp [ofFinsupp_apply]
  right_inv φ := by ext g; simp [ofFinsupp_apply]
  map_add' _ _ := by ext g; simp
  map_smul' _ _ := by ext g; simp

@[simp] theorem functCofiniteEquivFinsupp_apply [Ring K] (f : FunctSpace G K Filter.cofinite)
    (g : G) : functCofiniteEquivFinsupp f g = f g := by rfl
@[simp] theorem functCofiniteEquivFinsupp_symm_apply [Ring K] (φ : G →₀ K) :
    (functCofiniteEquivFinsupp (G := G) (K := K)).symm φ = ofFinsupp le_rfl φ := by rfl

/-- Left `K`-linear equivalence between `FunctSpace G K Filter.cofinite` and `MonoidAlgebra K G`.
-/
noncomputable def functCofiniteEquivMonoidAlgebra [Ring K] :
    FunctSpace G K Filter.cofinite ≃ₗ[K] MonoidAlgebra K G :=
  functCofiniteEquivFinsupp.trans (MonoidAlgebra.coeffLinearEquiv K).symm

@[simp] theorem functCofiniteEquivMonoidAlgebra_coeff [Ring K]
    (f : FunctSpace G K Filter.cofinite) (g : G) :
    (functCofiniteEquivMonoidAlgebra f).coeff g = f g := by rfl
@[simp] theorem functCofiniteEquivMonoidAlgebra_symm_apply [Ring K] (x : MonoidAlgebra K G) :
    (functCofiniteEquivMonoidAlgebra (G := G) (K := K)).symm x =
      ofFinsupp le_rfl x.coeff := by rfl

/-- Wrapper on `FunctSpace G K Filter.cofinite` carrying group-ring convolution without
attaching orphan instances to `FunctSpace`. -/
structure FunctGroupRing (G K : Type*) [Zero K] where
  /-- Underlying finitely supported function in `FunctSpace G K Filter.cofinite`. -/
  toFunct : FunctSpace G K Filter.cofinite

instance instFunLikeFunctGroupRing [Zero K] : FunLike (FunctGroupRing G K) G K where
  coe a := a.toFunct
  coe_injective a b h := by cases a; cases b; congr 1; exact FunctSpace.ext (congrFun h)

@[ext] theorem FunctGroupRing.ext [Zero K] {a b : FunctGroupRing G K} (heq : ∀ g, a g = b g) :
    a = b := DFunLike.ext a b heq
theorem FunctGroupRing.coe_injective [Zero K] :
    Function.Injective (fun a : FunctGroupRing G K ↦ (a : G → K)) := DFunLike.coe_injective
@[simp] theorem FunctGroupRing.toFunct_apply [Zero K] (a : FunctGroupRing G K) (g : G) :
    a.toFunct g = a g := by rfl
@[simp] theorem FunctGroupRing.mk_apply [Zero K] (f : FunctSpace G K Filter.cofinite) (g : G) :
    (⟨f⟩ : FunctGroupRing G K) g = f g := by rfl

instance instZeroFunctGroupRing [Zero K] : Zero (FunctGroupRing G K) := ⟨⟨0⟩⟩
instance instInhabitedFunctGroupRing [Zero K] : Inhabited (FunctGroupRing G K) := ⟨0⟩
instance instAddFunctGroupRing [AddZeroClass K] : Add (FunctGroupRing G K) :=
  ⟨fun a b ↦ ⟨a.toFunct + b.toFunct⟩⟩
instance instNegFunctGroupRing [AddGroup K] : Neg (FunctGroupRing G K) := ⟨fun a ↦ ⟨-a.toFunct⟩⟩
instance instSubFunctGroupRing [AddGroup K] : Sub (FunctGroupRing G K) :=
  ⟨fun a b ↦ ⟨a.toFunct - b.toFunct⟩⟩
instance instSMulNatFunctGroupRing [AddMonoid K] : SMul ℕ (FunctGroupRing G K) :=
  ⟨fun n a ↦ ⟨n • a.toFunct⟩⟩
instance instSMulIntFunctGroupRing [AddGroup K] : SMul ℤ (FunctGroupRing G K) :=
  ⟨fun n a ↦ ⟨n • a.toFunct⟩⟩
instance instSMulFunctGroupRing [Ring K] : SMul K (FunctGroupRing G K) :=
  ⟨fun k a ↦ ⟨k • a.toFunct⟩⟩

instance instAddCommGroupFunctGroupRing [AddCommGroup K] : AddCommGroup (FunctGroupRing G K) :=
  FunctGroupRing.coe_injective.addCommGroup _ (by rfl) (fun _ _ ↦ by rfl) (fun _ ↦ by rfl)
    (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)

instance instModuleFunctGroupRing [Ring K] : Module K (FunctGroupRing G K) :=
  FunctGroupRing.coe_injective.module K
    { toFun := fun a ↦ (a : G → K), map_zero' := by rfl, map_add' := fun _ _ ↦ by rfl }
    (fun _ _ ↦ by rfl)

noncomputable instance instOneFunctGroupRing [Monoid G] [Ring K] : One (FunctGroupRing G K) :=
  ⟨⟨functCofiniteEquivMonoidAlgebra.symm 1⟩⟩
noncomputable instance instMulFunctGroupRing [Monoid G] [Ring K] : Mul (FunctGroupRing G K) :=
  ⟨fun a b ↦ ⟨functCofiniteEquivMonoidAlgebra.symm
    (functCofiniteEquivMonoidAlgebra a.toFunct * functCofiniteEquivMonoidAlgebra b.toFunct)⟩⟩

private theorem ma_inj [Ring K] : Function.Injective (fun a : FunctGroupRing G K ↦
    functCofiniteEquivMonoidAlgebra a.toFunct) :=
  functCofiniteEquivMonoidAlgebra.injective.comp (by rintro ⟨_⟩ ⟨_⟩ rfl; rfl)
private theorem ma_add [Ring K] (a b : FunctGroupRing G K) :
    functCofiniteEquivMonoidAlgebra (a + b).toFunct =
      functCofiniteEquivMonoidAlgebra a.toFunct + functCofiniteEquivMonoidAlgebra b.toFunct :=
  map_add functCofiniteEquivMonoidAlgebra a.toFunct b.toFunct
private theorem ma_zero [Ring K] :
    functCofiniteEquivMonoidAlgebra (0 : FunctGroupRing G K).toFunct = 0 := map_zero _
private theorem ma_one [Monoid G] [Ring K] :
    functCofiniteEquivMonoidAlgebra (1 : FunctGroupRing G K).toFunct = 1 :=
  functCofiniteEquivMonoidAlgebra.apply_symm_apply 1
private theorem ma_mul [Monoid G] [Ring K] (a b : FunctGroupRing G K) :
    functCofiniteEquivMonoidAlgebra (a * b).toFunct =
      functCofiniteEquivMonoidAlgebra a.toFunct * functCofiniteEquivMonoidAlgebra b.toFunct :=
  functCofiniteEquivMonoidAlgebra.apply_symm_apply _

noncomputable instance instRingFunctGroupRing [Monoid G] [Ring K] :
    Ring (FunctGroupRing G K) where
  mul_assoc a b c := by exact ma_inj (by simp only [ma_mul, mul_assoc])
  zero_mul a := by exact ma_inj (by simp only [ma_mul, ma_zero, zero_mul])
  mul_zero a := by exact ma_inj (by simp only [ma_mul, ma_zero, mul_zero])
  one_mul a := by exact ma_inj (by simp only [ma_mul, ma_one, one_mul])
  mul_one a := by exact ma_inj (by simp only [ma_mul, ma_one, mul_one])
  left_distrib a b c := by exact ma_inj (by simp only [ma_mul, ma_add, left_distrib])
  right_distrib a b c := by exact ma_inj (by simp only [ma_mul, ma_add, right_distrib])
  natCast n := n • (1 : FunctGroupRing G K)
  natCast_zero := zero_nsmul _
  natCast_succ n := succ_nsmul _ n
  intCast z := z • (1 : FunctGroupRing G K)
  intCast_ofNat n := natCast_zsmul _ n
  intCast_negSucc n := by
    change Int.negSucc n • (1 : FunctGroupRing G K) = -((n + 1 : ℕ) • (1 : FunctGroupRing G K))
    rw [← natCast_zsmul, ← neg_zsmul, Int.negSucc_eq, Nat.cast_succ]

/-- Left `K`-linear equivalence between `FunctGroupRing G K` and `FunctSpace G K Filter.cofinite`.
-/
def functGroupRingEquivFunctSpace [Ring K] :
    FunctGroupRing G K ≃ₗ[K] FunctSpace G K Filter.cofinite where
  toFun a := a.toFunct
  invFun f := ⟨f⟩
  left_inv _ := by ext g; rfl
  right_inv _ := by ext g; rfl
  map_add' _ _ := by ext g; rfl
  map_smul' _ _ := by ext g; rfl

/-- Ring isomorphism between `FunctGroupRing G K` and `MonoidAlgebra K G`
(`main.tex:1246-1248`). -/
noncomputable def functGroupRingEquivMonoidAlgebra (G K : Type*) [Monoid G] [Ring K] :
    FunctGroupRing G K ≃+* MonoidAlgebra K G where
  toFun a := functCofiniteEquivMonoidAlgebra a.toFunct
  invFun x := ⟨functCofiniteEquivMonoidAlgebra.symm x⟩
  left_inv a := by cases a; simp
  right_inv x := functCofiniteEquivMonoidAlgebra.apply_symm_apply x
  map_mul' := ma_mul
  map_add' := ma_add

@[simp] theorem functGroupRingEquivMonoidAlgebra_coeff [Monoid G] [Ring K]
    (a : FunctGroupRing G K) (g : G) :
    (functGroupRingEquivMonoidAlgebra G K a).coeff g = a g := by rfl
@[simp] theorem functGroupRingEquivMonoidAlgebra_symm_apply [Monoid G] [Ring K]
    (x : MonoidAlgebra K G) (g : G) :
    ((functGroupRingEquivMonoidAlgebra G K).symm x) g = x.coeff g := by
  change (functCofiniteEquivMonoidAlgebra (G := G) (K := K)).symm x g = x.coeff g
  rw [functCofiniteEquivMonoidAlgebra_symm_apply, ofFinsupp_apply]

/-- Pointwise formula for the unit `1 : FunctGroupRing G K`. -/
theorem FunctGroupRing.one_apply [Monoid G] [Ring K] [DecidableEq G] (g : G) :
    (1 : FunctGroupRing G K) g = if g = 1 then 1 else 0 := by
  change (functCofiniteEquivMonoidAlgebra (1 : FunctGroupRing G K).toFunct).coeff g = _
  rw [ma_one, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp only [eq_comm]

/-- Left-indexed convolution formula for multiplication in `FunctGroupRing G K`. -/
theorem FunctGroupRing.mul_apply [Group G] [Ring K] (a b : FunctGroupRing G K) (g : G) :
    (a * b) g = ∑ᶠ h : G, a h * b (h⁻¹ * g) := by
  classical
  change (functCofiniteEquivMonoidAlgebra (a * b).toFunct).coeff g = _
  rw [ma_mul, MonoidAlgebra.coeff_mul_apply_left]
  refine (finsum_eq_sum_of_support_subset _
    (s := (functCofiniteEquivMonoidAlgebra a.toFunct).coeff.support) fun h hh ↦ ?_).symm
  by_contra hmem
  exact hh (by simp [show a h = 0 from by
    simpa [functCofiniteEquivMonoidAlgebra_coeff] using Finsupp.notMem_support_iff.mp hmem])

/-- Right-indexed convolution formula for multiplication in `FunctGroupRing G K`. -/
theorem FunctGroupRing.mul_apply_right [Group G] [Ring K] (a b : FunctGroupRing G K) (g : G) :
    (a * b) g = ∑ᶠ h : G, a (g * h⁻¹) * b h := by
  classical
  change (functCofiniteEquivMonoidAlgebra (a * b).toFunct).coeff g = _
  rw [ma_mul, MonoidAlgebra.coeff_mul_apply_right]
  refine (finsum_eq_sum_of_support_subset _
    (s := (functCofiniteEquivMonoidAlgebra b.toFunct).coeff.support) fun h hh ↦ ?_).symm
  by_contra hmem
  exact hh (by simp [show b h = 0 from by
    simpa [functCofiniteEquivMonoidAlgebra_coeff] using Finsupp.notMem_support_iff.mp hmem])

end GroupRing

/-! ### Delta elements in `FunctSpace` and matrix of a map -/

section DeltaAndMatrix

variable {G H K : Type*}

/-- The zero set of `colDelta g` belongs to `Filter.cofinite`. -/
theorem colDelta_zeroSet_mem_cofinite [Zero K] [One K] (g : G) :
    zeroSet (colDelta (K := K) g) ∈ (Filter.cofinite : Filter G) := by
  rw [Filter.mem_cofinite, zeroSet_compl_eq_support]
  exact (Set.finite_singleton g).subset fun x hx ↦ by
    by_contra hne; exact hx (colDelta_apply_ne hne)

/-- The zero set of `rowDelta g` belongs to `Filter.cofinite`. -/
theorem rowDelta_zeroSet_mem_cofinite [Zero K] [One K] (g : G) :
    zeroSet (rowDelta (K := K) g) ∈ (Filter.cofinite : Filter G) := by
  rw [Filter.mem_cofinite, zeroSet_compl_eq_support]
  exact (Set.finite_singleton g).subset fun x hx ↦ by
    by_contra hne; exact hx (rowDelta_apply_ne hne)

/-- Column Kronecker vector `δ^g` in `FunctSpace G K 𝔊` when `𝔊 ≤ Filter.cofinite`. -/
noncomputable def colDeltaFunct [Zero K] [One K] {𝔊 : Filter G} (h𝔊 : 𝔊 ≤ Filter.cofinite)
    (g : G) : FunctSpace G K 𝔊 :=
  ⟨colDelta g, h𝔊 (colDelta_zeroSet_mem_cofinite g)⟩

theorem coe_colDeltaFunct [Zero K] [One K] {𝔊 : Filter G} (h𝔊 : 𝔊 ≤ Filter.cofinite) (g : G) :
    (colDeltaFunct (K := K) h𝔊 g : G → K) = colDelta g := by rfl
@[simp] theorem colDeltaFunct_apply [Zero K] [One K] {𝔊 : Filter G} (h𝔊 : 𝔊 ≤ Filter.cofinite)
    (g x : G) : colDeltaFunct (K := K) h𝔊 g x = colDelta (K := K) g x := by rfl
theorem colDeltaFunct_apply_self [Zero K] [One K] {𝔊 : Filter G} (h𝔊 : 𝔊 ≤ Filter.cofinite)
    (g : G) : colDeltaFunct (K := K) h𝔊 g g = 1 := colDelta_apply_self g
theorem colDeltaFunct_apply_ne [Zero K] [One K] {𝔊 : Filter G} (h𝔊 : 𝔊 ≤ Filter.cofinite)
    {g x : G} (h : x ≠ g) : colDeltaFunct (K := K) h𝔊 g x = 0 := colDelta_apply_ne h

/-- Row Kronecker vector `δ_g` in `FunctSpace G K 𝔊` when `𝔊 ≤ Filter.cofinite`. -/
noncomputable def rowDeltaFunct [Zero K] [One K] {𝔊 : Filter G} (h𝔊 : 𝔊 ≤ Filter.cofinite)
    (g : G) : FunctSpace G K 𝔊 :=
  ⟨rowDelta g, h𝔊 (rowDelta_zeroSet_mem_cofinite g)⟩

theorem coe_rowDeltaFunct [Zero K] [One K] {𝔊 : Filter G} (h𝔊 : 𝔊 ≤ Filter.cofinite) (g : G) :
    (rowDeltaFunct (K := K) h𝔊 g : G → K) = rowDelta g := by rfl
@[simp] theorem rowDeltaFunct_apply [Zero K] [One K] {𝔊 : Filter G} (h𝔊 : 𝔊 ≤ Filter.cofinite)
    (g x : G) : rowDeltaFunct (K := K) h𝔊 g x = rowDelta (K := K) g x := by rfl
theorem rowDeltaFunct_apply_self [Zero K] [One K] {𝔊 : Filter G} (h𝔊 : 𝔊 ≤ Filter.cofinite)
    (g : G) : rowDeltaFunct (K := K) h𝔊 g g = 1 := rowDelta_apply_self g
theorem rowDeltaFunct_apply_ne [Zero K] [One K] {𝔊 : Filter G} (h𝔊 : 𝔊 ≤ Filter.cofinite)
    {g x : G} (h : x ≠ g) : rowDeltaFunct (K := K) h𝔊 g x = 0 := rowDelta_apply_ne h

/-- The `H × G` matrix `Φ` of a column map `φ`, with `Φ^{g*}_h = φ(δ^g)_h`
(`main.tex:1258-1260`). -/
noncomputable def matrixOfMap [Star G] [Zero K] [One K] {𝔊 : Filter G} {ℌ : Filter H}
    (h𝔊 : 𝔊 ≤ Filter.cofinite) (φ : FunctSpace G K 𝔊 → FunctSpace H K ℌ) : Matrix H G K :=
  Matrix.of fun h g ↦ φ (colDeltaFunct h𝔊 (Star.star g)) h

theorem matrixOfMap_def [Star G] [Zero K] [One K] {𝔊 : Filter G} {ℌ : Filter H}
    (h𝔊 : 𝔊 ≤ Filter.cofinite) :
    (matrixOfMap (H := H) (K := K) (ℌ := ℌ) h𝔊) =
      fun φ ↦ Matrix.of fun h g ↦ φ (colDeltaFunct h𝔊 (Star.star g)) h := by rfl
@[simp] theorem matrixOfMap_apply [Star G] [Zero K] [One K] {𝔊 : Filter G} {ℌ : Filter H}
    (h𝔊 : 𝔊 ≤ Filter.cofinite) (φ : FunctSpace G K 𝔊 → FunctSpace H K ℌ) (h : H) (g : G) :
    matrixOfMap h𝔊 φ h g = φ (colDeltaFunct h𝔊 (Star.star g)) h := by rfl
theorem matrixOfMap_apply_star [InvolutiveStar G] [Zero K] [One K] {𝔊 : Filter G} {ℌ : Filter H}
    (h𝔊 : 𝔊 ≤ Filter.cofinite) (φ : FunctSpace G K 𝔊 → FunctSpace H K ℌ) (h : H) (g : G) :
    matrixOfMap h𝔊 φ h (Star.star g) = φ (colDeltaFunct h𝔊 g) h := by
  rw [matrixOfMap_apply, star_star]
theorem matCol_matrixOfMap_star [InvolutiveStar G] [Zero K] [One K] {𝔊 : Filter G}
    {ℌ : Filter H} (h𝔊 : 𝔊 ≤ Filter.cofinite) (φ : FunctSpace G K 𝔊 → FunctSpace H K ℌ)
    (g : G) :
    matCol (matrixOfMap h𝔊 φ) (Star.star g) = (φ (colDeltaFunct h𝔊 g) : H → K) := by
  ext h; rw [matCol_apply]; exact matrixOfMap_apply_star h𝔊 φ h g

/-- The `G × H` matrix `Ψ` of a row map `ψ`, with `Ψ^h_{g*} = ψ(δ_g)^h`
(`main.tex:1272-1280`, `Remark \ref{rem}`). -/
noncomputable def rightMatrixOfMap [Star G] [Zero K] [One K] {𝔊 : Filter G} {ℌ : Filter H}
    (h𝔊 : 𝔊 ≤ Filter.cofinite) (ψ : FunctSpace G K 𝔊 → FunctSpace H K ℌ) : Matrix G H K :=
  Matrix.of fun g h ↦ ψ (rowDeltaFunct h𝔊 (Star.star g)) h

theorem rightMatrixOfMap_def [Star G] [Zero K] [One K] {𝔊 : Filter G} {ℌ : Filter H}
    (h𝔊 : 𝔊 ≤ Filter.cofinite) :
    (rightMatrixOfMap (H := H) (K := K) (ℌ := ℌ) h𝔊) =
      fun ψ ↦ Matrix.of fun g h ↦ ψ (rowDeltaFunct h𝔊 (Star.star g)) h := by rfl
@[simp] theorem rightMatrixOfMap_apply [Star G] [Zero K] [One K] {𝔊 : Filter G} {ℌ : Filter H}
    (h𝔊 : 𝔊 ≤ Filter.cofinite) (ψ : FunctSpace G K 𝔊 → FunctSpace H K ℌ) (g : G) (h : H) :
    rightMatrixOfMap h𝔊 ψ g h = ψ (rowDeltaFunct h𝔊 (Star.star g)) h := by rfl
theorem rightMatrixOfMap_apply_star [InvolutiveStar G] [Zero K] [One K] {𝔊 : Filter G}
    {ℌ : Filter H} (h𝔊 : 𝔊 ≤ Filter.cofinite) (ψ : FunctSpace G K 𝔊 → FunctSpace H K ℌ)
    (g : G) (h : H) :
    rightMatrixOfMap h𝔊 ψ (Star.star g) h = ψ (rowDeltaFunct h𝔊 g) h := by
  rw [rightMatrixOfMap_apply, star_star]

end DeltaAndMatrix

/-! ### `𝔊`-linearity (`Definition \ref{defn:Glin}`) and `Lemma \ref{lin}` -/

section FilterLinearity

universe uG

/-- Definition `defn:Glin` (right linear): `φ : {𝔊}K →ₗ[Kᵐᵒᵖ] {ℌ}K` preserves `FilterHasSum`
for families indexed in the domain universe `uG`. -/
def IsFilterLinear {G : Type uG} {H K : Type*} [Ring K] (𝔊 : Filter G) (ℌ : Filter H)
    (φ : FunctSpace G K 𝔊 →ₗ[Kᵐᵒᵖ] FunctSpace H K ℌ) : Prop :=
  ∀ {J : Type uG} (h : J → FunctSpace G K 𝔊) (f : FunctSpace G K 𝔊),
    FilterHasSum 𝔊 (fun j ↦ (h j : G → K)) (f : G → K) →
      FilterHasSum ℌ (fun j ↦ (φ (h j) : H → K)) (φ f : H → K)

theorem isFilterLinear_def {G : Type uG} {H K : Type*} [Ring K] (𝔊 : Filter G) (ℌ : Filter H) :
    (IsFilterLinear 𝔊 ℌ : (FunctSpace G K 𝔊 →ₗ[Kᵐᵒᵖ] FunctSpace H K ℌ) → Prop) =
      fun φ ↦ ∀ {J : Type uG} (h : J → FunctSpace G K 𝔊) (f : FunctSpace G K 𝔊),
        FilterHasSum 𝔊 (fun j ↦ (h j : G → K)) (f : G → K) →
          FilterHasSum ℌ (fun j ↦ (φ (h j) : H → K)) (φ f : H → K) := by rfl
@[simp] theorem isFilterLinear_iff {G : Type uG} {H K : Type*} [Ring K] {𝔊 : Filter G}
    {ℌ : Filter H} (φ : FunctSpace G K 𝔊 →ₗ[Kᵐᵒᵖ] FunctSpace H K ℌ) :
    IsFilterLinear 𝔊 ℌ φ ↔
      ∀ {J : Type uG} (h : J → FunctSpace G K 𝔊) (f : FunctSpace G K 𝔊),
        FilterHasSum 𝔊 (fun j ↦ (h j : G → K)) (f : G → K) →
          FilterHasSum ℌ (fun j ↦ (φ (h j) : H → K)) (φ f : H → K) := Iff.rfl

/-- `𝔊`-linear maps preserve `FilterSummable`. -/
theorem IsFilterLinear.filterSummable {G : Type uG} {H K : Type*} [Ring K] {𝔊 : Filter G}
    {ℌ : Filter H} {φ : FunctSpace G K 𝔊 →ₗ[Kᵐᵒᵖ] FunctSpace H K ℌ}
    (hφ : IsFilterLinear 𝔊 ℌ φ) {J : Type uG} (h : J → FunctSpace G K 𝔊)
    (hs : FilterSummable 𝔊 (fun j ↦ (h j : G → K))) :
    FilterSummable ℌ (fun j ↦ (φ (h j) : H → K)) := by
  rcases filterSummable_iff.mp hs with ⟨f, hf⟩
  exact filterSummable_iff.mpr ⟨φ ⟨f, hf.zeroSet_mem⟩, hφ h ⟨f, hf.zeroSet_mem⟩ hf⟩

/-- Definition `defn:Glin` (left linear): `ψ : K{𝔊} →ₗ[K] K{ℌ}` preserves `FilterHasSum` for
families indexed in the domain universe `uG`. -/
def IsFilterLinearLeft {G : Type uG} {H K : Type*} [Ring K] (𝔊 : Filter G) (ℌ : Filter H)
    (ψ : FunctSpace G K 𝔊 →ₗ[K] FunctSpace H K ℌ) : Prop :=
  ∀ {J : Type uG} (h : J → FunctSpace G K 𝔊) (f : FunctSpace G K 𝔊),
    FilterHasSum 𝔊 (fun j ↦ (h j : G → K)) (f : G → K) →
      FilterHasSum ℌ (fun j ↦ (ψ (h j) : H → K)) (ψ f : H → K)

theorem isFilterLinearLeft_def {G : Type uG} {H K : Type*} [Ring K]
    (𝔊 : Filter G) (ℌ : Filter H) :
    (IsFilterLinearLeft 𝔊 ℌ : (FunctSpace G K 𝔊 →ₗ[K] FunctSpace H K ℌ) → Prop) =
      fun ψ ↦ ∀ {J : Type uG} (h : J → FunctSpace G K 𝔊) (f : FunctSpace G K 𝔊),
        FilterHasSum 𝔊 (fun j ↦ (h j : G → K)) (f : G → K) →
          FilterHasSum ℌ (fun j ↦ (ψ (h j) : H → K)) (ψ f : H → K) := by rfl
@[simp] theorem isFilterLinearLeft_iff {G : Type uG} {H K : Type*} [Ring K] {𝔊 : Filter G}
    {ℌ : Filter H} (ψ : FunctSpace G K 𝔊 →ₗ[K] FunctSpace H K ℌ) :
    IsFilterLinearLeft 𝔊 ℌ ψ ↔
      ∀ {J : Type uG} (h : J → FunctSpace G K 𝔊) (f : FunctSpace G K 𝔊),
        FilterHasSum 𝔊 (fun j ↦ (h j : G → K)) (f : G → K) →
          FilterHasSum ℌ (fun j ↦ (ψ (h j) : H → K)) (ψ f : H → K) := Iff.rfl

private theorem col_term_eq {G K : Type*} [Ring K] {𝔊 : Filter G} (h𝔊 : 𝔊 ≤ Filter.cofinite)
    (a : FunctSpace G K 𝔊) (g : G) :
    ((MulOpposite.op (a g) • colDeltaFunct h𝔊 g : FunctSpace G K 𝔊) : G → K) =
      MulOpposite.op (a g) • colDelta (K := K) g := by
  ext x; simp [FunctSpace.op_smul_apply, colDeltaFunct_apply]
private theorem col_funct_term_eq {G K : Type*} [Ring K] {𝔊 : Filter G}
    (h𝔊 : 𝔊 ≤ Filter.cofinite) (a : FunctSpace G K 𝔊) (g : G) :
    (⟨MulOpposite.op (a g) • colDelta (K := K) g,
      (col_filterHasSum a).zeroSet_mem_term g⟩ : FunctSpace G K 𝔊) =
      MulOpposite.op (a g) • colDeltaFunct h𝔊 g := by
  ext x; simp [FunctSpace.op_smul_apply, colDeltaFunct_apply]
private theorem map_col_term_apply {G H K : Type*} [InvolutiveStar G] [Ring K] {𝔊 : Filter G}
    {ℌ : Filter H} (h𝔊 : 𝔊 ≤ Filter.cofinite)
    (φ : FunctSpace G K 𝔊 →ₗ[Kᵐᵒᵖ] FunctSpace H K ℌ) (a : FunctSpace G K 𝔊) (h : H) (g : G) :
    φ (MulOpposite.op (a g) • colDeltaFunct h𝔊 g) h = matrixOfMap h𝔊 φ h (Star.star g) * a g := by
  rw [φ.map_smul, FunctSpace.op_smul_apply, MulOpposite.unop_op, matrixOfMap_apply_star]

/-- `Lemma \ref{lin}` (`𝔊`-linear case): any `𝔊`-linear right `K`-linear map
`φ : {𝔊}K →ₗ[Kᵐᵒᵖ] {ℌ}K` acts as left multiplication by `matrixOfMap h𝔊 φ`. -/
theorem matMulVec_of_isFilterLinear {G H K : Type*} [InvolutiveStar G] [Ring K]
    {𝔊 : Filter G} {ℌ : Filter H} (h𝔊 : 𝔊 ≤ Filter.cofinite)
    {φ : FunctSpace G K 𝔊 →ₗ[Kᵐᵒᵖ] FunctSpace H K ℌ} (hφ : IsFilterLinear 𝔊 ℌ φ)
    (a : FunctSpace G K 𝔊) :
    MatMulVecDefined (matrixOfMap h𝔊 φ) a ∧ (φ a : H → K) = matMulVec (matrixOfMap h𝔊 φ) a := by
  have hcol : FilterHasSum 𝔊
      (fun g ↦ ((MulOpposite.op (a g) • colDeltaFunct h𝔊 g : FunctSpace G K 𝔊) : G → K))
      (a : G → K) := by simpa only [col_term_eq h𝔊 a] using col_filterHasSum a
  have hsum := filterHasSum_iff.mp (hφ (fun g ↦ MulOpposite.op (a g) • colDeltaFunct h𝔊 g) a hcol)
  rw [matMulVecDefined_iff]; refine ⟨fun h ↦ ?_, funext fun h ↦ ?_⟩
  · simpa only [map_col_term_apply h𝔊 φ a h] using (hsum.1 h).1
  · rw [matMulVec_apply]; simp_rw [← map_col_term_apply h𝔊 φ a h]; exact (hsum.1 h).2

/-- `Lemma \ref{lin}` (continuous case): any continuous right `K`-linear map over discrete `K`
acts as left multiplication by `matrixOfMap h𝔊 φ` (without needing `IsBalanced ℌ`). -/
theorem matMulVec_of_continuous {G H K : Type*} [InvolutiveStar G] [Ring K] [TopologicalSpace K]
    [DiscreteTopology K] {𝔊 : Filter G} {ℌ : Filter H} (h𝔊 : 𝔊 ≤ Filter.cofinite)
    {φ : FunctSpace G K 𝔊 →ₗ[Kᵐᵒᵖ] FunctSpace H K ℌ} (hφ : Continuous φ)
    (a : FunctSpace G K 𝔊) :
    MatMulVecDefined (matrixOfMap h𝔊 φ) a ∧ (φ a : H → K) = matMulVec (matrixOfMap h𝔊 φ) a := by
  have hcol : HasSum (fun g : G ↦ MulOpposite.op (a g) • colDeltaFunct h𝔊 g) a := by
    simpa only [col_funct_term_eq h𝔊 a] using col_hasSum_functSpace a
  have hmap := hcol.map φ.toAddMonoidHom hφ
  let ev (h : H) : FunctSpace H K ℌ →+ K :=
    { toFun := fun f ↦ f h, map_zero' := by rfl, map_add' := fun _ _ ↦ by rfl }
  have hev (h : H) := hmap.map (ev h) (continuous_eval_functSpace h)
  rw [matMulVecDefined_iff]; refine ⟨fun h ↦ ?_, funext fun h ↦ ?_⟩
  · have hsupp : Function.support (fun g : G ↦ matrixOfMap h𝔊 φ h (Star.star g) * a g) =
        Function.support (ev h ∘ fun g : G ↦ φ (MulOpposite.op (a g) • colDeltaFunct h𝔊 g)) := by
      ext g; simp only [Function.mem_support, ne_eq, Function.comp_apply]
      change matrixOfMap h𝔊 φ h (Star.star g) * a g ≠ 0 ↔
        φ (MulOpposite.op (a g) • colDeltaFunct h𝔊 g) h ≠ 0
      rw [map_col_term_apply h𝔊 φ a h g]
    rw [hsupp]; exact (hev h).summable.hasFiniteSupport_of_discreteTopology
  · rw [matMulVec_apply, ← finsum_congr fun g ↦ map_col_term_apply h𝔊 φ a h g]
    exact (hev h).tsum_eq.symm.trans
      (tsum_eq_finsum (hev h).summable.hasFiniteSupport_of_discreteTopology)

/-- `Lemma \ref{lin}` (bundled): any right `K`-linear map `φ : {𝔊}K →ₗ[Kᵐᵒᵖ] {ℌ}K` that is
either `𝔊`-linear or continuous satisfies `φ a = matrixOfMap h𝔊 φ · a`. -/
theorem map_eq_matMulVec_of_isFilterLinear_or_continuous {G H K : Type*} [InvolutiveStar G]
    [Ring K] [TopologicalSpace K] [DiscreteTopology K] {𝔊 : Filter G} {ℌ : Filter H}
    (h𝔊 : 𝔊 ≤ Filter.cofinite) {φ : FunctSpace G K 𝔊 →ₗ[Kᵐᵒᵖ] FunctSpace H K ℌ}
    (hφ : IsFilterLinear 𝔊 ℌ φ ∨ Continuous φ) (a : FunctSpace G K 𝔊) :
    MatMulVecDefined (matrixOfMap h𝔊 φ) a ∧ (φ a : H → K) = matMulVec (matrixOfMap h𝔊 φ) a :=
  hφ.elim (fun h1 ↦ matMulVec_of_isFilterLinear h𝔊 h1 a)
    (fun h2 ↦ matMulVec_of_continuous h𝔊 h2 a)

end FilterLinearity

/-! ### Conditions `(m1)`, `(m2)`, `Remark \ref{prop:ex}`, `Proposition \ref{prop:cont}`,
and `Lemma \ref{prop:MM}` -/

section MatrixConditions

variable {G H K : Type*}

/-- Matrix condition `(eq:m1)`: for every `B ∈ ℌ⊥`, `⋂ s ∈ Bᶜ, zeroSet (Φ_s) ∈ 𝔊⊥*`. -/
def SatisfiesM1 [Star G] [Zero K] (𝔊 : Filter G) (ℌ : Filter H) (Φ : Matrix H G K) : Prop :=
  ∀ B ∈ filterPerp ℌ, (⋂ s ∈ Bᶜ, zeroSet (matRow Φ s)) ∈ filterAdjoint 𝔊

theorem satisfiesM1_def [Star G] [Zero K] :
    (SatisfiesM1 : Filter G → Filter H → Matrix H G K → Prop) =
      fun 𝔊 ℌ Φ ↦ ∀ B ∈ filterPerp ℌ, (⋂ s ∈ Bᶜ, zeroSet (matRow Φ s)) ∈ filterAdjoint 𝔊 := by
  rfl
@[simp] theorem satisfiesM1_iff [Star G] [Zero K] {𝔊 : Filter G} {ℌ : Filter H}
    {Φ : Matrix H G K} :
    SatisfiesM1 𝔊 ℌ Φ ↔
      ∀ B ∈ filterPerp ℌ, (⋂ s ∈ Bᶜ, zeroSet (matRow Φ s)) ∈ filterAdjoint 𝔊 := Iff.rfl

/-- Matrix condition `(eq:m2)`: for every `A ∈ 𝔊`, `⋂ t ∈ Aᶜ, zeroSet (Φ^{t*}) ∈ ℌ`. -/
def SatisfiesM2 [Star G] [Zero K] (𝔊 : Filter G) (ℌ : Filter H) (Φ : Matrix H G K) : Prop :=
  ∀ A ∈ 𝔊, (⋂ t ∈ Aᶜ, zeroSet (matCol Φ (Star.star t))) ∈ ℌ

theorem satisfiesM2_def [Star G] [Zero K] :
    (SatisfiesM2 : Filter G → Filter H → Matrix H G K → Prop) =
      fun 𝔊 ℌ Φ ↦ ∀ A ∈ 𝔊, (⋂ t ∈ Aᶜ, zeroSet (matCol Φ (Star.star t))) ∈ ℌ := by rfl
@[simp] theorem satisfiesM2_iff [Star G] [Zero K] {𝔊 : Filter G} {ℌ : Filter H}
    {Φ : Matrix H G K} :
    SatisfiesM2 𝔊 ℌ Φ ↔ ∀ A ∈ 𝔊, (⋂ t ∈ Aᶜ, zeroSet (matCol Φ (Star.star t))) ∈ ℌ := Iff.rfl

/-- Each coordinate of `matMulVec Φ a` equals the row-column `pairing` with `matRow Φ h`. -/
theorem matMulVec_apply_eq_pairing [InvolutiveStar G] [AddCommMonoid K] [Mul K]
    (Φ : Matrix H G K) (a : G → K) (h : H) : matMulVec Φ a h = pairing (matRow Φ h) a := by
  rw [matMulVec_apply, pairing_eq_star_left]; exact finsum_congr fun g ↦ by rw [matRow_apply]

/-- Finite pairing of every row of `Φ` with `a` implies `MatMulVecDefined Φ a`. -/
theorem matMulVecDefined_of_forall_hasFinitePairing [InvolutiveStar G] [MulZeroClass K]
    {Φ : Matrix H G K} {a : G → K} (h : ∀ s : H, HasFinitePairing (matRow Φ s) a) :
    MatMulVecDefined Φ a := by
  rw [matMulVecDefined_iff]; intro s
  have hfin : (Function.support (fun x ↦ Φ s x * a (Star.star x))).Finite :=
    (hasFinitePairing_iff.mp (h s)).subset fun x hx ↦
      ⟨by simpa only [Function.mem_support, ne_eq, matRow_apply] using left_ne_zero_of_mul hx,
        Star.star x, right_ne_zero_of_mul hx, star_star x⟩
  have hcomp : (fun g : G ↦ Φ s (Star.star g) * a g) =
      (fun x : G ↦ Φ s x * a (Star.star x)) ∘ Equiv.Perm.star := by ext g; simp [star_star]
  rw [hcomp, Function.support_comp_eq_preimage]
  exact hfin.preimage Equiv.Perm.star.injective.injOn

/-- When `K` has no zero divisors, `MatMulVecDefined Φ a` is equivalent to every row having
finite pairing with `a`. -/
theorem matMulVecDefined_iff_forall_hasFinitePairing [InvolutiveStar G] [MulZeroClass K]
    [NoZeroDivisors K] {Φ : Matrix H G K} {a : G → K} :
    MatMulVecDefined Φ a ↔ ∀ s : H, HasFinitePairing (matRow Φ s) a := by
  refine ⟨fun hm s ↦ ?_, matMulVecDefined_of_forall_hasFinitePairing⟩
  rw [matMulVecDefined_iff] at hm; rw [hasFinitePairing_iff]
  refine ((hm s).image Star.star).subset fun x ⟨hx1, _, hy2, hyx⟩ ↦ ⟨Star.star x, ?_, star_star x⟩
  rw [Function.mem_support, ne_eq, star_star]
  exact mul_ne_zero (by simpa only [Function.mem_support, ne_eq, matRow_apply] using hx1)
    (by simpa only [Function.mem_support, ne_eq, ← hyx, star_star] using hy2)

/-- `Remark \ref{prop:ex}` a) (zero-set form): every row of `Φ` has zero set in `𝔊⊥*`. -/
theorem zeroSet_matRow_mem_filterAdjoint_of_satisfiesM1 [Star G] [Zero K] {𝔊 : Filter G}
    {ℌ : Filter H} {Φ : Matrix H G K} (hm1 : SatisfiesM1 𝔊 ℌ Φ) (h : H) :
    zeroSet (matRow Φ h) ∈ filterAdjoint 𝔊 := by
  have hmem := hm1 ({h}ᶜ : Set H) (filterPerp_le_cofinite ℌ
    (by simp only [Filter.mem_cofinite, _root_.compl_compl, Set.finite_singleton]))
  rwa [_root_.compl_compl, Set.biInter_singleton] at hmem

/-- `Remark \ref{prop:ex}` a): `SatisfiesM1 𝔊 ℌ Φ` implies every row of `Φ` belongs to
`K{𝔊⊥*}`. -/
theorem matRow_mem_filterAdjoint_of_satisfiesM1 [Star G] [Ring K] {𝔊 : Filter G} {ℌ : Filter H}
    {Φ : Matrix H G K} (hm1 : SatisfiesM1 𝔊 ℌ Φ) (h : H) :
    matRow Φ h ∈ functSubmodule G K (filterAdjoint 𝔊) :=
  mem_functSubmodule_iff.mpr (zeroSet_matRow_mem_filterAdjoint_of_satisfiesM1 hm1 h)

/-- `Remark \ref{prop:ex}` b) (definedness): `Φ · a` is defined for every `a : FunctSpace G K 𝔊`.
-/
theorem matMulVecDefined_of_satisfiesM1 [InvolutiveStar G] [MulZeroClass K] {𝔊 : Filter G}
    {ℌ : Filter H} {Φ : Matrix H G K} (hm1 : SatisfiesM1 𝔊 ℌ Φ) (a : FunctSpace G K 𝔊) :
    MatMulVecDefined Φ a :=
  matMulVecDefined_of_forall_hasFinitePairing fun s ↦
    hasFinitePairing_of_mem_funct_adjoint (zeroSet_matRow_mem_filterAdjoint_of_satisfiesM1 hm1 s)
      a.zeroSet_mem

/-- `MatMulVecDefined` is preserved by right scalar multiplication (`Kᵐᵒᵖ`). -/
theorem matMulVecDefined_op_smul [Star G] [Ring K] {Φ : Matrix H G K} {a : G → K}
    (ha : MatMulVecDefined Φ a) (k : Kᵐᵒᵖ) : MatMulVecDefined Φ (k • a) := by
  rw [matMulVecDefined_iff] at ha ⊢
  intro h; refine (ha h).subset fun g hg ↦ left_ne_zero_of_mul <| by
    simpa only [Function.mem_support, ne_eq, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
      ← mul_assoc] using hg

/-- Right `K`-linearity (`Kᵐᵒᵖ`) of `matMulVec` when `Φ · a` is defined. -/
theorem matMulVec_op_smul [Star G] [Ring K] {Φ : Matrix H G K} {a : G → K}
    (ha : MatMulVecDefined Φ a) (k : Kᵐᵒᵖ) : matMulVec Φ (k • a) = k • matMulVec Φ a := by
  rw [matMulVecDefined_iff] at ha; ext h
  simp only [matMulVec_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, ← mul_assoc]
  exact (finsum_mul' _ k.unop (ha h)).symm

/-- `Remark \ref{prop:ex}` b): under `SatisfiesM1 𝔊 ℌ Φ`, `a ↦ Φ · a` is right `K`-linear
`{𝔊}K →ₗ[Kᵐᵒᵖ] (H → K)`. -/
noncomputable def leftMulAmbientLinear [InvolutiveStar G] [Ring K] {𝔊 : Filter G} {ℌ : Filter H}
    {Φ : Matrix H G K} (hm1 : SatisfiesM1 𝔊 ℌ Φ) : FunctSpace G K 𝔊 →ₗ[Kᵐᵒᵖ] (H → K) where
  toFun a := matMulVec Φ a
  map_add' a b := matMulVec_add (matMulVecDefined_of_satisfiesM1 hm1 a)
    (matMulVecDefined_of_satisfiesM1 hm1 b)
  map_smul' k a := matMulVec_op_smul (matMulVecDefined_of_satisfiesM1 hm1 a) k

@[simp] theorem leftMulAmbientLinear_apply [InvolutiveStar G] [Ring K] {𝔊 : Filter G}
    {ℌ : Filter H} {Φ : Matrix H G K} (hm1 : SatisfiesM1 𝔊 ℌ Φ) (a : FunctSpace G K 𝔊)
    (h : H) : leftMulAmbientLinear hm1 a h = matMulVec Φ a h := by rfl

/-- `SatisfiesM2 𝔊 ℌ Φ` ensures `Φ · a` has zero set in `ℌ` for every `a : FunctSpace G K 𝔊`.
-/
theorem matMulVec_mem_funct_of_satisfiesM2 [Star G] [NonUnitalNonAssocSemiring K]
    {𝔊 : Filter G} {ℌ : Filter H} {Φ : Matrix H G K} (hm2 : SatisfiesM2 𝔊 ℌ Φ)
    (a : FunctSpace G K 𝔊) : zeroSet (matMulVec Φ a) ∈ ℌ := by
  refine Filter.mem_of_superset (hm2 (zeroSet (a : G → K)) a.zeroSet_mem) fun h hh ↦ ?_
  rw [mem_zeroSet_iff, matMulVec_apply]
  have hzero : (fun t : G ↦ Φ h (Star.star t) * a t) = fun _ ↦ 0 := funext fun t ↦ by
    by_cases ht : t ∈ zeroSet (a : G → K)
    · rw [mem_zeroSet_iff.mp ht, mul_zero]
    · have hcol := Set.mem_iInter₂.mp hh t ht
      rw [mem_zeroSet_iff, matCol_apply] at hcol; rw [hcol, zero_mul]
  rw [hzero, finsum_zero]

/-- Under `SatisfiesM1` and `SatisfiesM2`, left multiplication by `Φ` defines a right `K`-linear
map `FunctSpace G K 𝔊 →ₗ[Kᵐᵒᵖ] FunctSpace H K ℌ`. -/
noncomputable def leftMulLinear [InvolutiveStar G] [Ring K] {𝔊 : Filter G} {ℌ : Filter H}
    {Φ : Matrix H G K} (hm1 : SatisfiesM1 𝔊 ℌ Φ) (hm2 : SatisfiesM2 𝔊 ℌ Φ) :
    FunctSpace G K 𝔊 →ₗ[Kᵐᵒᵖ] FunctSpace H K ℌ where
  toFun a := ⟨matMulVec Φ a, matMulVec_mem_funct_of_satisfiesM2 hm2 a⟩
  map_add' a b := FunctSpace.ext fun h ↦ congrFun (matMulVec_add
    (matMulVecDefined_of_satisfiesM1 hm1 a) (matMulVecDefined_of_satisfiesM1 hm1 b)) h
  map_smul' k a := FunctSpace.ext fun h ↦ congrFun
    (matMulVec_op_smul (matMulVecDefined_of_satisfiesM1 hm1 a) k) h

theorem leftMulLinear_apply [InvolutiveStar G] [Ring K] {𝔊 : Filter G} {ℌ : Filter H}
    {Φ : Matrix H G K} (hm1 : SatisfiesM1 𝔊 ℌ Φ) (hm2 : SatisfiesM2 𝔊 ℌ Φ)
    (a : FunctSpace G K 𝔊) (h : H) : leftMulLinear hm1 hm2 a h = matMulVec Φ a h := by rfl

/-- `Proposition \ref{prop:cont}` (continuity): `leftMulLinear hm1 hm2` is continuous with
respect to `T(𝔊)` and `T(ℌ)`. -/
theorem continuous_leftMulLinear [InvolutiveStar G] [Ring K] {𝔊 : Filter G} {ℌ : Filter H}
    {Φ : Matrix H G K} (hm1 : SatisfiesM1 𝔊 ℌ Φ) (hm2 : SatisfiesM2 𝔊 ℌ Φ) :
    Continuous (leftMulLinear hm1 hm2) := by
  refine continuous_of_tendsto_nhds_zero (leftMulLinear hm1 hm2).toAddMonoidHom ?_
  rw [nhds_zero_hasBasis_functSpace.tendsto_iff nhds_zero_hasBasis_functSpace]
  intro B hB
  let C : Set G := ⋂ s ∈ Bᶜ, zeroSet (matRow Φ s)
  have hA : Star.star '' C ∈ filterPerp 𝔊 := by
    have hC := hm1 B hB; rw [filterAdjoint_apply] at hC; exact mem_filterStar_iff.mp hC
  refine ⟨Star.star '' C, hA, fun a ha ↦ ?_⟩
  rw [SetLike.mem_coe, mem_uSubspace_iff] at ha ⊢; intro s hs; rw [mem_zeroSet_iff]
  change leftMulLinear hm1 hm2 a s = 0; rw [leftMulLinear_apply, matMulVec_apply]
  have hzero : (fun g : G ↦ Φ s (Star.star g) * a g) = fun _ ↦ 0 := funext fun g ↦ by
    by_cases hg : g ∈ Star.star '' C
    · rcases hg with ⟨c, hcC, rfl⟩
      have hsc := Set.mem_iInter₂.mp hcC s hs
      rw [mem_zeroSet_iff, matRow_apply] at hsc; rw [star_star, hsc, zero_mul]
    · rw [mem_zeroSet_iff.mp (ha hg), mul_zero]
  rw [hzero, finsum_zero]

/-- `Proposition \ref{prop:cont}`: under `SatisfiesM1` and `SatisfiesM2`, left multiplication by
`Φ` defines a continuous right `K`-linear map `FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] FunctSpace H K ℌ`. -/
noncomputable def leftMulCLM [InvolutiveStar G] [Ring K] {𝔊 : Filter G} {ℌ : Filter H}
    {Φ : Matrix H G K} (hm1 : SatisfiesM1 𝔊 ℌ Φ) (hm2 : SatisfiesM2 𝔊 ℌ Φ) :
    FunctSpace G K 𝔊 →L[Kᵐᵒᵖ] FunctSpace H K ℌ :=
  ⟨leftMulLinear hm1 hm2, continuous_leftMulLinear hm1 hm2⟩

@[simp] theorem leftMulCLM_apply [InvolutiveStar G] [Ring K] {𝔊 : Filter G} {ℌ : Filter H}
    {Φ : Matrix H G K} (hm1 : SatisfiesM1 𝔊 ℌ Φ) (hm2 : SatisfiesM2 𝔊 ℌ Φ)
    (a : FunctSpace G K 𝔊) (h : H) : leftMulCLM hm1 hm2 a h = matMulVec Φ a h := by rfl

theorem coe_leftMulCLM [InvolutiveStar G] [Ring K] {𝔊 : Filter G} {ℌ : Filter H}
    {Φ : Matrix H G K} (hm1 : SatisfiesM1 𝔊 ℌ Φ) (hm2 : SatisfiesM2 𝔊 ℌ Φ)
    (a : FunctSpace G K 𝔊) : (leftMulCLM hm1 hm2 a : H → K) = matMulVec Φ a := by rfl

/-- The matrix of `leftMulCLM hm1 hm2` recovers `Φ` when `𝔊 ≤ Filter.cofinite`. -/
theorem matrixOfMap_leftMulCLM [InvolutiveStar G] [Ring K] {𝔊 : Filter G} {ℌ : Filter H}
    (h𝔊 : 𝔊 ≤ Filter.cofinite) {Φ : Matrix H G K} (hm1 : SatisfiesM1 𝔊 ℌ Φ)
    (hm2 : SatisfiesM2 𝔊 ℌ Φ) : matrixOfMap h𝔊 (leftMulCLM hm1 hm2) = Φ := by
  ext h g
  rw [matrixOfMap_apply, leftMulCLM_apply, matMulVec_apply, finsum_eq_single _ (Star.star g)]
  · rw [star_star, colDeltaFunct_apply_self, mul_one]
  · intro x hx; rw [colDeltaFunct_apply_ne h𝔊 hx, mul_zero]

@[simp] theorem sliceLeft_zeroSet_matrix [Zero K] (Φ : Matrix H G K) (t : G) :
    sliceLeft (zeroSet (Function.uncurry Φ)) t = zeroSet (matCol Φ t) := by
  ext h; simp only [mem_sliceLeft_iff, mem_zeroSet_iff, matCol_apply]; rfl
@[simp] theorem sliceRight_zeroSet_matrix [Zero K] (Φ : Matrix H G K) (s : H) :
    sliceRight (zeroSet (Function.uncurry Φ)) s = zeroSet (matRow Φ s) := by
  ext g; simp only [mem_sliceRight_iff, mem_zeroSet_iff, matRow_apply]; rfl

private theorem iInter_star_compl_matCol [InvolutiveStar G] [Zero K] (Φ : Matrix H G K)
    (A : Set G) :
    (⋂ t ∈ (Star.star '' A)ᶜ, zeroSet (matCol Φ t)) =
      (⋂ t ∈ Aᶜ, zeroSet (matCol Φ (Star.star t))) := by
  ext h; simp only [Set.mem_iInter, Set.mem_compl_iff, mem_zeroSet_iff, matCol_apply]
  refine ⟨fun h1 t ht ↦ h1 (Star.star t) fun ⟨a, haA, hat⟩ ↦ ht (star_injective hat ▸ haA),
    fun h2 t ht ↦ ?_⟩
  have hst : Star.star t ∉ A := fun ha ↦ ht ⟨Star.star t, ha, star_star t⟩
  simpa only [star_star] using h2 (Star.star t) hst

private theorem mem_dekFilter_zeroSet_iff [InvolutiveStar G] [Zero K] (𝔊 : Filter G)
    (ℌ : Filter H) (Φ : Matrix H G K) :
    zeroSet (Function.uncurry Φ) ∈ dekFilter ℌ (filterAdjoint 𝔊) ↔
      (∀ A ∈ filterPerp (filterPerp 𝔊),
        (⋂ t ∈ Aᶜ, zeroSet (matCol Φ (Star.star t))) ∈ ℌ) ∧ SatisfiesM1 𝔊 ℌ Φ := by
  rw [mem_dekFilter_iff_iInter]; simp only [sliceLeft_zeroSet_matrix, sliceRight_zeroSet_matrix]
  refine and_congr ⟨fun h A hA ↦ ?_, fun h A' hA' ↦ ?_⟩ Iff.rfl
  · have hA' : Star.star '' A ∈ filterPerp (filterAdjoint 𝔊) := by
      rw [filterAdjoint_apply, ← filterStar_filterPerp, mem_filterStar_iff]
      simpa only [Set.image_image, star_star, Set.image_id'] using hA
    simpa only [iInter_star_compl_matCol] using h (Star.star '' A) hA'
  · rw [filterAdjoint_apply, ← filterStar_filterPerp, mem_filterStar_iff] at hA'
    have himg : Star.star '' (Star.star '' A') = A' := by ext g; simp
    rw [← himg, iInter_star_compl_matCol]; exact h (Star.star '' A') hA'

/-- `Lemma \ref{prop:MM}` (unconditional forward implication): `𝒵(Φ) ∈ ⟨ℌ, 𝔊⊥*⟩` implies
`SatisfiesM1 𝔊 ℌ Φ ∧ SatisfiesM2 𝔊 ℌ Φ`. -/
theorem satisfiesM1_and_m2_of_mem_dekFilter [InvolutiveStar G] [Zero K] {𝔊 : Filter G}
    {ℌ : Filter H} {Φ : Matrix H G K}
    (hΦ : zeroSet (Function.uncurry Φ) ∈ dekFilter ℌ (filterAdjoint 𝔊)) :
    SatisfiesM1 𝔊 ℌ Φ ∧ SatisfiesM2 𝔊 ℌ Φ := by
  rcases (mem_dekFilter_zeroSet_iff 𝔊 ℌ Φ).mp hΦ with ⟨hm2', hm1⟩
  exact ⟨hm1, fun A hA ↦ hm2' A (filterPerp_filterPerp_le 𝔊 hA)⟩

/-- `Lemma \ref{prop:MM}` (equivalence under `IsBalanced 𝔊`): when `𝔊` is balanced,
`𝒵(Φ) ∈ ⟨ℌ, 𝔊⊥*⟩` iff `Φ` satisfies `(eq:m1)` and `(eq:m2)`. -/
theorem mem_dekFilter_iff_satisfiesM1_and_m2_of_isBalanced_right [InvolutiveStar G] [Zero K]
    {𝔊 : Filter G} {ℌ : Filter H} (h𝔊 : IsBalanced 𝔊) (Φ : Matrix H G K) :
    zeroSet (Function.uncurry Φ) ∈ dekFilter ℌ (filterAdjoint 𝔊) ↔
      SatisfiesM1 𝔊 ℌ Φ ∧ SatisfiesM2 𝔊 ℌ Φ := by
  rw [mem_dekFilter_zeroSet_iff, isBalanced_iff.mp h𝔊, and_comm]; rfl

/-- `Lemma \ref{prop:MM}` (equivalence under `IsBalanced ℌ` and `𝔊 ≤ cofinite`): when `ℌ` is
balanced and `𝔊 ≤ Filter.cofinite`, `𝒵(Φ) ∈ ⟨ℌ, 𝔊⊥*⟩` iff `Φ` satisfies `(eq:m1)` and
`(eq:m2)`. -/
theorem mem_dekFilter_iff_satisfiesM1_and_m2_of_isBalanced_left [InvolutiveStar G] [Zero K]
    {𝔊 : Filter G} {ℌ : Filter H} (hℌ : IsBalanced ℌ) (h𝔊 : 𝔊 ≤ Filter.cofinite)
    (Φ : Matrix H G K) :
    zeroSet (Function.uncurry Φ) ∈ dekFilter ℌ (filterAdjoint 𝔊) ↔
      SatisfiesM1 𝔊 ℌ Φ ∧ SatisfiesM2 𝔊 ℌ Φ := by
  refine ⟨satisfiesM1_and_m2_of_mem_dekFilter, ?_⟩
  rintro ⟨hm1, hm2⟩; rw [mem_dekFilter_zeroSet_iff]; refine ⟨fun A hA ↦ ?_, hm1⟩
  rw [← isBalanced_iff.mp hℌ, mem_filterPerp_iff]; intro B hB
  let C : Set G := ⋂ s ∈ Bᶜ, zeroSet (matRow Φ s)
  have hA' : Star.star '' C ∈ filterPerp 𝔊 := by
    have hC := hm1 B hB; rw [filterAdjoint_apply] at hC; exact mem_filterStar_iff.mp hC
  have hfin_G : (Aᶜ ∩ (Star.star '' C)ᶜ).Finite :=
    (mem_filterPerp_iff_inter_compl_finite.mp hA _ hA').subset fun _ ⟨h1, h2⟩ ↦ ⟨h1, h2⟩
  have hfin_col : ∀ t : G, ((zeroSet (matCol Φ (Star.star t)))ᶜ ∩ Bᶜ).Finite := fun t ↦ by
    have hcol_mem : zeroSet (matCol Φ (Star.star t)) ∈ ℌ := by
      have hm2t := hm2 ({t}ᶜ) (h𝔊 (by
        simp only [Filter.mem_cofinite, _root_.compl_compl, Set.finite_singleton]))
      rwa [_root_.compl_compl, Set.biInter_singleton] at hm2t
    exact (mem_filterPerp_iff_inter_compl_finite.mp hB _ hcol_mem).subset
      fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
  rw [Set.compl_union]
  refine (hfin_G.biUnion fun t _ ↦ hfin_col t).subset fun h ⟨hnotY, hhB⟩ ↦ ?_
  simp only [Set.mem_iInter, Set.mem_compl_iff, mem_zeroSet_iff, matCol_apply, not_forall]
    at hnotY
  rcases hnotY with ⟨t, htA, hnz⟩
  refine Set.mem_iUnion₂.mpr ⟨t, ⟨htA, fun ⟨c, hcC, hct⟩ ↦ hnz ?_⟩,
    ⟨by simpa only [Set.mem_compl_iff, mem_zeroSet_iff, matCol_apply] using hnz, hhB⟩⟩
  have hst := Set.mem_iInter₂.mp hcC h hhB
  rw [mem_zeroSet_iff, matRow_apply] at hst
  rw [← hct, star_star]; exact hst

end MatrixConditions

end Papers.arxiv_1907_00404

end

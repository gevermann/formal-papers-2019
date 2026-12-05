module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufeng Pei, Yunhe Sheng, Rong Tang, Kaiming
   Zhao, "Actions of monoidal categories and representations of Cartan type Lie algebras",
   arXiv:1908.02549 (v3), https://arxiv.org/abs/1908.02549, DOI:
   https://doi.org/10.1017/S147474802200007X. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1908_02549.CochainDGLA
public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg

/-!
# Cohomology of Crossed Homomorphisms and Isomorphism Invariance

Formalization of Section 5.2 of Y. Pei, Y. Sheng, R. Tang, and K. Zhao, *Actions of monoidal
categories and representations of Cartan type Lie algebras* (`arXiv:1908.02549v3`), proved under
standard Lean axioms over any commutative ring `R`:

1. Coboundary operator `crossedDiff`, cochain complex `crossedCochainComplex`, cocycles,
   coboundaries, quotient cohomology `Z^k(g, h) ⧸ B^k(g, h)`, and categorical cohomology in
   `ModuleCat R`.
2. Sign comparison between `crossedDiff` and the Maurer–Cartan twisted differential `d_H`.
3. Functoriality under morphisms of crossed homomorphisms with bijective domain map, isomorphism
   invariance across all degrees `k : ℕ`, and `[Nontrivial R]` Heisenberg witnesses.

## Main declarations

- `LieAlgebra.crossedDiff`, `LieAlgebra.crossedCochainComplex`,
  `LieAlgebra.crossedCochainComplexIsoCE`, `LieAlgebra.crossedCocycles`,
  `LieAlgebra.crossedDiffLinearZero`, `LieAlgebra.crossedCoboundaries`,
  `LieAlgebra.crossedCohomologyQuot`, `LieAlgebra.crossedCohomologyMk`,
  `LieAlgebra.crossedCohomology`, `LieAlgebra.crossedCohomologyIsoQuot`.
- `LieAlgebra.crossedDiff_eq_negOnePow_twistedDiff`.
- `LieAlgebra.crossedCochainMap`, `LieAlgebra.crossedCochainComplexMap`,
  `LieAlgebra.crossedCohomologyMap`, `LieAlgebra.crossedCohomologyQuotMap`,
  `LieAlgebra.crossedCohomologyIso`, `LieAlgebra.crossedCohomologyQuotEquiv`.

## Source correspondence

In `main.tex` (`arXiv:1908.02549v3`, Section 5.2, ll. 1673–1757):
- Def. 5.6 (`\label{de:opcoh}`, Eq. (22) `\label{eq:ocoh}`, ll. 1677–1705):
  `crossedDiff`, `crossedDiff_zero_apply`, `crossedDiff_succ_apply`, `crossedDiff_one_apply`,
  `crossedCochainComplex`, `crossedCocycles`, `mem_crossedCocycles_zero_iff`,
  `mem_crossedCocycles_one_iff`, `crossedCoboundaries`, `crossedCohomologyQuot`,
  `crossedCohomology`, `crossedCohomologyIsoQuot`.
- Prop. 5.7 (`\label{pro:danddT}`, ll. 1710–1729):
  `crossedDiff_eq_negOnePow_twistedDiff`.
- Thm. 5.8 (ll. 1731–1753): `crossedCochainMap`, `crossedDiff_comp_crossedCochainMap`,
  `crossedCochainComplexMap`, `crossedCohomologyMap`, `crossedCohomologyQuotMap`.
- Cor. 5.9 (ll. 1755–1757): `crossedCochainComplexIso`, `crossedCohomologyIso`,
  `crossedCohomologyQuotEquiv`.
-/

@[expose] public section

namespace Papers.arxiv_1908_02549

open scoped DirectSum TensorProduct
open AlternatingMap CategoryTheory Equiv Fin _root_.LieAlgebra

namespace LieAlgebra

/-! ### 1. Cohomology of crossed homomorphisms -/

section CrossedCohomology
open TauCeti.LieModule.Cohomology
variable {R g h : Type*} [CommRing R] [LieRing g] [LieAlgebra R g] [LieRing h] [LieAlgebra R h]
variable {ρ : g →ₗ⁅R⁆ LieDerivation R h h} (H : CrossedHom ρ)

/-- Coboundary operator `d_{ρ_H} : C^k(g, h) →ₗ[R] C^{k+1}(g, h)` of a crossed homomorphism `H`. -/
def crossedDiff (k : ℕ) : (g [⋀^Fin k]→ₗ[R] h) →ₗ[R] (g [⋀^Fin (k + 1)]→ₗ[R] h) :=
  ceDiffOfAction H.twistedAction k

/-- Definitional formula for `crossedDiff`. -/
theorem crossedDiff_def (k : ℕ) : crossedDiff H k = ceDiffOfAction H.twistedAction k := rfl

@[simp] theorem crossedDiff_crossedDiff (k : ℕ) (f : g [⋀^Fin k]→ₗ[R] h) :
    crossedDiff H (k + 1) (crossedDiff H k f) = 0 :=
  ceDiffOfAction_ceDiffOfAction H.twistedAction k f

/-- Consecutive crossed-homomorphism differentials compose to zero. -/
theorem crossedDiff_comp_crossedDiff (k : ℕ) : crossedDiff H (k + 1) ∘ₗ crossedDiff H k = 0 :=
  LinearMap.ext (crossedDiff_crossedDiff H k)

@[simp, grind =] theorem crossedDiff_zero_apply (f : g [⋀^Fin 0]→ₗ[R] h) (v : Fin 1 → g) :
    crossedDiff H 0 f v = ρ (v 0) (f ![]) + ⁅H (v 0), f ![]⁆ := by
  rw [crossedDiff_def, ceDiffOfAction_zero_apply, CrossedHom.twistedAction_apply]

/-- Explicit positive-degree formula for `crossedDiff`. -/
theorem crossedDiff_succ_apply {k : ℕ} (f : g [⋀^Fin (k + 1)]→ₗ[R] h) (v : Fin (k + 2) → g) :
    crossedDiff H (k + 1) f v =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • ρ (v i) (f (i.removeNth v)) +
        ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • ⁅H (v i), f (i.removeNth v)⁆ +
        ∑ i : Fin (k + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
          f (Matrix.vecCons ⁅v i.castSucc, v j.succ⁆ (j.removeNth (i.castSucc.removeNth v))) := by
  rw [crossedDiff_def, ceDiffOfAction_succ_apply]
  simp only [CrossedHom.twistedAction_apply, smul_add, Finset.sum_add_distrib]

@[simp, grind =] theorem crossedDiff_one_apply (f : g [⋀^Fin 1]→ₗ[R] h) (x y : g) :
    crossedDiff H 1 f ![x, y] =
      ρ x (f ![y]) - ρ y (f ![x]) + ⁅H x, f ![y]⁆ - ⁅H y, f ![x]⁆ - f ![⁅x, y⁆] := by
  rw [crossedDiff_def, ceDiffOfAction_one_apply]; simp only [CrossedHom.twistedAction_apply]; abel

/-- Cochain complex `(C^*(g, h), d_{ρ_H})` of `H : CrossedHom ρ` in `ModuleCat R`. -/
noncomputable def crossedCochainComplex : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun k ↦ ModuleCat.of R (g [⋀^Fin k]→ₗ[R] h))
    (fun k ↦ ModuleCat.ofHom (crossedDiff H k))
    fun k ↦ by rw [← ModuleCat.ofHom_comp, crossedDiff_comp_crossedDiff, ModuleCat.ofHom_zero]

@[simp] theorem crossedCochainComplex_X (k : ℕ) :
    (crossedCochainComplex H).X k = ModuleCat.of R (g [⋀^Fin k]→ₗ[R] h) := rfl

@[simp] theorem crossedCochainComplex_d_succ (k : ℕ) :
    (crossedCochainComplex H).d k (k + 1) = ModuleCat.ofHom (crossedDiff H k) := by
  simp [crossedCochainComplex]

/-- Canonical isomorphism between `crossedCochainComplex H` and
`TauCeti.LieModule.Cohomology.cochainComplex R g (ActModule H.twistedAction)`. -/
noncomputable def crossedCochainComplexIsoCE :
    crossedCochainComplex H ≅ cochainComplex R g (ActModule H.twistedAction) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun k ↦ (actCochainEquiv H.twistedAction k).toModuleIso)
    fun i j hij ↦ by
      obtain rfl : i + 1 = j := hij
      rw [crossedCochainComplex_d_succ, cochainComplex_d_succ]; apply ModuleCat.hom_ext; ext ω
      exact ((actCochainEquiv H.twistedAction (i + 1)).apply_symm_apply _).symm

/-- Submodule of `k`-cocycles `Z^k(g, h) = ker (crossedDiff H k)`. -/
def crossedCocycles (k : ℕ) : Submodule R (g [⋀^Fin k]→ₗ[R] h) := LinearMap.ker (crossedDiff H k)

/-- Definitional formula for `crossedCocycles`. -/
theorem crossedCocycles_def (k : ℕ) : crossedCocycles H k = LinearMap.ker (crossedDiff H k) := rfl

@[simp, grind =] theorem mem_crossedCocycles_iff {k : ℕ} {f : g [⋀^Fin k]→ₗ[R] h} :
    f ∈ crossedCocycles H k ↔ crossedDiff H k f = 0 := LinearMap.mem_ker

/-- Explicit `0`-cocycle criterion: `u = f ![]` is closed iff `ρ x u + ⁅H x, u⁆ = 0` for all `x`. -/
theorem mem_crossedCocycles_zero_iff {f : g [⋀^Fin 0]→ₗ[R] h} :
    f ∈ crossedCocycles H 0 ↔ ∀ x : g, ρ x (f ![]) + ⁅H x, f ![]⁆ = 0 := by
  rw [mem_crossedCocycles_iff]
  exact ⟨fun hf x ↦ by simpa using congrArg (fun ω : g [⋀^Fin 1]→ₗ[R] h ↦ ω ![x]) hf,
    fun hx ↦ by ext v; simpa using hx (v 0)⟩

/-- Explicit `1`-cocycle criterion on alternating `1`-cochains. -/
theorem mem_crossedCocycles_one_iff {f : g [⋀^Fin 1]→ₗ[R] h} :
    f ∈ crossedCocycles H 1 ↔
      ∀ x y : g, ρ x (f ![y]) - ρ y (f ![x]) + ⁅H x, f ![y]⁆ - ⁅H y, f ![x]⁆ - f ![⁅x, y⁆] = 0 := by
  rw [mem_crossedCocycles_iff]
  refine ⟨fun hf x y ↦ by simpa using congrArg (fun ω : g [⋀^Fin 2]→ₗ[R] h ↦ ω ![x, y]) hf,
    fun hxy ↦ ?_⟩
  ext v; rw [show v = ![v 0, v 1] by ext i; fin_cases i <;> rfl]; simpa using hxy (v 0) (v 1)

/-- Explicit `1`-cocycle criterion for a linear map `f : g →ₗ[R] h`. -/
theorem oneCochainEquiv_symm_mem_crossedCocycles_iff {f : g →ₗ[R] h} :
    (oneCochainEquiv R g h).symm f ∈ crossedCocycles H 1 ↔
      ∀ x y : g, ρ x (f y) - ρ y (f x) + ⁅H x, f y⁆ - ⁅H y, f x⁆ - f ⁅x, y⁆ = 0 := by
  simpa using mem_crossedCocycles_one_iff H (f := (oneCochainEquiv R g h).symm f)

/-- Degree-`0` crossed differential in linear-map form: sends `u : h` to `x ↦ ρ x u + ⁅H x, u⁆`. -/
def crossedDiffLinearZero (u : h) : g →ₗ[R] h :=
  oneCochainEquiv R g h (crossedDiff H 0 (constOfIsEmpty R g (Fin 0) u))

/-- Definitional formula for `crossedDiffLinearZero`. -/
theorem crossedDiffLinearZero_def (u : h) :
    crossedDiffLinearZero H u =
      oneCochainEquiv R g h (crossedDiff H 0 (constOfIsEmpty R g (Fin 0) u)) := rfl

@[simp, grind =] theorem crossedDiffLinearZero_apply (u : h) (x : g) :
    crossedDiffLinearZero H u x = ρ x u + ⁅H x, u⁆ := by simp [crossedDiffLinearZero_def]

/-- Every `crossedDiffLinearZero H u` is a `1`-cocycle of `H`. -/
theorem crossedDiffLinearZero_mem_cocycles (u : h) :
    (oneCochainEquiv R g h).symm (crossedDiffLinearZero H u) ∈ crossedCocycles H 1 := by
  rw [crossedDiffLinearZero_def, LinearEquiv.symm_apply_apply, mem_crossedCocycles_iff,
    crossedDiff_crossedDiff]

/-- Submodule of `k`-coboundaries `B^k(g, h) ≤ Z^k(g, h)` of `H`. -/
def crossedCoboundaries : (k : ℕ) → Submodule R (crossedCocycles H k)
  | 0 => ⊥
  | k + 1 => LinearMap.range ((crossedDiff H k).codRestrict (crossedCocycles H (k + 1)) fun f ↦
      (mem_crossedCocycles_iff H).mpr (crossedDiff_crossedDiff H k f))

@[simp, grind =] theorem mem_crossedCoboundaries_zero_iff {f : crossedCocycles H 0} :
    f ∈ crossedCoboundaries H 0 ↔ f = 0 := Submodule.mem_bot R

@[simp, grind =] theorem mem_crossedCoboundaries_succ_iff {k : ℕ} {f : crossedCocycles H (k + 1)} :
    f ∈ crossedCoboundaries H (k + 1) ↔ ∃ ω : g [⋀^Fin k]→ₗ[R] h, crossedDiff H k ω = f.1 := by
  simp [crossedCoboundaries, Subtype.ext_iff]

/-- Concrete `k`-th cohomology module `H^k(g, h) = Z^k(g, h) ⧸ B^k(g, h)` of `H`. -/
abbrev crossedCohomologyQuot (k : ℕ) := crossedCocycles H k ⧸ crossedCoboundaries H k

/-- Canonical quotient map `Z^k(g, h) →ₗ[R] H^k(g, h)`. -/
def crossedCohomologyMk (k : ℕ) : crossedCocycles H k →ₗ[R] crossedCohomologyQuot H k :=
  (crossedCoboundaries H k).mkQ

/-- Definitional formula for `crossedCohomologyMk`. -/
theorem crossedCohomologyMk_def (k : ℕ) :
    crossedCohomologyMk H k = (crossedCoboundaries H k).mkQ := rfl

/-- `crossedCohomologyMk H k` is surjective. -/
theorem crossedCohomologyMk_surjective (k : ℕ) :
    Function.Surjective (crossedCohomologyMk H k) := Submodule.mkQ_surjective _

@[simp, grind =] theorem crossedCohomologyMk_eq_zero_iff (k : ℕ) (f : crossedCocycles H k) :
    crossedCohomologyMk H k f = 0 ↔ f ∈ crossedCoboundaries H k := Submodule.Quotient.mk_eq_zero _

/-- Two `k`-cocycles represent the same class iff their difference is a coboundary. -/
theorem cohomologyClass_eq_iff (k : ℕ) (f₁ f₂ : crossedCocycles H k) :
    crossedCohomologyMk H k f₁ = crossedCohomologyMk H k f₂ ↔
      f₁ - f₂ ∈ crossedCoboundaries H k := by
  rw [← sub_eq_zero, ← map_sub, crossedCohomologyMk_eq_zero_iff]

/-- Two `1`-cocycles represent the same class in `H^1` iff their difference is
`x ↦ ρ x u + ⁅H x, u⁆` for some `u : h`. -/
theorem cohomologyClass_one_eq_iff (f₁ f₂ : crossedCocycles H 1) :
    crossedCohomologyMk H 1 f₁ = crossedCohomologyMk H 1 f₂ ↔
      ∃ u : h, ∀ x : g, f₁.1 ![x] - f₂.1 ![x] = ρ x u + ⁅H x, u⁆ := by
  rw [cohomologyClass_eq_iff, mem_crossedCoboundaries_succ_iff]
  refine ⟨fun ⟨ω, hω⟩ ↦ ⟨ω ![], fun x ↦ by
      simpa using (congrArg (fun φ : g [⋀^Fin 1]→ₗ[R] h ↦ φ ![x]) hω).symm⟩,
    fun ⟨u, hu⟩ ↦ ⟨constOfIsEmpty R g (Fin 0) u, ?_⟩⟩
  ext v; rw [show v = ![v 0] by ext i; fin_cases i; rfl]; simpa using (hu (v 0)).symm

/-- Categorical `k`-th cohomology `(crossedCochainComplex H).homology k` in `ModuleCat R`. -/
noncomputable abbrev crossedCohomology (k : ℕ) : ModuleCat R := (crossedCochainComplex H).homology k

/-- Canonical isomorphism in `ModuleCat R` identifying `crossedCohomology H k` with
`ModuleCat.of R (crossedCohomologyQuot H k)`. -/
noncomputable def crossedCohomologyIsoQuot (k : ℕ) :
    crossedCohomology H k ≅ ModuleCat.of R (crossedCohomologyQuot H k) := by
  let mkE {p q : ℕ} (hq : q = k + 1) :
      LinearMap.ker ((crossedCochainComplex H).sc' p k q).g.hom ≃ₗ[R] crossedCocycles H k := by
    subst hq
    have hker : LinearMap.ker ((crossedCochainComplex H).sc' p k (k + 1)).g.hom =
        crossedCocycles H k := by
      change LinearMap.ker ((crossedCochainComplex H).d k (k + 1)).hom = crossedCocycles H k
      rw [crossedCochainComplex_d_succ, crossedCocycles_def]; rfl
    exact { toFun x := ⟨x.1, hker ▸ x.2⟩, invFun x := ⟨x.1, hker.symm ▸ x.2⟩
            map_add' _ _ := rfl, map_smul' _ _ := rfl, left_inv _ := rfl, right_inv _ := rfl }
  cases k with
  | zero =>
    let S := (crossedCochainComplex H).sc' 0 0 1
    have hf : S.f = 0 := (crossedCochainComplex H).shape 0 0 (by simp)
    have hmap : Submodule.map (mkE (p := 0) rfl).toLinearMap (LinearMap.range S.moduleCatToCycles) =
        crossedCoboundaries H 0 := by
      ext f; simp only [Submodule.mem_map, LinearMap.mem_range, mem_crossedCoboundaries_zero_iff]
      refine ⟨fun ⟨_, ⟨ω, hω⟩, hf'⟩ ↦ ?_,
        fun h ↦ ⟨0, ⟨0, _root_.map_zero _⟩, by rw [h, _root_.map_zero]⟩⟩
      rw [← hf', ← hω]; ext v
      exact congrArg (fun φ : g [⋀^Fin 0]→ₗ[R] h ↦ φ v) (show S.f ω = 0 by rw [hf]; rfl)
    exact (crossedCochainComplex H).homologyIsoSc' 0 0 1 (by simp) (by simp) ≪≫
      S.moduleCatHomologyIso ≪≫ (Submodule.Quotient.equiv _ _ (mkE (p := 0) rfl) hmap).toModuleIso
  | succ k =>
    let S := (crossedCochainComplex H).sc' k (k + 1) (k + 2)
    have hSf : S.f.hom = crossedDiff H k := by
      change ((crossedCochainComplex H).d k (k + 1)).hom = _; rw [crossedCochainComplex_d_succ]; rfl
    have hmap : Submodule.map (mkE (p := k) rfl).toLinearMap (LinearMap.range S.moduleCatToCycles) =
        crossedCoboundaries H (k + 1) := by
      ext f; simp only [Submodule.mem_map, LinearMap.mem_range, mem_crossedCoboundaries_succ_iff]
      refine ⟨fun ⟨_, ⟨ω, hω⟩, hf'⟩ ↦ ⟨ω, ?_⟩,
        fun ⟨ω, hω⟩ ↦ ⟨S.moduleCatToCycles ω, ⟨ω, rfl⟩, ?_⟩⟩
      · rw [← hf', ← hω]; change crossedDiff H k ω = S.f.hom ω; rw [hSf]; rfl
      · exact Subtype.ext (by change S.f.hom ω = f.1; rwa [hSf])
    exact (crossedCochainComplex H).homologyIsoSc' k (k + 1) (k + 2) (by simp) (by simp) ≪≫
      S.moduleCatHomologyIso ≪≫ (Submodule.Quotient.equiv _ _ (mkE (p := k) rfl) hmap).toModuleIso

/-! #### Sign comparison between `crossedDiff` and the Maurer–Cartan twisted differential -/

private lemma directSum_of_domDomCongr {a b : ℕ} (hab : a = b) (ω : g [⋀^Fin a]→ₗ[R] h) :
    DirectSum.of (fun n ↦ g [⋀^Fin n]→ₗ[R] h) b (ω.domDomCongr (finCongr hab)) =
      DirectSum.of (fun n ↦ g [⋀^Fin n]→ₗ[R] h) a ω := by subst hab; simp

private lemma crossedDiff_sub_ceDiff :
    ∀ (k : ℕ) (f : g [⋀^Fin k]→ₗ[R] h), crossedDiff H k f - ceDiffOfAction ρ k f =
      (pairedWedge (lieBracketBilin R h) ((oneCochainEquiv R g h).symm H.toLinearMap) f).domDomCongr
        (finCongr (Nat.add_comm 1 k)) := by
  intro k; induction k with
  | zero =>
    intro f; ext v; rw [show v = ![v 0] by ext i; fin_cases i; rfl]
    simp [ceDiffOfAction_zero_apply]
  | succ k ih =>
    intro f; refine curryLeft_injective (LinearMap.ext fun x ↦ ?_)
    have hcur_sub : ∀ (φ ψ : g [⋀^Fin (k + 2)]→ₗ[R] h),
        (φ - ψ).curryLeft x = φ.curryLeft x - ψ.curryLeft x := fun _ _ ↦ by ext; simp
    have hcur_act : ∀ (σ : g →ₗ⁅R⁆ LieDerivation R h h) (ω : g [⋀^Fin (k + 1)]→ₗ[R] h),
        (actCochainEquiv σ (k + 1) ω).curryLeft x = actCochainEquiv σ k (ω.curryLeft x) :=
      fun σ ω ↦ by ext u; simp [actCochainEquiv_def, curryLeft_apply_apply]
    have hcur_ce : ∀ (σ : g →ₗ⁅R⁆ LieDerivation R h h) (ω : g [⋀^Fin (k + 1)]→ₗ[R] h),
        (ceDiffOfAction σ (k + 1) ω).curryLeft x =
          (actCochainEquiv σ (k + 1)).symm ⁅x, actCochainEquiv σ (k + 1) ω⁆ -
            ceDiffOfAction σ k (ω.curryLeft x) := fun σ ω ↦ by
      ext w
      have h := congrArg (fun φ : g [⋀^Fin (k + 1)]→ₗ[R] ActModule σ ↦ (φ w).ofAct)
        (curryLeft_d_succ (actCochainEquiv σ (k + 1) ω) x)
      rw [curryLeft_apply_apply, sub_apply, ActModule.ofAct_sub, hcur_act] at h
      simpa [ceDiffOfAction_def, curryLeft_apply_apply] using h
    have hlie_sub :
        (actCochainEquiv H.twistedAction (k + 1)).symm
            ⁅x, actCochainEquiv H.twistedAction (k + 1) f⁆ -
          (actCochainEquiv ρ (k + 1)).symm ⁅x, actCochainEquiv ρ (k + 1) f⁆ =
          (lieBracketBilin R h (H x)).compAlternatingMap f := by
      ext w
      have hsum : ∀ (σ : g →ₗ⁅R⁆ LieDerivation R h h),
          ((actCochainEquiv σ (k + 1)).symm ⁅x, actCochainEquiv σ (k + 1) f⁆) w =
            σ x (f w) - ∑ i, f (Function.update w i ⁅x, w i⁆) := fun σ ↦ by
        have hof : ∀ u : ActModule σ, u.ofAct = ActModule.equiv σ u := fun _ ↦ rfl
        rw [actCochainEquiv_symm_apply, AlternatingMap.lie_apply, hof, map_sub, map_sum]
        simp only [ActModule.equiv_apply, ActModule.lie_def, actCochainEquiv_apply_ofAct]
      rw [sub_apply, hsum H.twistedAction, hsum ρ, CrossedHom.twistedAction_apply]
      simp
    have hval0 : (((oneCochainEquiv R g h).symm H.toLinearMap).curryLeft x) 0 = H x := by
      simp [curryLeft_apply_apply]
    rw [hcur_sub, crossedDiff_def, hcur_ce H.twistedAction f, hcur_ce ρ f,
      curryLeft_domDomCongr_finCongr (Nat.add_comm 1 (k + 1)), curryLeft_pairedWedge,
      domDomCongr_add, domDomCongr_smul, domDomCongr_finCongr_trans, pairedWedge_zero_deg_left,
      hval0, pow_one, neg_smul, one_smul, ← ih (f.curryLeft x), crossedDiff_def, ← hlie_sub]
    abel

/-- **Sign Comparison Theorem**: on every degree-`k` cochain `f`, `crossedDiff H k f` agrees up to
`(-1)^(k - 1)` with the Maurer–Cartan twisted differential `d_H = d + ⟦H, ·⟧`. -/
theorem crossedDiff_eq_negOnePow_twistedDiff (k : ℕ) (f : g [⋀^Fin k]→ₗ[R] h) :
    DirectSum.of (fun n ↦ g [⋀^Fin n]→ₗ[R] h) (k + 1) (crossedDiff H k f) =
      ((k : ℤ) - 1).negOnePow • dgLieTwistedDiff (cochainBracket R g h) (cochainDiff ρ)
        (toDegreeOneCochain H.toLinearMap) (DirectSum.of (fun n ↦ g [⋀^Fin n]→ₗ[R] h) k f) := by
  rw [dgLieTwistedDiff_apply, cochainDiff_of, toDegreeOneCochain_apply, cochainBracket_of_of,
    ← directSum_of_domDomCongr (Nat.add_comm 1 k)]
  simp only [← DirectSum.lof_eq_of R ℕ (fun n ↦ g [⋀^Fin n]→ₗ[R] h) (k + 1), ← map_add,
    ← LinearMap.map_smul_of_tower]
  congr 1
  have hs1 : ((k : ℤ) - 1).negOnePow * ((k : ℤ) + 1).negOnePow = 1 := by
    rw [← Int.negOnePow_add, show (k : ℤ) - 1 + ((k : ℤ) + 1) = 2 * k by ring]
    exact Int.negOnePow_even _ ⟨k, by ring⟩
  have hs2 : (((k : ℤ) - 1).negOnePow : ℤ) * (-1 : ℤ) ^ (1 * k + 1) = 1 := by
    rw [show (-1 : ℤ) ^ (1 * k + 1) = (((k : ℤ) + 1).negOnePow : ℤ) by
      rw [one_mul, show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega, Int.coe_negOnePow_natCast],
      ← Units.val_mul, hs1, Units.val_one]
  simp only [cochainDiffDeg_def, cochainBracketDeg_def, LinearMap.smul_apply,
    pairedWedgeBilin_apply, domDomCongr_smul, smul_add, smul_smul, hs1, one_smul]
  rw [Units.smul_def, smul_smul, hs2, one_smul, ← crossedDiff_sub_ceDiff H k f]; abel

end CrossedCohomology

/-! ### 2. Functoriality and isomorphism invariance of crossed-homomorphism cohomology -/

section Functoriality
section LinearFunctoriality
variable {R g₁ h₁ g₂ h₂ g₃ h₃ : Type*} [CommRing R]
variable [LieRing g₁] [LieAlgebra R g₁] [LieRing h₁] [LieAlgebra R h₁]
variable [LieRing g₂] [LieAlgebra R g₂] [LieRing h₂] [LieAlgebra R h₂]
variable [LieRing g₃] [LieAlgebra R g₃] [LieRing h₃] [LieAlgebra R h₃]
variable {ρ' : g₁ →ₗ⁅R⁆ LieDerivation R h₁ h₁} {H' : CrossedHom ρ'}
variable {ρ : g₂ →ₗ⁅R⁆ LieDerivation R h₂ h₂} {H : CrossedHom ρ}
variable {ρ₃ : g₃ →ₗ⁅R⁆ LieDerivation R h₃ h₃} {H₃ : CrossedHom ρ₃}

private lemma ceDiffOfAction_comp_pushPull (φg : g₂ →ₗ⁅R⁆ g₁) (φh : h₁ →ₗ[R] h₂)
    (hcomm : ∀ (x : g₂) (u : h₁), φh (ρ' (φg x) u) = ρ x (φh u))
    (k : ℕ) (f : g₁ [⋀^Fin k]→ₗ[R] h₁) :
    ceDiffOfAction ρ k (φh.compAlternatingMap (f.compLinearMap φg.toLinearMap)) =
      φh.compAlternatingMap ((ceDiffOfAction ρ' k f).compLinearMap φg.toLinearMap) := by
  cases k with
  | zero =>
    ext v; simp only [ceDiffOfAction_zero_apply, LinearMap.compAlternatingMap_apply,
      compLinearMap_apply, LieHom.coe_toLinearMap, hcomm]
    congr 2; exact congrArg f (Subsingleton.elim _ _)
  | succ k =>
    ext v; simp only [ceDiffOfAction_succ_apply, LinearMap.compAlternatingMap_apply,
      compLinearMap_apply, LieHom.coe_toLinearMap, map_add, map_sum, map_zsmul]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← hcomm]; rfl
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; refine congrArg (fun a ↦ φh (f a)) (funext fun l ↦ ?_)
      cases l using Fin.cases with | zero => simp [LieHom.map_lie] | succ l => rfl

private lemma equiv_comp_symm_toHom (e : CrossedHom.Equiv ρ' H'.toLinearMap ρ H.toLinearMap) :
    e.toHom.comp e.symm.toHom = CrossedHom.Hom.id ρ H.toLinearMap := by
  rw [← CrossedHom.Equiv.trans_toHom, CrossedHom.Equiv.symm_trans_self,
    CrossedHom.Equiv.refl_toHom]

private lemma equiv_symm_comp_toHom (e : CrossedHom.Equiv ρ' H'.toLinearMap ρ H.toLinearMap) :
    e.symm.toHom.comp e.toHom = CrossedHom.Hom.id ρ' H'.toLinearMap := by
  rw [← CrossedHom.Equiv.trans_toHom, CrossedHom.Equiv.self_trans_symm,
    CrossedHom.Equiv.refl_toHom]

section HomMaps
variable (Φ : CrossedHom.Hom ρ' H'.toLinearMap ρ H.toLinearMap) (hdom : Function.Bijective Φ.dom)

/-- Cochain map `C^k(g₁, h₁) →ₗ[R] C^k(g₂, h₂)` induced by `Φ` with bijective `Φ.dom`, sending
`f ↦ Φ.cod ∘ f ∘ (Φ.dom⁻¹)^{\otimes k}`. -/
noncomputable def crossedCochainMap (k : ℕ) :
    (g₁ [⋀^Fin k]→ₗ[R] h₁) →ₗ[R] (g₂ [⋀^Fin k]→ₗ[R] h₂) where
  toFun f := Φ.cod.toLinearMap.compAlternatingMap
    (f.compLinearMap (LieEquiv.ofBijective Φ.dom hdom).symm.toLinearMap)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Definitional formula for `crossedCochainMap`. -/
theorem crossedCochainMap_def (k : ℕ) (f : g₁ [⋀^Fin k]→ₗ[R] h₁) :
    crossedCochainMap Φ hdom k f = Φ.cod.toLinearMap.compAlternatingMap
      (f.compLinearMap (LieEquiv.ofBijective Φ.dom hdom).symm.toLinearMap) := rfl

@[simp, grind =] theorem crossedCochainMap_apply (k : ℕ) (f : g₁ [⋀^Fin k]→ₗ[R] h₁)
    (v : Fin k → g₂) : crossedCochainMap Φ hdom k f v =
      Φ.cod (f fun i ↦ (LieEquiv.ofBijective Φ.dom hdom).symm (v i)) := rfl

/-- **Cochain Map Commutation**: `crossedCochainMap Φ hdom` commutes with `crossedDiff`. -/
theorem crossedDiff_comp_crossedCochainMap (k : ℕ) :
    crossedDiff H k ∘ₗ crossedCochainMap Φ hdom k =
      crossedCochainMap Φ hdom (k + 1) ∘ₗ crossedDiff H' k := by
  let e := LieEquiv.ofBijective Φ.dom hdom
  have hcomm : ∀ (x : g₂) (u : h₁), Φ.cod.toLinearMap (H'.twistedAction (e.symm.toLieHom x) u) =
      H.twistedAction x (Φ.cod.toLinearMap u) := fun x u ↦ by
    have he : Φ.dom (e.symm x) = x := e.apply_symm_apply x
    have hc : Φ.cod (H' (e.symm x)) = H x := by simpa [he] using (Φ.comp_comm (e.symm x)).symm
    simp only [LieHom.coe_toLinearMap, CrossedHom.twistedAction_apply, LieEquiv.coe_toLieHom,
      map_add, Φ.cod.map_lie, Φ.action_comm, he, hc]
  ext f v; rw [LinearMap.comp_apply, LinearMap.comp_apply, crossedDiff_def, crossedDiff_def,
    crossedCochainMap_def, crossedCochainMap_def]
  exact congrArg (fun ω : g₂ [⋀^Fin (k + 1)]→ₗ[R] h₂ ↦ ω v)
    (ceDiffOfAction_comp_pushPull e.symm.toLieHom Φ.cod.toLinearMap hcomm k f)

/-- Induced `R`-linear map on `k`-cocycles `crossedCocycles H' k →ₗ[R] crossedCocycles H k`. -/
noncomputable def crossedCocyclesMap (k : ℕ) : crossedCocycles H' k →ₗ[R] crossedCocycles H k :=
  (crossedCochainMap Φ hdom k ∘ₗ (crossedCocycles H' k).subtype).codRestrict
    (crossedCocycles H k) fun f ↦ by
      rw [mem_crossedCocycles_iff, LinearMap.comp_apply, Submodule.coe_subtype,
        ← LinearMap.comp_apply, crossedDiff_comp_crossedCochainMap, LinearMap.comp_apply,
        (mem_crossedCocycles_iff H').mp f.2, _root_.map_zero]

@[simp] theorem coe_crossedCocyclesMap (k : ℕ) (f : crossedCocycles H' k) :
    (crossedCocyclesMap Φ hdom k f).1 = crossedCochainMap Φ hdom k f.1 := rfl

/-- Induced `R`-linear map `crossedCohomologyQuot H' k →ₗ[R] crossedCohomologyQuot H k`. -/
noncomputable def crossedCohomologyQuotMap (k : ℕ) :
    crossedCohomologyQuot H' k →ₗ[R] crossedCohomologyQuot H k :=
  Submodule.mapQ (crossedCoboundaries H' k) (crossedCoboundaries H k)
    (crossedCocyclesMap Φ hdom k) fun f hf ↦ by
      cases k with
      | zero => obtain rfl : f = 0 := (mem_crossedCoboundaries_zero_iff H').mp hf; simp
      | succ k =>
        obtain ⟨ω, hω⟩ := (mem_crossedCoboundaries_succ_iff H').mp hf
        rw [Submodule.mem_comap, mem_crossedCoboundaries_succ_iff]
        refine ⟨crossedCochainMap Φ hdom k ω, ?_⟩
        rw [← LinearMap.comp_apply, crossedDiff_comp_crossedCochainMap, LinearMap.comp_apply, hω]
        rfl

@[simp, grind =] theorem crossedCohomologyQuotMap_mk (k : ℕ) (f : crossedCocycles H' k) :
    crossedCohomologyQuotMap Φ hdom k (crossedCohomologyMk H' k f) =
      crossedCohomologyMk H k (crossedCocyclesMap Φ hdom k f) := rfl

end HomMaps

/-- Identity functoriality of `crossedCochainMap`. -/
theorem crossedCochainMap_id (H₁ : CrossedHom ρ')
    (hid : Function.Bijective (CrossedHom.Hom.id ρ' H₁.toLinearMap).dom) (k : ℕ) :
    crossedCochainMap (CrossedHom.Hom.id ρ' H₁.toLinearMap) hid k = LinearMap.id := by
  ext f v
  have hinv : ∀ x, (LieEquiv.ofBijective (CrossedHom.Hom.id ρ' H₁.toLinearMap).dom hid).symm x =
      x := fun x ↦ (LieEquiv.ofBijective _ hid).apply_symm_apply x
  rw [crossedCochainMap_apply]; simp_rw [hinv]; rfl

/-- Composition functoriality of `crossedCochainMap`. -/
theorem crossedCochainMap_comp
    (Φ₂ : CrossedHom.Hom ρ H.toLinearMap ρ₃ H₃.toLinearMap) (hdom₂ : Function.Bijective Φ₂.dom)
    (Φ₁ : CrossedHom.Hom ρ' H'.toLinearMap ρ H.toLinearMap) (hdom₁ : Function.Bijective Φ₁.dom)
    (hcomp : Function.Bijective (Φ₂.comp Φ₁).dom) (k : ℕ) :
    crossedCochainMap (Φ₂.comp Φ₁) hcomp k =
      crossedCochainMap Φ₂ hdom₂ k ∘ₗ crossedCochainMap Φ₁ hdom₁ k := by
  ext f v
  have h1 : ∀ y, Φ₁.dom ((LieEquiv.ofBijective Φ₁.dom hdom₁).symm y) = y := fun y ↦
    (LieEquiv.ofBijective Φ₁.dom hdom₁).apply_symm_apply y
  have h2 : ∀ z, Φ₂.dom ((LieEquiv.ofBijective Φ₂.dom hdom₂).symm z) = z := fun z ↦
    (LieEquiv.ofBijective Φ₂.dom hdom₂).apply_symm_apply z
  have hinv : ∀ x, (LieEquiv.ofBijective (Φ₂.comp Φ₁).dom hcomp).symm x =
      (LieEquiv.ofBijective Φ₁.dom hdom₁).symm ((LieEquiv.ofBijective Φ₂.dom hdom₂).symm x) :=
    fun x ↦ (LieEquiv.ofBijective (Φ₂.comp Φ₁).dom hcomp).injective <| by
      rw [LieEquiv.coe_toLieHom, (LieEquiv.ofBijective (Φ₂.comp Φ₁).dom hcomp).apply_symm_apply]
      change x = Φ₂.dom (Φ₁.dom _); rw [h1, h2]
  rw [crossedCochainMap_apply, LinearMap.comp_apply, crossedCochainMap_apply,
    crossedCochainMap_apply]; simp_rw [hinv]; rfl

/-- Identity functoriality of `crossedCohomologyQuotMap`. -/
theorem crossedCohomologyQuotMap_id (H₁ : CrossedHom ρ')
    (hid : Function.Bijective (CrossedHom.Hom.id ρ' H₁.toLinearMap).dom) (k : ℕ) :
    crossedCohomologyQuotMap (CrossedHom.Hom.id ρ' H₁.toLinearMap) hid k = LinearMap.id := by
  ext f; change crossedCohomologyMk H₁ k ⟨crossedCochainMap _ hid k f.1, _⟩ =
    crossedCohomologyMk H₁ k f
  congr 1; ext v; simpa using congrArg (fun L ↦ L f.1 v) (crossedCochainMap_id H₁ hid k)

/-- Composition functoriality of `crossedCohomologyQuotMap`. -/
theorem crossedCohomologyQuotMap_comp
    (Φ₂ : CrossedHom.Hom ρ H.toLinearMap ρ₃ H₃.toLinearMap) (hdom₂ : Function.Bijective Φ₂.dom)
    (Φ₁ : CrossedHom.Hom ρ' H'.toLinearMap ρ H.toLinearMap) (hdom₁ : Function.Bijective Φ₁.dom)
    (hcomp : Function.Bijective (Φ₂.comp Φ₁).dom) (k : ℕ) :
    crossedCohomologyQuotMap (Φ₂.comp Φ₁) hcomp k =
      crossedCohomologyQuotMap Φ₂ hdom₂ k ∘ₗ crossedCohomologyQuotMap Φ₁ hdom₁ k := by
  ext f; change crossedCohomologyMk H₃ k ⟨crossedCochainMap _ hcomp k f.1, _⟩ =
    crossedCohomologyMk H₃ k ⟨crossedCochainMap Φ₂ hdom₂ k (crossedCochainMap Φ₁ hdom₁ k f.1), _⟩
  congr 1; ext v
  simpa using congrArg (fun L ↦ L f.1 v) (crossedCochainMap_comp Φ₂ hdom₂ Φ₁ hdom₁ hcomp k)

section EquivQuot
variable (e : CrossedHom.Equiv ρ' H'.toLinearMap ρ H.toLinearMap)

/-- Isomorphism of concrete quotient cohomology modules induced by a `CrossedHom.Equiv` for every
degree `k : ℕ`. -/
noncomputable def crossedCohomologyQuotEquiv (k : ℕ) :
    crossedCohomologyQuot H' k ≃ₗ[R] crossedCohomologyQuot H k :=
  LinearEquiv.ofLinearMap (crossedCohomologyQuotMap e.toHom e.dom.bijective k)
    (crossedCohomologyQuotMap e.symm.toHom e.symm.dom.bijective k)
    (by
      have hc : Function.Bijective (e.toHom.comp e.symm.toHom).dom :=
        e.dom.bijective.comp e.symm.dom.bijective
      rw [← crossedCohomologyQuotMap_comp e.toHom e.dom.bijective e.symm.toHom
        e.symm.dom.bijective hc]
      revert hc; rw [equiv_comp_symm_toHom e]; intro hc; exact crossedCohomologyQuotMap_id H hc k)
    (by
      have hc : Function.Bijective (e.symm.toHom.comp e.toHom).dom :=
        e.symm.dom.bijective.comp e.dom.bijective
      rw [← crossedCohomologyQuotMap_comp e.symm.toHom e.symm.dom.bijective e.toHom
        e.dom.bijective hc]
      revert hc; rw [equiv_symm_comp_toHom e]; intro hc; exact crossedCohomologyQuotMap_id H' hc k)

@[simp, grind =] theorem crossedCohomologyQuotEquiv_apply (k : ℕ) (x : crossedCohomologyQuot H' k) :
    crossedCohomologyQuotEquiv e k x = crossedCohomologyQuotMap e.toHom e.dom.bijective k x := rfl

@[simp, grind =] theorem crossedCohomologyQuotEquiv_symm_apply (k : ℕ)
    (x : crossedCohomologyQuot H k) :
    (crossedCohomologyQuotEquiv e k).symm x =
      crossedCohomologyQuotMap e.symm.toHom e.symm.dom.bijective k x := rfl

end EquivQuot
end LinearFunctoriality

section CategoricalFunctoriality
universe u v
variable {R : Type u} [CommRing R] {g₁ h₁ g₂ h₂ g₃ h₃ : Type v}
variable [LieRing g₁] [LieAlgebra R g₁] [LieRing h₁] [LieAlgebra R h₁]
variable [LieRing g₂] [LieAlgebra R g₂] [LieRing h₂] [LieAlgebra R h₂]
variable [LieRing g₃] [LieAlgebra R g₃] [LieRing h₃] [LieAlgebra R h₃]
variable {ρ' : g₁ →ₗ⁅R⁆ LieDerivation R h₁ h₁} {H' : CrossedHom ρ'}
variable {ρ : g₂ →ₗ⁅R⁆ LieDerivation R h₂ h₂} {H : CrossedHom ρ}
variable {ρ₃ : g₃ →ₗ⁅R⁆ LieDerivation R h₃ h₃} {H₃ : CrossedHom ρ₃}

section CatHomMaps
variable (Φ : CrossedHom.Hom ρ' H'.toLinearMap ρ H.toLinearMap) (hdom : Function.Bijective Φ.dom)

/-- Cochain complex morphism `crossedCochainComplex H' ⟶ crossedCochainComplex H` induced by `Φ`
with bijective `Φ.dom`. -/
noncomputable def crossedCochainComplexMap : crossedCochainComplex H' ⟶ crossedCochainComplex H
  where
  f k := ModuleCat.ofHom (crossedCochainMap Φ hdom k)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    rw [crossedCochainComplex_d_succ, crossedCochainComplex_d_succ]
    exact ModuleCat.hom_ext (crossedDiff_comp_crossedCochainMap Φ hdom i)

@[simp] theorem crossedCochainComplexMap_f (k : ℕ) :
    (crossedCochainComplexMap Φ hdom).f k = ModuleCat.ofHom (crossedCochainMap Φ hdom k) := rfl

/-- Induced morphism on categorical cohomology `crossedCohomology H' k ⟶ crossedCohomology H k`. -/
noncomputable def crossedCohomologyMap (k : ℕ) : crossedCohomology H' k ⟶ crossedCohomology H k :=
  HomologicalComplex.homologyMap (crossedCochainComplexMap Φ hdom) k

/-- Definitional formula for `crossedCohomologyMap`. -/
theorem crossedCohomologyMap_def (k : ℕ) : crossedCohomologyMap Φ hdom k =
    HomologicalComplex.homologyMap (crossedCochainComplexMap Φ hdom) k := rfl

end CatHomMaps

/-- Identity functoriality of `crossedCochainComplexMap`. -/
theorem crossedCochainComplexMap_id (H₁ : CrossedHom ρ')
    (hid : Function.Bijective (CrossedHom.Hom.id ρ' H₁.toLinearMap).dom) :
    crossedCochainComplexMap (CrossedHom.Hom.id ρ' H₁.toLinearMap) hid =
      𝟙 (crossedCochainComplex H₁) :=
  HomologicalComplex.hom_ext _ _ fun k ↦ ModuleCat.hom_ext (crossedCochainMap_id H₁ hid k)

/-- Composition functoriality of `crossedCochainComplexMap`. -/
theorem crossedCochainComplexMap_comp
    (Φ₂ : CrossedHom.Hom ρ H.toLinearMap ρ₃ H₃.toLinearMap) (hdom₂ : Function.Bijective Φ₂.dom)
    (Φ₁ : CrossedHom.Hom ρ' H'.toLinearMap ρ H.toLinearMap) (hdom₁ : Function.Bijective Φ₁.dom)
    (hcomp : Function.Bijective (Φ₂.comp Φ₁).dom) :
    crossedCochainComplexMap (Φ₂.comp Φ₁) hcomp =
      crossedCochainComplexMap Φ₁ hdom₁ ≫ crossedCochainComplexMap Φ₂ hdom₂ :=
  HomologicalComplex.hom_ext _ _ fun k ↦
    ModuleCat.hom_ext (crossedCochainMap_comp Φ₂ hdom₂ Φ₁ hdom₁ hcomp k)

section CatEquivMaps
variable (e : CrossedHom.Equiv ρ' H'.toLinearMap ρ H.toLinearMap)

/-- Isomorphism of cochain complexes induced by a `CrossedHom.Equiv`. -/
noncomputable def crossedCochainComplexIso : crossedCochainComplex H' ≅ crossedCochainComplex H
  where
  hom := crossedCochainComplexMap e.toHom e.dom.bijective
  inv := crossedCochainComplexMap e.symm.toHom e.symm.dom.bijective
  hom_inv_id := by
    have hc : Function.Bijective (e.symm.toHom.comp e.toHom).dom :=
      e.symm.dom.bijective.comp e.dom.bijective
    rw [← crossedCochainComplexMap_comp e.symm.toHom e.symm.dom.bijective e.toHom
      e.dom.bijective hc]
    revert hc; rw [equiv_symm_comp_toHom e]; intro hc; exact crossedCochainComplexMap_id H' hc
  inv_hom_id := by
    have hc : Function.Bijective (e.toHom.comp e.symm.toHom).dom :=
      e.dom.bijective.comp e.symm.dom.bijective
    rw [← crossedCochainComplexMap_comp e.toHom e.dom.bijective e.symm.toHom
      e.symm.dom.bijective hc]
    revert hc; rw [equiv_comp_symm_toHom e]; intro hc; exact crossedCochainComplexMap_id H hc

/-- Isomorphism `crossedCohomology H' k ≅ crossedCohomology H k` induced by `CrossedHom.Equiv`
for every degree `k : ℕ`. -/
noncomputable def crossedCohomologyIso (k : ℕ) : crossedCohomology H' k ≅ crossedCohomology H k :=
  (HomologicalComplex.homologyFunctor (ModuleCat R) (ComplexShape.up ℕ) k).mapIso
    (crossedCochainComplexIso e)

@[simp] theorem crossedCohomologyIso_hom (k : ℕ) :
    (crossedCohomologyIso e k).hom = crossedCohomologyMap e.toHom e.dom.bijective k := rfl

@[simp] theorem crossedCohomologyIso_inv (k : ℕ) :
    (crossedCohomologyIso e k).inv = crossedCohomologyMap e.symm.toHom e.symm.dom.bijective k := rfl

end CatEquivMaps
end CategoricalFunctoriality
end Functoriality

/-! ### 3. Nontrivial Heisenberg witnesses -/

section Witnesses
open TauCeti TauCeti.LieModule.Cohomology
variable (R : Type*) [CommRing R]

/-- Degree-`1` cochain in `CrossedCochains R (heisenberg R) (heisenberg R)` associated to
`CrossedHom.heisenbergWeightOneMap R`. -/
def heisenbergWeightOneCochain : CrossedCochains R (heisenberg R) (heisenberg R) :=
  toDegreeOneCochain (CrossedHom.heisenbergWeightOneMap R)

/-- Definitional formula for `heisenbergWeightOneCochain`. -/
theorem heisenbergWeightOneCochain_def :
    heisenbergWeightOneCochain R = toDegreeOneCochain (CrossedHom.heisenbergWeightOneMap R) := rfl

/-- `heisenbergWeightOneCochain R` lies in homogeneous degree `1`. -/
theorem heisenbergWeightOneCochain_mem_one :
    heisenbergWeightOneCochain R ∈ crossedCochainGrading R (heisenberg R) (heisenberg R) 1 :=
  toDegreeOneCochain_mem_one _

/-- Over any `[Nontrivial R]`, `heisenbergWeightOneCochain R` is nonzero. -/
theorem heisenbergWeightOneCochain_ne_zero [Nontrivial R] : heisenbergWeightOneCochain R ≠ 0 :=
  fun h0 ↦ CrossedHom.heisenbergWeightOneMap_ne_zero R
    (toDegreeOneCochain_injective (by rw [← heisenbergWeightOneCochain_def, h0, _root_.map_zero]))

/-- Over `[CommRing R] [Invertible (2 : R)]`, `heisenbergWeightOneCochain R` is Maurer–Cartan
for the adjoint action on `heisenberg R`. -/
theorem isLieMaurerCartan_heisenbergWeightOneCochain [Invertible (2 : R)] :
    IsLieMaurerCartan (crossedCochainGrading R (heisenberg R) (heisenberg R))
      (cochainBracket R (heisenberg R) (heisenberg R))
      (cochainDiff (LieDerivation.ad R (heisenberg R))) (heisenbergWeightOneCochain R) :=
  (isLieMaurerCartan_toDegreeOneCochain_iff _ _).mpr
    (CrossedHom.isCrossedHom_ad_heisenbergWeightOneMap R)

/-- Over `[CommRing R] [Invertible (2 : R)] [Nontrivial R]`, `heisenbergWeightOneCochain R` is
**not** Maurer–Cartan for the zero action `0`. -/
theorem not_isLieMaurerCartan_zero_heisenbergWeightOneCochain [Invertible (2 : R)] [Nontrivial R] :
    ¬ IsLieMaurerCartan (crossedCochainGrading R (heisenberg R) (heisenberg R))
      (cochainBracket R (heisenberg R) (heisenberg R))
      (cochainDiff (0 : heisenberg R →ₗ⁅R⁆ LieDerivation R (heisenberg R) (heisenberg R)))
      (heisenbergWeightOneCochain R) := by
  rw [heisenbergWeightOneCochain_def, isLieMaurerCartan_toDegreeOneCochain_iff]
  exact CrossedHom.not_isCrossedHom_zero_heisenbergWeightOneMap R

/-- Over `[CommRing R] [Invertible (2 : R)] [Nontrivial R]`, the degree-`1` identity cochain is
**not** Maurer–Cartan for `LieDerivation.ad R (heisenberg R)`. -/
theorem not_isLieMaurerCartan_ad_id_heisenberg [Invertible (2 : R)] [Nontrivial R] :
    ¬ IsLieMaurerCartan (crossedCochainGrading R (heisenberg R) (heisenberg R))
      (cochainBracket R (heisenberg R) (heisenberg R))
      (cochainDiff (LieDerivation.ad R (heisenberg R)))
      (toDegreeOneCochain (LinearMap.id : heisenberg R →ₗ[R] heisenberg R)) := by
  rw [isLieMaurerCartan_toDegreeOneCochain_iff, isCrossedHom_ad_iff]; intro h
  have hXY := h (heisenbergX R) (heisenbergY R)
  simp only [LinearMap.id_apply, lie_heisenbergX_heisenbergY] at hXY
  have h2 : (2 : R) • heisenbergZ R = 0 := by
    rw [two_smul]; have hsub := sub_eq_zero.mpr hXY.symm
    rwa [show heisenbergZ R + heisenbergZ R + heisenbergZ R - heisenbergZ R =
      heisenbergZ R + heisenbergZ R by abel] at hsub
  exact heisenbergZ_ne_zero
    (by simpa [smul_smul, invOf_mul_self] using congrArg (fun v ↦ ⅟(2 : R) • v) h2)

/-- Bundled crossed homomorphism `CrossedHom.heisenbergWeightOneMap R` for `ad`. -/
def heisenbergWeightOneCrossedHom : CrossedHom (LieDerivation.ad R (heisenberg R)) :=
  (CrossedHom.isCrossedHom_ad_heisenbergWeightOneMap R).toCrossedHom

@[simp, grind =] theorem heisenbergWeightOneCrossedHom_apply (U : heisenberg R) :
    heisenbergWeightOneCrossedHom R U = CrossedHom.heisenbergWeightOneMap R U := rfl

/-- Coordinate rank-one linear endomorphism `A ↦ A i j • v` of `heisenberg R`. -/
def heisenbergCoordMap (i j : Fin 3) (v : heisenberg R) : heisenberg R →ₗ[R] heisenberg R where
  toFun A := (A : Matrix (Fin 3) (Fin 3) R) i j • v
  map_add' A B := by
    change ((A : Matrix (Fin 3) (Fin 3) R) i j + (B : Matrix (Fin 3) (Fin 3) R) i j) • v = _
    rw [add_smul]
  map_smul' r A := by
    simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul]

@[simp, grind =] theorem heisenbergCoordMap_apply (i j : Fin 3) (v A : heisenberg R) :
    heisenbergCoordMap R i j v A = (A : Matrix (Fin 3) (Fin 3) R) i j • v := rfl

/-- Explicit `1`-cochain sending `a X + b Y + c Z ↦ a Y` on `heisenberg R`. -/
def heisenbergCocycleWitness : heisenberg R [⋀^Fin 1]→ₗ[R] heisenberg R :=
  (oneCochainEquiv R _ _).symm (heisenbergCoordMap R 0 1 (heisenbergY R))

/-- Definitional formula for `heisenbergCocycleWitness`. -/
theorem heisenbergCocycleWitness_def :
    heisenbergCocycleWitness R =
      (oneCochainEquiv R _ _).symm (heisenbergCoordMap R 0 1 (heisenbergY R)) := rfl

/-- Over any `[Nontrivial R]`, `heisenbergCocycleWitness R` is nonzero. -/
theorem heisenbergCocycleWitness_ne_zero [Nontrivial R] : heisenbergCocycleWitness R ≠ 0 := by
  intro h0
  have hX := congrArg (fun ω : heisenberg R [⋀^Fin 1]→ₗ[R] heisenberg R ↦
    ((ω ![heisenbergX R] : heisenberg R) : Matrix (Fin 3) (Fin 3) R) 1 2) h0
  simp only [heisenbergCocycleWitness_def, oneCochainEquiv_symm_apply, Matrix.cons_val_zero,
    heisenbergCoordMap_apply, coe_heisenbergX, SetLike.val_smul, Matrix.smul_apply,
    coe_heisenbergY, Matrix.single_apply, smul_eq_mul, zero_apply, ZeroMemClass.coe_zero,
    Matrix.zero_apply] at hX; norm_num at hX

/-- Over every `[CommRing R]`, `heisenbergCocycleWitness R` is a `1`-cocycle of
`heisenbergWeightOneCrossedHom R`. -/
theorem heisenbergCocycleWitness_mem_crossedCocycles :
    heisenbergCocycleWitness R ∈ crossedCocycles (heisenbergWeightOneCrossedHom R) 1 := by
  rw [heisenbergCocycleWitness_def, oneCochainEquiv_symm_mem_crossedCocycles_iff]; intro A B
  have hH : ∀ U : heisenberg R,
      ((heisenbergWeightOneCrossedHom R U : heisenberg R) : Matrix (Fin 3) (Fin 3) R) 0 1 =
        (U : Matrix (Fin 3) (Fin 3) R) 0 1 := fun U ↦ by
    simp [heisenbergWeightOneCrossedHom_apply, CrossedHom.heisenbergWeightOneMap_apply]
  have hAB : heisenbergCoordMap R 0 1 (heisenbergY R) ⁅A, B⁆ = 0 := by
    rw [lie_eq_smul_heisenbergZ A B, map_smul]; simp
  have hY : ∀ U : heisenberg R, ⁅U, heisenbergY R⁆ =
      (U : Matrix (Fin 3) (Fin 3) R) 0 1 • heisenbergZ R := fun U ↦ by
    rw [lie_eq_smul_heisenbergZ U (heisenbergY R)]; simp
  rw [hAB, sub_zero]; simp only [LieDerivation.ad_apply_apply, heisenbergCoordMap_apply,
    lie_smul, hY, hH, smul_smul]
  rw [mul_comm ((B : Matrix (Fin 3) (Fin 3) R) 0 1) ((A : Matrix (Fin 3) (Fin 3) R) 0 1)]; abel

/-- Over any `[Nontrivial R]`, `heisenbergCocycleWitness R` is **not** a `1`-coboundary of
`heisenbergWeightOneCrossedHom R`. -/
theorem heisenbergCocycleWitness_not_mem_crossedCoboundaries [Nontrivial R] :
    ⟨heisenbergCocycleWitness R, heisenbergCocycleWitness_mem_crossedCocycles R⟩ ∉
      crossedCoboundaries (heisenbergWeightOneCrossedHom R) 1 := by
  rw [mem_crossedCoboundaries_succ_iff]; rintro ⟨ω, hω⟩
  have hX := congrArg (fun φ : heisenberg R [⋀^Fin 1]→ₗ[R] heisenberg R ↦
    ((φ ![heisenbergX R] : heisenberg R) : Matrix (Fin 3) (Fin 3) R) 1 2) hω
  simp only [crossedDiff_zero_apply, Matrix.cons_val_zero, LieDerivation.ad_apply_apply,
    heisenbergCocycleWitness_def, oneCochainEquiv_symm_apply, heisenbergCoordMap_apply,
    coe_heisenbergX, SetLike.val_smul, Matrix.smul_apply, coe_heisenbergY,
    Matrix.single_apply, smul_eq_mul] at hX
  have hZ : (((⁅heisenbergX R, ω ![]⁆ + ⁅heisenbergWeightOneCrossedHom R (heisenbergX R), ω ![]⁆ :
      heisenberg R) : Matrix (Fin 3) (Fin 3) R) 1 2) = 0 := by
    rw [lie_eq_smul_heisenbergZ, lie_eq_smul_heisenbergZ]
    change (_ • (heisenbergZ R : Matrix (Fin 3) (Fin 3) R) +
      _ • (heisenbergZ R : Matrix (Fin 3) (Fin 3) R)) 1 2 = 0
    simp
  rw [hZ] at hX; norm_num at hX

/-- Over any `[Nontrivial R]`, `crossedCohomologyQuot (heisenbergWeightOneCrossedHom R) 1` is
nontrivial. -/
theorem nontrivial_crossedCohomologyQuot_one_heisenberg [Nontrivial R] :
    Nontrivial (crossedCohomologyQuot (heisenbergWeightOneCrossedHom R) 1) :=
  ⟨⟨crossedCohomologyMk (heisenbergWeightOneCrossedHom R) 1
    ⟨heisenbergCocycleWitness R, heisenbergCocycleWitness_mem_crossedCocycles R⟩, 0, by
    rw [ne_eq, crossedCohomologyMk_eq_zero_iff]
    exact heisenbergCocycleWitness_not_mem_crossedCoboundaries R⟩⟩

/-- Explicit `1`-cochain sending `a X + b Y + c Z ↦ c Z` on `heisenberg R`. -/
def heisenbergNonCocycleWitness : heisenberg R [⋀^Fin 1]→ₗ[R] heisenberg R :=
  (oneCochainEquiv R _ _).symm (heisenbergCoordMap R 0 2 (heisenbergZ R))

/-- Over any `[Nontrivial R]`, `heisenbergNonCocycleWitness R` is **not** a `1`-cocycle of
`heisenbergWeightOneCrossedHom R`. -/
theorem heisenbergNonCocycleWitness_not_mem_crossedCocycles [Nontrivial R] :
    heisenbergNonCocycleWitness R ∉ crossedCocycles (heisenbergWeightOneCrossedHom R) 1 := by
  rw [heisenbergNonCocycleWitness, oneCochainEquiv_symm_mem_crossedCocycles_iff]; intro h
  have hXY := h (heisenbergX R) (heisenbergY R)
  simp only [LieDerivation.ad_apply_apply, heisenbergCoordMap_apply,
    lie_heisenbergZ, lie_smul, smul_zero, sub_zero, add_zero, zero_sub,
    lie_heisenbergX_heisenbergY, coe_heisenbergZ, Matrix.single_apply, neg_eq_zero] at hXY
  norm_num at hXY; exact heisenbergZ_ne_zero hXY

end Witnesses

end LieAlgebra

end Papers.arxiv_1908_02549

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

public import PaperLib.Algebra.DifferentialGraded.Lie
public import PaperLib.Algebra.Lie.CrossedHom
public import PaperLib.LinearAlgebra.Alternating.Wedge
public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg

/-!
# Differential Graded Lie Algebra of Alternating Cochains and Maurer–Cartan Twisting

Formalization of Section 5.1 of Y. Pei, Y. Sheng, R. Tang, and K. Zhao, *Actions of monoidal
categories and representations of Cartan type Lie algebras* (`arXiv:1908.02549v3`), proved under
standard Lean axioms over any commutative ring `R` (requiring `[Invertible (2 : R)]` only for
Maurer–Cartan characterizations): DGLA Maurer–Cartan elements and twisting (reusing
`TauCeti.IsGradedLieAlgebra ℒ 0 bracket` and `TauCeti.IsDGLieAlgebra ℒ 0 bracket d`), the
alternating cochain DGLA `(C^*(g, h), ⟦·, ·⟧, d)` with `(m, n)`-shuffles, Maurer–Cartan equivalence
with `CrossedHom ρ`, and additive deformation control via the twisted differential `d_H`.

## Main declarations

- `LieAlgebra.dgLieTwistedDiff`, `LieAlgebra.IsLieMaurerCartan`, `LieAlgebra.lieMaurerCartanSet`,
  `LieAlgebra.IsLieMaurerCartan.isDGLieAlgebra_twistedDiff`, `LieAlgebra.IsLieMaurerCartan.add_iff`.
- `LieAlgebra.Shuffles`, `LieAlgebra.CrossedCochains`, `LieAlgebra.crossedCochainGrading`,
  `LieAlgebra.instDecompositionCrossedCochainGrading`, `LieAlgebra.toDegreeOneCochain`.
- `LieAlgebra.cochainBracketDeg`, `LieAlgebra.cochainBracket`, `LieAlgebra.cochainDiffDeg`,
  `LieAlgebra.cochainDiff`, `LieAlgebra.isDGLieAlgebra_cochain`,
  `LieAlgebra.isLieMaurerCartan_cochain_iff_isCrossedHom`, `LieAlgebra.maurerCartanEquivCrossedHom`,
  `LieAlgebra.isDGLieAlgebra_cochainTwistedDiff`,
  `LieAlgebra.isCrossedHom_add_iff_isLieMaurerCartan`.

## Source correspondence

In `main.tex` (`arXiv:1908.02549v3`, Section 5.1, ll. 1562–1671):
- Def. 5.1 (`\label{1.1}`, ll. 1564–1582): `TauCeti.IsGradedLieAlgebra ℒ 0 bracket`,
  `TauCeti.IsDGLieAlgebra ℒ 0 bracket d`.
- Def. 5.2 (`\label{MCE}`, Eq. (18) `\label{eq:mce}`, ll. 1584–1592):
  `IsLieMaurerCartan`, `lieMaurerCartanSet`.
- Prop. 5.3 (`\label{deformation-MCE}`, ll. 1594–1600): `dgLieTwistedDiff`,
  `IsLieMaurerCartan.isDGLieAlgebra_twistedDiff`, `IsLieMaurerCartan.add_iff`.
- Eqs. (19)–(20) (`\label{graded-der}`, `\label{graded-Lie}`, ll. 1602–1618):
  `CrossedCochains`, `crossedCochainGrading`, `Shuffles`, `cochainDiffDeg`,
  `cochainDiffDeg_zero_apply`, `cochainDiffDeg_succ_apply`, `cochainBracketDeg`,
  `cochainBracketDeg_apply`, `cochainBracketDeg_zero_zero`.
- Prop. 5.4 (`\label{crossed-homo-MC}`, ll. 1620–1646): `isDGLieAlgebra_cochain`,
  `isLieMaurerCartan_cochain_iff_isCrossedHom`, `maurerCartanEquivCrossedHom`.
- Thm. 5.5 (`\label{thm:deformation}`, ll. 1658–1671):
  `isDGLieAlgebra_cochainTwistedDiff`, `isCrossedHom_add_iff_isLieMaurerCartan`.
-/

@[expose] public section

namespace Papers.arxiv_1908_02549
open scoped DirectSum TensorProduct
open AlternatingMap CategoryTheory Equiv Fin _root_.LieAlgebra
namespace LieAlgebra
/-! ### 1. Maurer–Cartan elements and twisting in differential graded Lie algebras -/
section MaurerCartan
variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
/-- The twisted differential `d_μ := d + [μ, ·]` associated to `μ : L`. -/
def dgLieTwistedDiff (bracket : L →ₗ[R] L →ₗ[R] L) (d : L →ₗ[R] L) (μ : L) : L →ₗ[R] L :=
  d + bracket μ
/-- Definitional formula for `dgLieTwistedDiff`. -/
theorem dgLieTwistedDiff_def (bracket : L →ₗ[R] L →ₗ[R] L) (d : L →ₗ[R] L) (μ : L) :
    dgLieTwistedDiff bracket d μ = d + bracket μ := rfl
@[simp, grind =] theorem dgLieTwistedDiff_apply (bracket : L →ₗ[R] L →ₗ[R] L) (d : L →ₗ[R] L)
    (μ x : L) : dgLieTwistedDiff bracket d μ x = d x + bracket μ x := rfl
@[simp] theorem dgLieTwistedDiff_zero (bracket : L →ₗ[R] L →ₗ[R] L) (d : L →ₗ[R] L) :
    dgLieTwistedDiff bracket d 0 = d := by ext x; simp
/-- Iterated twisting adds the twisting elements: `(d_μ)_ν = d_{μ + ν}`. -/
theorem dgLieTwistedDiff_add (bracket : L →ₗ[R] L →ₗ[R] L) (d : L →ₗ[R] L) (μ ν : L) :
    dgLieTwistedDiff bracket (dgLieTwistedDiff bracket d μ) ν =
      dgLieTwistedDiff bracket d (μ + ν) := by ext x; simp [add_assoc]

section MC
variable [Invertible (2 : R)]
/-- An element `θ : L` is a **Maurer–Cartan element** of `(L, ℒ, bracket, d)` when `θ ∈ ℒ 1`
and `d θ + ⅟(2 : R) • bracket θ θ = 0`. -/
def IsLieMaurerCartan (ℒ : ℤ → Submodule R L) (bracket : L →ₗ[R] L →ₗ[R] L) (d : L →ₗ[R] L)
    (θ : L) : Prop := θ ∈ ℒ 1 ∧ d θ + ⅟(2 : R) • bracket θ θ = 0
/-- Definitional formula for `IsLieMaurerCartan`. -/
theorem isLieMaurerCartan_def (ℒ : ℤ → Submodule R L) (bracket : L →ₗ[R] L →ₗ[R] L)
    (d : L →ₗ[R] L) (θ : L) :
    IsLieMaurerCartan ℒ bracket d θ = (θ ∈ ℒ 1 ∧ d θ + ⅟(2 : R) • bracket θ θ = 0) := rfl
/-- Zero is always a Maurer–Cartan element. -/
@[simp, grind .] theorem isLieMaurerCartan_zero (ℒ : ℤ → Submodule R L)
    (bracket : L →ₗ[R] L →ₗ[R] L) (d : L →ₗ[R] L) :
    IsLieMaurerCartan ℒ bracket d 0 := ⟨zero_mem _, by simp⟩
/-- The set of Maurer–Cartan elements of `(L, ℒ, bracket, d)`. -/
def lieMaurerCartanSet (ℒ : ℤ → Submodule R L) (bracket : L →ₗ[R] L →ₗ[R] L) (d : L →ₗ[R] L) :
    Set L := {θ | IsLieMaurerCartan ℒ bracket d θ}
/-- Definitional equality for `lieMaurerCartanSet`. -/
theorem lieMaurerCartanSet_def (ℒ : ℤ → Submodule R L) (bracket : L →ₗ[R] L →ₗ[R] L)
    (d : L →ₗ[R] L) : lieMaurerCartanSet ℒ bracket d = {θ | IsLieMaurerCartan ℒ bracket d θ} := rfl
variable {ℒ : ℤ → Submodule R L} {bracket : L →ₗ[R] L →ₗ[R] L} {d : L →ₗ[R] L} {θ : L}
@[grind =] theorem isLieMaurerCartan_iff :
    IsLieMaurerCartan ℒ bracket d θ ↔ θ ∈ ℒ 1 ∧ d θ + ⅟(2 : R) • bracket θ θ = 0 := Iff.rfl
/-- Every Maurer–Cartan element lies in homogeneous degree `1`. -/
theorem IsLieMaurerCartan.mem_one (hθ : IsLieMaurerCartan ℒ bracket d θ) : θ ∈ ℒ 1 := hθ.1
/-- Every Maurer–Cartan element satisfies `d θ + ⅟(2 : R) • bracket θ θ = 0`. -/
theorem IsLieMaurerCartan.mc_eq_zero (hθ : IsLieMaurerCartan ℒ bracket d θ) :
    d θ + ⅟(2 : R) • bracket θ θ = 0 := hθ.2
@[simp, grind =] theorem mem_lieMaurerCartanSet :
    θ ∈ lieMaurerCartanSet ℒ bracket d ↔ IsLieMaurerCartan ℒ bracket d θ := Iff.rfl
private lemma invOf_two_smul_add_self (x : L) : ⅟(2 : R) • (x + x) = x := by
  rw [← two_smul R x, smul_smul, invOf_mul_self, one_smul]

/-- Twisting a degree-`0` DGLA `(L, ℒ, bracket, d)` by a Maurer–Cartan element `μ` yields a
degree-`0` DGLA with differential `d + bracket μ`. -/
theorem IsLieMaurerCartan.isDGLieAlgebra_twistedDiff {ℒ : ℤ → Submodule R L}
    [DirectSum.Decomposition ℒ] {bracket : L →ₗ[R] L →ₗ[R] L} {d : L →ₗ[R] L}
    {μ : L} (hμ : IsLieMaurerCartan ℒ bracket d μ)
    [hL : TauCeti.IsDGLieAlgebra ℒ 0 bracket d] :
    TauCeti.IsDGLieAlgebra ℒ 0 bracket (dgLieTwistedDiff bracket d μ) where
  __ := hL.toIsGradedLieAlgebra
  map_mem {p x} hx := by
    have hm := hL.bracket_mem hμ.mem_one hx; rw [add_zero, add_comm 1 p] at hm
    exact add_mem (hL.map_mem hx) hm
  sq_zero x := by
    have hleib := hL.leibniz hμ.mem_one x
    have hjac := hL.jacobi_of_decomposition hμ.mem_one hμ.mem_one x
    simp only [add_zero, mul_one, Int.negOnePow_one, Units.neg_smul, one_smul] at hleib hjac
    have h2 : bracket μ (bracket μ x) + bracket μ (bracket μ x) = bracket (bracket μ μ) x := by
      nth_rw 1 [hjac]; abel
    have hhalf : bracket μ (bracket μ x) = bracket (⅟(2 : R) • bracket μ μ) x := by
      rw [map_smul, LinearMap.smul_apply, ← h2, invOf_two_smul_add_self]
    rw [dgLieTwistedDiff_apply, dgLieTwistedDiff_apply, map_add, map_add, hL.sq_zero, zero_add,
      hleib, hhalf, show bracket (d μ) x + -(bracket μ (d x)) +
        (bracket μ (d x) + bracket (⅟(2 : R) • bracket μ μ) x) =
        bracket (d μ) x + bracket (⅟(2 : R) • bracket μ μ) x by abel,
      ← LinearMap.add_apply, ← map_add, hμ.mc_eq_zero, _root_.map_zero, LinearMap.zero_apply]
  leibniz {p x} hx y := by
    have hjac := hL.jacobi_of_decomposition hμ.mem_one hx y
    simp only [add_zero, one_mul] at hjac
    simp only [dgLieTwistedDiff_apply, hL.leibniz hx y, add_zero, hjac, map_add,
      LinearMap.add_apply, smul_add]; abel

/-- Shifting by a Maurer–Cartan element `μ` identifies Maurer–Cartan elements `μ + v` of `d` with
Maurer–Cartan elements `v` of `dgLieTwistedDiff bracket d μ`. -/
theorem IsLieMaurerCartan.add_iff {ℒ : ℤ → Submodule R L} {bracket : L →ₗ[R] L →ₗ[R] L}
    {d : L →ₗ[R] L} {μ : L} (hμ : IsLieMaurerCartan ℒ bracket d μ)
    (v : L) [hL : TauCeti.IsGradedLieAlgebra ℒ 0 bracket] :
    IsLieMaurerCartan ℒ bracket d (μ + v) ↔
      IsLieMaurerCartan ℒ bracket (dgLieTwistedDiff bracket d μ) v := by
  have hmem : μ + v ∈ ℒ 1 ↔ v ∈ ℒ 1 :=
    ⟨fun h ↦ by simpa using sub_mem h hμ.mem_one, fun hv ↦ add_mem hμ.mem_one hv⟩
  rw [isLieMaurerCartan_iff, isLieMaurerCartan_iff, hmem]; refine and_congr_right fun hv ↦ ?_
  have hsymm : bracket v μ = bracket μ v := by
    simpa [add_zero, Int.negOnePow_one] using hL.skew hμ.mem_one hv
  have heq : d (μ + v) + ⅟(2 : R) • bracket (μ + v) (μ + v) = (d μ + ⅟(2 : R) • bracket μ μ) +
      (dgLieTwistedDiff bracket d μ v + ⅟(2 : R) • bracket v v) := by
    simp only [dgLieTwistedDiff_apply, map_add, LinearMap.add_apply, hsymm]
    rw [show bracket μ μ + bracket μ v + (bracket μ v + bracket v v) =
      bracket μ μ + (bracket μ v + bracket μ v) + bracket v v by abel,
      smul_add, smul_add, invOf_two_smul_add_self]; abel
  rw [heq, hμ.mc_eq_zero, zero_add]
end MC
end MaurerCartan
/-! ### 2. Alternating cochains, `(m, n)`-shuffles, and the cochain DGLA -/
section Shuffles
/-- Finite set of `(m, n)`-shuffles in `Equiv.Perm (Fin (m + n))`: permutations strictly increasing
on the first `m` indices and on the last `n` indices. -/
def Shuffles (m n : ℕ) : Finset (Equiv.Perm (Fin (m + n))) :=
  Finset.univ.filter fun σ ↦
    (∀ i₁ i₂ : Fin m, i₁ < i₂ → σ (Fin.castAdd n i₁) < σ (Fin.castAdd n i₂)) ∧
    (∀ j₁ j₂ : Fin n, j₁ < j₂ → σ (Fin.natAdd m j₁) < σ (Fin.natAdd m j₂))
/-- Definitional formula for `Shuffles`. -/
theorem shuffles_def (m n : ℕ) :
    Shuffles m n = Finset.univ.filter fun σ : Equiv.Perm (Fin (m + n)) ↦
      (∀ i₁ i₂ : Fin m, i₁ < i₂ → σ (Fin.castAdd n i₁) < σ (Fin.castAdd n i₂)) ∧
      (∀ j₁ j₂ : Fin n, j₁ < j₂ → σ (Fin.natAdd m j₁) < σ (Fin.natAdd m j₂)) := rfl
@[simp, grind =] theorem mem_shuffles_iff {m n : ℕ} {σ : Equiv.Perm (Fin (m + n))} :
    σ ∈ Shuffles m n ↔
      (∀ i₁ i₂ : Fin m, i₁ < i₂ → σ (Fin.castAdd n i₁) < σ (Fin.castAdd n i₂)) ∧
      (∀ j₁ j₂ : Fin n, j₁ < j₂ → σ (Fin.natAdd m j₁) < σ (Fin.natAdd m j₂)) := by simp [Shuffles]
private lemma strictMono_perm_eq_one {k : ℕ} {π : Perm (Fin k)} (hπ : StrictMono π) : π = 1 :=
  Equiv.ext fun i ↦ congrFun
    ((Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin k)))
        (Finset.card_fin k) (fun _ ↦ Finset.mem_univ _) hπ).trans
      (Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin k)))
        (Finset.card_fin k) (fun _ ↦ Finset.mem_univ _) strictMono_id).symm) i
private noncomputable def sortPerm {k N : ℕ} {f : Fin k → Fin N} (hf : Function.Injective f) :
    { e : Fin k ↪o Fin N // ∃ π : Perm (Fin k), ∀ i, e (π i) = f i } := by
  classical
  have hs : (Finset.univ.image f).card = k := by
    rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
  let e := (Finset.univ.image f).orderEmbOfFin hs
  have hm : ∀ i, f i ∈ Set.range e := fun i ↦ by
    rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem f (Finset.mem_univ i)
  refine ⟨e, Equiv.ofBijective (fun i ↦ Classical.choose (hm i))
    (Finite.injective_iff_bijective.mp fun a b h ↦ hf <|
      (Classical.choose_spec (hm a)).symm.trans
        ((congrArg e h).trans (Classical.choose_spec (hm b)))),
    fun i ↦ Classical.choose_spec (hm i)⟩
private lemma pairedWedge_apply_eq_sum_shuffles {R M N₁ N₂ N₃ : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
    [AddCommGroup N₃] [Module R N₃] {m n : ℕ} (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃)
    (f₁ : M [⋀^Fin m]→ₗ[R] N₁) (f₂ : M [⋀^Fin n]→ₗ[R] N₂) (v : Fin (m + n) → M) :
    pairedWedge B f₁ f₂ v =
      ∑ σ ∈ Shuffles m n, (Perm.sign σ : ℤ) •
        B (f₁ fun i ↦ v (σ (Fin.castAdd n i))) (f₂ fun j ↦ v (σ (Fin.natAdd m j))) := by
  classical
  rw [pairedWedge_def, LinearMap.compAlternatingMap_apply, domDomCongr_apply, domCoprod_apply,
    sum_apply, map_sum]; symm
  refine Finset.sum_bij (fun (σ : Perm (Fin (m + n))) _ ↦
      Quotient.mk'' (finSumFinEquiv.symm.permCongr σ)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro σ₁ hσ₁ σ₂ hσ₂ heq; rw [mem_shuffles_iff] at hσ₁ hσ₂
    obtain ⟨⟨sl, sr⟩, hmul⟩ := QuotientGroup.leftRel_apply.mp (Quotient.exact' heq)
    have hmul' : finSumFinEquiv.symm.permCongr σ₂ =
        finSumFinEquiv.symm.permCongr σ₁ * Perm.sumCongrHom (Fin m) (Fin n) (sl, sr) := by
      simpa [mul_assoc] using (congrArg (finSumFinEquiv.symm.permCongr σ₁ * ·) hmul).symm
    have hL : ∀ i, σ₂ (Fin.castAdd n i) = σ₁ (Fin.castAdd n (sl i)) := fun i ↦ by
      simpa [Equiv.permCongr_apply, Perm.mul_apply, Perm.sumCongrHom_apply, Perm.sumCongr_apply]
        using congrArg (fun τ : Perm (Fin m ⊕ Fin n) ↦ finSumFinEquiv (τ (.inl i))) hmul'
    have hR : ∀ j, σ₂ (Fin.natAdd m j) = σ₁ (Fin.natAdd m (sr j)) := fun j ↦ by
      simpa [Equiv.permCongr_apply, Perm.mul_apply, Perm.sumCongrHom_apply, Perm.sumCongr_apply]
        using congrArg (fun τ : Perm (Fin m ⊕ Fin n) ↦ finSumFinEquiv (τ (.inr j))) hmul'
    have hsl : sl = 1 := strictMono_perm_eq_one fun a b hab ↦
      (StrictMono.lt_iff_lt fun x y h ↦ hσ₁.1 x y h).mp (by rw [← hL, ← hL]; exact hσ₂.1 a b hab)
    have hsr : sr = 1 := strictMono_perm_eq_one fun a b hab ↦
      (StrictMono.lt_iff_lt fun x y h ↦ hσ₁.2 x y h).mp (by rw [← hR, ← hR]; exact hσ₂.2 a b hab)
    ext k; induction k using Fin.addCases with
    | left i => rw [hL, hsl]; rfl | right j => rw [hR, hsr]; rfl
  · intro q _; induction q using Quotient.inductionOn' with | h τ =>
    obtain ⟨eL, sl, hsl⟩ := sortPerm (f := fun i : Fin m ↦ finSumFinEquiv (τ (.inl i)))
      fun _ _ h ↦ Sum.inl_injective (τ.injective (finSumFinEquiv.injective h))
    obtain ⟨eR, sr, hsr⟩ := sortPerm (f := fun j : Fin n ↦ finSumFinEquiv (τ (.inr j)))
      fun _ _ h ↦ Sum.inr_injective (τ.injective (finSumFinEquiv.injective h))
    have hdisj : ∀ (i : Fin m) (j : Fin n), eL i ≠ eR j := fun i j h ↦ by
      have h1 := hsl (sl.symm i); have h2 := hsr (sr.symm j)
      simp only [Equiv.apply_symm_apply] at h1 h2
      exact Sum.inl_ne_inr (τ.injective (finSumFinEquiv.injective (h1.symm.trans (h.trans h2))))
    let g : Fin (m + n) → Fin (m + n) := fun k ↦ Sum.elim eL eR (finSumFinEquiv.symm k)
    have hg : Function.Injective g := fun x y hxy ↦ finSumFinEquiv.symm.injective <| by
      rcases hx : finSumFinEquiv.symm x with i | j <;>
        rcases hy : finSumFinEquiv.symm y with i' | j' <;>
        simp only [g, hx, hy, Sum.elim_inl, Sum.elim_inr] at hxy
      · exact congrArg Sum.inl (eL.injective hxy)
      · exact (hdisj i j' hxy).elim
      · exact (hdisj i' j hxy.symm).elim
      · exact congrArg Sum.inr (eR.injective hxy)
    let σ : Perm (Fin (m + n)) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg)
    have hσL : ∀ i, σ (Fin.castAdd n i) = eL i := fun i ↦ by
      change g (finSumFinEquiv (.inl i)) = eL i; simp [g]
    have hσR : ∀ j, σ (Fin.natAdd m j) = eR j := fun j ↦ by
      change g (finSumFinEquiv (.inr j)) = eR j; simp [g]
    refine ⟨σ, mem_shuffles_iff.mpr ⟨fun a b h ↦ by rw [hσL, hσL]; exact eL.strictMono h,
      fun a b h ↦ by rw [hσR, hσR]; exact eR.strictMono h⟩, Quotient.sound' ?_⟩
    rw [QuotientGroup.leftRel_apply]; refine ⟨(sl, sr), Eq.symm (inv_mul_eq_iff_eq_mul.mpr ?_)⟩
    ext (i | j) <;> apply finSumFinEquiv.injective
    · simp only [Perm.mul_apply, Perm.sumCongrHom_apply, Perm.sumCongr_apply, Sum.map_inl,
        Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
      exact (hσL (sl i) ▸ hsl i).symm
    · simp only [Perm.mul_apply, Perm.sumCongrHom_apply, Perm.sumCongr_apply, Sum.map_inr,
        Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
      exact (hσR (sr j) ▸ hsr j).symm
  · intro σ _
    rw [domCoprod.summand_mk'', smul_apply, LinearMap.map_smul_of_tower,
      MultilinearMap.domDomCongr_apply, MultilinearMap.domCoprod_apply, coe_multilinearMap,
      TensorProduct.lift.tmul, Perm.sign_permCongr, Units.smul_def]
    congr 1; refine congrArg₂ (fun a b ↦ B a b)
      (congrArg f₁ (funext fun i ↦ ?_)) (congrArg f₂ (funext fun j ↦ ?_)) <;>
      simp [Equiv.permCongr_apply]
end Shuffles
section CochainGrading
variable (R g h : Type*) [CommRing R] [AddCommGroup g] [Module R g] [AddCommGroup h] [Module R h]
/-- Graded `R`-module of alternating cochains `C^*(g, h) = ⨁_{k : ℕ} (g [⋀^Fin k]→ₗ[R] h)`. -/
abbrev CrossedCochains := DirectSum ℕ (fun k : ℕ ↦ g [⋀^Fin k]→ₗ[R] h)
/-- Internal `ℤ`-grading on `CrossedCochains R g h`: degree `k : ℕ` is `range (lof k)` and
negative degrees are `⊥`. -/
def crossedCochainGrading : ℤ → Submodule R (CrossedCochains R g h)
  | Int.ofNat k => LinearMap.range (DirectSum.lof R ℕ (fun n ↦ g [⋀^Fin n]→ₗ[R] h) k)
  | Int.negSucc _ => ⊥
variable {R g h}
@[simp, grind =] theorem crossedCochainGrading_ofNat (k : ℕ) :
    crossedCochainGrading R g h (k : ℤ) =
      LinearMap.range (DirectSum.lof R ℕ (fun n ↦ g [⋀^Fin n]→ₗ[R] h) k) := rfl
@[simp, grind =] theorem crossedCochainGrading_negSucc (n : ℕ) :
    crossedCochainGrading R g h (Int.negSucc n) = ⊥ := rfl
/-- Homogeneous degree-`k` membership characterizes single-degree `k`-cochains. -/
theorem mem_crossedCochainGrading_nat_iff {k : ℕ} {x : CrossedCochains R g h} :
    x ∈ crossedCochainGrading R g h (k : ℤ) ↔
      ∃ ω : g [⋀^Fin k]→ₗ[R] h, DirectSum.of (fun n ↦ g [⋀^Fin n]→ₗ[R] h) k ω = x := Iff.rfl
theorem mem_crossedCochainGrading_negSucc_iff {n : ℕ} {x : CrossedCochains R g h} :
    x ∈ crossedCochainGrading R g h (Int.negSucc n) ↔ x = 0 := Submodule.mem_bot R
/-- Every `DirectSum.of _ k ω` lies in homogeneous degree `k`. -/
theorem of_mem_crossedCochainGrading (k : ℕ) (ω : g [⋀^Fin k]→ₗ[R] h) :
    DirectSum.of (fun n ↦ g [⋀^Fin n]→ₗ[R] h) k ω ∈ crossedCochainGrading R g h (k : ℤ) := ⟨ω, rfl⟩
/-- Every homogeneous degree-`k` element equals `DirectSum.of _ k (x k)`. -/
theorem of_apply_eq_self_of_mem {k : ℕ} {x : CrossedCochains R g h}
    (hx : x ∈ crossedCochainGrading R g h (k : ℤ)) :
    DirectSum.of (fun n ↦ g [⋀^Fin n]→ₗ[R] h) k (x k) = x := by
  obtain ⟨ω, rfl⟩ := mem_crossedCochainGrading_nat_iff.mp hx; simp
variable (R g h) in
/-- Canonical internal `ℤ`-graded `DirectSum.Decomposition` of `CrossedCochains R g h`. -/
instance instDecompositionCrossedCochainGrading :
    DirectSum.Decomposition (crossedCochainGrading R g h) where
  decompose' := DirectSum.toAddMonoid fun k : ℕ ↦
    { toFun ω := DirectSum.of (fun i : ℤ ↦ crossedCochainGrading R g h i) (k : ℤ)
        ⟨DirectSum.of (fun n ↦ g [⋀^Fin n]→ₗ[R] h) k ω, of_mem_crossedCochainGrading k ω⟩
      map_zero' := by
        rw [show (⟨DirectSum.of (fun n ↦ g [⋀^Fin n]→ₗ[R] h) k 0,
          of_mem_crossedCochainGrading k 0⟩ : crossedCochainGrading R g h (k : ℤ)) = 0 from
          Subtype.ext (_root_.map_zero _), _root_.map_zero]
      map_add' ω₁ ω₂ := by
        rw [← map_add]; exact congrArg (DirectSum.of (fun i : ℤ ↦ crossedCochainGrading R g h i)
          (k : ℤ)) (Subtype.ext (map_add _ ω₁ ω₂)) }
  left_inv x := by
    induction x using DirectSum.induction_on with
    | zero => simp | add x y hx hy => rw [map_add, map_add, hx, hy]
    | of k ω => simp only [DirectSum.toAddMonoid_of, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        DirectSum.coeAddMonoidHom_of]
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero => simp | add x y hx hy => rw [map_add, map_add, hx, hy]
    | of i v => rcases v with ⟨v, hv⟩; cases i with
      | ofNat k =>
        obtain ⟨ω, rfl⟩ := mem_crossedCochainGrading_nat_iff.mp hv
        simp only [DirectSum.coeAddMonoidHom_of, DirectSum.toAddMonoid_of, AddMonoidHom.coe_mk,
          ZeroHom.coe_mk]; rfl
      | negSucc n =>
        obtain rfl : v = 0 := mem_crossedCochainGrading_negSucc_iff.mp hv
        change DirectSum.toAddMonoid _ (DirectSum.coeAddMonoidHom _ (DirectSum.of _ _ 0)) =
          DirectSum.of _ _ 0; simp only [_root_.map_zero]
private lemma directSum_of_domDomCongr {a b : ℕ} (hab : a = b) (ω : g [⋀^Fin a]→ₗ[R] h) :
    DirectSum.of (fun n ↦ g [⋀^Fin n]→ₗ[R] h) b (ω.domDomCongr (finCongr hab)) =
      DirectSum.of (fun n ↦ g [⋀^Fin n]→ₗ[R] h) a ω := by subst hab; simp
end CochainGrading
section LieBracketBilin
/-- The Lie bracket on `h` bundled as an `R`-bilinear map `h →ₗ[R] h →ₗ[R] h`. -/
def lieBracketBilin (R h : Type*) [CommRing R] [LieRing h] [LieAlgebra R h] :
    h →ₗ[R] h →ₗ[R] h :=
  LinearMap.mk₂ R (fun u v : h ↦ ⁅u, v⁆) add_lie smul_lie lie_add lie_smul
@[simp, grind =] theorem lieBracketBilin_apply {R h : Type*} [CommRing R] [LieRing h]
    [LieAlgebra R h] (u v : h) : lieBracketBilin R h u v = ⁅u, v⁆ := rfl
end LieBracketBilin
section CochainDGLA
open TauCeti.LieModule.Cohomology
variable {R g h : Type*} [CommRing R] [LieRing g] [LieAlgebra R g] [LieRing h] [LieAlgebra R h]
/-- Embed a linear map `f : g →ₗ[R] h` as a degree-`1` element of `CrossedCochains R g h`. -/
def toDegreeOneCochain : (g →ₗ[R] h) →ₗ[R] CrossedCochains R g h :=
  (DirectSum.lof R ℕ (fun k ↦ g [⋀^Fin k]→ₗ[R] h) 1) ∘ₗ (oneCochainEquiv R g h).symm.toLinearMap
/-- Definitional formula for `toDegreeOneCochain`. -/
theorem toDegreeOneCochain_def :
    (toDegreeOneCochain : (g →ₗ[R] h) →ₗ[R] CrossedCochains R g h) =
      (DirectSum.lof R ℕ (fun k ↦ g [⋀^Fin k]→ₗ[R] h) 1) ∘ₗ
        (oneCochainEquiv R g h).symm.toLinearMap := rfl
@[simp, grind =] theorem toDegreeOneCochain_apply (f : g →ₗ[R] h) :
    toDegreeOneCochain f = DirectSum.of (fun k ↦ g [⋀^Fin k]→ₗ[R] h) 1
      ((oneCochainEquiv R g h).symm f) := rfl
/-- Every `toDegreeOneCochain f` lies in homogeneous degree `1`. -/
theorem toDegreeOneCochain_mem_one (f : g →ₗ[R] h) :
    toDegreeOneCochain f ∈ crossedCochainGrading R g h 1 := of_mem_crossedCochainGrading 1 _
/-- `toDegreeOneCochain` is injective. -/
theorem toDegreeOneCochain_injective :
    Function.Injective (toDegreeOneCochain (R := R) (g := g) (h := h)) := fun _ _ hEq ↦ by
  have h1 := congrArg (fun x : CrossedCochains R g h ↦ x 1) hEq
  simp only [toDegreeOneCochain_apply, DirectSum.of_eq_same] at h1
  exact (oneCochainEquiv R g h).symm.injective h1
variable (R g h) in
/-- Degreewise bilinear bracket `⟦·, ·⟧ : C^m(g, h) →ₗ[R] C^n(g, h) →ₗ[R] C^{m+n}(g, h)`. -/
def cochainBracketDeg (m n : ℕ) :
    (g [⋀^Fin m]→ₗ[R] h) →ₗ[R] (g [⋀^Fin n]→ₗ[R] h) →ₗ[R] (g [⋀^Fin (m + n)]→ₗ[R] h) :=
  (-1 : ℤ) ^ (m * n + 1) • pairedWedgeBilin (lieBracketBilin R h)
/-- Definitional formula for `cochainBracketDeg`. -/
theorem cochainBracketDeg_def (m n : ℕ) :
    cochainBracketDeg R g h m n =
      (-1 : ℤ) ^ (m * n + 1) • pairedWedgeBilin (lieBracketBilin R h) := rfl
/-- Explicit `(m, n)`-shuffle formula for `cochainBracketDeg`. -/
theorem cochainBracketDeg_apply {m n : ℕ} (f₁ : g [⋀^Fin m]→ₗ[R] h) (f₂ : g [⋀^Fin n]→ₗ[R] h)
    (v : Fin (m + n) → g) :
    cochainBracketDeg R g h m n f₁ f₂ v =
      (-1 : ℤ) ^ (m * n + 1) • ∑ σ ∈ Shuffles m n, (Perm.sign σ : ℤ) •
        ⁅f₁ (fun i ↦ v (σ (Fin.castAdd n i))), f₂ (fun j ↦ v (σ (Fin.natAdd m j)))⁆ := by
  simp only [cochainBracketDeg_def, LinearMap.smul_apply, pairedWedgeBilin_apply, smul_apply,
    pairedWedge_apply_eq_sum_shuffles]; rfl
/-- On degree-`0` cochains (elements of `h`), `⟦u, v⟧ = -[u, v]_h`. -/
@[simp, grind =] theorem cochainBracketDeg_zero_zero (u v : g [⋀^Fin 0]→ₗ[R] h) :
    cochainBracketDeg R g h 0 0 u v ![] = -⁅u ![], v ![]⁆ := by
  rw [cochainBracketDeg_def, LinearMap.smul_apply, LinearMap.smul_apply, pairedWedgeBilin_apply,
    smul_apply, Nat.zero_mul, Nat.zero_add, pow_one, neg_smul, one_smul,
    pairedWedge_zero_deg_right_apply]
  exact congrArg (fun a ↦ -⁅u ![], v a⁆) (Subsingleton.elim 0 ![])
@[simp, grind =] theorem cochainBracketDeg_one_one_apply (f₁ f₂ : g [⋀^Fin 1]→ₗ[R] h) (x y : g) :
    cochainBracketDeg R g h 1 1 f₁ f₂ ![x, y] = ⁅f₁ ![x], f₂ ![y]⁆ - ⁅f₁ ![y], f₂ ![x]⁆ := by
  rw [cochainBracketDeg_def, LinearMap.smul_apply, LinearMap.smul_apply, pairedWedgeBilin_apply,
    smul_apply, pairedWedge_one_one_apply]; norm_num
variable (R g h) in
/-- Total graded Lie bracket `⟦·, ·⟧` on `CrossedCochains R g h`. -/
def cochainBracket :
    CrossedCochains R g h →ₗ[R] CrossedCochains R g h →ₗ[R] CrossedCochains R g h :=
  DirectSum.toModule R ℕ (CrossedCochains R g h →ₗ[R] CrossedCochains R g h) fun m ↦
    { toFun f₁ := DirectSum.toModule R ℕ (CrossedCochains R g h) fun n ↦
        (DirectSum.lof R ℕ (fun k ↦ g [⋀^Fin k]→ₗ[R] h) (m + n)) ∘ₗ cochainBracketDeg R g h m n f₁
      map_add' _ _ := DirectSum.linearMap_ext R fun _ ↦ LinearMap.ext fun _ ↦ by simp
      map_smul' _ _ := DirectSum.linearMap_ext R fun _ ↦ LinearMap.ext fun _ ↦ by simp }
@[simp, grind =] theorem cochainBracket_of_of {m n : ℕ} (f₁ : g [⋀^Fin m]→ₗ[R] h)
    (f₂ : g [⋀^Fin n]→ₗ[R] h) :
    cochainBracket R g h (DirectSum.of (fun k ↦ g [⋀^Fin k]→ₗ[R] h) m f₁)
        (DirectSum.of (fun k ↦ g [⋀^Fin k]→ₗ[R] h) n f₂) =
      DirectSum.of (fun k ↦ g [⋀^Fin k]→ₗ[R] h) (m + n) (cochainBracketDeg R g h m n f₁ f₂) := by
  rw [cochainBracket, ← DirectSum.lof_eq_of R ℕ (fun k ↦ g [⋀^Fin k]→ₗ[R] h) m,
    DirectSum.toModule_lof, ← DirectSum.lof_eq_of R ℕ (fun k ↦ g [⋀^Fin k]→ₗ[R] h) n]
  change DirectSum.toModule R ℕ (CrossedCochains R g h) _
    (DirectSum.lof R ℕ (fun k ↦ g [⋀^Fin k]→ₗ[R] h) n f₂) = _
  rw [DirectSum.toModule_lof, LinearMap.comp_apply, DirectSum.lof_eq_of]

section ActionDiff
variable (ρ : g →ₗ⁅R⁆ LieDerivation R h h)
/-- Equivalence transporting `h`-valued alternating cochains to `ActModule ρ`-valued ones. -/
def actCochainEquiv (k : ℕ) : (g [⋀^Fin k]→ₗ[R] h) ≃ₗ[R] (g [⋀^Fin k]→ₗ[R] ActModule ρ) :=
  LinearEquiv.alternatingMapCongrRight (ActModule.equiv ρ).symm.toLinearEquiv
/-- Definitional formula for `actCochainEquiv`. -/
theorem actCochainEquiv_def (k : ℕ) :
    actCochainEquiv ρ k =
      LinearEquiv.alternatingMapCongrRight (ActModule.equiv ρ).symm.toLinearEquiv := rfl
@[simp, grind =] theorem actCochainEquiv_apply_ofAct (k : ℕ) (ω : g [⋀^Fin k]→ₗ[R] h)
    (v : Fin k → g) : (actCochainEquiv ρ k ω v).ofAct = ω v := rfl
@[simp, grind =] theorem actCochainEquiv_symm_apply (k : ℕ) (ω : g [⋀^Fin k]→ₗ[R] ActModule ρ)
    (v : Fin k → g) : (actCochainEquiv ρ k).symm ω v = (ω v).ofAct := rfl
/-- Chevalley–Eilenberg differential on `h`-valued alternating cochains for an action `ρ`. -/
def ceDiffOfAction (k : ℕ) : (g [⋀^Fin k]→ₗ[R] h) →ₗ[R] (g [⋀^Fin (k + 1)]→ₗ[R] h) :=
  (actCochainEquiv ρ (k + 1)).symm.toLinearMap ∘ₗ d R g (ActModule ρ) k ∘ₗ
    (actCochainEquiv ρ k).toLinearMap
/-- Definitional formula for `ceDiffOfAction`. -/
theorem ceDiffOfAction_def (k : ℕ) :
    ceDiffOfAction ρ k = (actCochainEquiv ρ (k + 1)).symm.toLinearMap ∘ₗ
      d R g (ActModule ρ) k ∘ₗ (actCochainEquiv ρ k).toLinearMap := rfl
@[simp] theorem actCochainEquiv_ceDiffOfAction (k : ℕ) (ω : g [⋀^Fin k]→ₗ[R] h) :
    actCochainEquiv ρ (k + 1) (ceDiffOfAction ρ k ω) =
      d R g (ActModule ρ) k (actCochainEquiv ρ k ω) := by simp [ceDiffOfAction_def]
/-- Consecutive applications of `ceDiffOfAction ρ` vanish. -/
@[simp] theorem ceDiffOfAction_ceDiffOfAction (k : ℕ) (ω : g [⋀^Fin k]→ₗ[R] h) :
    ceDiffOfAction ρ (k + 1) (ceDiffOfAction ρ k ω) = 0 := by
  simp only [ceDiffOfAction_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, d_d, _root_.map_zero]
/-- Explicit degree-`0` evaluation formula for `ceDiffOfAction`. -/
theorem ceDiffOfAction_zero_apply (ω : g [⋀^Fin 0]→ₗ[R] h) (v : Fin 1 → g) :
    ceDiffOfAction ρ 0 ω v = ρ (v 0) (ω ![]) := by
  change (d R g (ActModule ρ) 0 (actCochainEquiv ρ 0 ω) v).ofAct = _; rw [d_zero_apply]; rfl
/-- Explicit positive-degree evaluation formula for `ceDiffOfAction`. -/
theorem ceDiffOfAction_succ_apply {k : ℕ} (ω : g [⋀^Fin (k + 1)]→ₗ[R] h)
    (v : Fin (k + 2) → g) :
    ceDiffOfAction ρ (k + 1) ω v =
      ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) • ρ (v i) (ω (i.removeNth v)) +
        ∑ i : Fin (k + 1), ∑ j ≥ i, (-1 : ℤ) ^ (i + j + 1 : ℕ) •
          ω (Matrix.vecCons ⁅v i.castSucc, v j.succ⁆ (j.removeNth (i.castSucc.removeNth v))) := by
  have hof : ∀ u : ActModule ρ, u.ofAct = ActModule.equiv ρ u := fun _ ↦ rfl
  change (d R g (ActModule ρ) (k + 1) (actCochainEquiv ρ (k + 1) ω) v).ofAct = _
  rw [d_succ_apply, hof, map_add, map_sum, map_sum]
  simp only [map_sum, map_zsmul, ActModule.equiv_apply, ActModule.lie_def]; rfl
/-- Explicit degree-`1` evaluation formula for `ceDiffOfAction`. -/
theorem ceDiffOfAction_one_apply (ω : g [⋀^Fin 1]→ₗ[R] h) (x y : g) :
    ceDiffOfAction ρ 1 ω ![x, y] = ρ x (ω ![y]) - ρ y (ω ![x]) - ω ![⁅x, y⁆] := by
  have hrm0 : removeNth 0 ![x, y] = ![y] := by ext i; fin_cases i; rfl
  have hrm1 : removeNth 1 ![x, y] = ![x] := by ext i; fin_cases i; rfl
  have hIci : Finset.Ici (0 : Fin 1) = {0} := by decide
  rw [ceDiffOfAction_succ_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, hIci, Finset.sum_singleton, hrm1, Fin.val_zero,
    Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, add_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.castSucc_zero, Fin.succ_zero_eq_one, Nat.zero_add, hrm0]
  rw [show Matrix.vecCons ⁅x, y⁆ (removeNth 0 ![y]) = ![⁅x, y⁆] by ext i; fin_cases i; rfl]; abel
/-- Degreewise DGLA differential `d : C^m(g, h) →ₗ[R] C^{m+1}(g, h)` scaled by `(-1)^(m + 1)`. -/
def cochainDiffDeg (m : ℕ) : (g [⋀^Fin m]→ₗ[R] h) →ₗ[R] (g [⋀^Fin (m + 1)]→ₗ[R] h) :=
  ((m : ℤ) + 1).negOnePow • ceDiffOfAction ρ m
/-- Definitional formula for `cochainDiffDeg`. -/
theorem cochainDiffDeg_def (m : ℕ) :
    cochainDiffDeg ρ m = ((m : ℤ) + 1).negOnePow • ceDiffOfAction ρ m := rfl
@[simp, grind =] theorem cochainDiffDeg_zero_apply (f : g [⋀^Fin 0]→ₗ[R] h) (v : Fin 1 → g) :
    cochainDiffDeg ρ 0 f v = -ρ (v 0) (f ![]) := by
  rw [cochainDiffDeg_def, LinearMap.smul_apply, smul_apply, ceDiffOfAction_zero_apply]; simp
/-- Explicit positive-degree formula for `cochainDiffDeg`. -/
theorem cochainDiffDeg_succ_apply {m : ℕ} (f : g [⋀^Fin (m + 1)]→ₗ[R] h) (v : Fin (m + 2) → g) :
    cochainDiffDeg ρ (m + 1) f v =
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ (m + 1 + (i : ℕ) + 1) • ρ (v i) (f (i.removeNth v)) +
        ∑ i : Fin (m + 1), ∑ j ≥ i, (-1 : ℤ) ^ (m + 1 + (i : ℕ) + (j : ℕ) + 2) •
          f (Matrix.vecCons ⁅v i.castSucc, v j.succ⁆ (j.removeNth (i.castSucc.removeNth v))) := by
  rw [cochainDiffDeg_def, LinearMap.smul_apply, smul_apply, ceDiffOfAction_succ_apply,
    Units.smul_def, show (((m + 1 : ℕ) : ℤ) + 1) = ((m + 2 : ℕ) : ℤ) by omega,
    Int.coe_negOnePow_natCast, smul_add, Finset.smul_sum, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [smul_smul, ← pow_add]; congr 2; omega
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [smul_smul, ← pow_add]; congr 2; omega
@[simp, grind =] theorem cochainDiffDeg_one_apply (f : g [⋀^Fin 1]→ₗ[R] h) (x y : g) :
    cochainDiffDeg ρ 1 f ![x, y] = ρ x (f ![y]) - ρ y (f ![x]) - f ![⁅x, y⁆] := by
  rw [cochainDiffDeg_def, LinearMap.smul_apply, smul_apply, ceDiffOfAction_one_apply,
    show (((1 : ℕ) : ℤ) + 1).negOnePow = 1 from Int.negOnePow_even _ ⟨1, rfl⟩, one_smul]
/-- Total differential `d` on `CrossedCochains R g h` induced by `ρ`. -/
def cochainDiff : CrossedCochains R g h →ₗ[R] CrossedCochains R g h :=
  DirectSum.toModule R ℕ (CrossedCochains R g h) fun m ↦
    (DirectSum.lof R ℕ (fun k ↦ g [⋀^Fin k]→ₗ[R] h) (m + 1)) ∘ₗ cochainDiffDeg ρ m
/-- Definitional formula for `cochainDiff`. -/
theorem cochainDiff_def : cochainDiff ρ = DirectSum.toModule R ℕ (CrossedCochains R g h) fun m ↦
    (DirectSum.lof R ℕ (fun k ↦ g [⋀^Fin k]→ₗ[R] h) (m + 1)) ∘ₗ cochainDiffDeg ρ m := rfl
@[simp, grind =] theorem cochainDiff_of {m : ℕ} (f : g [⋀^Fin m]→ₗ[R] h) :
    cochainDiff ρ (DirectSum.of (fun k ↦ g [⋀^Fin k]→ₗ[R] h) m f) =
      DirectSum.of (fun k ↦ g [⋀^Fin k]→ₗ[R] h) (m + 1) (cochainDiffDeg ρ m f) := by
  rw [cochainDiff_def, ← DirectSum.lof_eq_of R ℕ (fun k ↦ g [⋀^Fin k]→ₗ[R] h) m,
    DirectSum.toModule_lof, LinearMap.comp_apply, DirectSum.lof_eq_of]
/-! #### DGLA axioms, Maurer–Cartan equivalence, and deformation control -/
private lemma pairedWedge_zsmul_left {N₁ N₂ N₃ : Type*} [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂] [AddCommGroup N₃] [Module R N₃] {a b : ℕ}
    (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃) (c : ℤ) (φ : g [⋀^Fin a]→ₗ[R] N₁) (ψ : g [⋀^Fin b]→ₗ[R] N₂) :
    pairedWedge B (c • φ) ψ = c • pairedWedge B φ ψ := by
  rw [← pairedWedgeBilin_apply, ← pairedWedgeBilin_apply, map_zsmul, LinearMap.smul_apply]
private lemma pairedWedge_zsmul_right {N₁ N₂ N₃ : Type*} [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂] [AddCommGroup N₃] [Module R N₃] {a b : ℕ}
    (B : N₁ →ₗ[R] N₂ →ₗ[R] N₃) (c : ℤ) (φ : g [⋀^Fin a]→ₗ[R] N₁) (ψ : g [⋀^Fin b]→ₗ[R] N₂) :
    pairedWedge B φ (c • ψ) = c • pairedWedge B φ ψ := by
  rw [← pairedWedgeBilin_apply, ← pairedWedgeBilin_apply, map_zsmul]
private lemma pairedWedge_lieBracket_jacobi {p q r : ℕ}
    (f₁ : g [⋀^Fin p]→ₗ[R] h) (f₂ : g [⋀^Fin q]→ₗ[R] h) (f₃ : g [⋀^Fin r]→ₗ[R] h) :
    pairedWedge (lieBracketBilin R h) f₁ (pairedWedge (lieBracketBilin R h) f₂ f₃) =
      (pairedWedge (lieBracketBilin R h) (pairedWedge (lieBracketBilin R h) f₁ f₂) f₃).domDomCongr
        (finCongr (Nat.add_assoc p q r)) +
      (-1 : ℤ) ^ (p * q) •
        (pairedWedge (lieBracketBilin R h) f₂ (pairedWedge (lieBracketBilin R h) f₁ f₃)).domDomCongr
          (finCongr (show q + (p + r) = p + (q + r) by omega)) := by
  let B := lieBracketBilin R h; let T : h →ₗ[R] h →ₗ[R] h ⊗[R] h := TensorProduct.mk R h h
  let P₁ : h →ₗ[R] (h ⊗[R] h) →ₗ[R] h :=
    { toFun a := TensorProduct.lift (LinearMap.llcomp R h h h (B a) ∘ₗ B)
      map_add' _ _ := TensorProduct.ext' fun _ _ ↦ add_lie _ _ _
      map_smul' _ _ := TensorProduct.ext' fun _ _ ↦ smul_lie _ _ _ }
  let P₂ : h →ₗ[R] (h ⊗[R] h) →ₗ[R] h :=
    { toFun a := TensorProduct.lift (B ∘ₗ B a)
      map_add' _ _ := TensorProduct.ext' fun _ _ ↦ by simp [B]
      map_smul' _ _ := TensorProduct.ext' fun _ _ ↦ by simp [B] }
  let Q : (h ⊗[R] h) →ₗ[R] h →ₗ[R] h :=
    TensorProduct.lift (LinearMap.mk₂ R (fun a b ↦ LinearMap.llcomp R h h h (B b) (B a))
      (fun _ _ _ ↦ by ext; simp [B]) (fun _ _ _ ↦ by ext; simp [B])
      (fun _ _ _ ↦ by ext; simp [B]) (fun _ _ _ ↦ by ext; simp [B]))
  have h1 : pairedWedge P₁ f₁ (pairedWedge T f₂ f₃) = pairedWedge B f₁ (pairedWedge B f₂ f₃) := by
    have hid : ∀ {k : ℕ} (ω : g [⋀^Fin k]→ₗ[R] h), LinearMap.id.compAlternatingMap ω = ω :=
      fun _ ↦ by ext; rfl
    have hcomp := compAlternatingMap_pairedWedge T B LinearMap.id LinearMap.id
      (TensorProduct.lift B) (fun _ _ ↦ rfl) f₂ f₃
    simpa only [hcomp, hid] using compAlternatingMap_pairedWedge P₁ B LinearMap.id
      (TensorProduct.lift B) LinearMap.id (fun a t ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul b c => rfl
        | add x y hx hy => simp only [LinearMap.id_apply, map_add] at hx hy ⊢; rw [hx, hy])
      f₁ (pairedWedge T f₂ f₃)
  have h2 := (pairedWedge_assoc B B T P₂ (fun _ _ _ ↦ rfl) f₁ f₂ f₃).symm
  have h3a := (pairedWedge_assoc T Q T (P₁ - P₂) (fun a b c ↦ by
    change ⁅b, ⁅a, c⁆⁆ = ⁅a, ⁅b, c⁆⁆ - ⁅⁅a, b⁆, c⁆; rw [leibniz_lie a b c]; abel) f₁ f₂ f₃).symm
  have h3b := pairedWedge_assoc T.flip Q B B (fun _ _ _ ↦ rfl) f₂ f₁ f₃
  have hflip : pairedWedge T f₁ f₂ = (-1 : ℤ) ^ (p * q) •
      (pairedWedge T.flip f₂ f₁).domDomCongr (finCongr (Nat.add_comm q p)) := by
    rw [pairedWedge_flip T f₁ f₂, smul_smul, ← pow_add, ← two_mul, pow_mul]; simp
  rw [← h1, show P₁ = P₂ + (P₁ - P₂) from (add_sub_cancel P₂ P₁).symm, add_pairedWedge, h2, h3a,
    hflip, pairedWedge_zsmul_left, domDomCongr_smul, pairedWedge_domDomCongr_finCongr_left,
    domDomCongr_finCongr_trans, ← h3b, domDomCongr_finCongr_trans]
private lemma actModule_bracket_der (x : g) (a b : ActModule ρ) :
    ⁅x, lieBracketBilin R (ActModule ρ) a b⁆ =
      lieBracketBilin R (ActModule ρ) ⁅x, a⁆ b + lieBracketBilin R (ActModule ρ) a ⁅x, b⁆ := by
  ext; change ρ x ⁅a.ofAct, b.ofAct⁆ = ⁅ρ x a.ofAct, b.ofAct⁆ + ⁅a.ofAct, ρ x b.ofAct⁆
  rw [LieDerivation.apply_lie_eq_sub, sub_eq_add_neg, ← lie_skew (ρ x a.ofAct) b.ofAct, add_comm]
private lemma ceDiff_actModule_comp_lie (u : ActModule ρ) :
    ∀ (n : ℕ) (f₂ : g [⋀^Fin n]→ₗ[R] ActModule ρ),
      d R g (ActModule ρ) n ((lieBracketBilin R (ActModule ρ) u).compAlternatingMap f₂) =
        (pairedWedge (lieBracketBilin R (ActModule ρ))
          (d R g (ActModule ρ) 0 (constOfIsEmpty R g (Fin 0) u)) f₂).domDomCongr
            (finCongr (Nat.add_comm 1 n)) +
        (lieBracketBilin R (ActModule ρ) u).compAlternatingMap (d R g (ActModule ρ) n f₂) := by
  let B := lieBracketBilin R (ActModule ρ)
  intro n; induction n with
  | zero =>
    intro f₂; refine AlternatingMap.ext fun v ↦ ?_
    have hv : v = ![v 0] := by ext i; fin_cases i; rfl
    rw [hv, d_zero_apply, LinearMap.compAlternatingMap_apply, add_apply, domDomCongr_apply,
      pairedWedge_zero_deg_right_apply, LinearMap.compAlternatingMap_apply, d_zero_apply,
      d_zero_apply]
    simp only [Matrix.cons_val_zero, Function.comp_apply, finCongr_apply, Fin.cast_zero,
      constOfIsEmpty_apply, Subsingleton.elim (0 : Fin 0 → g) ![]]
    exact actModule_bracket_der ρ (v 0) u (f₂ ![])
  | succ n ih =>
    intro f₂; refine curryLeft_injective (LinearMap.ext fun x ↦ ?_)
    have hlie : ⁅x, (B u).compAlternatingMap f₂⁆ =
        (B ⁅x, u⁆).compAlternatingMap f₂ + (B u).compAlternatingMap ⁅x, f₂⁆ :=
      AlternatingMap.ext fun w ↦ by
        simp only [AlternatingMap.lie_apply, add_apply, LinearMap.compAlternatingMap_apply, B,
          actModule_bracket_der, map_sub, map_sum]; abel
    have hsub : ∀ φ ψ : g [⋀^Fin (n + 1)]→ₗ[R] ActModule ρ, (B u).compAlternatingMap (φ - ψ) =
        (B u).compAlternatingMap φ - (B u).compAlternatingMap ψ := fun _ _ ↦ by ext; simp
    have hval0 : ((d R g (ActModule ρ) 0 (constOfIsEmpty R g (Fin 0) u)).curryLeft x) 0 =
        ⁅x, u⁆ := by rw [curryLeft_d_zero]; simp
    rw [curryLeft_d_succ, curryLeft_compAlternatingMap, hlie, ih, curryLeft_add,
      LinearMap.add_apply, curryLeft_domDomCongr_finCongr (Nat.add_comm 1 (n + 1)),
      curryLeft_pairedWedge, domDomCongr_add, domDomCongr_smul, domDomCongr_finCongr_trans,
      pairedWedge_zero_deg_left, hval0, pow_one, neg_smul, one_smul, curryLeft_compAlternatingMap,
      curryLeft_d_succ, hsub]; abel
private lemma ceDiff_actModule_pairedWedge :
    ∀ (s : ℕ) {m n : ℕ}, m + n = s →
      ∀ (f₁ : g [⋀^Fin m]→ₗ[R] ActModule ρ) (f₂ : g [⋀^Fin n]→ₗ[R] ActModule ρ),
      d R g (ActModule ρ) (m + n) (pairedWedge (lieBracketBilin R (ActModule ρ)) f₁ f₂) =
        (pairedWedge (lieBracketBilin R (ActModule ρ)) (d R g (ActModule ρ) m f₁) f₂).domDomCongr
          (finCongr (show m + 1 + n = m + n + 1 by omega)) +
        (-1 : ℤ) ^ m • pairedWedge (lieBracketBilin R (ActModule ρ)) f₁
          (d R g (ActModule ρ) n f₂) := by
  let B := lieBracketBilin R (ActModule ρ)
  have hd_dom : ∀ {a b : ℕ} (hab : a = b) (ω : g [⋀^Fin a]→ₗ[R] ActModule ρ),
      d R g (ActModule ρ) b (ω.domDomCongr (finCongr hab)) =
        (d R g (ActModule ρ) a ω).domDomCongr (finCongr (by omega)) := fun hab _ ↦ by subst hab; rfl
  have hsmul_cur : ∀ {k : ℕ} (c : ℤ) (ω : g [⋀^Fin (k + 1)]→ₗ[R] ActModule ρ) (x : g),
      (c • ω).curryLeft x = c • ω.curryLeft x := fun _ _ _ ↦ by ext; simp
  have hzero : ∀ {n : ℕ} (φ : g [⋀^Fin 0]→ₗ[R] ActModule ρ) (ψ : g [⋀^Fin n]→ₗ[R] ActModule ρ),
      d R g (ActModule ρ) (0 + n) (pairedWedge B φ ψ) =
        (pairedWedge B (d R g (ActModule ρ) 0 φ) ψ).domDomCongr
          (finCongr (show 0 + 1 + n = 0 + n + 1 by omega)) +
        (-1 : ℤ) ^ 0 • pairedWedge B φ (d R g (ActModule ρ) n ψ) := fun {n} φ ψ ↦ by
    apply (domDomCongrEquiv (finCongr (show 0 + n + 1 = n + 1 by omega))).injective
    change (d R g (ActModule ρ) (0 + n) (pairedWedge B φ ψ)).domDomCongr _ =
      ((pairedWedge B (d R g (ActModule ρ) 0 φ) ψ).domDomCongr _ +
        (-1 : ℤ) ^ 0 • pairedWedge B φ (d R g (ActModule ρ) n ψ)).domDomCongr _
    rw [← hd_dom (Nat.zero_add n), pairedWedge_zero_deg_left, ceDiff_actModule_comp_lie,
      pow_zero, one_smul, domDomCongr_add, domDomCongr_finCongr_trans, pairedWedge_zero_deg_left]
    have hφ : φ = constOfIsEmpty R g (Fin 0) (φ 0) :=
      AlternatingMap.ext fun v ↦ congrArg φ (Subsingleton.elim v 0)
    conv_rhs => rw [hφ]
    rfl
  intro s; induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro m n hmn f₁ f₂; cases m with
    | zero => exact hzero f₁ f₂
    | succ m => cases n with
      | zero =>
        have hflip : pairedWedge B f₁ f₂ =
            -((pairedWedge B f₂ f₁).domDomCongr (finCongr (Nat.add_comm 0 (m + 1)))) := by
          have h := pairedWedge_anticomm_of_skew (B := B) (fun a b ↦ (lie_skew a b).symm) f₁ f₂
          simp only [Nat.mul_zero, pow_zero, one_smul] at h
          exact neg_eq_iff_eq_neg.mp h.symm
        have hfl_d1 := pairedWedge_anticomm_of_skew (B := B) (fun a b ↦ (lie_skew a b).symm)
          (d R g (ActModule ρ) (m + 1) f₁) f₂
        have hfl_d2 := pairedWedge_anticomm_of_skew (B := B) (fun a b ↦ (lie_skew a b).symm)
          f₁ (d R g (ActModule ρ) 0 f₂)
        simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, pow_zero, one_smul] at hfl_d1 hfl_d2
        have h0 := hzero f₂ f₁
        simp only [pow_zero, one_smul] at h0
        rw [hflip, map_neg, hd_dom (Nat.add_comm 0 (m + 1)), h0, domDomCongr_add,
          domDomCongr_finCongr_trans]
        have h1 : (pairedWedge B (d R g (ActModule ρ) 0 f₂) f₁).domDomCongr
            (finCongr (show 0 + 1 + (m + 1) = m + 1 + 0 + 1 by omega)) =
            -((-1 : ℤ) ^ (m + 1) • pairedWedge B f₁ (d R g (ActModule ρ) 0 f₂)) := hfl_d2
        have h2 : (pairedWedge B f₂ (d R g (ActModule ρ) (m + 1) f₁)).domDomCongr
            (finCongr (show 0 + (m + 1 + 1) = m + 1 + 0 + 1 by omega)) =
            -(pairedWedge B (d R g (ActModule ρ) (m + 1) f₁) f₂) := hfl_d1
        rw [h1, h2, finCongr_refl, domDomCongr_refl]; abel
      | succ n =>
        refine curryLeft_injective (LinearMap.ext fun x ↦ ?_)
        have hih1 := ih (m + (n + 1)) (by omega) rfl (f₁.curryLeft x) f₂
        have hih2 := ih ((m + 1) + n) (by omega) rfl f₁ (f₂.curryLeft x)
        have hdom_sub : ∀ {a b : ℕ} (hab : a = b) (φ ψ : g [⋀^Fin a]→ₗ[R] ActModule ρ),
            (φ - ψ).domDomCongr (finCongr hab) =
              φ.domDomCongr (finCongr hab) - ψ.domDomCongr (finCongr hab) :=
          fun _ _ _ ↦ by ext; simp
        have hcurL : (d R g (ActModule ρ) ((m + 1 + n) + 1)
            (pairedWedge (k := m + 1) (l := n + 1) B f₁ f₂)).curryLeft x =
            ⁅x, pairedWedge (k := m + 1) (l := n + 1) B f₁ f₂⁆ -
              d R g (ActModule ρ) (m + 1 + n)
                ((pairedWedge (k := m + 1) (l := n + 1) B f₁ f₂).curryLeft x) :=
          curryLeft_d_succ (pairedWedge (k := m + 1) (l := n + 1) B f₁ f₂) x
        change (d R g (ActModule ρ) ((m + 1 + n) + 1)
            (pairedWedge (k := m + 1) (l := n + 1) B f₁ f₂)).curryLeft x = _
        rw [hcurL, lie_pairedWedge x (actModule_bracket_der ρ x) f₁ f₂, curryLeft_pairedWedge,
          map_add, hd_dom, hih1, map_zsmul, hih2, curryLeft_add, LinearMap.add_apply, hsmul_cur,
          curryLeft_domDomCongr_finCongr (show m + 1 + 1 + (n + 1) = m + 1 + (n + 1) + 1 by omega),
          curryLeft_pairedWedge, curryLeft_pairedWedge, curryLeft_d_succ, curryLeft_d_succ,
          pairedWedge_sub_left, pairedWedge_sub_right]
        simp only [domDomCongr_add, domDomCongr_smul, hdom_sub, domDomCongr_finCongr_trans,
          smul_add, smul_sub, smul_smul, finCongr_refl, domDomCongr_refl, pow_succ]
        rw [show (-1 : ℤ) ^ m * -1 * -1 = (-1 : ℤ) ^ m by ring,
          show (-1 : ℤ) ^ m * -1 * ((-1 : ℤ) ^ m * -1) = 1 by
            rw [← sq, mul_pow, ← pow_mul, mul_comm m 2, pow_mul]; simp]
        simp only [mul_neg_one, neg_smul, one_smul]; abel
private lemma ceDiffOfAction_pairedWedge {m n : ℕ}
    (f₁ : g [⋀^Fin m]→ₗ[R] h) (f₂ : g [⋀^Fin n]→ₗ[R] h) :
    ceDiffOfAction ρ (m + n) (pairedWedge (lieBracketBilin R h) f₁ f₂) =
      (pairedWedge (lieBracketBilin R h) (ceDiffOfAction ρ m f₁) f₂).domDomCongr
        (finCongr (show m + 1 + n = m + n + 1 by omega)) +
      (-1 : ℤ) ^ m • pairedWedge (lieBracketBilin R h) f₁ (ceDiffOfAction ρ n f₂) := by
  have hact_pw : ∀ {a b : ℕ} (φ : g [⋀^Fin a]→ₗ[R] h) (ψ : g [⋀^Fin b]→ₗ[R] h),
      actCochainEquiv ρ (a + b) (pairedWedge (lieBracketBilin R h) φ ψ) =
        pairedWedge (lieBracketBilin R (ActModule ρ))
          (actCochainEquiv ρ a φ) (actCochainEquiv ρ b ψ) := fun φ ψ ↦
    compAlternatingMap_pairedWedge (lieBracketBilin R h) (lieBracketBilin R (ActModule ρ))
      (ActModule.equiv ρ).symm.toLinearMap (ActModule.equiv ρ).symm.toLinearMap
      (ActModule.equiv ρ).symm.toLinearMap (fun _ _ ↦ rfl) φ ψ
  have hact_pw2 : actCochainEquiv ρ (m + n + 1)
      (pairedWedge (k := m) (l := n + 1) (lieBracketBilin R h) f₁ (ceDiffOfAction ρ n f₂)) =
      pairedWedge (k := m) (l := n + 1) (lieBracketBilin R (ActModule ρ))
        (actCochainEquiv ρ m f₁) (actCochainEquiv ρ (n + 1) (ceDiffOfAction ρ n f₂)) :=
    hact_pw f₁ (ceDiffOfAction ρ n f₂)
  have hdom : ∀ {a b : ℕ} (hab : a = b) (ω : g [⋀^Fin a]→ₗ[R] h),
      actCochainEquiv ρ b (ω.domDomCongr (finCongr hab)) =
        (actCochainEquiv ρ a ω).domDomCongr (finCongr hab) := fun hab _ ↦ by subst hab; rfl
  apply (actCochainEquiv ρ (m + n + 1)).injective
  rw [actCochainEquiv_ceDiffOfAction, hact_pw, ceDiff_actModule_pairedWedge ρ (m + n) rfl,
    map_add, map_zsmul, hdom, hact_pw (a := m + 1) (b := n), hact_pw2,
    actCochainEquiv_ceDiffOfAction, actCochainEquiv_ceDiffOfAction]

/-- **Alternating Cochain DGLA Theorem**: `(CrossedCochains R g h, cochainBracket, cochainDiff ρ)`
is a differential graded Lie algebra of degree `0` over any commutative ring `R`. -/
theorem isDGLieAlgebra_cochain :
    TauCeti.IsDGLieAlgebra (crossedCochainGrading R g h) 0
      (cochainBracket R g h) (cochainDiff ρ) where
  bracket_mem {p q x y} hx hy := by
    cases p with
    | negSucc _ => obtain rfl : x = 0 := mem_crossedCochainGrading_negSucc_iff.mp hx; simp
    | ofNat m => cases q with
      | negSucc _ => obtain rfl : y = 0 := mem_crossedCochainGrading_negSucc_iff.mp hy; simp
      | ofNat n =>
        obtain ⟨f₁, rfl⟩ := mem_crossedCochainGrading_nat_iff.mp hx
        obtain ⟨f₂, rfl⟩ := mem_crossedCochainGrading_nat_iff.mp hy
        rw [cochainBracket_of_of]; exact of_mem_crossedCochainGrading (m + n) _
  skew {p q x y} hx hy := by
    cases p with
    | negSucc _ => obtain rfl : x = 0 := mem_crossedCochainGrading_negSucc_iff.mp hx; simp
    | ofNat m => cases q with
      | negSucc _ => obtain rfl : y = 0 := mem_crossedCochainGrading_negSucc_iff.mp hy; simp
      | ofNat n =>
        obtain ⟨f₁, rfl⟩ := mem_crossedCochainGrading_nat_iff.mp hx
        obtain ⟨f₂, rfl⟩ := mem_crossedCochainGrading_nat_iff.mp hy
        rw [cochainBracket_of_of, cochainBracket_of_of,
          ← directSum_of_domDomCongr (Nat.add_comm n m)]
        simp only [← DirectSum.lof_eq_of R ℕ (fun k ↦ g [⋀^Fin k]→ₗ[R] h) (m + n),
          ← LinearMap.map_smul_of_tower, ← _root_.map_neg]
        congr 1
        simp only [add_zero, Int.ofNat_eq_natCast, ← Nat.cast_mul, Units.smul_def,
          Int.coe_negOnePow_natCast, cochainBracketDeg_def, LinearMap.smul_apply,
          pairedWedgeBilin_apply, domDomCongr_smul,
          pairedWedge_anticomm_of_skew (B := lieBracketBilin R h) (fun a b ↦ (lie_skew a b).symm),
          pairedWedge_neg_right, pairedWedge_zsmul_right, smul_neg, smul_smul, mul_comm n m,
          mul_comm ((-1 : ℤ) ^ (m * n + 1))]
  jacobi {p q r x y z} hx hy hz := by
    cases p with
    | negSucc _ => obtain rfl : x = 0 := mem_crossedCochainGrading_negSucc_iff.mp hx; simp
    | ofNat m => cases q with
      | negSucc _ => obtain rfl : y = 0 := mem_crossedCochainGrading_negSucc_iff.mp hy; simp
      | ofNat n => cases r with
        | negSucc _ => obtain rfl : z = 0 := mem_crossedCochainGrading_negSucc_iff.mp hz; simp
        | ofNat k =>
          obtain ⟨f₁, rfl⟩ := mem_crossedCochainGrading_nat_iff.mp hx
          obtain ⟨f₂, rfl⟩ := mem_crossedCochainGrading_nat_iff.mp hy
          obtain ⟨f₃, rfl⟩ := mem_crossedCochainGrading_nat_iff.mp hz
          simp only [add_zero, Int.ofNat_eq_natCast, ← Nat.cast_mul, cochainBracket_of_of]
          rw [← directSum_of_domDomCongr (Nat.add_assoc m n k),
            ← directSum_of_domDomCongr (show n + (m + k) = m + (n + k) by omega)]
          simp only [← DirectSum.lof_eq_of R ℕ (fun l ↦ g [⋀^Fin l]→ₗ[R] h) (m + (n + k)),
            ← LinearMap.map_smul_of_tower, ← map_add]
          congr 1
          have hp : ∀ a b : ℕ, (-1 : ℤ) ^ (a + 1) * (-1 : ℤ) ^ (b + 1) = (-1 : ℤ) ^ (a + b) :=
            fun a b ↦ by rw [← pow_add, show a + 1 + (b + 1) = a + b + 2 by ring, pow_add]; simp
          have hs1 : m * (n + k) + n * k = m * n + m * k + n * k := by ring
          have hs2 : (m + n) * k + m * n = m * n + m * k + n * k := by ring
          have hs3 : m * n + (n * (m + k) + m * k) = m * n + m * k + n * k + m * n := by ring
          simp only [cochainBracketDeg_def, LinearMap.smul_apply, pairedWedgeBilin_apply,
            pairedWedge_zsmul_left, pairedWedge_zsmul_right, domDomCongr_smul, Units.smul_def,
            Int.coe_negOnePow_natCast, smul_smul, hp, hs1, hs2, ← pow_add, hs3]
          rw [pairedWedge_lieBracket_jacobi f₁ f₂ f₃, smul_add, smul_smul, ← pow_add]
  map_mem {p x} hx := by
    cases p with
    | negSucc _ => obtain rfl : x = 0 := mem_crossedCochainGrading_negSucc_iff.mp hx; simp
    | ofNat m =>
      obtain ⟨f, rfl⟩ := mem_crossedCochainGrading_nat_iff.mp hx
      rw [cochainDiff_of]; exact of_mem_crossedCochainGrading (m + 1) _
  sq_zero x := by
    induction x using DirectSum.induction_on with
    | zero => simp | add x y hx hy => simp [hx, hy]
    | of m f => simp only [cochainDiff_of, cochainDiffDeg_def, LinearMap.smul_apply,
        LinearMap.map_smul_of_tower, ceDiffOfAction_ceDiffOfAction, smul_zero, _root_.map_zero]
  leibniz {p x} hx y := by
    cases p with
    | negSucc _ => obtain rfl : x = 0 := mem_crossedCochainGrading_negSucc_iff.mp hx; simp
    | ofNat m =>
      obtain ⟨f₁, rfl⟩ := mem_crossedCochainGrading_nat_iff.mp hx
      induction y using DirectSum.induction_on with
      | zero => simp | add y₁ y₂ hy₁ hy₂ => simp only [map_add, smul_add, hy₁, hy₂]; abel
      | of n f₂ =>
        simp only [add_zero, Int.ofNat_eq_natCast, cochainBracket_of_of, cochainDiff_of]
        rw [← directSum_of_domDomCongr (show m + 1 + n = m + n + 1 by omega),
          ← directSum_of_domDomCongr (show m + (n + 1) = m + n + 1 by omega)]
        simp only [← DirectSum.lof_eq_of R ℕ (fun l ↦ g [⋀^Fin l]→ₗ[R] h) (m + n + 1),
          ← LinearMap.map_smul_of_tower, ← map_add]
        congr 1
        have hpow : ∀ k : ℕ, (((k : ℤ) + 1).negOnePow : ℤ) = (-1 : ℤ) ^ (k + 1) := fun k ↦ by
          rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega, Int.coe_negOnePow_natCast]
        have hs1 : m * n + 1 + (m + n + 1) = m + 1 + ((m + 1) * n + 1) := by ring
        have hs2 : m * n + 1 + (m + n + 1 + m) = m + (n + 1 + (m * (n + 1) + 1)) := by ring
        simp only [cochainDiffDeg_def, cochainBracketDeg_def, LinearMap.smul_apply,
          pairedWedgeBilin_apply, Units.smul_def, hpow, Int.coe_negOnePow_natCast, map_zsmul,
          ceDiffOfAction_pairedWedge, domDomCongr_smul, smul_add, smul_smul, ← pow_add, hs1, hs2,
          finCongr_refl, domDomCongr_refl]
variable [Invertible (2 : R)]
/-- **Maurer–Cartan Characterization of Crossed Homomorphisms**: over `[CommRing R]` with
`[Invertible (2 : R)]`, `DirectSum.of _ 1 ω` is Maurer–Cartan iff `oneCochainEquiv R g h ω` is a
crossed homomorphism with respect to `ρ`. -/
theorem isLieMaurerCartan_cochain_iff_isCrossedHom (ω : g [⋀^Fin 1]→ₗ[R] h) :
    IsLieMaurerCartan (crossedCochainGrading R g h) (cochainBracket R g h) (cochainDiff ρ)
        (DirectSum.of (fun k ↦ g [⋀^Fin k]→ₗ[R] h) 1 ω) ↔
      IsCrossedHom ρ (oneCochainEquiv R g h ω) := by
  have hmem : DirectSum.of (fun k ↦ g [⋀^Fin k]→ₗ[R] h) 1 ω ∈ crossedCochainGrading R g h 1 :=
    of_mem_crossedCochainGrading 1 ω
  rw [isLieMaurerCartan_iff, and_iff_right hmem, cochainDiff_of, cochainBracket_of_of]
  change DirectSum.lof R ℕ (fun k ↦ g [⋀^Fin k]→ₗ[R] h) 2 (cochainDiffDeg ρ 1 ω) +
      ⅟(2 : R) • DirectSum.lof R ℕ (fun k ↦ g [⋀^Fin k]→ₗ[R] h) 2
        (cochainBracketDeg R g h 1 1 ω ω) = 0 ↔ _
  rw [← map_smul, ← map_add, DirectSum.lof_eq_of, isCrossedHom_def]
  have hof0 : ∀ φ : g [⋀^Fin 2]→ₗ[R] h,
      DirectSum.of (fun k ↦ g [⋀^Fin k]→ₗ[R] h) 2 φ = 0 ↔ φ = 0 := fun φ ↦
    ⟨fun hφ ↦ by simpa using congrArg (fun x : CrossedCochains R g h ↦ x 2) hφ,
     fun hφ ↦ by rw [hφ, _root_.map_zero]⟩
  have hhalf : ∀ x y : g, ⅟(2 : R) • (⁅ω ![x], ω ![y]⁆ - ⁅ω ![y], ω ![x]⁆) = ⁅ω ![x], ω ![y]⁆ :=
    fun x y ↦ by rw [sub_eq_add_neg, lie_skew (ω ![x]) (ω ![y]), invOf_two_smul_add_self]
  rw [hof0]; refine ⟨fun h0 x y ↦ ?_, fun hH ↦ ?_⟩
  · have hxy := congrArg (fun φ : g [⋀^Fin 2]→ₗ[R] h ↦ φ ![x, y]) h0
    simp only [add_apply, smul_apply, zero_apply, cochainDiffDeg_one_apply,
      cochainBracketDeg_one_one_apply, hhalf] at hxy
    simp only [oneCochainEquiv_apply]; exact eq_of_sub_eq_zero (by rw [← neg_eq_zero.mpr hxy]; abel)
  · ext v; rw [show v = ![v 0, v 1] by ext i; fin_cases i <;> rfl]
    simp only [add_apply, smul_apply, zero_apply, cochainDiffDeg_one_apply,
      cochainBracketDeg_one_one_apply, hhalf]
    have h1 := hH (v 0) (v 1); simp only [oneCochainEquiv_apply] at h1; rw [h1]; abel
/-- `toDegreeOneCochain f` is Maurer–Cartan for `cochainDiff ρ` iff `IsCrossedHom ρ f`. -/
theorem isLieMaurerCartan_toDegreeOneCochain_iff (f : g →ₗ[R] h) :
    IsLieMaurerCartan (crossedCochainGrading R g h) (cochainBracket R g h) (cochainDiff ρ)
        (toDegreeOneCochain f) ↔ IsCrossedHom ρ f := by
  simpa [toDegreeOneCochain_apply] using
    isLieMaurerCartan_cochain_iff_isCrossedHom ρ ((oneCochainEquiv R g h).symm f)
/-- Canonical bijection between Maurer–Cartan elements of `(CrossedCochains R g h, cochainBracket,
cochainDiff ρ)` and bundled crossed homomorphisms `CrossedHom ρ`. -/
def maurerCartanEquivCrossedHom :
    { θ : CrossedCochains R g h //
      IsLieMaurerCartan (crossedCochainGrading R g h) (cochainBracket R g h) (cochainDiff ρ) θ } ≃
      CrossedHom ρ where
  toFun θ := ((isLieMaurerCartan_cochain_iff_isCrossedHom ρ (θ.1 1)).mp
      (of_apply_eq_self_of_mem (k := 1) θ.2.mem_one ▸ θ.2)).toCrossedHom
  invFun H := ⟨toDegreeOneCochain H.toLinearMap,
      (isLieMaurerCartan_toDegreeOneCochain_iff ρ H.toLinearMap).mpr H.isCrossedHom⟩
  left_inv θ := Subtype.ext <| by
    change toDegreeOneCochain (oneCochainEquiv R g h (θ.1 1)) = θ.1
    rw [toDegreeOneCochain_apply, LinearEquiv.symm_apply_apply]
    exact of_apply_eq_self_of_mem (k := 1) θ.2.mem_one
  right_inv H := CrossedHom.ext fun x ↦ by
    change oneCochainEquiv R g h ((toDegreeOneCochain H.toLinearMap) 1) x = H x
    simp [toDegreeOneCochain_apply]
@[simp, grind =] theorem maurerCartanEquivCrossedHom_apply
    (θ : { θ : CrossedCochains R g h //
      IsLieMaurerCartan (crossedCochainGrading R g h) (cochainBracket R g h) (cochainDiff ρ) θ })
    (x : g) : maurerCartanEquivCrossedHom ρ θ x = θ.1 1 ![x] := oneCochainEquiv_apply (θ.1 1) x
@[simp, grind =] theorem maurerCartanEquivCrossedHom_symm_apply_coe (H : CrossedHom ρ) :
    ((maurerCartanEquivCrossedHom ρ).symm H).1 = toDegreeOneCochain H.toLinearMap := rfl
end ActionDiff

/-- Twisting `(CrossedCochains R g h, cochainBracket, cochainDiff ρ)` by `H : CrossedHom ρ`
produces a degree-`0` differential graded Lie algebra. -/
theorem isDGLieAlgebra_cochainTwistedDiff [Invertible (2 : R)]
    {ρ : g →ₗ⁅R⁆ LieDerivation R h h} (H : CrossedHom ρ) :
    TauCeti.IsDGLieAlgebra (crossedCochainGrading R g h) 0 (cochainBracket R g h)
      (dgLieTwistedDiff (cochainBracket R g h) (cochainDiff ρ)
        (toDegreeOneCochain H.toLinearMap)) := by
  have _ := isDGLieAlgebra_cochain ρ
  exact ((isLieMaurerCartan_toDegreeOneCochain_iff ρ H.toLinearMap).mpr
    H.isCrossedHom).isDGLieAlgebra_twistedDiff
/-- **Deformation Control Theorem**: for `H : CrossedHom ρ` and `H' : g →ₗ[R] h`, `H + H'` is a
crossed homomorphism iff `toDegreeOneCochain H'` is Maurer–Cartan for the twisted DGLA `d_H`. -/
theorem isCrossedHom_add_iff_isLieMaurerCartan [Invertible (2 : R)]
    {ρ : g →ₗ⁅R⁆ LieDerivation R h h} (H : CrossedHom ρ) (H' : g →ₗ[R] h) :
    IsCrossedHom ρ (H.toLinearMap + H') ↔
      IsLieMaurerCartan (crossedCochainGrading R g h) (cochainBracket R g h)
        (dgLieTwistedDiff (cochainBracket R g h) (cochainDiff ρ)
          (toDegreeOneCochain H.toLinearMap)) (toDegreeOneCochain H') := by
  have _ := (isDGLieAlgebra_cochain ρ).toIsGradedLieAlgebra
  have h1 := (isLieMaurerCartan_toDegreeOneCochain_iff ρ H.toLinearMap).mpr H.isCrossedHom
  rw [← isLieMaurerCartan_toDegreeOneCochain_iff ρ (H.toLinearMap + H'), map_add]
  exact h1.add_iff (toDegreeOneCochain H')
end CochainDGLA
end LieAlgebra
end Papers.arxiv_1908_02549

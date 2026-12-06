module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debbie Leung, Andreas Winter, Nengkun Yu,
   "LOCC protocols with bounded width per round optimize convex functions", arXiv:1904.10985,
   https://arxiv.org/abs/1904.10985, DOI: https://doi.org/10.1142/S0129055X21500136. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Carathéodory's theorem, barycentre distributions, and Minkowski–Carathéodory

This module establishes the finite-dimensional convex-analytic results used in both compression
methods of Leung, Winter, and Yu (`arXiv:1904.10985`):

- **Lemma 3** (`main.tex:652-657`): Carathéodory's theorem in finite-dimensional real vector spaces,
  affine subspaces, and `ℝ^n` (`caratheodory_finrank`, `caratheodory_affineSubspace`,
  `caratheodory_rn`).
- **Barycentre hull theorems** (`mem_convexHull_of_integral`, `mem_convexHull_of_hasSum`):
  the Bochner integral or convergent countable convex combination of points in a subset `S` of a
  finite-dimensional space lies in `convexHull ℝ S`.
- **Corollary 5** (`main.tex:757-803`): Improved Carathéodory's theorem characterizing the set
  `P(H; v)` of probability distributions with fixed barycentre `v`, in both the finite-index
  setting (`barycentreDistSet`) and the bounded `ℓ¹` setting (`barycentreL1Set`): closedness,
  convexity, and the support cardinality bound `≤ dim + 1` for extreme points.
- **Finite-dimensional Minkowski–Carathéodory theorem** (`convexHull_extremePoints_eq`):
  every compact convex subset of a finite-dimensional real normed space is the convex hull of its
  extreme points.
-/

public section

namespace Papers.arxiv_1904_10985

open scoped BigOperators Topology NNReal ENNReal Pointwise
open Set Finset MeasureTheory

/-! ### 1. Carathéodory's theorem (Lemma 3) -/

section Caratheodory

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Helper: `vectorSpan ℝ (A : Set E) ≤ A.direction` for any affine subspace `A`. -/
private theorem vectorSpan_coe_le_direction (A : AffineSubspace ℝ E) :
    vectorSpan ℝ (A : Set E) ≤ A.direction := by
  rw [vectorSpan_def, Submodule.span_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact AffineSubspace.vsub_mem_direction ha hb

/-- Helper: the direction of `⊤ : AffineSubspace ℝ E` is `⊤ : Submodule ℝ E`. -/
private theorem direction_top_eq_top :
    ((⊤ : AffineSubspace ℝ E).direction) = (⊤ : Submodule ℝ E) := by
  rw [eq_top_iff]
  intro v _
  rw [← AffineSubspace.vadd_mem_iff_mem_direction _ (AffineSubspace.mem_top ℝ E (0 : E))]
  exact AffineSubspace.mem_top ℝ E _

/-- **Lemma 3 (`main.tex:652-657`, Carathéodory's theorem in an affine subspace)**: if `H ⊆ A`
where `A` is an affine subspace with finite-dimensional direction of dimension `d`, then any
`x ∈ convexHull ℝ H` is a convex combination of at most `d + 1` elements of `H`. -/
theorem caratheodory_affineSubspace {H : Set E} {A : AffineSubspace ℝ E}
    [FiniteDimensional ℝ A.direction] (hHA : H ⊆ (A : Set E)) {x : E}
    (hx : x ∈ convexHull ℝ H) :
    ∃ (s : Finset E) (w : E → ℝ),
      (↑s : Set E) ⊆ H ∧
      s.card ≤ Module.finrank ℝ A.direction + 1 ∧
      (∀ y ∈ s, 0 < w y) ∧
      ∑ y ∈ s, w y = 1 ∧
      ∑ y ∈ s, w y • y = x := by
  classical
  rw [convexHull_eq_union] at hx
  simp only [Set.mem_iUnion, exists_prop] at hx
  obtain ⟨t, htH, htAff, hxt⟩ := hx
  rw [Finset.convexHull_eq] at hxt
  obtain ⟨w, hw0, hw1, hwx⟩ := hxt
  let s : Finset E := t.filter fun y => w y ≠ 0
  have hs_sub_t : s ⊆ t := Finset.filter_subset _ t
  have hs_sub_H : (↑s : Set E) ⊆ H := (Finset.coe_subset.mpr hs_sub_t).trans htH
  have hs_aff : AffineIndependent ℝ ((↑) : s → E) :=
    htAff.comp_embedding ⟨Set.inclusion (Finset.coe_subset.mpr hs_sub_t),
      Set.inclusion_injective _⟩
  have hcard : s.card ≤ Module.finrank ℝ A.direction + 1 := by
    by_cases hne : s.Nonempty
    · have : Nonempty s := hne.to_subtype
      have hspan : vectorSpan ℝ (Set.range ((↑) : s → E)) ≤ A.direction := by
        rw [Subtype.range_coe_subtype]
        have hsub : (↑s : Set E) ⊆ (A : Set E) := hs_sub_H.trans hHA
        exact (vectorSpan_mono ℝ hsub).trans (vectorSpan_coe_le_direction A)
      have h1 := hs_aff.finrank_vectorSpan_add_one
      have h2 := Submodule.finrank_mono hspan
      have h3 : Fintype.card s = s.card := Fintype.card_coe s
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  refine ⟨s, w, hs_sub_H, hcard, ?_, ?_, ?_⟩
  · intro y hy
    have hyt : y ∈ t := (Finset.mem_filter.mp hy).1
    have hne : w y ≠ 0 := (Finset.mem_filter.mp hy).2
    exact lt_of_le_of_ne (hw0 y hyt) (Ne.symm hne)
  · rw [Finset.sum_filter_ne_zero]
    exact hw1
  · rw [Finset.centerMass_eq_of_sum_1 _ id hw1] at hwx
    rw [← hwx]
    exact Finset.sum_filter_of_ne fun y _ hy => by
      intro h0
      exact hy (by rw [h0, zero_smul])

/-- **Lemma 3 (`main.tex:652-657`, Carathéodory's theorem in a finite-dimensional real vector
space)**: any `x ∈ convexHull ℝ H` is a strictly positive convex combination of at most
`Module.finrank ℝ E + 1` elements of `H`. -/
theorem caratheodory_finrank [FiniteDimensional ℝ E] {H : Set E} {x : E}
    (hx : x ∈ convexHull ℝ H) :
    ∃ (s : Finset E) (w : E → ℝ),
      (↑s : Set E) ⊆ H ∧
      s.card ≤ Module.finrank ℝ E + 1 ∧
      (∀ y ∈ s, 0 < w y) ∧
      ∑ y ∈ s, w y = 1 ∧
      ∑ y ∈ s, w y • y = x := by
  have htop : H ⊆ ((⊤ : AffineSubspace ℝ E) : Set E) := fun _ _ => trivial
  obtain ⟨s, w, hsH, hcard, hwpos, hw1, hwx⟩ := caratheodory_affineSubspace htop hx
  refine ⟨s, w, hsH, ?_, hwpos, hw1, hwx⟩
  rwa [direction_top_eq_top, finrank_top] at hcard

/-- **Lemma 3 (`main.tex:652-657`, Carathéodory's Theorem in `ℝ^n`)**: for `H ⊆ (Fin n → ℝ)` and
`x ∈ convexHull ℝ H`, `x` is a convex combination of at most `n + 1` elements of `H`. -/
theorem caratheodory_rn {n : ℕ} {H : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hx : x ∈ convexHull ℝ H) :
    ∃ (s : Finset (Fin n → ℝ)) (w : (Fin n → ℝ) → ℝ),
      (↑s : Set (Fin n → ℝ)) ⊆ H ∧
      s.card ≤ n + 1 ∧
      (∀ y ∈ s, 0 < w y) ∧
      ∑ y ∈ s, w y = 1 ∧
      ∑ y ∈ s, w y • y = x := by
  obtain ⟨s, w, hsH, hcard, hwpos, hw1, hwx⟩ := caratheodory_finrank hx
  refine ⟨s, w, hsH, ?_, hwpos, hw1, hwx⟩
  simpa only [Module.finrank_pi, Fintype.card_fin] using hcard

end Caratheodory

/-! ### 2. Finite-dimensional barycentre theorems -/

section BarycentreHull

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- If `S ⊆ E` contains `0` and `V = Submodule.span ℝ S`, then the preimage of `convexHull ℝ S`
in `V` has nonempty interior in `V`. -/
private theorem nonempty_interior_convexHull_in_span {S : Set E} (h0 : (0 : E) ∈ S) :
    (interior ((((↑) : Submodule.span ℝ S → E) ⁻¹' convexHull ℝ S))).Nonempty := by
  classical
  let V := Submodule.span ℝ S
  let C : Set V := ((↑) : V → E) ⁻¹' convexHull ℝ S
  have hgen : Submodule.span ℝ ((((↑) : V → E) ⁻¹' S)) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : (v : E) ∈ Submodule.span ℝ S := v.2
    refine Submodule.span_induction (p := fun y hy => (⟨y, hy⟩ : V) ∈
        Submodule.span ℝ (((↑) : V → E) ⁻¹' S)) ?_ ?_ ?_ ?_ hv
    · intro x hx
      exact Submodule.subset_span hx
    · exact Submodule.zero_mem _
    · intro x y hx hy hxv hyv
      exact Submodule.add_mem _ hxv hyv
    · intro a x hx hxv
      exact Submodule.smul_mem _ a hxv
  obtain ⟨I, hIS, hSpanEq, hLinInd⟩ := exists_linearIndependent ℝ ((((↑) : V → E) ⁻¹' S))
  have hSpanI : Submodule.span ℝ (Set.range ((↑) : I → V)) = ⊤ := by
    rw [Subtype.range_coe_subtype]
    exact hSpanEq.trans hgen
  let b : Module.Basis I ℝ V := Module.Basis.mk hLinInd (le_of_eq hSpanI.symm)
  have hIfin : Finite I := hLinInd.finite
  have : Fintype I := Fintype.ofFinite I
  let d : ℕ := Fintype.card I
  let U : Set V := {v : V | (∀ i : I, 0 < b.repr v i) ∧ ∑ i : I, b.repr v i < 1}
  have hrepr_cont : ∀ i : I, Continuous (fun v : V => b.repr v i) := fun i =>
    ((Finsupp.lapply i).comp b.repr.toLinearMap).continuous_of_finiteDimensional
  have hU_open : IsOpen U := by
    have h1 : IsOpen {v : V | ∀ i : I, 0 < b.repr v i} := by
      have : {v : V | ∀ i : I, 0 < b.repr v i} = ⋂ i : I, {v : V | 0 < b.repr v i} := by
        ext v; simp
      rw [this]
      exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (hrepr_cont i)
    have h2 : IsOpen {v : V | ∑ i : I, b.repr v i < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    exact h1.inter h2
  have hU_sub : U ⊆ C := by
    intro v hv
    change (v : E) ∈ convexHull ℝ S
    have hrepr_eq : ∑ i : I, b.repr v i • (i.1 : E) = (v : E) := by
      have hsum := b.sum_repr v
      have hcoe := congrArg ((↑) : V → E) hsum
      simp only [Submodule.coe_sum, SetLike.val_smul, b, Module.Basis.mk_apply] at hcoe
      exact hcoe
    let w0 : ℝ := 1 - ∑ i : I, b.repr v i
    have hw0_pos : 0 < w0 := sub_pos.mpr hv.2
    let f : Option I → E := Option.elim' 0 (fun i => (i.1 : E))
    let w : Option I → ℝ := Option.elim' w0 (fun i => b.repr v i)
    have hw_nonneg : ∀ j ∈ (Finset.univ : Finset (Option I)), 0 ≤ w j := by
      intro j _
      cases j with
      | none => exact hw0_pos.le
      | some i => exact (hv.1 i).le
    have hw_sum : ∑ j : Option I, w j = 1 := by
      rw [Fintype.sum_option]
      simp only [w, Option.elim'_none, Option.elim'_some, w0]
      ring
    have hf_mem : ∀ j ∈ (Finset.univ : Finset (Option I)), f j ∈ S := by
      intro j _
      cases j with
      | none => exact h0
      | some i => exact hIS i.2
    have hv_eq : ∑ j : Option I, w j • f j = (v : E) := by
      rw [Fintype.sum_option]
      simp only [w, f, Option.elim'_none, Option.elim'_some, smul_zero, zero_add]
      exact hrepr_eq
    rw [← hv_eq]
    exact (convex_convexHull ℝ S).sum_mem hw_nonneg hw_sum fun j hj =>
      subset_convexHull ℝ S (hf_mem j hj)
  let v0 : V := ∑ i : I, ((1 : ℝ) / (d + 1 : ℝ)) • b i
  have hv0_mem : v0 ∈ U := by
    have hpos : (0 : ℝ) < (d + 1 : ℝ) := by positivity
    have hcoord : ∀ i : I, b.repr v0 i = 1 / (d + 1 : ℝ) := by
      intro i
      change (Finsupp.lapply (R := ℝ) i) (b.repr v0) = 1 / (d + 1 : ℝ)
      simp only [v0, map_sum, map_smul, Finsupp.lapply_apply, b.repr_self, Finsupp.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine ⟨fun i => by rw [hcoord i]; positivity, ?_⟩
    simp only [hcoord, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change (d : ℝ) * (1 / ((d : ℝ) + 1)) < 1
    rw [mul_one_div, div_lt_one hpos]
    linarith
  exact ⟨v0, interior_maximal hU_sub hU_open hv0_mem⟩

/-- Helper: `HasSum (fun i => ENNReal.ofReal (f i)) (ENNReal.ofReal s)` for nonnegative `f`. -/
private theorem hasSum_ennreal_ofReal {ι : Type*} {f : ι → ℝ} {s : ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hfs : HasSum f s) :
    HasSum (fun i => ENNReal.ofReal (f i)) (ENNReal.ofReal s) := by
  have ht : Filter.Tendsto (fun t : Finset ι => ENNReal.ofReal (∑ i ∈ t, f i))
      Filter.atTop (𝓝 (ENNReal.ofReal s)) :=
    (ENNReal.continuous_ofReal.tendsto s).comp hfs
  refine ht.congr fun t => ?_
  exact ENNReal.ofReal_sum_of_nonneg fun i _ => hf0 i

/-- **Measure-theoretic barycentre hull theorem**: if `X : Ω → E` is an integrable function on a
probability space `(Ω, μ)` into a finite-dimensional real normed space `E` with `X ω ∈ S` almost
everywhere, then `∫ ω, X ω ∂μ ∈ convexHull ℝ S`. -/
theorem mem_convexHull_of_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Set E} {X : Ω → E} (hX : Integrable X μ)
    (hmem : ∀ᵐ ω ∂μ, X ω ∈ S) :
    ∫ ω, X ω ∂μ ∈ convexHull ℝ S := by
  suffices h : ∀ (n : ℕ) (T : Set E) (Y : Ω → E),
      Module.finrank ℝ (vectorSpan ℝ T) ≤ n →
      Integrable Y μ →
      (∀ᵐ ω ∂μ, Y ω ∈ T) →
      ∫ ω, Y ω ∂μ ∈ convexHull ℝ T by
    exact h (Module.finrank ℝ (vectorSpan ℝ S)) S X le_rfl hX hmem
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro T Y hdim hY hYmem
    have hTne : T.Nonempty := by
      obtain ⟨ω, hω⟩ := hYmem.exists
      exact ⟨Y ω, hω⟩
    obtain ⟨t0, ht0⟩ := hTne
    let T' : Set E := (fun y => y - t0) '' T
    let Y' : Ω → E := fun ω => Y ω - t0
    have h0T' : (0 : E) ∈ T' := ⟨t0, ht0, sub_self t0⟩
    have hY'_int : Integrable Y' μ := hY.sub (integrable_const t0)
    have hY'_mem : ∀ᵐ ω ∂μ, Y' ω ∈ T' := hYmem.mono fun ω hω => ⟨Y ω, hω, rfl⟩
    have hIntY' : ∫ ω, Y' ω ∂μ = (∫ ω, Y ω ∂μ) - t0 := by
      rw [integral_sub hY (integrable_const t0), integral_const, probReal_univ, one_smul]
    suffices h' : ∫ ω, Y' ω ∂μ ∈ convexHull ℝ T' by
      let φ : E →ᵃ[ℝ] E := AffineMap.id ℝ E - AffineMap.const ℝ E t0
      have hφ_apply : ∀ y, φ y = y - t0 := fun _ => rfl
      have htr : convexHull ℝ T' = (fun y => y - t0) '' convexHull ℝ T := by
        simpa only [T', hφ_apply] using (AffineMap.image_convexHull φ T).symm
      rw [htr, hIntY'] at h'
      obtain ⟨z, hz, hzeq⟩ := h'
      have : ∫ ω, Y ω ∂μ = z := sub_left_inj.mp hzeq.symm
      rwa [this]
    let V : Submodule ℝ E := Submodule.span ℝ T'
    have hV_eq_vspan : V = vectorSpan ℝ T := by
      have hT'eq : T' = (-t0) +ᵥ T := by
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨z, hz, by simp [vadd_eq_add, sub_eq_add_neg, add_comm]⟩
        · rintro ⟨z, hz, rfl⟩
          exact ⟨z, hz, by simp [vadd_eq_add, sub_eq_add_neg, add_comm]⟩
      have hv1 : vectorSpan ℝ T = vectorSpan ℝ T' := by
        rw [hT'eq, vectorSpan_vadd]
      rw [hv1]
      apply le_antisymm
      · rw [Submodule.span_le]
        intro y hy
        change y ∈ vectorSpan ℝ T'
        simpa only [vsub_eq_sub, sub_zero] using vsub_mem_vectorSpan ℝ hy h0T'
      · rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact Submodule.sub_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)
    have hV_dim : Module.finrank ℝ V ≤ n := hV_eq_vspan ▸ hdim
    have hxV : ∫ ω, Y' ω ∂μ ∈ V :=
      V.convex.integral_mem V.isClosed_of_finiteDimensional
        (hY'_mem.mono fun ω hω => Submodule.subset_span hω) hY'_int
    by_contra hxnot
    let C : Set V := ((↑) : V → E) ⁻¹' convexHull ℝ T'
    have hC_conv : Convex ℝ C := (convex_convexHull ℝ T').linear_preimage V.subtype
    have hC_int : (interior C).Nonempty := nonempty_interior_convexHull_in_span h0T'
    let xV : V := ⟨∫ ω, Y' ω ∂μ, hxV⟩
    have hxV_not : xV ∉ interior C := fun h => by
      have hmemC : xV ∈ C := interior_subset h
      exact hxnot hmemC
    obtain ⟨f, hf_ne, hf_le⟩ :=
      geometric_hahn_banach_of_nonempty_interior_point hC_conv hxV_not hC_int
    obtain ⟨F, hFV, _⟩ := exists_extension_norm_eq V f
    have hF_le : ∀ y ∈ T', F y ≤ F (∫ ω, Y' ω ∂μ) := fun y hy => by
      have h1 : F y = f ⟨y, Submodule.subset_span hy⟩ := hFV ⟨y, Submodule.subset_span hy⟩
      have h2 : F (∫ ω, Y' ω ∂μ) = f xV := hFV xV
      rw [h1, h2]
      exact hf_le ⟨y, Submodule.subset_span hy⟩ (subset_convexHull ℝ T' hy)
    have hdiff_nonneg : ∀ᵐ ω ∂μ, 0 ≤ F (∫ ω', Y' ω' ∂μ) - F (Y' ω) :=
      hY'_mem.mono fun ω hω => sub_nonneg.mpr (hF_le (Y' ω) hω)
    have hdiff_int : Integrable (fun ω => F (∫ ω', Y' ω' ∂μ) - F (Y' ω)) μ :=
      (integrable_const _).sub (F.integrable_comp hY'_int)
    have hdiff_integral : ∫ ω, (F (∫ ω', Y' ω' ∂μ) - F (Y' ω)) ∂μ = 0 := by
      rw [integral_sub (integrable_const _) (F.integrable_comp hY'_int),
        integral_const, probReal_univ, one_smul, F.integral_comp_comm hY'_int, sub_self]
    have hdiff_ae : (fun ω => F (∫ ω', Y' ω' ∂μ) - F (Y' ω)) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg hdiff_int).mp hdiff_integral
    let T'' : Set E := {y ∈ T' | F y = F (∫ ω', Y' ω' ∂μ)}
    have hY'_mem'' : ∀ᵐ ω ∂μ, Y' ω ∈ T'' := by
      filter_upwards [hY'_mem, hdiff_ae] with ω hω heq
      exact ⟨hω, (sub_eq_zero.mp heq).symm⟩
    have hsub_V : vectorSpan ℝ T'' ≤ V := by
      have : vectorSpan ℝ T'' ≤ vectorSpan ℝ T' := vectorSpan_mono ℝ (fun _ h => h.1)
      refine this.trans ?_
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)
    have hlt_V : vectorSpan ℝ T'' < V := by
      refine lt_of_le_of_ne hsub_V ?_
      intro heq
      have hF_zero_vspan : ∀ v ∈ vectorSpan ℝ T'', F v = 0 := by
        intro v hv
        rw [vectorSpan_def] at hv
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
        · rintro _ ⟨a, ha, b, hb, rfl⟩
          dsimp only
          rw [vsub_eq_sub, map_sub, ha.2, hb.2, sub_self]
        · exact map_zero F
        · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
        · intro c x _ hx; rw [map_smul, hx, smul_zero]
      apply hf_ne
      ext v
      have hv : (v : E) ∈ vectorSpan ℝ T'' := heq.symm ▸ v.2
      rw [← hFV v, hF_zero_vspan (v : E) hv, zero_apply]
    have hdim'' : Module.finrank ℝ (vectorSpan ℝ T'') < n :=
      lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt hlt_V) hV_dim
    have hres := ih (Module.finrank ℝ (vectorSpan ℝ T'')) hdim'' T'' Y' le_rfl hY'_int hY'_mem''
    exact hxnot (convexHull_mono (Set.sep_subset T' _) hres)

/-- **Countable barycentre hull theorem**: if `p : ι → ℝ` is a probability distribution
(`0 ≤ p i`, `HasSum p 1`) and `HasSum (fun i => p i • v i) x` in a finite-dimensional real normed
space `E`, then `x ∈ convexHull ℝ {v i | p i ≠ 0}`. -/
theorem mem_convexHull_of_hasSum {ι : Type*} {v : ι → E} {p : ι → ℝ} {x : E}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : HasSum p 1) (hxv : HasSum (fun i => p i • v i) x) :
    x ∈ convexHull ℝ {y : E | ∃ i, p i ≠ 0 ∧ v i = y} := by
  classical
  have hsupp_cnt : (Function.support p).Countable := hp1.summable.countable_support
  let α := Function.support p
  have : Countable α := hsupp_cnt.to_subtype
  let _ : MeasurableSpace α := ⊤
  let μ' : Measure α := Measure.sum fun i : α => ENNReal.ofReal (p i.1) • Measure.dirac i
  have hp1_sub : HasSum (fun i : α => p i.1) 1 := by
    change HasSum (p ∘ ((↑) : α → ι)) 1
    rw [hasSum_subtype_iff_of_support_subset (fun i hi => hi)]
    exact hp1
  have hμ'_univ : μ' Set.univ = 1 := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    have hsumE : HasSum (fun i : α => ENNReal.ofReal (p i.1)) (ENNReal.ofReal 1) :=
      hasSum_ennreal_ofReal (fun i => hp0 i.1) hp1_sub
    rw [hsumE.tsum_eq, ENNReal.ofReal_one]
  have : IsProbabilityMeasure μ' := ⟨hμ'_univ⟩
  have hxv_sub : HasSum (fun i : α => p i.1 • v i.1) x := by
    change HasSum ((fun i => p i • v i) ∘ ((↑) : α → ι)) x
    rw [hasSum_subtype_iff_of_support_subset]
    · exact hxv
    · intro i hi
      simp only [Function.mem_support, ne_eq] at hi ⊢
      intro hp0'
      exact hi (by rw [hp0', zero_smul])
  have hnorm_sum : Summable (fun i : α => p i.1 * ‖v i.1‖) := by
    have hs : Summable (fun i : α => ‖p i.1 • v i.1‖) := hxv_sub.summable.norm
    refine hs.congr fun i => ?_
    rw [norm_smul, Real.norm_of_nonneg (hp0 i.1)]
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hmeas_E : Measurable (fun i : α => v i.1) := fun _ _ => trivial
  have hmeas_enn : ∀ g : α → ℝ≥0∞, Measurable g := fun _ _ _ => trivial
  have hint : Integrable (fun i : α => v i.1) μ' := by
    refine ⟨hmeas_E.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, lintegral_sum_measure]
    have hterm : ∀ i : α, ∫⁻ j, ‖v j.1‖ₑ ∂(ENNReal.ofReal (p i.1) • Measure.dirac i) =
        ENNReal.ofReal (p i.1 * ‖v i.1‖) := fun i => by
      rw [lintegral_smul_measure, lintegral_dirac' _ (hmeas_enn _), smul_eq_mul,
        ENNReal.ofReal_mul (hp0 i.1), ofReal_norm]
    simp_rw [hterm]
    rw [(hasSum_ennreal_ofReal (fun i : α => mul_nonneg (hp0 i.1) (norm_nonneg _))
      hnorm_sum.hasSum).tsum_eq]
    exact ENNReal.ofReal_lt_top
  have hint_eq : ∫ i : α, v i.1 ∂μ' = x := by
    have hsum_dirac : μ' = Measure.sum (fun i : α => ENNReal.ofReal (p i.1) • Measure.dirac i) :=
      rfl
    have heq_f : ∀ f : StrongDual ℝ E, f (∫ i : α, v i.1 ∂μ') = f x := by
      intro f
      rw [← f.integral_comp_comm hint]
      have hfi : Integrable (fun i : α => f (v i.1)) μ' := f.integrable_comp hint
      have hpos : ∫⁻ i : α, ENNReal.ofReal (f (v i.1)) ∂μ' =
          ∑' i : α, ENNReal.ofReal (p i.1 * max (f (v i.1)) 0) := by
        rw [hsum_dirac, lintegral_sum_measure]
        refine tsum_congr fun i => ?_
        rw [lintegral_smul_measure, lintegral_dirac' _ (hmeas_enn _), smul_eq_mul,
          ← ENNReal.ofReal_mul (hp0 i.1)]
        by_cases hfv : 0 ≤ f (v i.1)
        · rw [max_eq_left hfv]
        · push Not at hfv
          have hle : p i.1 * f (v i.1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hp0 i.1) hfv.le
          rw [max_eq_right hfv.le, mul_zero, ENNReal.ofReal_of_nonpos hle, ENNReal.ofReal_zero]
      have hneg : ∫⁻ i : α, ENNReal.ofReal (-f (v i.1)) ∂μ' =
          ∑' i : α, ENNReal.ofReal (p i.1 * max (-f (v i.1)) 0) := by
        rw [hsum_dirac, lintegral_sum_measure]
        refine tsum_congr fun i => ?_
        rw [lintegral_smul_measure, lintegral_dirac' _ (hmeas_enn _), smul_eq_mul,
          ← ENNReal.ofReal_mul (hp0 i.1)]
        by_cases hfv : 0 ≤ -f (v i.1)
        · rw [max_eq_left hfv]
        · push Not at hfv
          have hle : p i.1 * (-f (v i.1)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hp0 i.1) hfv.le
          rw [max_eq_right hfv.le, mul_zero, ENNReal.ofReal_of_nonpos hle, ENNReal.ofReal_zero]
      have hsum_pos : Summable (fun i : α => p i.1 * max (f (v i.1)) 0) := by
        refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hp0 i.1) (le_max_right _ _))
          (fun i => ?_) (hnorm_sum.mul_left ‖f‖)
        have h1 : max (f (v i.1)) 0 ≤ ‖f‖ * ‖v i.1‖ :=
          max_le ((le_abs_self _).trans (f.le_opNorm (v i.1))) (by positivity)
        calc p i.1 * max (f (v i.1)) 0 ≤ p i.1 * (‖f‖ * ‖v i.1‖) :=
              mul_le_mul_of_nonneg_left h1 (hp0 i.1)
          _ = ‖f‖ * (p i.1 * ‖v i.1‖) := by ring
      have hsum_neg : Summable (fun i : α => p i.1 * max (-f (v i.1)) 0) := by
        refine Summable.of_nonneg_of_le (fun i => mul_nonneg (hp0 i.1) (le_max_right _ _))
          (fun i => ?_) (hnorm_sum.mul_left ‖f‖)
        have h1 : max (-f (v i.1)) 0 ≤ ‖f‖ * ‖v i.1‖ :=
          max_le ((neg_le_abs _).trans (f.le_opNorm (v i.1))) (by positivity)
        calc p i.1 * max (-f (v i.1)) 0 ≤ p i.1 * (‖f‖ * ‖v i.1‖) :=
              mul_le_mul_of_nonneg_left h1 (hp0 i.1)
          _ = ‖f‖ * (p i.1 * ‖v i.1‖) := by ring
      have hnn_pos : 0 ≤ ∑' i : α, p i.1 * max (f (v i.1)) 0 :=
        tsum_nonneg fun i => mul_nonneg (hp0 i.1) (le_max_right _ _)
      have hnn_neg : 0 ≤ ∑' i : α, p i.1 * max (-f (v i.1)) 0 :=
        tsum_nonneg fun i => mul_nonneg (hp0 i.1) (le_max_right _ _)
      rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hfi, hpos, hneg,
        (hasSum_ennreal_ofReal (fun i : α => mul_nonneg (hp0 i.1) (le_max_right _ _))
          hsum_pos.hasSum).tsum_eq,
        (hasSum_ennreal_ofReal (fun i : α => mul_nonneg (hp0 i.1) (le_max_right _ _))
          hsum_neg.hasSum).tsum_eq,
        ENNReal.toReal_ofReal hnn_pos, ENNReal.toReal_ofReal hnn_neg,
        ← hsum_pos.tsum_sub hsum_neg]
      have hf_hasSum : HasSum (fun i : α => p i.1 * f (v i.1)) (f x) :=
        (hxv_sub.map f.toLinearMap f.continuous).congr_fun fun i => by
          simp only [Function.comp_apply, ContinuousLinearMap.coe_coe, map_smul, smul_eq_mul]
      rw [← hf_hasSum.tsum_eq]
      refine tsum_congr fun i => ?_
      have : max (f (v i.1)) 0 - max (-f (v i.1)) 0 = f (v i.1) := by
        by_cases h : 0 ≤ f (v i.1)
        · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
        · push Not at h
          rw [max_eq_right h.le, max_eq_left (by linarith), zero_sub, neg_neg]
      rw [← mul_sub, this]
    by_contra hne
    obtain ⟨f, hlt⟩ := geometric_hahn_banach_point_point hne
    linarith [heq_f f]
  rw [← hint_eq]
  exact mem_convexHull_of_integral hint (Filter.Eventually.of_forall fun i => ⟨i.1, i.2, rfl⟩)

end BarycentreHull

/-! ### 3. Improved Carathéodory's theorem (Corollary 5) -/

section ImprovedCaratheodory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set `P(H; v)` of finite probability distributions `p : ι → ℝ` on an indexed family
`v : ι → E` with barycentre `x`: `∀ i, 0 ≤ p i`, `∑ i, p i = 1`, and `∑ i, p i • v i = x`. -/
def barycentreDistSet {ι : Type*} [Fintype ι] (v : ι → E) (x : E) : Set (ι → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∑ i, p i • v i = x}

theorem mem_barycentreDistSet_iff {ι : Type*} [Fintype ι] {v : ι → E} {x : E} {p : ι → ℝ} :
    p ∈ barycentreDistSet v x ↔ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∑ i, p i • v i = x :=
  Iff.rfl

/-- `P(H; v)` is closed (finite-index case of Corollary 5, `main.tex:757-803`). -/
theorem isClosed_barycentreDistSet {ι : Type*} [Fintype ι] (v : ι → E) (x : E) :
    IsClosed (barycentreDistSet v x) := by
  have h1 : IsClosed {p : ι → ℝ | ∀ i, 0 ≤ p i} := by
    have : {p : ι → ℝ | ∀ i, 0 ≤ p i} = ⋂ i : ι, {p : ι → ℝ | 0 ≤ p i} := by ext p; simp
    rw [this]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {p : ι → ℝ | ∑ i : ι, p i = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have h3 : IsClosed {p : ι → ℝ | ∑ i : ι, p i • v i = x} :=
    isClosed_eq (by fun_prop) continuous_const
  exact h1.inter (h2.inter h3)

/-- `P(H; v)` is compact for a finite index set `ι`. -/
theorem isCompact_barycentreDistSet {ι : Type*} [Fintype ι] (v : ι → E) (x : E) :
    IsCompact (barycentreDistSet v x) := by
  refine (isCompact_univ_pi fun _ : ι => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_barycentreDistSet v x) fun p hp i _ => ?_
  refine ⟨hp.1 i, ?_⟩
  calc p i ≤ ∑ j, p j := Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
    _ = 1 := hp.2.1

/-- `P(H; v)` is convex (finite-index case of Corollary 5, `main.tex:757-803`). -/
theorem convex_barycentreDistSet {ι : Type*} [Fintype ι] (v : ι → E) (x : E) :
    Convex ℝ (barycentreDistSet v x) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)), ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hp.2.1, hq.2.1, mul_one, hab]
  · calc ∑ i, (a • p + b • q) i • v i
        = ∑ i, (a • (p i • v i) + b • (q i • v i)) := Finset.sum_congr rfl fun i _ => by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul]
      _ = a • (∑ i, p i • v i) + b • (∑ i, q i • v i) := by
            rw [Finset.sum_add_distrib, Finset.smul_sum, Finset.smul_sum]
      _ = (a + b) • x := by rw [hp.2.2, hq.2.2, add_smul]
      _ = x := by rw [hab, one_smul]

/-- **Corollary 5 (`main.tex:757-803`, Improved Carathéodory's Theorem — affine-subspace form)**:
if `v i ∈ A` for an affine subspace `A` of finite dimension `d`, then every extreme point `q` of
`barycentreDistSet v x` has support cardinality at most `d + 1`. -/
theorem card_support_le_of_mem_extremePoints_barycentreDistSet_affineSubspace
    {ι : Type*} [Fintype ι] {v : ι → E} {A : AffineSubspace ℝ E}
    [FiniteDimensional ℝ A.direction] (hvA : ∀ i, v i ∈ A) {x : E} {q : ι → ℝ}
    (hq : q ∈ (barycentreDistSet v x).extremePoints ℝ) :
    (Finset.univ.filter fun i => q i ≠ 0).card ≤ Module.finrank ℝ A.direction + 1 := by
  classical
  let S : Finset ι := Finset.univ.filter fun i => q i ≠ 0
  by_contra hgt
  push Not at hgt
  have hq_mem : q ∈ barycentreDistSet v x := hq.1
  have hq_pos : ∀ i ∈ S, 0 < q i := fun i hi =>
    lt_of_le_of_ne (hq_mem.1 i) (Ne.symm (Finset.mem_filter.mp hi).2)
  have hx_hull : x ∈ convexHull ℝ (v '' (S : Set ι)) := by
    have hsum1 : ∑ i ∈ S, q i = 1 := by
      rw [← hq_mem.2.1]
      exact Finset.sum_filter_ne_zero _
    have hsumx : ∑ i ∈ S, q i • v i = x := by
      rw [← hq_mem.2.2]
      exact Finset.sum_filter_of_ne fun i _ hi h0 => hi (by rw [h0, zero_smul])
    rw [← hsumx]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hq_mem.1 i) hsum1
      fun i hi => subset_convexHull ℝ _ ⟨i, hi, rfl⟩
  have hsubA : v '' (S : Set ι) ⊆ (A : Set E) := by
    rintro _ ⟨i, _, rfl⟩; exact hvA i
  obtain ⟨T, w, hTsub, hTcard, hwpos, hw1, hwx⟩ := caratheodory_affineSubspace hsubA hx_hull
  have hpre : ∀ y ∈ T, ∃ i ∈ S, v i = y := fun y hy => hTsub hy
  let idx : T → ι := fun y => (hpre y.1 y.2).choose
  have hidx_mem : ∀ y : T, idx y ∈ S := fun y => (hpre y.1 y.2).choose_spec.1
  have hidx_eq : ∀ y : T, v (idx y) = y.1 := fun y => (hpre y.1 y.2).choose_spec.2
  have hidx_inj : Function.Injective idx := fun y₁ y₂ heq => by
    apply Subtype.ext
    rw [← hidx_eq y₁, ← hidx_eq y₂, heq]
  let r : ι → ℝ := fun i =>
    if h : ∃ y : T, idx y = i then w h.choose.1 else 0
  have hr_nonneg : ∀ i, 0 ≤ r i := by
    intro i; dsimp only [r]
    split_ifs with h
    · exact (hwpos _ h.choose.2).le
    · exact le_rfl
  have hr_zero_outside : ∀ i, i ∉ Finset.univ.image idx → r i = 0 := by
    intro i hi
    simp only [r, Finset.mem_image, Finset.mem_univ, true_and] at hi ⊢
    simp [hi]
  have hr_at_idx : ∀ y : T, r (idx y) = w y.1 := by
    intro y
    have h : ∃ y' : T, idx y' = idx y := ⟨y, rfl⟩
    have hc : h.choose = y := hidx_inj h.choose_spec
    simp only [r, h, ↓reduceDIte, hc]
  have hr_sum1 : ∑ i : ι, r i = 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image idx))
      (fun i _ hi => hr_zero_outside i hi), Finset.sum_image (fun a _ b _ h => hidx_inj h)]
    simp_rw [hr_at_idx]
    rw [Finset.sum_coe_sort T w]
    exact hw1
  have hr_sumx : ∑ i : ι, r i • v i = x := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image idx))
      (fun i _ hi => by rw [hr_zero_outside i hi, zero_smul]),
      Finset.sum_image (fun a _ b _ h => hidx_inj h)]
    simp_rw [hr_at_idx, hidx_eq]
    rw [Finset.sum_coe_sort T (fun y => w y • y)]
    exact hwx
  have hr_mem : r ∈ barycentreDistSet v x := ⟨hr_nonneg, hr_sum1, hr_sumx⟩
  have hr_ne_q : r ≠ q := by
    intro heq
    have hsub : S ⊆ Finset.univ.image idx := by
      intro i hi
      by_contra hni
      have h0 : r i = 0 := hr_zero_outside i hni
      rw [heq] at h0
      exact (Finset.mem_filter.mp hi).2 h0
    have hle1 : S.card ≤ (Finset.univ.image idx).card := Finset.card_le_card hsub
    have hle2 : (Finset.univ.image idx).card ≤ T.card := by
      rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_coe]
    have hSlt : Module.finrank ℝ A.direction + 1 < S.card := hgt
    omega
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by
    have hSlt : Module.finrank ℝ A.direction + 1 < S.card := hgt
    omega)
  let m : ℝ := min 1 (S.inf' hS_ne fun i => q i / (r i + 1))
  let t : ℝ := (1 / 2) * m
  have hmin_pos : 0 < S.inf' hS_ne fun i => q i / (r i + 1) := by
    rw [Finset.lt_inf'_iff]
    intro i hi
    exact div_pos (hq_pos i hi) (by linarith [hr_nonneg i])
  have hm_pos : 0 < m := lt_min zero_lt_one hmin_pos
  have hm_le_one : m ≤ 1 := min_le_left _ _
  have ht_pos : 0 < t := by dsimp only [t]; linarith
  have ht_lt_one : t < 1 := by dsimp only [t]; linarith
  have ht_le : ∀ i : ι, t * r i ≤ q i := by
    intro i
    by_cases hi : i ∈ S
    · have hm_le_i : m ≤ q i / (r i + 1) := (min_le_right _ _).trans (Finset.inf'_le _ hi)
      have h1 : t ≤ q i / (r i + 1) := by dsimp only [t]; linarith
      have hden : 0 < r i + 1 := by linarith [hr_nonneg i]
      have h3 : t * (r i + 1) ≤ q i := (le_div_iff₀ hden).mp h1
      nlinarith [ht_pos]
    · have hr0 : r i = 0 := hr_zero_outside i fun h => by
        rcases Finset.mem_image.mp h with ⟨y, _, rfl⟩
        exact hi (hidx_mem y)
      rw [hr0, mul_zero]
      exact hq_mem.1 i
  let r' : ι → ℝ := fun i => (1 - t)⁻¹ * (q i - t * r i)
  have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht_lt_one
  have hr'_mem : r' ∈ barycentreDistSet v x := by
    refine ⟨fun i => mul_nonneg (inv_nonneg.mpr h1mt_pos.le) (sub_nonneg.mpr (ht_le i)), ?_, ?_⟩
    · simp only [r', ← Finset.mul_sum, Finset.sum_sub_distrib, hq_mem.2.1, hr_sum1, mul_one]
      exact inv_mul_cancel₀ h1mt_pos.ne'
    · calc ∑ i : ι, r' i • v i
          = (1 - t)⁻¹ • ∑ i : ι, (q i • v i - t • (r i • v i)) := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [r', mul_smul, sub_smul]
        _ = (1 - t)⁻¹ • (∑ i : ι, q i • v i - t • ∑ i : ι, r i • v i) := by
              rw [Finset.sum_sub_distrib, Finset.smul_sum]
        _ = (1 - t)⁻¹ • ((1 - t) • x) := by
              rw [hq_mem.2.2, hr_sumx, sub_smul, one_smul]
        _ = x := by rw [smul_smul, inv_mul_cancel₀ h1mt_pos.ne', one_smul]
  have hseg : q ∈ openSegment ℝ r r' := by
    refine ⟨t, 1 - t, ht_pos, h1mt_pos, add_sub_cancel _ _, ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, r']
    field_simp [h1mt_pos.ne']
    ring
  exact hr_ne_q (hq.2 hr_mem hr'_mem hseg)

/-- **Corollary 5 (`main.tex:757-803`, Improved Carathéodory's Theorem in finite-dimensional `E`)**:
every extreme point of `barycentreDistSet v x` has support cardinality at most
`Module.finrank ℝ E + 1`. -/
theorem card_support_le_of_mem_extremePoints_barycentreDistSet
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] {v : ι → E} {x : E} {q : ι → ℝ}
    (hq : q ∈ (barycentreDistSet v x).extremePoints ℝ) :
    (Finset.univ.filter fun i => q i ≠ 0).card ≤ Module.finrank ℝ E + 1 := by
  have h := card_support_le_of_mem_extremePoints_barycentreDistSet_affineSubspace
    (A := (⊤ : AffineSubspace ℝ E)) (fun _ => trivial) hq
  rwa [direction_top_eq_top, finrank_top] at h

/-- **Corollary 5 (`main.tex:757-803`, Improved Carathéodory's Theorem in `ℝ^n`)**:
the set `P(H; v)` of probability distributions on a finite family `v : ι → (Fin n → ℝ)` with
barycentre `x` is closed and convex, and every extreme point has support cardinality at most
`n + 1`. -/
theorem improved_caratheodory_rn {n : ℕ} {ι : Type*} [Fintype ι] (v : ι → Fin n → ℝ)
    (x : Fin n → ℝ) :
    IsClosed (barycentreDistSet v x) ∧
    Convex ℝ (barycentreDistSet v x) ∧
    ∀ q ∈ (barycentreDistSet v x).extremePoints ℝ,
      (Finset.univ.filter fun i => q i ≠ 0).card ≤ n + 1 := by
  refine ⟨isClosed_barycentreDistSet v x, convex_barycentreDistSet v x, fun q hq => ?_⟩
  have h := card_support_le_of_mem_extremePoints_barycentreDistSet hq
  simpa only [Module.finrank_pi, Fintype.card_fin] using h

/-- The `ℓ¹` barycentre set `P(H; v)` for an arbitrary (possibly infinite) index type `ι`:
all `p ∈ lp (fun _ : ι => ℝ) 1` with `∀ i, 0 ≤ p i`, `HasSum (fun i => p i) 1`, and
`HasSum (fun i => p i • v i) x`. -/
def barycentreL1Set {ι : Type*} (v : ι → E) (x : E) : Set (lp (fun _ : ι => ℝ) 1) :=
  {p | (∀ i, 0 ≤ p i) ∧ HasSum (fun i => p i) 1 ∧ HasSum (fun i => p i • v i) x}

theorem mem_barycentreL1Set_iff {ι : Type*} {v : ι → E} {x : E} {p : lp (fun _ : ι => ℝ) 1} :
    p ∈ barycentreL1Set v x ↔
      (∀ i, 0 ≤ p i) ∧ HasSum (fun i => p i) 1 ∧ HasSum (fun i => p i • v i) x :=
  Iff.rfl

/-- `barycentreL1Set v x` is convex for any family `v : ι → E`. -/
theorem convex_barycentreL1Set {ι : Type*} (v : ι → E) (x : E) :
    Convex ℝ (barycentreL1Set v x) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i => ?_, ?_, ?_⟩
  · change 0 ≤ a * p i + b * q i
    exact add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i))
  · have h1 : HasSum (fun i => a * p i + b * q i) (a * 1 + b * 1) :=
      (hp.2.1.mul_left a).add (hq.2.1.mul_left b)
    rw [mul_one, mul_one, hab] at h1
    exact h1.congr_fun fun _ => rfl
  · have h2 : HasSum (fun i => a • (p i • v i) + b • (q i • v i)) (a • x + b • x) :=
      (hp.2.2.const_smul a).add (hq.2.2.const_smul b)
    rw [← add_smul, hab, one_smul] at h2
    refine h2.congr_fun fun i => ?_
    change (a * p i + b * q i) • v i = a • (p i • v i) + b • (q i • v i)
    rw [add_smul, smul_smul, smul_smul]

/-- For a norm-bounded family `v : ι → E`, the `ℓ¹` barycentre set `barycentreL1Set v x` is
closed in `lp (fun _ : ι => ℝ) 1`. -/
theorem isClosed_barycentreL1Set [CompleteSpace E] {ι : Type*} {v : ι → E} {M : ℝ}
    (hM : ∀ i, ‖v i‖ ≤ M) (x : E) :
    IsClosed (barycentreL1Set v x) := by
  have h1 : IsClosed {p : lp (fun _ : ι => ℝ) 1 | ∀ i, 0 ≤ p i} := by
    have : {p : lp (fun _ : ι => ℝ) 1 | ∀ i, 0 ≤ p i} =
        ⋂ i : ι, {p : lp (fun _ : ι => ℝ) 1 | 0 ≤ p i} := by ext p; simp
    rw [this]
    refine isClosed_iInter fun i => isClosed_le continuous_const ?_
    let ev : lp (fun _ : ι => ℝ) 1 →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun p => p i
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        1 (fun p => by rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) p i)
    exact ev.continuous
  have hsum_summable : ∀ p : lp (fun _ : ι => ℝ) 1, Summable (fun i => ‖p i‖) := fun p => by
    have hm := lp.memℓp p
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)] at hm
    simpa only [ENNReal.toReal_one, Real.rpow_one] using hm
  have htsum_norm_le : ∀ p : lp (fun _ : ι => ℝ) 1, ∑' i, ‖p i‖ ≤ ‖p‖ := fun p => by
    have hnorm := lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal) p
    simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one] at hnorm
    exact le_of_eq hnorm.symm
  let L1 : lp (fun _ : ι => ℝ) 1 →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun p => ∑' i, p i
        map_add' := fun p q => (hsum_summable p).of_norm.tsum_add (hsum_summable q).of_norm
        map_smul' := fun c p => by
          change ∑' i, c * p i = c * ∑' i, p i
          exact tsum_mul_left }
      1 (fun p => by
        rw [one_mul]
        calc ‖∑' i, p i‖ ≤ ∑' i, ‖p i‖ := norm_tsum_le_tsum_norm (hsum_summable p)
          _ ≤ ‖p‖ := htsum_norm_le p)
  have hL2_norm_sum : ∀ p : lp (fun _ : ι => ℝ) 1, Summable (fun i => ‖p i • v i‖) := fun p =>
    ((hsum_summable p).mul_right (max M 0)).of_nonneg_of_le (fun _ => norm_nonneg _) fun i => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left ((hM i).trans (le_max_left M 0)) (norm_nonneg _)
  have hL2_sum : ∀ p : lp (fun _ : ι => ℝ) 1, Summable (fun i => p i • v i) := fun p =>
    Summable.of_norm (hL2_norm_sum p)
  let L2 : lp (fun _ : ι => ℝ) 1 →L[ℝ] E :=
    LinearMap.mkContinuous
      { toFun := fun p => ∑' i, p i • v i
        map_add' := fun p q => by
          simpa only [lp.coeFn_add, Pi.add_apply, add_smul] using
            (hL2_sum p).tsum_add (hL2_sum q)
        map_smul' := fun c p => by
          have h := (hL2_sum p).hasSum.const_smul c
          simpa only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply] using
            h.tsum_eq }
      (max M 0) (fun p => by
        have hMs : Summable (fun i => ‖p i • v i‖) := hL2_norm_sum p
        calc ‖∑' i, p i • v i‖ ≤ ∑' i, ‖p i • v i‖ := norm_tsum_le_tsum_norm hMs
          _ ≤ ∑' i, ‖p i‖ * max M 0 :=
              hMs.tsum_le_tsum (fun i => by
                rw [norm_smul]
                exact mul_le_mul_of_nonneg_left ((hM i).trans (le_max_left M 0)) (norm_nonneg _))
                ((hsum_summable p).mul_right (max M 0))
          _ = max M 0 * ∑' i, ‖p i‖ := by rw [tsum_mul_right, mul_comm]
          _ ≤ max M 0 * ‖p‖ := mul_le_mul_of_nonneg_left (htsum_norm_le p) (le_max_right M 0))
  have h2 : IsClosed {p : lp (fun _ : ι => ℝ) 1 | L1 p = 1} :=
    isClosed_eq L1.continuous continuous_const
  have h3 : IsClosed {p : lp (fun _ : ι => ℝ) 1 | L2 p = x} :=
    isClosed_eq L2.continuous continuous_const
  have heq : barycentreL1Set v x =
      {p | ∀ i, 0 ≤ p i} ∩ ({p | L1 p = 1} ∩ {p | L2 p = x}) := by
    ext p
    simp only [barycentreL1Set, Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨h0, h1', h2'⟩
      exact ⟨h0, h1'.tsum_eq, h2'.tsum_eq⟩
    · rintro ⟨h0, h1', h2'⟩
      exact ⟨h0, h1' ▸ (hsum_summable p).of_norm.hasSum, h2' ▸ (hL2_sum p).hasSum⟩
  rw [heq]
  exact h1.inter (h2.inter h3)

/-- **Corollary 5 (`main.tex:757-803`, arbitrary-index `ℓ¹` extreme-point support bound)**:
for any family `v : ι → E` into an affine subspace `A` of finite dimension `d`, every extreme
point `q` of `barycentreL1Set v x` has finite support of cardinality at most `d + 1`. -/
theorem ncard_support_le_of_mem_extremePoints_barycentreL1Set [FiniteDimensional ℝ E]
    {ι : Type*} {v : ι → E} {A : AffineSubspace ℝ E} [FiniteDimensional ℝ A.direction]
    (hvA : ∀ i, v i ∈ A) {x : E} {q : lp (fun _ : ι => ℝ) 1}
    (hq : q ∈ (barycentreL1Set v x).extremePoints ℝ) :
    (Function.support fun i => q i).Finite ∧
      (Function.support fun i => q i).ncard ≤ Module.finrank ℝ A.direction + 1 := by
  classical
  have hq_mem : q ∈ barycentreL1Set v x := hq.1
  have hx_hull : x ∈ convexHull ℝ {y : E | ∃ i, q i ≠ 0 ∧ v i = y} :=
    mem_convexHull_of_hasSum hq_mem.1 hq_mem.2.1 hq_mem.2.2
  have hsubA : {y : E | ∃ i, q i ≠ 0 ∧ v i = y} ⊆ (A : Set E) := by
    rintro _ ⟨i, _, rfl⟩; exact hvA i
  obtain ⟨T, w, hTsub, hTcard, hwpos, hw1, hwx⟩ := caratheodory_affineSubspace hsubA hx_hull
  have hpre : ∀ y ∈ T, ∃ i, q i ≠ 0 ∧ v i = y := fun y hy => hTsub hy
  let idx : T → ι := fun y => (hpre y.1 y.2).choose
  have hidx_ne : ∀ y : T, q (idx y) ≠ 0 := fun y => (hpre y.1 y.2).choose_spec.1
  have hidx_eq : ∀ y : T, v (idx y) = y.1 := fun y => (hpre y.1 y.2).choose_spec.2
  have hidx_inj : Function.Injective idx := fun y₁ y₂ heq => by
    apply Subtype.ext; rw [← hidx_eq y₁, ← hidx_eq y₂, heq]
  let S_r : Finset ι := Finset.univ.image idx
  let rf : ι → ℝ := fun i => if h : ∃ y : T, idx y = i then w h.choose.1 else 0
  have hrf_zero : ∀ i ∉ S_r, rf i = 0 := fun i hi => by
    simp only [rf, S_r, Finset.mem_image, Finset.mem_univ, true_and] at hi ⊢
    simp [hi]
  have hrf_nonneg : ∀ i, 0 ≤ rf i := fun i => by
    dsimp only [rf]; split_ifs with h
    · exact (hwpos _ h.choose.2).le
    · exact le_rfl
  have hrf_at : ∀ y : T, rf (idx y) = w y.1 := fun y => by
    have h : ∃ y' : T, idx y' = idx y := ⟨y, rfl⟩
    have hc : h.choose = y := hidx_inj h.choose_spec
    simp only [rf, h, ↓reduceDIte, hc]
  have hrf_memℓp : Memℓp rf 1 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_one, Real.rpow_one]
    exact summable_of_ne_finset_zero (s := S_r) fun i hi => by rw [hrf_zero i hi, norm_zero]
  let r : lp (fun _ : ι => ℝ) 1 := ⟨rf, hrf_memℓp⟩
  have hr_sum1 : HasSum (fun i => r i) 1 := by
    have h1 : ∑ i ∈ S_r, rf i = 1 := by
      rw [Finset.sum_image (fun a _ b _ h => hidx_inj h)]
      simp_rw [hrf_at]
      rw [Finset.sum_coe_sort T w]
      exact hw1
    rw [← h1]
    exact hasSum_sum_of_ne_finset_zero fun i hi => hrf_zero i hi
  have hr_sumx : HasSum (fun i => r i • v i) x := by
    have h1 : ∑ i ∈ S_r, rf i • v i = x := by
      rw [Finset.sum_image (fun a _ b _ h => hidx_inj h)]
      simp_rw [hrf_at, hidx_eq]
      rw [Finset.sum_coe_sort T (fun y => w y • y)]
      exact hwx
    rw [← h1]
    exact hasSum_sum_of_ne_finset_zero fun i hi => by
      change rf i • v i = 0; rw [hrf_zero i hi, zero_smul]
  have hr_mem : r ∈ barycentreL1Set v x := ⟨hrf_nonneg, hr_sum1, hr_sumx⟩
  have hSr_ne : S_r.Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    have h0 : (0 : ℝ) = 1 := by
      have h1 : HasSum (fun i => r i) 0 := by
        simpa only [Finset.sum_empty] using
          (hasSum_sum_of_ne_finset_zero (s := (∅ : Finset ι)) fun i _ =>
            hrf_zero i (by rw [hEmpty]; simp))
      exact h1.unique hr_sum1
    norm_num at h0
  have hq_pos_Sr : ∀ i ∈ S_r, 0 < q i := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨y, _, rfl⟩
    exact lt_of_le_of_ne (hq_mem.1 _) (Ne.symm (hidx_ne y))
  let m : ℝ := min 1 (S_r.inf' hSr_ne fun i => q i / (r i + 1))
  let t : ℝ := (1 / 2) * m
  have hmin_pos : 0 < S_r.inf' hSr_ne fun i => q i / (r i + 1) := by
    rw [Finset.lt_inf'_iff]
    intro i hi
    exact div_pos (hq_pos_Sr i hi) (by linarith [hrf_nonneg i])
  have hm_pos : 0 < m := lt_min zero_lt_one hmin_pos
  have hm_le_one : m ≤ 1 := min_le_left _ _
  have ht_pos : 0 < t := by dsimp only [t]; linarith
  have ht_lt_one : t < 1 := by dsimp only [t]; linarith
  have ht_le : ∀ i : ι, t * r i ≤ q i := fun i => by
    by_cases hi : i ∈ S_r
    · have hm_le_i : m ≤ q i / (r i + 1) := (min_le_right _ _).trans (Finset.inf'_le _ hi)
      have h1 : t ≤ q i / (r i + 1) := by dsimp only [t]; linarith
      have hden : 0 < r i + 1 := by linarith [hrf_nonneg i]
      have h3 : t * (r i + 1) ≤ q i := (le_div_iff₀ hden).mp h1
      nlinarith [ht_pos]
    · have : r i = 0 := hrf_zero i hi
      rw [this, mul_zero]
      exact hq_mem.1 i
  have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht_lt_one
  let r' : lp (fun _ : ι => ℝ) 1 := (1 - t)⁻¹ • (q - t • r)
  have hr'_mem : r' ∈ barycentreL1Set v x := by
    refine ⟨fun i => ?_, ?_, ?_⟩
    · change 0 ≤ (1 - t)⁻¹ * (q i - t * r i)
      exact mul_nonneg (inv_nonneg.mpr h1mt_pos.le) (sub_nonneg.mpr (ht_le i))
    · have h1 : HasSum (fun i => (1 - t)⁻¹ * (q i - t * r i)) ((1 - t)⁻¹ * (1 - t * 1)) :=
        (hq_mem.2.1.sub (hr_sum1.mul_left t)).mul_left (1 - t)⁻¹
      rw [mul_one, inv_mul_cancel₀ h1mt_pos.ne'] at h1
      exact h1.congr_fun fun _ => rfl
    · have h2 : HasSum (fun i => (1 - t)⁻¹ • (q i • v i - t • (r i • v i)))
          ((1 - t)⁻¹ • (x - t • x)) :=
        (hq_mem.2.2.sub (hr_sumx.const_smul t)).const_smul (1 - t)⁻¹
      have hx2 : (1 - t)⁻¹ • (x - t • x) = x := by
        calc (1 - t)⁻¹ • (x - t • x) = (1 - t)⁻¹ • ((1 - t) • x) := by rw [sub_smul, one_smul]
          _ = x := by rw [smul_smul, inv_mul_cancel₀ h1mt_pos.ne', one_smul]
      rw [hx2] at h2
      refine h2.congr_fun fun i => ?_
      change ((1 - t)⁻¹ * (q i - t * r i)) • v i = (1 - t)⁻¹ • (q i • v i - t • (r i • v i))
      rw [mul_smul, sub_smul, smul_smul]
  have hseg : q ∈ openSegment ℝ r r' := by
    refine ⟨t, 1 - t, ht_pos, h1mt_pos, add_sub_cancel _ _, ?_⟩
    ext i
    simp only [r', lp.coeFn_add, lp.coeFn_smul, lp.coeFn_sub, Pi.add_apply, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul]
    field_simp [h1mt_pos.ne']
    ring
  have hrq : r = q := hq.2 hr_mem hr'_mem hseg
  have hsupp_sub : (Function.support fun i => q i) ⊆ (S_r : Set ι) := by
    intro i hi
    by_contra hni
    have : q i = 0 := by rw [← hrq]; exact hrf_zero i hni
    exact hi this
  refine ⟨S_r.finite_toSet.subset hsupp_sub, ?_⟩
  calc (Function.support fun i => q i).ncard
      ≤ (S_r : Set ι).ncard := Set.ncard_le_ncard hsupp_sub S_r.finite_toSet
    _ = S_r.card := Set.ncard_coe_finset S_r
    _ ≤ T.card := by
        rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_coe]
    _ ≤ Module.finrank ℝ A.direction + 1 := hTcard

end ImprovedCaratheodory

/-! ### 4. Finite-dimensional Minkowski–Carathéodory theorem -/

section MinkowskiCaratheodory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Finite-dimensional Minkowski–Carathéodory theorem**: every compact convex set `K` in a
finite-dimensional real normed space equals the convex hull of its extreme points. -/
theorem convexHull_extremePoints_eq {K : Set E} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) :
    convexHull ℝ (K.extremePoints ℝ) = K := by
  apply Set.Subset.antisymm (convexHull_min extremePoints_subset hK_conv)
  suffices h : ∀ (n : ℕ) (S : Set E),
      Module.finrank ℝ (vectorSpan ℝ S) ≤ n →
      IsCompact S → Convex ℝ S → S ⊆ convexHull ℝ (S.extremePoints ℝ) by
    exact h (Module.finrank ℝ (vectorSpan ℝ K)) K le_rfl hK_comp hK_conv
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro S hdim hS_comp hS_conv x hx
    by_cases hext : x ∈ S.extremePoints ℝ
    · exact subset_convexHull ℝ _ hext
    have hV_dim_zero : Module.finrank ℝ (vectorSpan ℝ S) = 0 →
        x ∈ convexHull ℝ (S.extremePoints ℝ) := fun h0 => by
      have hsub : S ⊆ {x} := fun y hy => by
        have hv : y -ᵥ x ∈ vectorSpan ℝ S := vsub_mem_vectorSpan ℝ hy hx
        have hbot : vectorSpan ℝ S = ⊥ := Submodule.finrank_eq_zero.mp h0
        rw [hbot, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hv
        exact hv
      have heq : S = {x} := Set.Subset.antisymm hsub (Set.singleton_subset_iff.mpr hx)
      rw [heq, extremePoints_singleton]
      exact subset_convexHull ℝ _ (Set.mem_singleton x)
    by_cases h0 : Module.finrank ℝ (vectorSpan ℝ S) = 0
    · exact hV_dim_zero h0
    rw [mem_extremePoints] at hext
    push Not at hext
    obtain ⟨y, hyS, z, hzS, hxseg, hne⟩ := hext hx
    have hd_ne : z - y ≠ 0 := by
      intro h0'
      have hyz : z = y := sub_eq_zero.mp h0'
      subst hyz
      rw [openSegment_same, Set.mem_singleton_iff] at hxseg
      exact hne hxseg.symm (by rw [hxseg])
    let d : E := z - y
    let I : Set ℝ := {t : ℝ | x + t • d ∈ S}
    have hI_closed : IsClosed I :=
      hS_comp.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const))
    have hI_bdd : Bornology.IsBounded I := by
      obtain ⟨R, hR⟩ := hS_comp.isBounded.subset_closedBall x
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨R / ‖d‖, fun t ht => ?_⟩
      have h1 : dist (x + t • d) x ≤ R := hR ht
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at h1
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
      exact (le_div_iff₀ (norm_pos_iff.mpr hd_ne)).mpr h1
    have hI_comp : IsCompact I := Metric.isCompact_of_isClosed_isBounded hI_closed hI_bdd
    obtain ⟨a, b, ha, hb, hab, hxy⟩ := hxseg
    have ha_mem : (-b) ∈ I := by
      change x + (-b) • (z - y) ∈ S
      have : x + (-b) • (z - y) = y := by
        rw [← hxy, smul_sub, neg_smul, neg_smul]
        calc a • y + b • z + (-(b • z) - -(b • y))
            = (a + b) • y := by rw [add_smul]; abel
          _ = y := by rw [hab, one_smul]
      rwa [this]
    have hb_mem : a ∈ I := by
      change x + a • (z - y) ∈ S
      have : x + a • (z - y) = z := by
        rw [← hxy, smul_sub]
        calc a • y + b • z + (a • z - a • y)
            = (a + b) • z := by rw [add_smul]; abel
          _ = z := by rw [hab, one_smul]
      rwa [this]
    obtain ⟨tmax, htmax_mem, htmax_max⟩ := hI_comp.exists_isMaxOn ⟨a, hb_mem⟩ continuousOn_id
    obtain ⟨tmin, htmin_mem, htmin_min⟩ := hI_comp.exists_isMinOn ⟨-b, ha_mem⟩ continuousOn_id
    have htmax_pos : 0 < tmax := lt_of_lt_of_le ha (htmax_max hb_mem)
    have htmin_neg : tmin < 0 := lt_of_le_of_lt (htmin_min ha_mem) (neg_lt_zero.mpr hb)
    let p1 : E := x + tmin • d
    let p2 : E := x + tmax • d
    have hp1S : p1 ∈ S := htmin_mem
    have hp2S : p2 ∈ S := htmax_mem
    have hx_seg : x ∈ segment ℝ p1 p2 := by
      have hden : 0 < tmax - tmin := by linarith
      let α : ℝ := tmax / (tmax - tmin)
      let β : ℝ := (-tmin) / (tmax - tmin)
      have h1 : α + β = 1 := by dsimp only [α, β]; field_simp [hden.ne']; ring
      have h2 : α * tmin + β * tmax = 0 := by dsimp only [α, β]; field_simp [hden.ne']; ring
      refine ⟨α, β, div_nonneg htmax_pos.le hden.le, div_nonneg (by linarith) hden.le, h1, ?_⟩
      calc α • p1 + β • p2
          = (α • x + (α * tmin) • d) + (β • x + (β * tmax) • d) := by
              simp only [p1, p2, smul_add, smul_smul]
        _ = (α + β) • x + (α * tmin + β * tmax) • d := by rw [add_smul, add_smul]; abel
        _ = x := by rw [h1, h2, one_smul, zero_smul, add_zero]
    have hbdry : ∀ p ∈ S, (∃ s : ℝ, s ≠ 0 ∧ ∀ ε > 0, p + (ε * s) • d ∉ S) →
        p ∈ convexHull ℝ (S.extremePoints ℝ) := by
      intro p hpS ⟨s, _, hray⟩
      let S' : Set E := (fun w => w - p) '' S
      have h0S' : (0 : E) ∈ S' := ⟨p, hpS, sub_self p⟩
      let V : Submodule ℝ E := Submodule.span ℝ S'
      have hS'eq : S' = (-p) +ᵥ S := by
        ext w
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact ⟨u, hu, by simp [vadd_eq_add, sub_eq_add_neg, add_comm]⟩
        · rintro ⟨u, hu, rfl⟩
          exact ⟨u, hu, by simp [vadd_eq_add, sub_eq_add_neg, add_comm]⟩
      have hV_eq : V = vectorSpan ℝ S := by
        have hv1 : vectorSpan ℝ S = vectorSpan ℝ S' := by
          rw [hS'eq, vectorSpan_vadd]
        rw [hv1]
        apply le_antisymm
        · rw [Submodule.span_le]; intro w hw
          change w ∈ vectorSpan ℝ S'
          simpa only [vsub_eq_sub, sub_zero] using vsub_mem_vectorSpan ℝ hw h0S'
        · rw [vectorSpan_def, Submodule.span_le]
          rintro _ ⟨a, ha, b, hb, rfl⟩
          exact Submodule.sub_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)
      let C : Set V := ((↑) : V → E) ⁻¹' S'
      have hS'_conv : Convex ℝ S' := by
        rw [hS'eq]
        exact hS_conv.vadd (-p)
      have hC_conv : Convex ℝ C := hS'_conv.linear_preimage V.subtype
      have hC_int : (interior C).Nonempty := by
        have h1 := nonempty_interior_convexHull_in_span h0S'
        rwa [hS'_conv.convexHull_eq] at h1
      have h0_not_int : (0 : V) ∉ interior C := by
        intro h0int
        have hdV : d ∈ V := by rw [hV_eq]; exact vsub_mem_vectorSpan ℝ hzS hyS
        let dV : V := ⟨s • d, V.smul_mem s hdV⟩
        have hcont : Continuous (fun ε : ℝ => ε • dV) := continuous_id.smul continuous_const
        have hnhds : {ε : ℝ | ε • dV ∈ interior C} ∈ 𝓝 (0 : ℝ) :=
          hcont.continuousAt.preimage_mem_nhds
            (by simpa only [zero_smul] using isOpen_interior.mem_nhds h0int)
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hnhds
        have hhalf : (δ / 2) ∈ Metric.ball (0 : ℝ) δ := by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by linarith)]; linarith
        have hmemC : ((δ / 2) • dV : V) ∈ C := interior_subset (hδ hhalf)
        rcases hmemC with ⟨u, huS, hu_eq⟩
        have hu_eq' : p + ((δ / 2) * s) • d = u := by
          have hsub : u - p = ((δ / 2) * s) • d := by
            simpa [dV, smul_smul] using hu_eq
          rw [← hsub, add_sub_cancel]
        exact hray (δ / 2) (by linarith) (hu_eq'.symm ▸ huS)
      obtain ⟨f, hf_ne, hf_le⟩ :=
        geometric_hahn_banach_of_nonempty_interior_point hC_conv h0_not_int hC_int
      obtain ⟨F, hFV, _⟩ := exists_extension_norm_eq V f
      have hF_max : ∀ u ∈ S, F u ≤ F p := fun u hu => by
        have hup : u - p ∈ S' := ⟨u, hu, rfl⟩
        have h1 : F (u - p) = f ⟨u - p, Submodule.subset_span hup⟩ :=
          hFV ⟨u - p, Submodule.subset_span hup⟩
        have h2 : f ⟨u - p, Submodule.subset_span hup⟩ ≤ f 0 := hf_le _ hup
        rw [map_zero] at h2
        rw [map_sub] at h1
        linarith
      let G : Set E := {u ∈ S | ∀ w ∈ S, F w ≤ F u}
      have hG_eq : G = {u ∈ S | F u = F p} := by
        ext u; simp only [G, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hu, hmax⟩; exact ⟨hu, le_antisymm (hF_max u hu) (hmax p hpS)⟩
        · rintro ⟨hu, heq⟩; exact ⟨hu, fun w hw => heq.symm ▸ hF_max w hw⟩
      have hG_exp : IsExposed ℝ S G := fun _ => ⟨F, rfl⟩
      have hG_ext : IsExtreme ℝ S G := hG_exp.isExtreme
      have hG_comp : IsCompact G := hG_exp.isCompact hS_comp
      have hG_conv : Convex ℝ G := hG_exp.convex hS_conv
      have hpG : p ∈ G := by rw [hG_eq]; exact ⟨hpS, rfl⟩
      have hG_vspan_le : vectorSpan ℝ G ≤ V := by
        rw [hV_eq]; exact vectorSpan_mono ℝ (fun _ h => h.1)
      have hG_vspan_lt : vectorSpan ℝ G < V := by
        refine lt_of_le_of_ne hG_vspan_le ?_
        intro heq
        have hF_zero : ∀ v ∈ vectorSpan ℝ G, F v = 0 := by
          intro v hv
          rw [vectorSpan_def] at hv
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
          · rintro _ ⟨a, ha, b, hb, rfl⟩
            rw [hG_eq] at ha hb
            dsimp only
            rw [vsub_eq_sub, map_sub, ha.2, hb.2, sub_self]
          · exact map_zero F
          · intro u w _ _ hu hw; rw [map_add, hu, hw, add_zero]
          · intro c u _ hu; rw [map_smul, hu, smul_zero]
        apply hf_ne
        ext v
        have hv : (v : E) ∈ vectorSpan ℝ G := heq.symm ▸ v.2
        rw [← hFV v, hF_zero (v : E) hv, zero_apply]
      have hG_dim : Module.finrank ℝ (vectorSpan ℝ G) < n :=
        lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt hG_vspan_lt) (hV_eq ▸ hdim)
      have hp_ch := ih (Module.finrank ℝ (vectorSpan ℝ G)) hG_dim G le_rfl hG_comp hG_conv hpG
      exact convexHull_mono hG_ext.extremePoints_subset_extremePoints hp_ch
    have hp1_ch : p1 ∈ convexHull ℝ (S.extremePoints ℝ) := by
      refine hbdry p1 hp1S ⟨-1, by norm_num, fun ε hε hmem => ?_⟩
      have hmemI : (tmin - ε) ∈ I := by
        change x + (tmin - ε) • d ∈ S
        have : x + (tmin - ε) • d = p1 + (ε * -1) • d := by
          simp only [p1]; rw [sub_smul, mul_neg_one, neg_smul]; abel
        rwa [this]
      have hle : tmin ≤ tmin - ε := htmin_min hmemI
      linarith
    have hp2_ch : p2 ∈ convexHull ℝ (S.extremePoints ℝ) := by
      refine hbdry p2 hp2S ⟨1, by norm_num, fun ε hε hmem => ?_⟩
      have hmemI : (tmax + ε) ∈ I := by
        change x + (tmax + ε) • d ∈ S
        have : x + (tmax + ε) • d = p2 + (ε * 1) • d := by
          simp only [p2]; rw [add_smul, mul_one]; abel
        rwa [this]
      have hle : tmax + ε ≤ tmax := htmax_max hmemI
      linarith
    exact (convex_convexHull ℝ _).segment_subset hp1_ch hp2_ch hx_seg

end MinkowskiCaratheodory

end Papers.arxiv_1904_10985

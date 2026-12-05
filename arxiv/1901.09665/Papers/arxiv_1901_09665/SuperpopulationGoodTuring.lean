module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annalisa Cerquetti, "Exact Good-Turing
   characterization of the two-parameter Poisson-Dirichlet superpopulation model",
   arXiv:1901.09665, https://arxiv.org/abs/1901.09665. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1901_09665.SuperpopulationEPPF
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Superpopulation Partition Law, Kingman EPPF Invariance, and Exact Good-Turing Identities

This module continues `SuperpopulationEPPF` to prove under standard Lean axioms:
1. The exact induced sample-partition probability law
   `measureReal_sampleFinpartition_eq_kingmanEPPF` (Eq. (9)), permutation invariance
   `kingmanEPPF_congr_perm`, and the ordered species frequency posterior expectation formula
   `setIntegral_orderedSpeciesFreq_sampleFinpartition`.
2. The three exact Good-Turing posterior expectation identities (Eqs. (17)–(18)) for a general
   random discrete superpopulation:
   `IsRandomDiscreteDist.integral_superpopFirstPickFreq_cond_eq_tsum_ratio`,
   `IsRandomDiscreteDist.integral_superpopFirstPickFreq_cond_eq_structural_ratio`, and
   `IsRandomDiscreteDist.integral_superpopFirstPickFreq_cond_eq_freqCount_ratio`.

## Source correspondence

* Kingman's EPPF on finite partitions and permutation invariance (Eq. (9)):
  `IsRandomDiscreteDist.measureReal_sampleFinpartition_eq_kingmanEPPF`,
  `IsRandomDiscreteDist.setIntegral_orderedSpeciesFreq_sampleFinpartition`,
  `IsRandomDiscreteDist.kingmanEPPF_congr_perm`.
* General superpopulation exact Good-Turing identities (Eqs. (17)–(18)):
  `IsRandomDiscreteDist.integral_superpopFirstPickFreq_cond_eq_tsum_ratio`,
  `IsRandomDiscreteDist.integral_superpopFirstPickFreq_cond_eq_structural_ratio`,
  `IsRandomDiscreteDist.integral_superpopFirstPickFreq_cond_eq_freqCount_ratio`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Finset

namespace Papers.arxiv_1901_09665

/-! ### 1. Exact sample-partition law and ordered species frequency expectation -/

private lemma eq_of_mem_sampleFinpartition_part {n : ℕ} {x : Fin n → ℕ}
    {π : Finpartition (Finset.univ : Finset (Fin n))} (hx : sampleFinpartition x = π)
    (a b : Fin n) :
    x a = x b ↔ π.part a = π.part b := by
  have hmem : b ∈ (sampleFinpartition x).part a ↔ b ∈ π.part a := by rw [hx]
  have ha : b ∈ (sampleFinpartition x).part a ↔ x a = x b :=
    mem_part_sampleFinpartition x a b
  have hb : b ∈ π.part a ↔ π.part a = π.part b := by
    constructor
    · intro hba
      exact (π.part_eq_of_mem (π.part_mem.mpr (Finset.mem_univ a)) hba).symm
    · intro hab
      rw [hab]
      exact π.mem_part (Finset.mem_univ b)
  exact ha.symm.trans (hmem.trans hb)

/-- For a fixed partition $\pi$ of $\mathrm{Fin}\,n$, the set of sample tuples $x$ inducing $\pi$
is in canonical bijection with embeddings
$f : \mathrm{Fin}\,\pi.\mathrm{parts.card} \hookrightarrow \mathbb{N}$
by mapping each ordered block to its species label. -/
noncomputable def sampleFinpartitionFiberEquiv {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    {x : Fin n → ℕ // sampleFinpartition x = π} ≃ (Fin π.parts.card ↪ ℕ) where
  toFun x :=
    { toFun := fun j ↦
        let B := orderedPartsEquiv π j
        x.1 (B.1.min' (π.nonempty_of_mem_parts B.2))
      inj' := by
        intro j₁ j₂ hEq
        let B₁ := orderedPartsEquiv π j₁
        let B₂ := orderedPartsEquiv π j₂
        let i₁ := B₁.1.min' (π.nonempty_of_mem_parts B₁.2)
        let i₂ := B₂.1.min' (π.nonempty_of_mem_parts B₂.2)
        have hpart : π.part i₁ = π.part i₂ :=
          (eq_of_mem_sampleFinpartition_part x.2 i₁ i₂).mp hEq
        have hi₁ : i₁ ∈ B₁.1 := Finset.min'_mem B₁.1 (π.nonempty_of_mem_parts B₁.2)
        have hi₂ : i₂ ∈ B₂.1 := Finset.min'_mem B₂.1 (π.nonempty_of_mem_parts B₂.2)
        have hB₁ : π.part i₁ = B₁.1 := π.part_eq_of_mem B₁.2 hi₁
        have hB₂ : π.part i₂ = B₂.1 := π.part_eq_of_mem B₂.2 hi₂
        have hBeq : B₁ = B₂ := Subtype.ext (hB₁.symm.trans (hpart.trans hB₂))
        exact (orderedPartsEquiv π).injective hBeq }
  invFun f :=
    ⟨fun i ↦ f ((orderedPartsEquiv π).symm ⟨π.part i, π.part_mem.mpr (Finset.mem_univ i)⟩), by
      ext B
      rw [mem_parts_sampleFinpartition]
      constructor
      · rintro ⟨j, hj, rfl⟩
        rw [Finset.mem_image] at hj
        rcases hj with ⟨i₀, _, rfl⟩
        have hpart_eq :
            ({r : Fin n |
                f ((orderedPartsEquiv π).symm ⟨π.part r, π.part_mem.mpr (Finset.mem_univ r)⟩) =
                f ((orderedPartsEquiv π).symm
                  ⟨π.part i₀, π.part_mem.mpr (Finset.mem_univ i₀)⟩)} : Finset (Fin n)) =
              π.part i₀ := by
          ext r
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f.injective.eq_iff,
            Equiv.apply_eq_iff_eq, Subtype.mk.injEq]
          constructor
          · intro hpart
            rw [← hpart]
            exact π.mem_part (Finset.mem_univ r)
          · intro hr
            exact π.part_eq_of_mem (π.part_mem.mpr (Finset.mem_univ i₀)) hr
        rw [hpart_eq]
        exact π.part_mem.mpr (Finset.mem_univ i₀)
      · intro hB
        obtain ⟨i₀, hi₀⟩ := π.nonempty_of_mem_parts hB
        have hB_eq : π.part i₀ = B := π.part_eq_of_mem hB hi₀
        refine ⟨f ((orderedPartsEquiv π).symm ⟨π.part i₀, π.part_mem.mpr (Finset.mem_univ i₀)⟩),
          Finset.mem_image_of_mem _ (Finset.mem_univ i₀), ?_⟩
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f.injective.eq_iff,
          Equiv.apply_eq_iff_eq, Subtype.mk.injEq]
        rw [hB_eq]
        constructor
        · intro hpart
          rw [← hpart]
          exact π.mem_part (Finset.mem_univ r)
        · intro hr
          exact π.part_eq_of_mem hB hr⟩
  left_inv x := by
    ext i
    dsimp only
    set B : π.parts := ⟨π.part i, π.part_mem.mpr (Finset.mem_univ i)⟩
    set j : Fin π.parts.card := (orderedPartsEquiv π).symm B
    have hjB : orderedPartsEquiv π j = B := (orderedPartsEquiv π).apply_symm_apply B
    set m := (orderedPartsEquiv π j).1.min'
      (π.nonempty_of_mem_parts (orderedPartsEquiv π j).2)
    have hmB : m ∈ B.1 := by
      rw [← hjB]
      exact Finset.min'_mem _ _
    have hpart : π.part m = π.part i := π.part_eq_of_mem B.2 hmB
    exact (eq_of_mem_sampleFinpartition_part x.2 m i).mpr hpart
  right_inv f := by
    ext j
    dsimp only
    set B := orderedPartsEquiv π j
    set m := B.1.min' (π.nonempty_of_mem_parts B.2)
    have hm : m ∈ B.1 := Finset.min'_mem B.1 (π.nonempty_of_mem_parts B.2)
    have hpart : (⟨π.part m, π.part_mem.mpr (Finset.mem_univ m)⟩ : π.parts) = B :=
      Subtype.ext (π.part_eq_of_mem B.2 hm)
    have hsym : (orderedPartsEquiv π).symm ⟨π.part m, π.part_mem.mpr (Finset.mem_univ m)⟩ = j := by
      rw [hpart]
      exact (orderedPartsEquiv π).symm_apply_apply j
    exact congrArg f hsym

/-- Product factorization along a partition $\pi$: for $x$ in the fiber `sampleFinpartition x = π`
corresponding to embedding $f$, $\prod_{i=0}^{n-1} p(x_i) = \prod_j p(f(j))^{|\pi_j|}$. -/
private lemma prod_fiber_eq_prod_blockCard {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) (p : ℕ → ℝ)
    (x : {x : Fin n → ℕ // sampleFinpartition x = π}) :
    (∏ i : Fin n, p (x.1 i)) =
      ∏ j : Fin π.parts.card,
        p (sampleFinpartitionFiberEquiv π x j) ^ (orderedPartsEquiv π j).1.card := by
  have hx_const : ∀ j : Fin π.parts.card, ∀ i ∈ (orderedPartsEquiv π j).1,
      x.1 i = sampleFinpartitionFiberEquiv π x j := by
    intro j i hi
    set B := orderedPartsEquiv π j
    set m := B.1.min' (π.nonempty_of_mem_parts B.2)
    have hm : m ∈ B.1 := Finset.min'_mem B.1 (π.nonempty_of_mem_parts B.2)
    have hpart : π.part i = π.part m :=
      (π.part_eq_of_mem B.2 hi).trans (π.part_eq_of_mem B.2 hm).symm
    exact (eq_of_mem_sampleFinpartition_part x.2 i m).mpr hpart
  have h1 : (∏ i : Fin n, p (x.1 i)) =
      ∏ B ∈ π.parts, ∏ i ∈ B, p (x.1 i) := by
    have huniv : (Finset.univ : Finset (Fin n)) = π.parts.biUnion id := by
      rw [← Finset.sup_eq_biUnion, π.sup_parts]
    calc
      (∏ i : Fin n, p (x.1 i)) = ∏ i ∈ π.parts.biUnion id, p (x.1 i) := by
        rw [← huniv]
      _ = ∏ B ∈ π.parts, ∏ i ∈ B, p (x.1 i) := Finset.prod_biUnion π.disjoint
  rw [h1]
  have hbij : (∏ B ∈ π.parts, ∏ i ∈ B, p (x.1 i)) =
      ∏ j : Fin π.parts.card, ∏ i ∈ (orderedPartsEquiv π j).1, p (x.1 i) := by
    symm
    refine Finset.prod_bij (fun j _ ↦ (orderedPartsEquiv π j).1) ?_ ?_ ?_ ?_
    · intro j _
      exact (orderedPartsEquiv π j).2
    · intro j₁ _ j₂ _ hEq
      exact (orderedPartsEquiv π).injective (Subtype.ext hEq)
    · intro B hB
      refine ⟨(orderedPartsEquiv π).symm ⟨B, hB⟩, Finset.mem_univ _, ?_⟩
      exact congrArg Subtype.val ((orderedPartsEquiv π).apply_symm_apply ⟨B, hB⟩)
    · intro j _
      rfl
  rw [hbij]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hconst : (∏ i ∈ (orderedPartsEquiv π j).1, p (x.1 i)) =
      ∏ _i ∈ (orderedPartsEquiv π j).1, p (sampleFinpartitionFiberEquiv π x j) :=
    Finset.prod_congr rfl fun i hi ↦ by rw [hx_const j i hi]
  rw [hconst, Finset.prod_const]

/-- On the fiber `sampleFinpartition x = π`, `orderedAppearanceSpecies x j` agrees with
`sampleFinpartitionFiberEquiv π x j` whenever `j < π.parts.card`. -/
private lemma orderedAppearanceSpecies_eq_fiberEquiv {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n)))
    (x : {x : Fin n → ℕ // sampleFinpartition x = π})
    {j : ℕ} (hj : j < π.parts.card) :
    orderedAppearanceSpecies x.1 j = sampleFinpartitionFiberEquiv π x ⟨j, hj⟩ := by
  have hcard : (sampleFinpartition x.1).parts.card = π.parts.card := by rw [x.2]
  have hj' : j < (sampleFinpartition x.1).parts.card := hcard.symm ▸ hj
  rw [orderedAppearanceSpecies_def, dite_eq_left hj']
  cases x with | mk x hx =>
  subst hx
  rfl

/-- **Kingman's EPPF identity** for the induced sample partition: for any fixed partition $\pi$ of
$\mathrm{Fin}\,n$, the probability that `sampleFinpartition X = π` equals `kingmanEPPF μ P m`
where $m_j = |\pi_j|$ are the block sizes of $\pi$ in order of first appearance. -/
theorem IsRandomDiscreteDist.measureReal_sampleFinpartition_eq_kingmanEPPF
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    (hP : IsRandomDiscreteDist μ P) {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n))) :
    (superpopJointMeasure μ P n).real {z | sampleFinpartition z.2 = π} =
      kingmanEPPF μ P (fun j : Fin π.parts.card ↦ (orderedPartsEquiv π j).1.card) := by
  let _ := hP.isProbabilityMeasure
  have hm : ∀ j : Fin π.parts.card, 1 ≤ (orderedPartsEquiv π j).1.card := fun j ↦
    Finset.card_pos.mpr (π.nonempty_of_mem_parts (orderedPartsEquiv π j).2)
  have hset : ({z : Ω × (Fin n → ℕ) | sampleFinpartition z.2 = π}) =
      Prod.snd ⁻¹' {x : Fin n → ℕ | sampleFinpartition x = π} := rfl
  rw [hset, hP.superpopJointMeasure_real_preimage_snd {x : Fin n → ℕ | sampleFinpartition x = π}]
  let S : Set (Fin n → ℕ) := {x : Fin n → ℕ | sampleFinpartition x = π}
  have htsum_eq : ∀ ω : Ω, (∀ k, 0 ≤ P ω k) → HasSum (P ω) 1 →
      (∑' x : Fin n → ℕ, S.indicator (fun x ↦ ∏ i : Fin n, P ω (x i)) x) =
      ∑' f : Fin π.parts.card ↪ ℕ,
        ∏ j : Fin π.parts.card, P ω (f j) ^ (orderedPartsEquiv π j).1.card := by
    intro ω _h0 _h1
    rw [← tsum_subtype S (fun x ↦ ∏ i : Fin n, P ω (x i))]
    let e := sampleFinpartitionFiberEquiv π
    change (∑' x : {x : Fin n → ℕ // sampleFinpartition x = π},
        ∏ i : Fin n, P ω (x.1 i)) = _
    rw [← e.symm.tsum_eq]
    congr 1 with f
    have hprod := prod_fiber_eq_prod_blockCard π (P ω) (e.symm f)
    simpa [e, e.apply_symm_apply f] using hprod
  have hae : (fun ω ↦ ∑' x : Fin n → ℕ, S.indicator (fun x ↦ ∏ i : Fin n, P ω (x i)) x) =ᵐ[μ]
      fun ω ↦ ∑' f : Fin π.parts.card ↪ ℕ,
        ∏ j : Fin π.parts.card, P ω (f j) ^ (orderedPartsEquiv π j).1.card := by
    filter_upwards [hP.ae_nonneg, hP.ae_hasSum] with ω h0 h1
    exact htsum_eq ω h0 h1
  rw [integral_congr_ae hae, hP.kingmanEPPF_eq_integral_tsum hm]

/-- Exact posterior formula on a fixed partition $\pi$ for the $(r+1)$-th ordered species
frequency $\tilde{P}_{r+1}$:
$\int_{\{X \in \pi\}} \tilde{P}_{r+1}\,d(\mu \otimes \kappa_n) =
  \mathrm{kingmanEPPF}(\mu, P, m + \mathbf{1}_r)$. -/
theorem IsRandomDiscreteDist.setIntegral_orderedSpeciesFreq_sampleFinpartition
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    (hP : IsRandomDiscreteDist μ P) {n : ℕ}
    (π : Finpartition (Finset.univ : Finset (Fin n)))
    {r : ℕ} (hr : r < π.parts.card) :
    ∫ z in {z : Ω × (Fin n → ℕ) | sampleFinpartition z.2 = π},
        orderedSpeciesFreq P z.1 z.2 r ∂superpopJointMeasure μ P n =
      kingmanEPPF μ P (fun j : Fin π.parts.card ↦
        (orderedPartsEquiv π j).1.card + if j = ⟨r, hr⟩ then 1 else 0) := by
  let _ := hP.isProbabilityMeasure
  let _ := hP.isProbabilityMeasure_superpopJointMeasure n
  have hmeas_g : Measurable fun z : Ω × (Fin n → ℕ) ↦ orderedSpeciesFreq P z.1 z.2 r :=
    measurable_orderedSpeciesFreq hP.measurable n r
  have hbound_g : ∀ᵐ z ∂superpopJointMeasure μ P n,
      ‖orderedSpeciesFreq P z.1 z.2 r‖ ≤ (1 : ℝ) := by
    rw [superpopJointMeasure_of_measurable hP.measurable]
    have hm_set : MeasurableSet {ω : Ω | ∀ k, 0 ≤ P ω k ∧ P ω k ≤ 1} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun k ↦
        (measurableSet_le measurable_const ((measurable_pi_apply k).comp hP.measurable)).inter
          (measurableSet_le ((measurable_pi_apply k).comp hP.measurable) measurable_const)
    have hae_fst : ∀ᵐ z ∂(μ ⊗ₘ Kernel.comap (speciesSampleKernel n) P hP.measurable),
        ∀ k, 0 ≤ P z.1 k ∧ P z.1 k ≤ 1 :=
      Measure.ae_compProd_of_ae_fst _ hm_set ((hP.ae_nonneg.and hP.ae_le_one).mono fun ω h k ↦
        ⟨h.1 k, h.2 k⟩)
    refine hae_fst.mono fun z hz ↦ ?_
    rw [orderedSpeciesFreq_apply, Real.norm_of_nonneg (hz _).1]
    exact (hz _).2
  have hset : ({z : Ω × (Fin n → ℕ) | sampleFinpartition z.2 = π}) =
      Prod.snd ⁻¹' {x : Fin n → ℕ | sampleFinpartition x = π} := rfl
  rw [hset, hP.setIntegral_superpopJointMeasure_preimage_snd
    {x : Fin n → ℕ | sampleFinpartition x = π} hmeas_g.aestronglyMeasurable hbound_g]
  let e := sampleFinpartitionFiberEquiv π
  change (∑' x : {x : Fin n → ℕ // sampleFinpartition x = π},
      ∫ ω, (∏ i : Fin n, P ω (x.1 i)) * orderedSpeciesFreq P ω x.1 r ∂μ) = _
  rw [← e.symm.tsum_eq]
  have hterm : ∀ f : Fin π.parts.card ↪ ℕ,
      (∫ ω, (∏ i : Fin n, P ω ((e.symm f).1 i)) *
          orderedSpeciesFreq P ω (e.symm f).1 r ∂μ) =
      ∫ ω, (∏ j : Fin π.parts.card,
        P ω (f j) ^ ((orderedPartsEquiv π j).1.card + if j = ⟨r, hr⟩ then 1 else 0)) ∂μ := by
    intro f
    refine integral_congr_ae ?_
    filter_upwards with ω
    have hprod := prod_fiber_eq_prod_blockCard π (P ω) (e.symm f)
    have hf_eq : sampleFinpartitionFiberEquiv π (e.symm f) = f := e.apply_symm_apply f
    have happ_eq : orderedAppearanceSpecies (e.symm f).1 r = f ⟨r, hr⟩ := by
      rw [orderedAppearanceSpecies_eq_fiberEquiv π (e.symm f) hr, hf_eq]
    rw [hprod]
    simp_rw [hf_eq]
    rw [orderedSpeciesFreq_apply, happ_eq]
    have hsingle : P ω (f ⟨r, hr⟩) =
        ∏ j : Fin π.parts.card, if j = ⟨r, hr⟩ then P ω (f j) else 1 := by
      rw [Finset.prod_eq_single ⟨r, hr⟩]
      · simp
      · intro j _ hj
        exact ite_eq_right hj
      · simp
    rw [hsingle, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hj : j = ⟨r, hr⟩
    · subst hj; simp [pow_succ]
    · simp [hj]
  simp_rw [hterm]
  rw [kingmanEPPF_def]

/-- **Permutation invariance** (exchangeability) of `kingmanEPPF`: permuting the block sizes
$m : \mathrm{Fin}\,k \to \mathbb{N}$ by an equivalence
$\sigma : \mathrm{Fin}\,k \simeq \mathrm{Fin}\,k$ leaves `kingmanEPPF μ P m` unchanged. -/
theorem IsRandomDiscreteDist.kingmanEPPF_congr_perm
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    (_hP : IsRandomDiscreteDist μ P) {k : ℕ} (m : Fin k → ℕ) (σ : Equiv.Perm (Fin k)) :
    kingmanEPPF μ P (m ∘ σ) = kingmanEPPF μ P m := by
  rw [kingmanEPPF_def, kingmanEPPF_def]
  let e : (Fin k ↪ ℕ) ≃ (Fin k ↪ ℕ) :=
    { toFun := fun f ↦ σ.toEmbedding.trans f
      invFun := fun g ↦ σ.symm.toEmbedding.trans g
      left_inv := fun f ↦ by ext j; simp
      right_inv := fun g ↦ by ext j; simp }
  rw [← e.tsum_eq]
  congr 1 with f
  congr 1 with ω
  exact Fintype.prod_equiv σ (fun j ↦ P ω (e f j) ^ (m ∘ σ) j)
    (fun j ↦ P ω (f j) ^ m j) (fun _ ↦ rfl)

/-! ### 2. Exact Good-Turing theorem for general random discrete superpopulations -/

private lemma tsum_sampleProd_firstCount_fiber {p : ℕ → ℝ} (h0 : ∀ k, 0 ≤ p k) (h1 : HasSum p 1)
    {n : ℕ} (hn : 0 < n) (j l : ℕ) :
    (∑' x : Fin n → ℕ,
      if x ⟨0, hn⟩ = j ∧ superpopFirstCount hn x = l then ∏ i : Fin n, p (x i) else 0) =
    if 1 ≤ l then ((n - 1).choose (l - 1) : ℝ) * p j ^ l * (1 - p j) ^ (n - l) else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let e : (Fin (m + 1) → ℕ) ≃ ℕ × (Fin m → ℕ) := (Fin.consEquiv fun _ ↦ ℕ).symm
  rw [← e.symm.tsum_eq]
  have hsumm : Summable fun q : ℕ × (Fin m → ℕ) ↦
      if e.symm q ⟨0, hn⟩ = j ∧ superpopFirstCount hn (e.symm q) = l then
        ∏ i : Fin (m + 1), p (e.symm q i)
      else 0 := by
    refine Summable.of_nonneg_of_le
      (fun q ↦ by split_ifs <;> [exact sampleProd_nonneg h0 _; exact le_rfl])
      (fun q ↦ by split_ifs <;> [exact le_rfl; exact sampleProd_nonneg h0 _])
      ((Equiv.summable_iff e.symm).mpr (hasSum_sampleProd h0 h1 (m + 1)).summable)
  rw [hsumm.tsum_prod]
  have hterm_k : ∀ k : ℕ, ∀ y : Fin m → ℕ,
      (if e.symm (k, y) ⟨0, hn⟩ = j ∧ superpopFirstCount hn (e.symm (k, y)) = l then
        ∏ i : Fin (m + 1), p (e.symm (k, y) i) else 0) =
      if k = j ∧ 1 ≤ l ∧ superpopAbundance y j = l - 1 then
        p k * ∏ i : Fin m, p (y i)
      else 0 := by
    intro k y
    have hcons : (e.symm (k, y) : Fin (m + 1) → ℕ) = Fin.cons (α := fun _ ↦ ℕ) k y := rfl
    have hcons0 : e.symm (k, y) ⟨0, hn⟩ = k := by
      rw [hcons]; exact Fin.cons_zero (α := fun _ ↦ ℕ) k y
    have hprod : (∏ i : Fin (m + 1), p (e.symm (k, y) i)) = p k * ∏ i : Fin m, p (y i) := by
      rw [hcons, Fin.prod_univ_succ]; rfl
    have habund : superpopAbundance (e.symm (k, y)) k = superpopAbundance y k + 1 := by
      rw [superpopAbundance_def, superpopAbundance_def, hcons]
      have hpart : (Finset.univ.filter (fun i : Fin (m + 1) ↦
          Fin.cons (α := fun _ ↦ ℕ) k y i = k)) =
          insert 0 ((Finset.univ.filter (fun r : Fin m ↦ y r = k)).map
            ⟨Fin.succ, Fin.succ_injective (n := m)⟩) := by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro r
          simp
      rw [hpart, Finset.card_insert_of_notMem (by simp), Finset.card_map]
    have hfirst : superpopFirstCount hn (e.symm (k, y)) = superpopAbundance y k + 1 := by
      rw [superpopFirstCount_def, hcons0, habund]
    have hiff : (e.symm (k, y) ⟨0, hn⟩ = j ∧ superpopFirstCount hn (e.symm (k, y)) = l) ↔
        (k = j ∧ 1 ≤ l ∧ superpopAbundance y j = l - 1) := by
      rw [hcons0, hfirst]
      constructor
      · rintro ⟨rfl, hl⟩
        exact ⟨rfl, by omega, by omega⟩
      · rintro ⟨rfl, hl1, hy⟩
        exact ⟨rfl, by omega⟩
    by_cases hc : k = j ∧ 1 ≤ l ∧ superpopAbundance y j = l - 1
    · have hc' : e.symm (k, y) ⟨0, hn⟩ = j ∧ superpopFirstCount hn (e.symm (k, y)) = l :=
        hiff.mpr hc
      rw [ite_eq_left hc', ite_eq_left hc, hprod]
    · have hc' : ¬ (e.symm (k, y) ⟨0, hn⟩ = j ∧ superpopFirstCount hn (e.symm (k, y)) = l) :=
        fun h ↦ hc (hiff.mp h)
      rw [ite_eq_right hc', ite_eq_right hc]
  simp_rw [hterm_k]
  rw [tsum_eq_single j]
  · by_cases hl : 1 ≤ l
    · rw [ite_eq_left hl]
      have hfactor : (∑' y : Fin m → ℕ,
          if j = j ∧ 1 ≤ l ∧ superpopAbundance y j = l - 1 then
            p j * ∏ i : Fin m, p (y i) else 0) =
          p j * ∑' y : Fin m → ℕ,
            if superpopAbundance y j = l - 1 then ∏ i : Fin m, p (y i) else 0 := by
        rw [← tsum_mul_left]
        congr 1 with y
        by_cases hy : superpopAbundance y j = l - 1
        · have hc : j = j ∧ 1 ≤ l ∧ superpopAbundance y j = l - 1 := ⟨rfl, hl, hy⟩
          rw [ite_eq_left hc, ite_eq_left hy]
        · have hc : ¬ (j = j ∧ 1 ≤ l ∧ superpopAbundance y j = l - 1) := fun h ↦ hy h.2.2
          rw [ite_eq_right hc, ite_eq_right hy, mul_zero]
      have heq_sub : m.succ - 1 = m := by omega
      have hsub_sub : m - (l - 1) = m.succ - l := by omega
      rw [hfactor, tsum_sampleProd_abundance_eq h0 h1 j (l - 1), heq_sub, hsub_sub]
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hl
      subst hr
      simp only [Nat.add_sub_cancel]
      rw [pow_succ']
      ring
    · rw [ite_eq_right hl]
      have hz : (fun c : Fin m → ℕ ↦
          if j = j ∧ 1 ≤ l ∧ superpopAbundance c j = l - 1 then
            p j * ∏ i : Fin m, p (c i) else 0) = fun _ ↦ 0 := by
        funext c
        exact ite_eq_right fun h ↦ hl h.2.1
      rw [hz, tsum_zero]
  · intro k hkj
    have hz : (fun c : Fin m → ℕ ↦
        if k = j ∧ 1 ≤ l ∧ superpopAbundance c j = l - 1 then
          p k * ∏ i : Fin m, p (c i) else 0) = fun _ ↦ 0 := by
      funext c
      exact ite_eq_right fun h ↦ hkj h.1
    rw [hz, tsum_zero]

private lemma tsum_sampleProd_firstCount_eq {p : ℕ → ℝ} (h0 : ∀ k, 0 ≤ p k) (h1 : HasSum p 1)
    {n : ℕ} (hn : 0 < n) (l : ℕ) :
    (∑' x : Fin n → ℕ, if superpopFirstCount hn x = l then ∏ i : Fin n, p (x i) else 0) =
      if 1 ≤ l then
        ∑' j : ℕ, ((n - 1).choose (l - 1) : ℝ) * p j ^ l * (1 - p j) ^ (n - l)
      else 0 := by
  have hp1 : ∀ j, p j ≤ 1 := fun j ↦
    (Summable.le_tsum h1.summable j fun k _ ↦ h0 k).trans_eq h1.tsum_eq
  by_cases hl : 1 ≤ l
  · rw [ite_eq_left hl]
    have hnonneg_j : ∀ j : ℕ, 0 ≤ ((n - 1).choose (l - 1) : ℝ) * p j ^ l * (1 - p j) ^ (n - l) :=
      fun j ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (h0 j) l))
        (pow_nonneg (sub_nonneg.mpr (hp1 j)) _)
    have hbound_j : ∀ j : ℕ,
        ((n - 1).choose (l - 1) : ℝ) * p j ^ l * (1 - p j) ^ (n - l) ≤
          ((n - 1).choose (l - 1) : ℝ) * p j := by
      intro j
      obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hl
      rw [hr]
      have hpow1 : p j ^ (r + 1) ≤ p j := by
        rw [pow_succ']
        exact mul_le_of_le_one_right (h0 j) (pow_le_one₀ (h0 j) (hp1 j))
      have hpow2 : (1 - p j) ^ (n - (r + 1)) ≤ 1 :=
        pow_le_one₀ (sub_nonneg.mpr (hp1 j)) (sub_le_self _ (h0 j))
      calc
        ((n - 1).choose (r + 1 - 1) : ℝ) * p j ^ (r + 1) * (1 - p j) ^ (n - (r + 1))
          ≤ ((n - 1).choose (r + 1 - 1) : ℝ) * p j ^ (r + 1) * 1 :=
              mul_le_mul_of_nonneg_left hpow2 (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (h0 j) _))
        _ = ((n - 1).choose (r + 1 - 1) : ℝ) * p j ^ (r + 1) := mul_one _
        _ ≤ ((n - 1).choose (r + 1 - 1) : ℝ) * p j :=
            mul_le_mul_of_nonneg_left hpow1 (Nat.cast_nonneg _)
    have hsum_j : Summable fun j : ℕ ↦
        ((n - 1).choose (l - 1) : ℝ) * p j ^ l * (1 - p j) ^ (n - l) :=
      Summable.of_nonneg_of_le hnonneg_j hbound_j (h1.summable.mul_left _)
    have hsum_x : Summable fun x : Fin n → ℕ ↦
        if superpopFirstCount hn x = l then ∏ i : Fin n, p (x i) else 0 :=
      Summable.of_nonneg_of_le
        (fun x ↦ by split_ifs <;> [exact sampleProd_nonneg h0 x; exact le_rfl])
        (fun x ↦ by split_ifs <;> [exact le_rfl; exact sampleProd_nonneg h0 x])
        (hasSum_sampleProd h0 h1 n).summable
    rw [← ENNReal.toReal_ofReal (tsum_nonneg fun x ↦ by
        split_ifs <;> [exact sampleProd_nonneg h0 x; exact le_rfl]),
      ← ENNReal.toReal_ofReal (tsum_nonneg hnonneg_j)]
    congr 1
    rw [ENNReal.ofReal_tsum_of_nonneg
        (fun x ↦ by split_ifs <;> [exact sampleProd_nonneg h0 x; exact le_rfl]) hsum_x,
      ENNReal.ofReal_tsum_of_nonneg hnonneg_j hsum_j]
    trans ∑' x : Fin n → ℕ, ∑' j : ℕ,
        ENNReal.ofReal (if x ⟨0, hn⟩ = j ∧ superpopFirstCount hn x = l then
          ∏ i : Fin n, p (x i) else 0)
    · congr 1 with x
      rw [tsum_eq_single (x ⟨0, hn⟩)]
      · simp
      · intro j hj
        have hnot : ¬ (x ⟨0, hn⟩ = j ∧ superpopFirstCount hn x = l) := fun h ↦ hj h.1.symm
        rw [ite_eq_right hnot, ENNReal.ofReal_zero]
    · rw [tsum_comm]
      congr 1 with j
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun x ↦ by split_ifs <;> [exact sampleProd_nonneg h0 x; exact le_rfl])
        (Summable.of_nonneg_of_le
          (fun x ↦ by split_ifs <;> [exact sampleProd_nonneg h0 x; exact le_rfl])
          (fun x ↦ by split_ifs <;> [exact le_rfl; exact sampleProd_nonneg h0 x])
          (hasSum_sampleProd h0 h1 n).summable),
        tsum_sampleProd_firstCount_fiber h0 h1 hn j l, ite_eq_left hl]
  · rw [ite_eq_right hl]
    have hzero : ∀ x : Fin n → ℕ,
        (if superpopFirstCount hn x = l then ∏ i : Fin n, p (x i) else 0) = 0 := by
      intro x
      have hpos : 1 ≤ superpopFirstCount hn x := by
        rw [superpopFirstCount_def, superpopAbundance_def]
        exact Finset.card_pos.mpr ⟨⟨0, hn⟩, by simp⟩
      have hne : superpopFirstCount hn x ≠ l := fun hEq ↦ hl (hEq ▸ hpos)
      exact ite_eq_right hne
    simp_rw [superpopFirstCount_def, superpopAbundance_def] at hzero ⊢
    simp_rw [hzero]
    exact tsum_zero

private lemma measureReal_superpopFirstCount_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P : Ω → ℕ → ℝ} (hP : IsRandomDiscreteDist μ P)
    {n : ℕ} (hn : 0 < n) {l : ℕ} (hl : 1 ≤ l) :
    (superpopJointMeasure μ P n).real {z | superpopFirstCount hn z.2 = l} =
      ((n - 1).choose (l - 1) : ℝ) *
        ∫ ω, (∑' j : ℕ, P ω j ^ l * (1 - P ω j) ^ (n - l)) ∂μ := by
  let _ := hP.isProbabilityMeasure
  let _ := hP.isProbabilityMeasure_superpopJointMeasure n
  have hset : ({z : Ω × (Fin n → ℕ) | superpopFirstCount hn z.2 = l}) =
      Prod.snd ⁻¹' {x : Fin n → ℕ | superpopFirstCount hn x = l} := rfl
  rw [hset, hP.superpopJointMeasure_real_preimage_snd
    {x : Fin n → ℕ | superpopFirstCount hn x = l}]
  have hae : (fun ω ↦ ∑' x : Fin n → ℕ,
        ({x : Fin n → ℕ | superpopFirstCount hn x = l}).indicator
          (fun x ↦ ∏ i : Fin n, P ω (x i)) x) =ᵐ[μ]
      fun ω ↦ ((n - 1).choose (l - 1) : ℝ) *
        ∑' j : ℕ, P ω j ^ l * (1 - P ω j) ^ (n - l) := by
    filter_upwards [hP.ae_nonneg, hP.ae_hasSum] with ω h0 h1
    have hind : (∑' x : Fin n → ℕ,
        ({x : Fin n → ℕ | superpopFirstCount hn x = l}).indicator
          (fun x ↦ ∏ i : Fin n, P ω (x i)) x) =
        ∑' x : Fin n → ℕ,
          if superpopFirstCount hn x = l then ∏ i : Fin n, P ω (x i) else 0 := by
      congr 1 with x
      by_cases hx : superpopFirstCount hn x = l
      · have hx' : x ∈ {x : Fin n → ℕ | superpopFirstCount hn x = l} := hx
        rw [Set.indicator_of_mem hx', ite_eq_left hx]
      · have hx' : x ∉ {x : Fin n → ℕ | superpopFirstCount hn x = l} := hx
        rw [Set.indicator_of_notMem hx', ite_eq_right hx]
    rw [hind, tsum_sampleProd_firstCount_eq h0 h1 hn l, ite_eq_left hl, ← tsum_mul_left]
    congr 1 with j
    ring
  rw [integral_congr_ae hae, integral_const_mul]

private lemma setIntegral_superpopFirstPickFreq_firstCount {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P : Ω → ℕ → ℝ} (hP : IsRandomDiscreteDist μ P)
    {n : ℕ} (hn : 0 < n) {l : ℕ} (hl : 1 ≤ l) :
    ∫ z in {z : Ω × (Fin n → ℕ) | superpopFirstCount hn z.2 = l},
        superpopFirstPickFreq P hn z ∂superpopJointMeasure μ P n =
      ((n - 1).choose (l - 1) : ℝ) *
        ∫ ω, (∑' j : ℕ, P ω j ^ (l + 1) * (1 - P ω j) ^ (n - l)) ∂μ := by
  let _ := hP.isProbabilityMeasure
  let _ := hP.isProbabilityMeasure_superpopJointMeasure n
  have hmeas_g : Measurable (superpopFirstPickFreq P hn) :=
    measurable_superpopFirstPickFreq hP.measurable hn
  have hbound_g : ∀ᵐ z ∂superpopJointMeasure μ P n,
      ‖superpopFirstPickFreq P hn z‖ ≤ (1 : ℝ) := by
    rw [superpopJointMeasure_of_measurable hP.measurable]
    have hm_set : MeasurableSet {ω : Ω | ∀ k, 0 ≤ P ω k ∧ P ω k ≤ 1} := by
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun k ↦
        (measurableSet_le measurable_const ((measurable_pi_apply k).comp hP.measurable)).inter
          (measurableSet_le ((measurable_pi_apply k).comp hP.measurable) measurable_const)
    have hae_fst : ∀ᵐ z ∂(μ ⊗ₘ Kernel.comap (speciesSampleKernel n) P hP.measurable),
        ∀ k, 0 ≤ P z.1 k ∧ P z.1 k ≤ 1 :=
      Measure.ae_compProd_of_ae_fst _ hm_set ((hP.ae_nonneg.and hP.ae_le_one).mono fun ω h k ↦
        ⟨h.1 k, h.2 k⟩)
    refine hae_fst.mono fun z hz ↦ ?_
    rw [superpopFirstPickFreq_apply, Real.norm_of_nonneg (hz _).1]
    exact (hz _).2
  have hset : ({z : Ω × (Fin n → ℕ) | superpopFirstCount hn z.2 = l}) =
      Prod.snd ⁻¹' {x : Fin n → ℕ | superpopFirstCount hn x = l} := rfl
  rw [hset, hP.setIntegral_superpopJointMeasure_preimage_snd
    {x : Fin n → ℕ | superpopFirstCount hn x = l} hmeas_g.aestronglyMeasurable hbound_g]
  let S : Set (Fin n → ℕ) := {x : Fin n → ℕ | superpopFirstCount hn x = l}
  have hmeas_x : ∀ x : S, AEStronglyMeasurable
      (fun ω ↦ (∏ i : Fin n, P ω (x.1 i)) * superpopFirstPickFreq P hn (ω, x.1)) μ := by
    intro x
    have hm : Measurable fun ω ↦
        (∏ i : Fin n, P ω (x.1 i)) * P ω (x.1 ⟨0, hn⟩) :=
      (Finset.measurable_prod Finset.univ fun i _ ↦
        (measurable_pi_apply (x.1 i)).comp hP.measurable).mul
        ((measurable_pi_apply (x.1 ⟨0, hn⟩)).comp hP.measurable)
    simpa only [superpopFirstPickFreq_apply] using hm.aestronglyMeasurable
  have htsum_int :
      (∑' x : S, ∫ ω, (∏ i : Fin n, P ω (x.1 i)) *
          superpopFirstPickFreq P hn (ω, x.1) ∂μ) =
      ∫ ω, (∑' x : S, (∏ i : Fin n, P ω (x.1 i)) *
          superpopFirstPickFreq P hn (ω, x.1)) ∂μ := by
    symm
    refine MeasureTheory.integral_tsum hmeas_x ?_
    rw [← lintegral_tsum fun x ↦ (hmeas_x x).eNorm]
    have hae : ∀ᵐ ω ∂μ, (∑' x : S, ‖(∏ i : Fin n, P ω (x.1 i)) *
        superpopFirstPickFreq P hn (ω, x.1)‖ₑ) ≤ 1 := by
      filter_upwards [hP.ae_nonneg, hP.ae_hasSum, hP.ae_le_one] with ω h0 h1 hp1
      have hle_prod : ∀ x : S,
          ‖(∏ i : Fin n, P ω (x.1 i)) * superpopFirstPickFreq P hn (ω, x.1)‖ₑ ≤
          ENNReal.ofReal (∏ i : Fin n, P ω (x.1 i)) := by
        intro x
        rw [superpopFirstPickFreq_apply,
          Real.eNorm_eq_ofReal (mul_nonneg (sampleProd_nonneg h0 x.1) (h0 _))]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_of_le_one_right (sampleProd_nonneg h0 x.1) (hp1 _))
      calc
        (∑' x : S, ‖(∏ i : Fin n, P ω (x.1 i)) *
            superpopFirstPickFreq P hn (ω, x.1)‖ₑ)
          ≤ ∑' x : S, ENNReal.ofReal (∏ i : Fin n, P ω (x.1 i)) :=
              tsum_le_tsum hle_prod
        _ ≤ ∑' x : Fin n → ℕ, ENNReal.ofReal (∏ i : Fin n, P ω (x i)) :=
            tsum_comp_le_tsum_of_injective (g := fun x : Fin n → ℕ ↦
              ENNReal.ofReal (∏ i : Fin n, P ω (x i))) Subtype.coe_injective
        _ = ENNReal.ofReal (∑' x : Fin n → ℕ, ∏ i : Fin n, P ω (x i)) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun x ↦ sampleProd_nonneg h0 x)
              (hasSum_sampleProd h0 h1 n).summable).symm
        _ = 1 := by simp [(hasSum_sampleProd h0 h1 n).tsum_eq]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono_ae hae).trans_eq (by simp))
  rw [htsum_int]
  have hae_eval :
      (fun ω ↦ ∑' x : S, (∏ i : Fin n, P ω (x.1 i)) *
          superpopFirstPickFreq P hn (ω, x.1)) =ᵐ[μ]
      fun ω ↦ ((n - 1).choose (l - 1) : ℝ) *
        ∑' j : ℕ, P ω j ^ (l + 1) * (1 - P ω j) ^ (n - l) := by
    filter_upwards [hP.ae_nonneg, hP.ae_hasSum, hP.ae_le_one] with ω h0 h1 hp1
    have hnonneg_j : ∀ j : ℕ,
        0 ≤ ((n - 1).choose (l - 1) : ℝ) * P ω j ^ (l + 1) * (1 - P ω j) ^ (n - l) :=
      fun j ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (h0 j) _))
        (pow_nonneg (sub_nonneg.mpr (hp1 j)) _)
    have hbound_j : ∀ j : ℕ,
        ((n - 1).choose (l - 1) : ℝ) * P ω j ^ (l + 1) * (1 - P ω j) ^ (n - l) ≤
          ((n - 1).choose (l - 1) : ℝ) * P ω j := by
      intro j
      have hpow1 : P ω j ^ (l + 1) ≤ P ω j := by
        rw [pow_succ']
        exact mul_le_of_le_one_right (h0 j) (pow_le_one₀ (h0 j) (hp1 j))
      have hpow2 : (1 - P ω j) ^ (n - l) ≤ 1 :=
        pow_le_one₀ (sub_nonneg.mpr (hp1 j)) (sub_le_self _ (h0 j))
      calc
        ((n - 1).choose (l - 1) : ℝ) * P ω j ^ (l + 1) * (1 - P ω j) ^ (n - l)
          ≤ ((n - 1).choose (l - 1) : ℝ) * P ω j ^ (l + 1) * 1 :=
              mul_le_mul_of_nonneg_left hpow2 (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (h0 j) _))
        _ = ((n - 1).choose (l - 1) : ℝ) * P ω j ^ (l + 1) := mul_one _
        _ ≤ ((n - 1).choose (l - 1) : ℝ) * P ω j :=
            mul_le_mul_of_nonneg_left hpow1 (Nat.cast_nonneg _)
    have hsum_j : Summable fun j : ℕ ↦
        ((n - 1).choose (l - 1) : ℝ) * P ω j ^ (l + 1) * (1 - P ω j) ^ (n - l) :=
      Summable.of_nonneg_of_le hnonneg_j hbound_j (h1.summable.mul_left _)
    have hsum_S : Summable fun x : S ↦
        (∏ i : Fin n, P ω (x.1 i)) * superpopFirstPickFreq P hn (ω, x.1) := by
      have hsum_all : Summable fun x : Fin n → ℕ ↦
          (∏ i : Fin n, P ω (x i)) * superpopFirstPickFreq P hn (ω, x) :=
        Summable.of_nonneg_of_le
          (fun x ↦ mul_nonneg (sampleProd_nonneg h0 x)
            (by rw [superpopFirstPickFreq_apply]; exact h0 _))
          (fun x ↦ mul_le_of_le_one_right (sampleProd_nonneg h0 x)
            (by rw [superpopFirstPickFreq_apply]; exact hp1 _))
          (hasSum_sampleProd h0 h1 n).summable
      exact hsum_all.comp_injective Subtype.coe_injective
    have hnonneg_S : ∀ x : S,
        0 ≤ (∏ i : Fin n, P ω (x.1 i)) * superpopFirstPickFreq P hn (ω, x.1) := fun x ↦
      mul_nonneg (sampleProd_nonneg h0 x.1) (by rw [superpopFirstPickFreq_apply]; exact h0 _)
    rw [← ENNReal.toReal_ofReal (tsum_nonneg hnonneg_S)]
    have hmul_const : ((n - 1).choose (l - 1) : ℝ) *
        ∑' j : ℕ, P ω j ^ (l + 1) * (1 - P ω j) ^ (n - l) =
        ∑' j : ℕ, ((n - 1).choose (l - 1) : ℝ) * P ω j ^ (l + 1) * (1 - P ω j) ^ (n - l) := by
      rw [← tsum_mul_left]
      congr 1 with j
      ring
    rw [hmul_const, ← ENNReal.toReal_ofReal (tsum_nonneg hnonneg_j)]
    congr 1
    rw [ENNReal.ofReal_tsum_of_nonneg hnonneg_S hsum_S,
      ENNReal.ofReal_tsum_of_nonneg hnonneg_j hsum_j]
    have hsub_eq : (∑' x : S, ENNReal.ofReal
        ((∏ i : Fin n, P ω (x.1 i)) * superpopFirstPickFreq P hn (ω, x.1))) =
        ∑' x : Fin n → ℕ, S.indicator (fun x ↦ ENNReal.ofReal
          ((∏ i : Fin n, P ω (x i)) * superpopFirstPickFreq P hn (ω, x))) x :=
      tsum_subtype S (fun x ↦ ENNReal.ofReal
        ((∏ i : Fin n, P ω (x i)) * superpopFirstPickFreq P hn (ω, x)))
    rw [hsub_eq]
    trans ∑' x : Fin n → ℕ, ∑' j : ℕ,
        ENNReal.ofReal (if x ⟨0, hn⟩ = j ∧ superpopFirstCount hn x = l then
          (∏ i : Fin n, P ω (x i)) * P ω j else 0)
    · congr 1 with x
      rw [tsum_eq_single (x ⟨0, hn⟩)]
      · by_cases hx : superpopFirstCount hn x = l
        · have hxS : x ∈ S := hx
          rw [Set.indicator_of_mem hxS, superpopFirstPickFreq_apply,
            ite_eq_left ⟨rfl, hx⟩]
        · have hxS : x ∉ S := hx
          have hnot : ¬ (x ⟨0, hn⟩ = x ⟨0, hn⟩ ∧ superpopFirstCount hn x = l) := fun h ↦ hx h.2
          rw [Set.indicator_of_notMem hxS, ite_eq_right hnot, ENNReal.ofReal_zero]
      · intro j hj
        have hnot : ¬ (x ⟨0, hn⟩ = j ∧ superpopFirstCount hn x = l) := fun h ↦ hj h.1.symm
        rw [ite_eq_right hnot, ENNReal.ofReal_zero]
    · rw [tsum_comm]
      congr 1 with j
      have hfactor_x : (∑' x : Fin n → ℕ, ENNReal.ofReal
          (if x ⟨0, hn⟩ = j ∧ superpopFirstCount hn x = l then
            (∏ i : Fin n, P ω (x i)) * P ω j else 0)) =
          ENNReal.ofReal (P ω j * ∑' x : Fin n → ℕ,
            if x ⟨0, hn⟩ = j ∧ superpopFirstCount hn x = l then
              ∏ i : Fin n, P ω (x i) else 0) := by
        have hsumm_x : Summable fun x : Fin n → ℕ ↦
            if x ⟨0, hn⟩ = j ∧ superpopFirstCount hn x = l then
              ∏ i : Fin n, P ω (x i) else 0 :=
          Summable.of_nonneg_of_le
            (fun x ↦ by split_ifs <;> [exact sampleProd_nonneg h0 x; exact le_rfl])
            (fun x ↦ by split_ifs <;> [exact le_rfl; exact sampleProd_nonneg h0 x])
            (hasSum_sampleProd h0 h1 n).summable
        rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
          (fun x ↦ mul_nonneg (h0 j)
            (by split_ifs <;> [exact sampleProd_nonneg h0 x; exact le_rfl]))
          (hsumm_x.mul_left (P ω j))]
        congr 1 with x
        split_ifs with h
        · rw [mul_comm]
        · simp
      rw [hfactor_x, tsum_sampleProd_firstCount_fiber h0 h1 hn j l, ite_eq_left hl]
      congr 1
      rw [pow_succ (P ω j) l]
      ring
  rw [integral_congr_ae hae_eval, integral_const_mul]

private lemma superpopFirstCount_bounds_of_ne_zero
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    {n l : ℕ} (hn : 0 < n)
    (hcond : superpopJointMeasure μ P n {z | superpopFirstCount hn z.2 = l} ≠ 0) :
    1 ≤ l ∧ l ≤ n := by
  by_contra hnot
  have hzero : ({z : Ω × (Fin n → ℕ) | superpopFirstCount hn z.2 = l} :
      Set (Ω × (Fin n → ℕ))) = ∅ := by
    ext ⟨ω, x⟩
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hEq
    have h1 : 1 ≤ superpopFirstCount hn x := by
      rw [superpopFirstCount_def, superpopAbundance_def]
      exact Finset.card_pos.mpr ⟨⟨0, hn⟩, by simp⟩
    have h2 : superpopFirstCount hn x ≤ n := by
      rw [superpopFirstCount_def, superpopAbundance_def]
      exact (Finset.card_filter_le _ _).trans_eq (by simp)
    omega
  rw [hzero, measure_empty] at hcond
  exact hcond rfl

/-- **General superpopulation exact Good-Turing identity (population series form)**:
for $0 < n$ and any conditioning multiplicity $l$ with nonzero event probability
$\mu_{\mathrm{joint}}(\{N_{1,n} = l\}) \neq 0$,
$\mathbb{E}[\tilde{P}_1 \mid N_{1,n} = l] =
  \frac{\int_\Omega \sum_{j=0}^\infty P_\omega(j)^{l+1} (1 - P_\omega(j))^{n - l}\,d\mu(\omega)}
       {\int_\Omega \sum_{j=0}^\infty P_\omega(j)^l (1 - P_\omega(j))^{n - l}\,d\mu(\omega)}$. -/
theorem IsRandomDiscreteDist.integral_superpopFirstPickFreq_cond_eq_tsum_ratio
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    (hP : IsRandomDiscreteDist μ P) {n : ℕ} (hn : 0 < n) {l : ℕ}
    (hcond : superpopJointMeasure μ P n {z | superpopFirstCount hn z.2 = l} ≠ 0) :
    ∫ z, superpopFirstPickFreq P hn z
        ∂((superpopJointMeasure μ P n)[|{z | superpopFirstCount hn z.2 = l}]) =
      (∫ ω, (∑' j : ℕ, P ω j ^ (l + 1) * (1 - P ω j) ^ (n - l)) ∂μ) /
        (∫ ω, (∑' j : ℕ, P ω j ^ l * (1 - P ω j) ^ (n - l)) ∂μ) := by
  let _ := hP.isProbabilityMeasure_superpopJointMeasure n
  obtain ⟨hl₁, _hl₂⟩ := superpopFirstCount_bounds_of_ne_zero hn hcond
  rw [ProbabilityTheory.cond, integral_smul_measure,
    setIntegral_superpopFirstPickFreq_firstCount hP hn hl₁,
    ENNReal.toReal_inv, ← measureReal_def,
    measureReal_superpopFirstCount_eq hP hn hl₁]
  have hchoose_pos : ((n - 1).choose (l - 1) : ℝ) ≠ 0 := by
    have hle : l - 1 ≤ n - 1 := by omega
    exact Nat.cast_ne_zero.mpr (Nat.choose_pos hle).ne'
  rw [smul_eq_mul, inv_mul_eq_div, mul_div_mul_left _ _ hchoose_pos]

/-- **General superpopulation exact Good-Turing identity (structural distribution form)**:
for $0 < n$ and nonzero conditioning event $\mu_{\mathrm{joint}}(\{N_{1,n} = l\}) \neq 0$,
$\mathbb{E}[\tilde{P}_1 \mid N_{1,n} = l] =
  \frac{\int q^l (1 - q)^{n - l}\,d\nu(q)}
       {\int q^{l-1} (1 - q)^{n - l}\,d\nu(q)}$. -/
theorem IsRandomDiscreteDist.integral_superpopFirstPickFreq_cond_eq_structural_ratio
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    (hP : IsRandomDiscreteDist μ P) {n : ℕ} (hn : 0 < n) {l : ℕ}
    (hcond : superpopJointMeasure μ P n {z | superpopFirstCount hn z.2 = l} ≠ 0) :
    ∫ z, superpopFirstPickFreq P hn z
        ∂((superpopJointMeasure μ P n)[|{z | superpopFirstCount hn z.2 = l}]) =
      (∫ q, q ^ l * (1 - q) ^ (n - l) ∂structuralMeasure μ P) /
        (∫ q, q ^ (l - 1) * (1 - q) ^ (n - l) ∂structuralMeasure μ P) := by
  obtain ⟨hl₁, _⟩ := superpopFirstCount_bounds_of_ne_zero hn hcond
  rw [hP.integral_superpopFirstPickFreq_cond_eq_tsum_ratio hn hcond]
  have hnum :
      ∫ ω, (∑' j : ℕ, P ω j ^ (l + 1) * (1 - P ω j) ^ (n - l)) ∂μ =
      ∫ q, q ^ l * (1 - q) ^ (n - l) ∂structuralMeasure μ P := by
    have h1 := hP.integral_tsum_eq_structuralMeasure
      (f := fun q ↦ q ^ (l + 1) * (1 - q) ^ (n - l))
      ((measurable_id.pow_const (l + 1)).mul ((measurable_const.sub measurable_id).pow_const _))
      (by simp)
      (fun q hq ↦ mul_nonneg (pow_nonneg hq.1 _) (pow_nonneg (sub_nonneg.mpr hq.2) _))
      ⟨1, zero_le_one, fun q hq ↦ by
        have hpow1 : q ^ (l + 1) ≤ q := by
          rw [pow_succ']
          exact mul_le_of_le_one_right hq.1.le (pow_le_one₀ hq.1.le hq.2)
        have hpow2 : (1 - q) ^ (n - l) ≤ 1 :=
          pow_le_one₀ (sub_nonneg.mpr hq.2) (sub_le_self _ hq.1.le)
        calc
          q ^ (l + 1) * (1 - q) ^ (n - l) ≤ q ^ (l + 1) * 1 :=
            mul_le_mul_of_nonneg_left hpow2 (pow_nonneg hq.1.le _)
          _ = q ^ (l + 1) := mul_one _
          _ ≤ 1 * q := by rw [one_mul]; exact hpow1⟩
    rw [h1]
    refine integral_congr_ae ?_
    filter_upwards [hP.ae_mem_Ioc_structuralMeasure] with q hq
    rw [pow_succ']
    field_simp [hq.1.ne']
  have hden :
      ∫ ω, (∑' j : ℕ, P ω j ^ l * (1 - P ω j) ^ (n - l)) ∂μ =
      ∫ q, q ^ (l - 1) * (1 - q) ^ (n - l) ∂structuralMeasure μ P := by
    have h1 := hP.integral_tsum_eq_structuralMeasure
      (f := fun q ↦ q ^ l * (1 - q) ^ (n - l))
      ((measurable_id.pow_const l).mul ((measurable_const.sub measurable_id).pow_const _))
      (by
        have hl0 : l ≠ 0 := by omega
        simp [zero_pow hl0])
      (fun q hq ↦ mul_nonneg (pow_nonneg hq.1 _) (pow_nonneg (sub_nonneg.mpr hq.2) _))
      ⟨1, zero_le_one, fun q hq ↦ by
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hl₁
        rw [hr]
        have hpow1 : q ^ (r + 1) ≤ q := by
          rw [pow_succ']
          exact mul_le_of_le_one_right hq.1.le (pow_le_one₀ hq.1.le hq.2)
        have hpow2 : (1 - q) ^ (n - (r + 1)) ≤ 1 :=
          pow_le_one₀ (sub_nonneg.mpr hq.2) (sub_le_self _ hq.1.le)
        calc
          q ^ (r + 1) * (1 - q) ^ (n - (r + 1)) ≤ q ^ (r + 1) * 1 :=
            mul_le_mul_of_nonneg_left hpow2 (pow_nonneg hq.1.le _)
          _ = q ^ (r + 1) := mul_one _
          _ ≤ 1 * q := by rw [one_mul]; exact hpow1⟩
    rw [h1]
    refine integral_congr_ae ?_
    filter_upwards [hP.ae_mem_Ioc_structuralMeasure] with q hq
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hl₁
    rw [hr, Nat.add_sub_cancel, pow_succ']
    field_simp [hq.1.ne']
  rw [hnum, hden]

/-- **General superpopulation exact Good-Turing identity (expected frequency-count ratio)**:
for $0 < n$ and nonzero conditioning event $\mu_{\mathrm{joint}}(\{N_{1,n} = l\}) \neq 0$,
$\mathbb{E}[\tilde{P}_1 \mid N_{1,n} = l] =
  \frac{l + 1}{n + 1} \frac{\mathbb{E}[C_{l+1, n+1}]}{\mathbb{E}[C_{l, n}]}$. -/
theorem IsRandomDiscreteDist.integral_superpopFirstPickFreq_cond_eq_freqCount_ratio
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Ω → ℕ → ℝ}
    (hP : IsRandomDiscreteDist μ P) {n : ℕ} (hn : 0 < n) {l : ℕ}
    (hcond : superpopJointMeasure μ P n {z | superpopFirstCount hn z.2 = l} ≠ 0) :
    ∫ z, superpopFirstPickFreq P hn z
        ∂((superpopJointMeasure μ P n)[|{z | superpopFirstCount hn z.2 = l}]) =
      ((l + 1 : ℝ) / (n + 1 : ℝ)) *
        ((∫ y, (superpopFreqCount (l + 1) y.2 : ℝ) ∂superpopJointMeasure μ P (n + 1)) /
          (∫ x, (superpopFreqCount l x.2 : ℝ) ∂superpopJointMeasure μ P n)) := by
  obtain ⟨hl₁, hl₂⟩ := superpopFirstCount_bounds_of_ne_zero hn hcond
  rw [hP.integral_superpopFirstPickFreq_cond_eq_structural_ratio hn hcond,
    hP.integral_superpopFreqCount_eq_structural (n + 1) (by omega),
    hP.integral_superpopFreqCount_eq_structural n hl₁]
  simp only [Nat.add_sub_cancel, Nat.add_sub_add_right]
  have hchoose_id :
      ((n + 1).choose (l + 1) : ℝ) * (l + 1 : ℝ) = (n + 1 : ℝ) * (n.choose l : ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq n l).symm
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hc0 : (n.choose l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hl₂).ne'
  set A := ∫ q, q ^ l * (1 - q) ^ (n - l) ∂structuralMeasure μ P
  set B := ∫ q, q ^ (l - 1) * (1 - q) ^ (n - l) ∂structuralMeasure μ P
  calc
    A / B = (((n + 1 : ℝ) * (n.choose l : ℝ)) * A) / ((n + 1 : ℝ) * ((n.choose l : ℝ) * B)) := by
      rw [← mul_assoc (n + 1 : ℝ) (n.choose l : ℝ) B,
        mul_div_mul_left A B (mul_ne_zero hn1 hc0)]
    _ = ((((n + 1).choose (l + 1) : ℝ) * (l + 1 : ℝ)) * A) /
          ((n + 1 : ℝ) * ((n.choose l : ℝ) * B)) := by
      rw [hchoose_id]
    _ = ((l + 1 : ℝ) / (n + 1 : ℝ)) *
          ((((n + 1).choose (l + 1) : ℝ) * A) / ((n.choose l : ℝ) * B)) := by
      rw [div_mul_div_comm]
      congr 1
      ring

end Papers.arxiv_1901_09665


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

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Topology.Instances.ZMod
public import Papers.arxiv_1907_00404.OperatorRingTopology

import Mathlib.Data.Rat.Denumerable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Counterexamples to Source Discrepancies and Non-Vacuity Witnesses

Formal counterexamples verifying four local mathematical discrepancies in Nikolay Dubrovin,
"Topological linear spaces of formal linear sums and continuous linear operators"
(`arXiv:1907.00404v1`), under all standing hypotheses of the paper, together with non-degenerate
joint-hypothesis witnesses for the main theorems:

1. `Example \ref{top}` (3) (`main.tex:566-567`): `(FunctSpace ℚ K (coAcc ℚ), T(coAcc ℚ))` fails
   to be first-countable, yet IS separable whenever `K` is countable (`erratum_example_top_3`,
   `erratum_example_top_3_rat`, `erratum_example_top_3_zmod2`).
2. `Lemma \ref{prop:MM}` (`main.tex:1427-1430`): without `IsBalanced`, a proper filter
   `nonBalancedProdFilter ≤ Filter.cofinite` with trivial involution and the identity matrix
   `matUnit` satisfy `SatisfiesM1` and `SatisfiesM2` while `zeroSet Φ ∉ dekFilter 𝔉 𝔉⊥*`
   (`erratum_lemma_prop_MM`).
3. `Corollary \ref{cor}` (`main.tex:1700-1705`): for Dubrovin's proper, self-adjoint, balanced
   filter `coDcc StarInt`, the inverse of `pairingDualEquiv` is not continuous from the weak dual
   topology to `T(𝔊⊥*)` (`erratum_cor_not_continuous_symm`,
   `erratum_cor_not_continuous_symm_zmod2`).
4. `Proposition \ref{cc}` (`main.tex:1996-2028`): for balanced proper filters
   `𝔊 = Filter.cofinite` and `ℌ = coDcc StarInt`, a sequence `propCCMatrix K n` converges to `0`
   in `T(⟨ℌ, 𝔊⊥*⟩)` while neither `Φ_n · a` converges in `T(𝔊)` nor `γ · Φ_n` converges in
   `T(ℌ⊥*)` (`erratum_prop_cc_fails`, `erratum_prop_cc_fails_zmod2`,
   `erratum_prop_cc_fails_rat`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_1907_00404

open Filter TopologicalSpace
open scoped Topology

/-! ### Note 1: `Example \ref{top}` (3) (`main.tex:566-567`) -/

section Erratum1

/-- `Example \ref{top}` (3) (`main.tex:566-567`): `FunctSpace ℚ K (coAcc ℚ)` is not
first-countable, yet it is separable whenever `K` is countable (refuting the source's deduction
"in particular, this space is not separable"). -/
theorem erratum_example_top_3 (K : Type*) [DivisionRing K] [Countable K] :
    ¬ FirstCountableTopology (FunctSpace ℚ K (coAcc ℚ)) ∧
      SeparableSpace (FunctSpace ℚ K (coAcc ℚ)) :=
  ⟨not_firstCountableTopology_functSpace_coAcc_rat K,
    separableSpace_functSpace_coAcc_rat_of_countable K⟩

/-- Specialization of `erratum_example_top_3` to `K = ℚ`. -/
theorem erratum_example_top_3_rat :
    ¬ FirstCountableTopology (FunctSpace ℚ ℚ (coAcc ℚ)) ∧
      SeparableSpace (FunctSpace ℚ ℚ (coAcc ℚ)) :=
  erratum_example_top_3 ℚ

/-- Specialization of `erratum_example_top_3` to `K = ZMod 2`. -/
theorem erratum_example_top_3_zmod2 :
    ¬ FirstCountableTopology (FunctSpace ℚ (ZMod 2) (coAcc ℚ)) ∧
      SeparableSpace (FunctSpace ℚ (ZMod 2) (coAcc ℚ)) :=
  erratum_example_top_3 (ZMod 2)

end Erratum1

/-! ### Note 2: `Lemma \ref{prop:MM}` (`main.tex:1427-1430`) -/

section Erratum2

/-- Proper non-balanced filter on `IdStar (ℕ × ℕ)` (`(Filter.atTop).prod Filter.cofinite` lifted
to `IdStar (ℕ × ℕ)`): sets missing only finitely many entries on every row `m ≥ N`. -/
def nonBalancedProdFilter : Filter (IdStar (ℕ × ℕ)) where
  sets :=
    {X : Set (IdStar (ℕ × ℕ)) |
      ∃ N : ℕ, ∀ m ≥ N, {n : ℕ | (⟨(m, n)⟩ : IdStar (ℕ × ℕ)) ∉ X}.Finite}
  univ_sets := ⟨0, fun _ _ ↦ by simp⟩
  sets_of_superset {X Y} hX hXY := by
    rcases hX with ⟨N, hN⟩
    exact ⟨N, fun m hm ↦ (hN m hm).subset fun n hn hnx ↦ hn (hXY hnx)⟩
  inter_sets {X Y} hX hY := by
    rcases hX with ⟨N₁, hN₁⟩
    rcases hY with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun m hm ↦ ?_⟩
    refine ((hN₁ m ((le_max_left _ _).trans hm)).union
      (hN₂ m ((le_max_right _ _).trans hm))).subset fun n hn ↦ ?_
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, not_and] at hn
    by_cases hnx : (⟨(m, n)⟩ : IdStar (ℕ × ℕ)) ∈ X
    · exact Or.inr (hn hnx)
    · exact Or.inl hnx

/-- Unfolding of `nonBalancedProdFilter.sets`. -/
theorem nonBalancedProdFilter_sets_eq :
    nonBalancedProdFilter.sets =
      {X : Set (IdStar (ℕ × ℕ)) |
        ∃ N : ℕ, ∀ m ≥ N, {n : ℕ | (⟨(m, n)⟩ : IdStar (ℕ × ℕ)) ∉ X}.Finite} := by rfl

/-- Membership characterization for `nonBalancedProdFilter`. -/
@[simp] theorem mem_nonBalancedProdFilter_iff {X : Set (IdStar (ℕ × ℕ))} :
    X ∈ nonBalancedProdFilter ↔
      ∃ N : ℕ, ∀ m ≥ N, {n : ℕ | (⟨(m, n)⟩ : IdStar (ℕ × ℕ)) ∉ X}.Finite := by rfl

/-- `nonBalancedProdFilter` is a proper filter (`NeBot`). -/
theorem nonBalancedProdFilter_neBot : nonBalancedProdFilter.NeBot := by
  rw [neBot_iff_empty_notMem, mem_nonBalancedProdFilter_iff]
  rintro ⟨N, hN⟩
  have hfin : (Set.univ : Set ℕ).Finite := by
    simpa only [Set.notMem_empty, not_false_eq_true, Set.ofPred_true] using hN N le_rfl
  exact Set.infinite_univ hfin

/-- `nonBalancedProdFilter` contains the cofinite filter (`≤ Filter.cofinite`). -/
theorem nonBalancedProdFilter_le_cofinite : nonBalancedProdFilter ≤ Filter.cofinite := by
  intro X hX
  rw [Filter.mem_cofinite] at hX
  rw [mem_nonBalancedProdFilter_iff]
  refine ⟨0, fun m _ ↦ ?_⟩
  exact hX.preimage fun n₁ _ n₂ _ h ↦ (Prod.ext_iff.mp (congrArg IdStar.val h)).2

/-- The perpendicular filter of `nonBalancedProdFilter` is `Filter.cofinite`. -/
theorem filterPerp_nonBalancedProdFilter :
    filterPerp nonBalancedProdFilter = Filter.cofinite := by
  refine le_antisymm (filterPerp_le_cofinite nonBalancedProdFilter) fun A hA ↦ ?_
  rw [Filter.mem_cofinite]
  by_contra hinf
  by_cases hrow : ∃ m₀ : ℕ, {n : ℕ | (⟨(m₀, n)⟩ : IdStar (ℕ × ℕ)) ∉ A}.Infinite
  · rcases hrow with ⟨m₀, hm₀⟩
    let X : Set (IdStar (ℕ × ℕ)) := {x | m₀ + 1 ≤ x.val.1}
    have hX : X ∈ nonBalancedProdFilter := by
      rw [mem_nonBalancedProdFilter_iff]
      refine ⟨m₀ + 1, fun m hm ↦ ?_⟩
      have hemp : {n : ℕ | (⟨(m, n)⟩ : IdStar (ℕ × ℕ)) ∉ X} = ∅ := by
        ext n
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not, X]
        exact hm
      rw [hemp]; exact Set.finite_empty
    have hfin := mem_filterPerp_iff_inter_compl_finite.mp hA X hX
    have hfin' : {n : ℕ | (⟨(m₀, n)⟩ : IdStar (ℕ × ℕ)) ∉ A}.Finite := by
      refine hfin.preimage (f := fun n ↦ ⟨(m₀, n)⟩)
        (fun n₁ _ n₂ _ h ↦ (Prod.ext_iff.mp (congrArg IdStar.val h)).2) |>.subset fun n hn ↦ ?_
      exact ⟨hn, by simp [X]⟩
    exact hm₀ hfin'
  · push Not at hrow
    have hAmem : A ∈ nonBalancedProdFilter :=
      mem_nonBalancedProdFilter_iff.mpr ⟨0, fun m _ ↦ hrow m⟩
    have hfin := mem_filterPerp_iff_inter_compl_finite.mp hA A hAmem
    rw [Set.inter_self] at hfin
    exact hinf hfin

/-- `nonBalancedProdFilter` is not balanced (`𝔉⊥⊥ = ⊥ ≠ 𝔉`). -/
theorem not_isBalanced_nonBalancedProdFilter : ¬ IsBalanced nonBalancedProdFilter := by
  intro hbal
  rw [isBalanced_iff, filterPerp_nonBalancedProdFilter, filterPerp_cofinite] at hbal
  exact nonBalancedProdFilter_neBot.ne hbal.symm

/-- `Lemma \ref{prop:MM}` counterexample: without `IsBalanced`, `(m1)` and `(m2)` do not imply
`zeroSet (Function.uncurry Φ) ∈ dekFilter 𝔉 (filterAdjoint 𝔉)`. -/
theorem erratum_lemma_prop_MM :
    let 𝔉 := nonBalancedProdFilter
    let Φ := matUnit (IdStar (ℕ × ℕ)) ℚ
    𝔉.NeBot ∧ 𝔉 ≤ Filter.cofinite ∧
      SatisfiesM1 𝔉 𝔉 Φ ∧ SatisfiesM2 𝔉 𝔉 Φ ∧
        zeroSet (Function.uncurry Φ) ∉ dekFilter 𝔉 (filterAdjoint 𝔉) := by
  intro 𝔉 Φ
  refine ⟨nonBalancedProdFilter_neBot, nonBalancedProdFilter_le_cofinite, ?_, ?_, ?_⟩
  · rw [satisfiesM1_iff]
    intro B hB
    rw [filterPerp_nonBalancedProdFilter, Filter.mem_cofinite] at hB
    have hrow_mem : ∀ s : IdStar (ℕ × ℕ),
        zeroSet (matRow Φ s) ∈ (Filter.cofinite : Filter (IdStar (ℕ × ℕ))) := fun s ↦ by
      rw [Filter.mem_cofinite, zeroSet_compl_eq_support]
      refine (Set.finite_singleton s).subset fun g hg ↦ ?_
      by_contra hne
      have hne' : s ≠ Star.star g := fun h ↦ hne (by simpa [star_trivial] using h.symm)
      exact hg (by simpa [matRow_apply, Φ] using matUnit_apply_ne_star (K := ℚ) hne')
    have hfin_int : (⋂ s ∈ Bᶜ, zeroSet (matRow Φ s)) ∈
        (Filter.cofinite : Filter (IdStar (ℕ × ℕ))) :=
      (Filter.biInter_mem hB).mpr fun s _ ↦ hrow_mem s
    rw [filterAdjoint_apply, filterPerp_nonBalancedProdFilter]
    simpa only [filterStar_cofinite] using hfin_int
  · rw [satisfiesM2_iff]
    intro A hA
    refine Filter.mem_of_superset hA fun s hs ↦ Set.mem_iInter₂.mpr fun t ht ↦ ?_
    rw [mem_zeroSet_iff, matCol_apply]
    have hne : s ≠ Star.star (Star.star t) := fun h ↦ ht (by rw [star_star] at h; exact h ▸ hs)
    exact matUnit_apply_ne_star hne
  · intro hdek
    rw [mem_dekFilter_iff] at hdek
    have hemp : (∅ : Set (IdStar (ℕ × ℕ))) ∈ filterPerp (filterAdjoint 𝔉) := by
      have hadj : filterAdjoint 𝔉 = Filter.cofinite := by
        rw [filterAdjoint_apply, filterPerp_nonBalancedProdFilter, filterStar_cofinite]
      rw [hadj, filterPerp_cofinite]
      exact Filter.mem_bot
    rcases hdek.1 ∅ hemp with ⟨B', hB', hsub⟩
    obtain ⟨x, hx⟩ := nonBalancedProdFilter_neBot.nonempty_of_mem hB'
    have h0 : (x, x) ∈ B' ×ˢ (∅ : Set (IdStar (ℕ × ℕ)))ᶜ := ⟨hx, Set.notMem_empty x⟩
    have hz : Function.uncurry Φ (x, x) = 0 := mem_zeroSet_iff.mp (hsub h0)
    change Φ x x = 0 at hz
    have h1 : Φ x x = 1 := matUnit_apply_star (K := ℚ) (by simp [star_trivial])
    exact one_ne_zero (h1.symm.trans hz)

end Erratum2

/-! ### `StarInt` carrier and `coDcc StarInt` properties -/

section StarIntCarrier

/-- Integers equipped with negation `star x = -x` and standard linear order, providing Dubrovin's
proper, self-adjoint, balanced filter `coDcc StarInt` without orphan instances on `ℤ`. -/
@[ext] structure StarInt where
  /-- Underlying integer. -/
  val : ℤ

instance instDecidableEqStarInt : DecidableEq StarInt :=
  fun a b ↦ decidable_of_iff (a.val = b.val) ⟨StarInt.ext, congrArg StarInt.val⟩

instance instLinearOrderStarInt : LinearOrder StarInt :=
  LinearOrder.lift' StarInt.val fun _ _ h ↦ StarInt.ext h

instance instStarStarInt : Star StarInt := ⟨fun x ↦ ⟨-x.val⟩⟩

instance instInvolutiveStarStarInt : InvolutiveStar StarInt :=
  ⟨fun x ↦ StarInt.ext (neg_neg x.val)⟩

/-- Involution evaluation on `StarInt`. -/
@[simp] theorem starInt_star (x : StarInt) : Star.star x = ⟨-x.val⟩ := rfl

/-- Order characterization on `StarInt`. -/
@[simp] theorem starInt_le_iff (a b : StarInt) : a ≤ b ↔ a.val ≤ b.val := Iff.rfl

/-- Strict order characterization on `StarInt`. -/
@[simp] theorem starInt_lt_iff (a b : StarInt) : a < b ↔ a.val < b.val := Iff.rfl

/-- `StarInt` is infinite. -/
theorem infinite_starInt : Infinite StarInt :=
  Infinite.of_injective (fun z : ℤ ↦ (⟨z⟩ : StarInt)) fun _ _ h ↦ congrArg StarInt.val h

/-- `coDcc StarInt` is a proper filter. -/
theorem coDcc_starInt_neBot : (coDcc StarInt).NeBot := by
  refine coDcc_neBot_iff_exists_strictAnti.mpr ⟨fun n ↦ ⟨-(n : ℤ)⟩, fun m n hmn ↦ ?_⟩
  rw [starInt_lt_iff]
  exact Int.neg_lt_neg (Int.ofNat_lt.mpr hmn)

/-- `coDcc StarInt` contains `Filter.cofinite`. -/
theorem coDcc_starInt_le_cofinite : coDcc StarInt ≤ Filter.cofinite := coDcc_le_cofinite

/-- `coDcc StarInt` is balanced. -/
theorem coDcc_starInt_isBalanced : IsBalanced (coDcc StarInt) := isBalanced_coDcc StarInt

/-- Negation maps `coAcc StarInt` to `coDcc StarInt`. -/
theorem filterStar_coAcc_starInt : filterStar (coAcc StarInt) = coDcc StarInt := by
  ext s
  rw [mem_filterStar_iff, mem_coAcc_iff_no_strictMono, mem_coDcc_iff_no_strictAnti]
  rw [show (Star.star '' s)ᶜ = Star.star '' sᶜ from Equiv.Perm.star.image_compl s |>.symm]
  constructor
  · intro h f hf hmem
    refine h (fun n ↦ Star.star (f n)) (fun m n hmn ↦ ?_) (fun n ↦ ⟨f n, hmem n, rfl⟩)
    dsimp only
    rw [starInt_lt_iff, starInt_star, starInt_star]
    exact Int.neg_lt_neg (hf hmn)
  · intro h f hf hmem
    refine h (fun n ↦ Star.star (f n)) (fun m n hmn ↦ ?_) fun n ↦ ?_
    · dsimp only
      rw [starInt_lt_iff, starInt_star, starInt_star]
      exact Int.neg_lt_neg (hf hmn)
    · rcases hmem n with ⟨x, hx, hfx⟩
      rw [← hfx, star_star]
      exact hx

/-- `coDcc StarInt` equals its own adjoint filter. -/
theorem filterAdjoint_coDcc_starInt : filterAdjoint (coDcc StarInt) = coDcc StarInt := by
  rw [filterAdjoint_apply, filterPerp_coDcc, filterStar_coAcc_starInt]

/-- `coDcc StarInt` is self-adjoint. -/
theorem coDcc_starInt_isSelfAdjoint : IsSelfAdjoint (coDcc StarInt) :=
  isSelfAdjoint_iff.mpr filterAdjoint_coDcc_starInt

/-- Adjoint of `coDcc StarInt` contains `Filter.cofinite`. -/
theorem filterAdjoint_coDcc_starInt_le_cofinite :
    filterAdjoint (coDcc StarInt) ≤ Filter.cofinite := by
  rw [filterAdjoint_coDcc_starInt]
  exact coDcc_le_cofinite

private theorem negNatCompl_mem_coAcc_starInt :
    (Set.range (fun n : ℕ ↦ (⟨-(n : ℤ)⟩ : StarInt)))ᶜ ∈ coAcc StarInt := by
  rw [mem_coAcc_iff_no_strictMono, _root_.compl_compl]
  intro f hf hmem
  choose k hk using hmem
  have hk_anti : StrictAnti k := fun m n hmn ↦ by
    have hlt : f m < f n := hf hmn
    rw [← hk m, ← hk n, starInt_lt_iff] at hlt
    exact Int.ofNat_lt.mp (Int.neg_lt_neg_iff.mp hlt)
  exact not_strictAnti_of_wellFoundedLT k hk_anti

end StarIntCarrier

/-! ### Note 3: `Corollary \ref{cor}` (`main.tex:1700-1705`) -/

section Erratum3

private theorem functSpace_sum_apply {ι G K : Type*} [Ring K] {𝔊 : Filter G}
    (s : Finset ι) (f : ι → FunctSpace G K 𝔊) (g : G) :
    (∑ i ∈ s, f i) g = ∑ i ∈ s, f i g :=
  map_sum ({ toFun := fun a ↦ a g, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    FunctSpace G K 𝔊 →+ K) f s

/-- `Corollary \ref{cor}` (`main.tex:1700-1705`): even when `𝔊 = coDcc StarInt` is proper,
self-adjoint, and balanced and `K` is a discrete division ring, the inverse of `pairingDualEquiv`
is not continuous from `weakDualTopology StarInt K 𝔊` to `T(𝔊⊥*)`. -/
theorem erratum_cor_not_continuous_symm (K : Type*) [DivisionRing K] [TopologicalSpace K]
    [DiscreteTopology K] :
    ¬ @Continuous (FunctSpace StarInt K (coDcc StarInt) →L[Kᵐᵒᵖ] K)
        (FunctSpace StarInt K (filterAdjoint (coDcc StarInt)))
        (weakDualTopology StarInt K (coDcc StarInt)) _
        (pairingDualEquiv coDcc_starInt_isBalanced).symm := by
  classical
  intro hcont
  let 𝔊 := coDcc StarInt
  let h𝔊 := coDcc_starInt_isBalanced
  let e := pairingDualEquiv (G := StarInt) (K := K) h𝔊
  let U : Set StarInt := (Set.range (fun n : ℕ ↦ (⟨-(n : ℤ)⟩ : StarInt)))ᶜ
  have hU_perp : U ∈ filterPerp (filterAdjoint 𝔊) := by
    rw [filterAdjoint_coDcc_starInt, filterPerp_coDcc]
    exact negNatCompl_mem_coAcc_starInt
  let N : Set (FunctSpace StarInt K (filterAdjoint 𝔊)) :=
    (uSubspace (K := K) (𝔊 := filterAdjoint 𝔊) U : Set _)
  have hN_nhds : N ∈ 𝓝 (0 : FunctSpace StarInt K (filterAdjoint 𝔊)) :=
    mem_nhds_zero_functSpace_iff.mpr ⟨U, hU_perp, Set.Subset.rfl⟩
  have hpre : e.symm ⁻¹' N ∈ @nhds (FunctSpace StarInt K 𝔊 →L[Kᵐᵒᵖ] K)
      (weakDualTopology StarInt K 𝔊) 0 := by
    refine (@Continuous.tendsto _ _ (weakDualTopology StarInt K 𝔊) _ e.symm hcont 0) ?_
    rw [map_zero]
    exact hN_nhds
  rw [weakDualTopology_def, @mem_nhds_induced] at hpre
  rcases hpre with ⟨W, hW_nhds, hW_sub⟩
  change W ∈ 𝓝 (0 : FunctSpace StarInt K 𝔊 → K) at hW_nhds
  rw [nhds_pi,
    show (fun i : FunctSpace StarInt K 𝔊 ↦ 𝓝 ((0 : FunctSpace StarInt K 𝔊 → K) i)) =
      fun _ ↦ pure (0 : K) by funext _; rw [nhds_discrete K]; rfl,
    Filter.mem_pi_pure] at hW_nhds
  rcases hW_nhds with ⟨I, hI_fin, hI_mem⟩
  let S : Finset (FunctSpace StarInt K 𝔊) := hI_fin.toFinset
  let m : ℕ := S.card + 1
  let evalMap : (Fin m → K) →ₗ[K] (↥S → K) :=
    { toFun := fun c a ↦ ∑ i : Fin m, c i * a.1 ⟨(i : ℤ)⟩
      map_add' := fun c₁ c₂ ↦ funext fun a ↦ by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun k c ↦ funext fun a ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  have hdim : Module.finrank K (↥S → K) < Module.finrank K (Fin m → K) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fin_fun, Fintype.card_coe]
    exact Nat.lt_succ_self S.card
  obtain ⟨c, hc_ker, hc_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.ker_ne_bot_of_finrank_lt (f := evalMap) hdim)
  let γ : FunctSpace StarInt K (filterAdjoint 𝔊) :=
    ∑ i : Fin m, c i • rowDeltaFunct filterAdjoint_coDcc_starInt_le_cofinite ⟨-(i : ℤ)⟩
  let φ : FunctSpace StarInt K 𝔊 →L[Kᵐᵒᵖ] K := e γ
  have hφ_zero : ∀ a ∈ S, φ a = 0 := fun a haS ↦ by
    have hφ_sum : φ = ∑ i : Fin m,
        c i • e (rowDeltaFunct filterAdjoint_coDcc_starInt_le_cofinite ⟨-(i : ℤ)⟩) := by
      simp only [φ, γ, map_sum, map_smul]
    rw [hφ_sum, sum_apply]
    have hterm : ∀ i : Fin m,
        (c i • e (rowDeltaFunct filterAdjoint_coDcc_starInt_le_cofinite ⟨-(i : ℤ)⟩)) a =
          c i * a ⟨(i : ℤ)⟩ := fun i ↦ by
      rw [smul_apply, smul_eq_mul, pairingDualEquiv_apply, pairingForm_apply,
        pairing_apply]
      congr 1
      rw [finsum_eq_single _ (⟨-(i : ℤ)⟩ : StarInt)]
      · rw [rowDeltaFunct_apply_self, one_mul, starInt_star, neg_neg]
      · intro x hx
        rw [rowDeltaFunct_apply_ne filterAdjoint_coDcc_starInt_le_cofinite hx, zero_mul]
    simp_rw [hterm]
    exact congrFun (LinearMap.mem_ker.mp hc_ker) ⟨a, haS⟩
  have hφ_in_W : (φ : FunctSpace StarInt K 𝔊 → K) ∈ W :=
    hI_mem _ fun a haI ↦ hφ_zero a (hI_fin.mem_toFinset.mpr haI)
  have hγ_in_N : γ ∈ N := by
    have hsymm := hW_sub hφ_in_W
    simpa only [Set.mem_preimage, φ, e.symm_apply_apply] using hsymm
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, c i₀ ≠ 0 := Function.ne_iff.mp hc_ne
  have hγ_mem_Uc : (⟨-(i₀ : ℤ)⟩ : StarInt) ∈ Uᶜ := by simp [U]
  have hγ_zero := mem_zeroSet_iff.mp ((mem_uSubspace_iff.mp hγ_in_N) hγ_mem_Uc)
  have hγ_val : γ ⟨-(i₀ : ℤ)⟩ = c i₀ := by
    dsimp only [γ]
    rw [functSpace_sum_apply, Fintype.sum_eq_single i₀]
    · rw [FunctSpace.smul_apply, rowDeltaFunct_apply_self, mul_one]
    · intro i hi
      have hne : (⟨-(i₀ : ℤ)⟩ : StarInt) ≠ ⟨-(i : ℤ)⟩ := fun heq ↦ hi (by
        apply Fin.ext
        have hval : -(i₀ : ℤ) = -(i : ℤ) := congrArg StarInt.val heq
        omega)
      rw [FunctSpace.smul_apply,
        rowDeltaFunct_apply_ne filterAdjoint_coDcc_starInt_le_cofinite hne, mul_zero]
  exact hi₀ (hγ_val.symm.trans hγ_zero)

/-- Concrete zero-hypothesis instantiation of `erratum_cor_not_continuous_symm` over `ZMod 2`. -/
theorem erratum_cor_not_continuous_symm_zmod2 :
    ¬ @Continuous (FunctSpace StarInt (ZMod 2) (coDcc StarInt) →L[(ZMod 2)ᵐᵒᵖ] ZMod 2)
        (FunctSpace StarInt (ZMod 2) (filterAdjoint (coDcc StarInt)))
        (weakDualTopology StarInt (ZMod 2) (coDcc StarInt)) _
        (pairingDualEquiv coDcc_starInt_isBalanced).symm :=
  erratum_cor_not_continuous_symm (ZMod 2)

end Erratum3

/-! ### Note 4: `Proposition \ref{cc}` (`main.tex:1996-2028`) -/

section Erratum4

/-- Counterexample matrix sequence `Φ_n = δ^{(n)} · δ_0 + δ^0 · δ_{(-n)}` on `StarInt × StarInt`
for `Proposition \ref{cc}`. -/
noncomputable def propCCMatrix (K : Type*) [Zero K] [One K] [Add K] [Mul K] (n : ℕ) :
    Matrix StarInt StarInt K :=
  colMulRow (colDelta ⟨(n : ℤ)⟩) (rowDelta ⟨0⟩) + colMulRow (colDelta ⟨0⟩) (rowDelta ⟨-(n : ℤ)⟩)

/-- Function-level unfolding of `propCCMatrix`. -/
theorem propCCMatrix_def (K : Type*) [Zero K] [One K] [Add K] [Mul K] :
    propCCMatrix K = fun n ↦
      colMulRow (colDelta ⟨(n : ℤ)⟩) (rowDelta ⟨0⟩) +
        colMulRow (colDelta ⟨0⟩) (rowDelta ⟨-(n : ℤ)⟩) := by rfl

/-- Entrywise evaluation of `propCCMatrix`. -/
@[simp] theorem propCCMatrix_apply (K : Type*) [Zero K] [One K] [Add K] [Mul K]
    (n : ℕ) (h g : StarInt) :
    propCCMatrix K n h g =
      (if h = ⟨(n : ℤ)⟩ then (1 : K) else 0) * (if g = ⟨0⟩ then 1 else 0) +
        (if h = ⟨0⟩ then 1 else 0) * (if g = ⟨-(n : ℤ)⟩ then 1 else 0) := by
  simp only [propCCMatrix, Matrix.add_apply, colMulRow_apply, colDelta_apply, rowDelta_apply]

/-- Every `propCCMatrix K n` has finite support, hence zero set in `Filter.cofinite`. -/
theorem propCCMatrix_zeroSet_mem_cofinite (K : Type*) [Ring K] (n : ℕ) :
    zeroSet (Function.uncurry (propCCMatrix K n)) ∈
      (Filter.cofinite : Filter (StarInt × StarInt)) := by
  rw [Filter.mem_cofinite, zeroSet_compl_eq_support]
  refine ({(⟨(n : ℤ)⟩, ⟨0⟩), (⟨0⟩, ⟨-(n : ℤ)⟩)} : Finset (StarInt × StarInt)).finite_toSet.subset
    fun p hp ↦ ?_
  by_contra hmem
  rcases p with ⟨h, g⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq, not_or, not_and] at hmem
  rw [Function.mem_support] at hp
  change propCCMatrix K n h g ≠ 0 at hp
  rw [propCCMatrix_apply] at hp
  have ht1 : (if h = ⟨(n : ℤ)⟩ then (1 : K) else 0) * (if g = ⟨0⟩ then 1 else 0) = 0 := by
    split_ifs with h1 g1
    · exact False.elim (hmem.1 h1 g1)
    · simp
    · simp
    · simp
  have ht2 : (if h = ⟨0⟩ then (1 : K) else 0) * (if g = ⟨-(n : ℤ)⟩ then 1 else 0) = 0 := by
    split_ifs with h2 g2
    · exact False.elim (hmem.2 h2 g2)
    · simp
    · simp
    · simp
  exact hp (by rw [ht1, ht2, add_zero])

/-- Every `propCCMatrix K n` belongs to
`dekFilter (coDcc StarInt) (filterAdjoint Filter.cofinite)`. -/
theorem propCCMatrix_zeroSet_mem_dekFilter (K : Type*) [Ring K] (n : ℕ) :
    zeroSet (Function.uncurry (propCCMatrix K n)) ∈
      dekFilter (coDcc StarInt) (filterAdjoint (Filter.cofinite : Filter StarInt)) :=
  dekFilter_le_cofinite_of_le_cofinite coDcc_starInt_le_cofinite
    (by rw [filterAdjoint_cofinite]; exact bot_le)
    (propCCMatrix_zeroSet_mem_cofinite K n)

/-- Left multiplication of `colDeltaFunct le_rfl ⟨0⟩` by `propCCMatrix K n` lies in
`FunctSpace StarInt K Filter.cofinite`. -/
theorem matMulVec_propCCMatrix_zeroSet_mem (K : Type*) [Ring K] (n : ℕ) :
    zeroSet (matMulVec (propCCMatrix K n) (colDeltaFunct le_rfl (⟨0⟩ : StarInt) : StarInt → K)) ∈
      (Filter.cofinite : Filter StarInt) := by
  rw [matMulVec_colDeltaFunct (K := K) le_rfl (propCCMatrix K n) ⟨0⟩, starInt_star, neg_zero]
  rw [Filter.mem_cofinite, zeroSet_compl_eq_support]
  refine ({⟨(n : ℤ)⟩, ⟨0⟩} : Finset StarInt).finite_toSet.subset fun h hh ↦ ?_
  by_contra hmem
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or] at hmem
  rw [Function.mem_support, matCol_apply, propCCMatrix_apply] at hh
  simp [hmem.1, hmem.2] at hh

/-- Right multiplication of `rowDeltaFunct _ ⟨0⟩` by `propCCMatrix K n` lies in
`FunctSpace StarInt K (filterAdjoint (coDcc StarInt))`. -/
theorem vecMulMat_propCCMatrix_zeroSet_mem (K : Type*) [Ring K] (n : ℕ) :
    zeroSet (vecMulMat (rowDeltaFunct filterAdjoint_coDcc_starInt_le_cofinite (⟨0⟩ : StarInt) :
        StarInt → K) (propCCMatrix K n)) ∈ filterAdjoint (coDcc StarInt) := by
  refine filterAdjoint_coDcc_starInt_le_cofinite ?_
  rw [vecMulMat_rowDeltaFunct (K := K) filterAdjoint_coDcc_starInt_le_cofinite
    (propCCMatrix K n) ⟨0⟩, starInt_star, neg_zero]
  rw [Filter.mem_cofinite, zeroSet_compl_eq_support]
  refine ({⟨0⟩, ⟨-(n : ℤ)⟩} : Finset StarInt).finite_toSet.subset fun g hg ↦ ?_
  by_contra hmem
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or] at hmem
  rw [Function.mem_support, matRow_apply, propCCMatrix_apply] at hg
  simp [hmem.1, hmem.2] at hg

private noncomputable def chooseSeqGt {P : ℕ → Prop} (h : ∀ N, ∃ n ≥ N, P n) : ℕ → ℕ
  | 0 => Classical.choose (h 0)
  | m + 1 => Classical.choose (h (chooseSeqGt h m + 1))

private theorem chooseSeqGt_lt {P : ℕ → Prop} (h : ∀ N, ∃ n ≥ N, P n) (m : ℕ) :
    chooseSeqGt h m < chooseSeqGt h (m + 1) :=
  Nat.lt_of_succ_le (Classical.choose_spec (h (chooseSeqGt h m + 1))).1

private theorem chooseSeqGt_spec {P : ℕ → Prop} (h : ∀ N, ∃ n ≥ N, P n) (m : ℕ) :
    P (chooseSeqGt h m) := by
  cases m with
  | zero => exact (Classical.choose_spec (h 0)).2
  | succ m => exact (Classical.choose_spec (h (chooseSeqGt h m + 1))).2

private theorem eventually_mem_of_mem_coAcc_starInt {B : Set StarInt} (hB : B ∈ coAcc StarInt) :
    ∃ N : ℕ, ∀ n ≥ N, (⟨(n : ℤ)⟩ : StarInt) ∈ B := by
  by_contra hnot
  push Not at hnot
  let k : ℕ → ℕ := chooseSeqGt hnot
  exact mem_coAcc_iff_no_strictMono.mp hB (fun m ↦ ⟨((k m : ℕ) : ℤ)⟩)
    (strictMono_nat_of_lt_succ fun m ↦ by
      rw [starInt_lt_iff]
      exact Int.ofNat_lt.mpr (chooseSeqGt_lt hnot m))
    fun m ↦ chooseSeqGt_spec hnot m

private theorem eventually_neg_mem_of_mem_cofinite {A : Set StarInt}
    (hA : A ∈ (Filter.cofinite : Filter StarInt)) :
    ∃ N : ℕ, ∀ n ≥ N, (⟨-(n : ℤ)⟩ : StarInt) ∈ A := by
  rw [Filter.mem_cofinite] at hA
  have hfin : {n : ℕ | (⟨-(n : ℤ)⟩ : StarInt) ∈ Aᶜ}.Finite :=
    hA.preimage fun n₁ _ n₂ _ h ↦ by
      have hval : -(n₁ : ℤ) = -(n₂ : ℤ) := congrArg StarInt.val h
      omega
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  by_contra hnA
  exact (Nat.lt_of_succ_le hn).not_ge (hN hnA)

private theorem row_zero_mem_coAcc_of_mem_filterPerp_dekFilter {Z : Set (StarInt × StarInt)}
    (hZ : Z ∈ filterPerp (dekFilter (coDcc StarInt) (⊥ : Filter StarInt))) :
    {h : StarInt | (h, (⟨0⟩ : StarInt)) ∈ Z} ∈ coAcc StarInt := by
  by_contra hns
  rw [mem_coAcc_iff_no_strictMono] at hns
  push Not at hns
  rcases hns with ⟨f, hf, hfZ⟩
  let X : Set (StarInt × StarInt) := {p | p.2 = ⟨0⟩ → p.1 ∉ Set.range f}
  have hX : X ∈ dekFilter (coDcc StarInt) (⊥ : Filter StarInt) := by
    rw [mem_dekFilter_iff]
    refine ⟨fun _ _ ↦ ⟨(Set.range f)ᶜ, ?_, fun ⟨h, g⟩ ⟨hh, _⟩ _ ↦ hh⟩,
      fun _ _ ↦ ⟨∅, Filter.mem_bot, fun ⟨_, _⟩ ⟨_, hg⟩ ↦ False.elim hg⟩⟩
    rw [mem_coDcc_iff_no_strictAnti, _root_.compl_compl]
    intro g hg hgm
    choose k hk using hgm
    have hk_anti : StrictAnti k := fun m n hmn ↦
      hf.lt_iff_lt.mp (by rw [hk n, hk m]; exact hg hmn)
    exact not_strictAnti_of_wellFoundedLT k hk_anti
  have hfin := mem_filterPerp_iff_inter_compl_finite.mp hZ X hX
  have hsub : Set.range (fun n : ℕ ↦ (f n, (⟨0⟩ : StarInt))) ⊆ Zᶜ ∩ Xᶜ := by
    rintro _ ⟨n, rfl⟩
    exact ⟨hfZ n, fun hmem ↦ hmem rfl ⟨n, rfl⟩⟩
  exact (Set.infinite_range_of_injective fun m n h ↦
    hf.injective (Prod.ext_iff.mp h).1) (hfin.subset hsub)

private theorem finite_snd_compl_of_mem_filterPerp_dekFilter {Z : Set (StarInt × StarInt)}
    (hZ : Z ∈ filterPerp (dekFilter (coDcc StarInt) (⊥ : Filter StarInt))) :
    (Prod.snd '' Zᶜ).Finite := by
  by_contra hinf
  let e : ℕ ↪ ↥(Prod.snd '' Zᶜ) := @Infinite.natEmbedding _ (Set.Infinite.to_subtype hinf)
  let g : ℕ → StarInt := fun k ↦ (e k).1
  have hg_inj : Function.Injective g := Subtype.coe_injective.comp e.injective
  have hg_mem : ∀ k : ℕ, ∃ h : StarInt, (h, g k) ∈ Zᶜ := fun k ↦ by
    rcases (e k).2 with ⟨⟨h, y⟩, hyZ, hy⟩
    have hy' : y = g k := hy
    exact ⟨h, hy' ▸ hyZ⟩
  choose h hh using hg_mem
  let X : Set (StarInt × StarInt) := {p | ∀ k : ℕ, p.2 = g k → p.1 ≠ h k}
  have hX : X ∈ dekFilter (coDcc StarInt) (⊥ : Filter StarInt) := by
    rw [mem_dekFilter_iff]
    refine ⟨fun A hA ↦ ?_, fun _ _ ↦ ⟨∅, Filter.mem_bot, fun ⟨_, _⟩ ⟨_, hg⟩ ↦ False.elim hg⟩⟩
    rw [filterPerp_bot, Filter.mem_cofinite] at hA
    have hk_fin : {k : ℕ | g k ∈ Aᶜ}.Finite := hA.preimage hg_inj.injOn
    refine ⟨(h '' {k : ℕ | g k ∈ Aᶜ})ᶜ, coDcc_starInt_le_cofinite ?_, ?_⟩
    · rw [Filter.mem_cofinite, _root_.compl_compl]
      exact hk_fin.image h
    · rintro ⟨x, y⟩ ⟨hx, hy⟩ k rfl hxk
      exact hx ⟨k, hy, hxk.symm⟩
  have hfin := mem_filterPerp_iff_inter_compl_finite.mp hZ X hX
  have hsub : Set.range (fun k : ℕ ↦ (h k, g k)) ⊆ Zᶜ ∩ Xᶜ := by
    rintro _ ⟨k, rfl⟩
    exact ⟨hh k, fun hmem ↦ hmem k rfl rfl⟩
  exact (Set.infinite_range_of_injective fun m n hmn ↦
    hg_inj (Prod.ext_iff.mp hmn).2) (hfin.subset hsub)

/-- `Proposition \ref{cc}` (`main.tex:1996-2028`): for balanced proper filters `𝔊 = Filter.cofinite`
and `ℌ = coDcc StarInt` on `StarInt`, `propCCMatrix K n` converges to `0` in `T(⟨ℌ, 𝔊⊥*⟩)` (and
defines continuous maps `K{𝔊} →L K{ℌ}`), yet `Φ_n · a` fails to converge to `0` in `T(𝔊)` and
`γ · Φ_n` fails to converge to `0` in `T(ℌ⊥*)` (refuting the source's swapped topologies, whereas
the proof actually establishes convergence in `T(ℌ)` and `T(𝔊⊥*)`). -/
theorem erratum_prop_cc_fails (K : Type*) [DivisionRing K] :
    let 𝔊 : Filter StarInt := Filter.cofinite
    let ℌ : Filter StarInt := coDcc StarInt
    let Φ : ℕ → Matrix StarInt StarInt K := propCCMatrix K
    let a : FunctSpace StarInt K 𝔊 := colDeltaFunct le_rfl ⟨0⟩
    let γ : FunctSpace StarInt K (filterAdjoint ℌ) :=
      rowDeltaFunct filterAdjoint_coDcc_starInt_le_cofinite ⟨0⟩
    𝔊.NeBot ∧ IsBalanced 𝔊 ∧ 𝔊 ≤ Filter.cofinite ∧
      ℌ.NeBot ∧ IsBalanced ℌ ∧ ℌ ≤ Filter.cofinite ∧
      (∀ n, IsLeftMulContinuous 𝔊 ℌ (Φ n)) ∧
      Tendsto
        (fun n ↦ (⟨Function.uncurry (Φ n), propCCMatrix_zeroSet_mem_dekFilter K n⟩ :
          FunctSpace (StarInt × StarInt) K (dekFilter ℌ (filterAdjoint 𝔊))))
        atTop (𝓝 0) ∧
      ¬ Tendsto
        (fun n ↦ (⟨matMulVec (Φ n) (a : StarInt → K), matMulVec_propCCMatrix_zeroSet_mem K n⟩ :
          FunctSpace StarInt K 𝔊))
        atTop (𝓝 0) ∧
      ¬ Tendsto
        (fun n ↦ (⟨vecMulMat (γ : StarInt → K) (Φ n), vecMulMat_propCCMatrix_zeroSet_mem K n⟩ :
          FunctSpace StarInt K (filterAdjoint ℌ)))
        atTop (𝓝 0) := by
  intro 𝔊 ℌ Φ a γ
  have h𝔊_ne : 𝔊.NeBot := cofinite_neBot_iff_infinite.mpr infinite_starInt
  refine ⟨h𝔊_ne, isBalanced_cofinite, le_rfl, coDcc_starInt_neBot,
    coDcc_starInt_isBalanced, coDcc_starInt_le_cofinite, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (isLeftMulContinuous_iff_mem_dekFilter isBalanced_cofinite
      coDcc_starInt_isBalanced (Φ n)).mpr (propCCMatrix_zeroSet_mem_dekFilter K n)
  · rw [nhds_zero_hasBasis_functSpace.tendsto_right_iff]
    intro Z hZ
    have hZ' : Z ∈ filterPerp (dekFilter (coDcc StarInt) (⊥ : Filter StarInt)) := by
      simpa only [𝔊, ℌ, filterAdjoint_cofinite] using hZ
    obtain ⟨N₁, hN₁⟩ := eventually_mem_of_mem_coAcc_starInt
      (row_zero_mem_coAcc_of_mem_filterPerp_dekFilter hZ')
    have hfin_snd : (Prod.snd '' Zᶜ).Finite := finite_snd_compl_of_mem_filterPerp_dekFilter hZ'
    obtain ⟨N₂, hN₂⟩ := eventually_neg_mem_of_mem_cofinite
      (Filter.mem_cofinite.mpr (by rwa [_root_.compl_compl]))
    rw [Filter.eventually_atTop]
    refine ⟨max N₁ N₂, fun n hn ↦ SetLike.mem_coe.mpr (mem_uSubspace_iff.mpr fun p hp ↦ ?_)⟩
    rcases p with ⟨h, g⟩
    have hZ_left : (⟨(n : ℤ)⟩, (⟨0⟩ : StarInt)) ∈ Z := hN₁ n ((le_max_left _ _).trans hn)
    have hZ_right : ((⟨0⟩ : StarInt), ⟨-(n : ℤ)⟩) ∈ Z := by
      have hnot_snd := hN₂ n ((le_max_right _ _).trans hn)
      by_contra hnot
      exact hnot_snd ⟨(⟨0⟩, ⟨-(n : ℤ)⟩), hnot, rfl⟩
    rw [mem_zeroSet_iff, FunctSpace.coe_mk]
    change propCCMatrix K n h g = 0
    rw [propCCMatrix_apply]
    have ht1 : (if h = ⟨(n : ℤ)⟩ then (1 : K) else 0) * (if g = ⟨0⟩ then 1 else 0) = 0 := by
      split_ifs with h1 g1
      · exact False.elim (hp (by rw [h1, g1]; exact hZ_left))
      · simp
      · simp
      · simp
    have ht2 : (if h = ⟨0⟩ then (1 : K) else 0) * (if g = ⟨-(n : ℤ)⟩ then 1 else 0) = 0 := by
      split_ifs with h2 g2
      · exact False.elim (hp (by rw [h2, g2]; exact hZ_right))
      · simp
      · simp
      · simp
    rw [ht1, ht2, add_zero]
  · intro htend
    rw [@nhds_discrete _ _ (discreteTopology_functSpace_cofinite StarInt K)] at htend
    have h0 : ({0} : Set (FunctSpace StarInt K 𝔊)) ∈
        (pure (0 : FunctSpace StarInt K 𝔊)) := Filter.mem_pure.mpr rfl
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend h0)
    let n : ℕ := max N 1
    have h1 := congrArg (fun f : FunctSpace StarInt K 𝔊 ↦ f ⟨(n : ℤ)⟩)
      (Set.mem_singleton_iff.mp (hN n (le_max_left N 1)))
    rw [FunctSpace.coe_mk, matMulVec_colDeltaFunct le_rfl (Φ n) ⟨0⟩,
      starInt_star, neg_zero, matCol_apply, FunctSpace.zero_apply] at h1
    change propCCMatrix K n ⟨(n : ℤ)⟩ ⟨0⟩ = 0 at h1
    rw [propCCMatrix_apply] at h1
    have hne_neg : (⟨0⟩ : StarInt) ≠ ⟨-(n : ℤ)⟩ := fun heq ↦ by
      have hval : (0 : ℤ) = -(n : ℤ) := congrArg StarInt.val heq
      omega
    simp [hne_neg] at h1
  · intro htend
    let V : Set StarInt := (Set.range (fun n : ℕ ↦ (⟨-(n : ℤ)⟩ : StarInt)))ᶜ
    have hV_perp : V ∈ filterPerp (filterAdjoint ℌ) := by
      rw [filterAdjoint_coDcc_starInt, filterPerp_coDcc]
      exact negNatCompl_mem_coAcc_starInt
    have hN_nhds : (uSubspace (K := K) (𝔊 := filterAdjoint ℌ) V :
        Set (FunctSpace StarInt K (filterAdjoint ℌ))) ∈
        𝓝 (0 : FunctSpace StarInt K (filterAdjoint ℌ)) :=
      mem_nhds_zero_functSpace_iff.mpr ⟨V, hV_perp, Set.Subset.rfl⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend hN_nhds)
    let n : ℕ := max N 1
    have hnVc : (⟨-(n : ℤ)⟩ : StarInt) ∈ Vᶜ := by simp [V]
    have hmem := mem_zeroSet_iff.mp ((mem_uSubspace_iff.mp (hN n (le_max_left N 1))) hnVc)
    rw [FunctSpace.coe_mk, vecMulMat_rowDeltaFunct filterAdjoint_coDcc_starInt_le_cofinite
      (Φ n) ⟨0⟩, starInt_star, neg_zero, matRow_apply] at hmem
    change propCCMatrix K n ⟨0⟩ ⟨-(n : ℤ)⟩ = 0 at hmem
    rw [propCCMatrix_apply] at hmem
    have hne0 : (⟨0⟩ : StarInt) ≠ ⟨(n : ℤ)⟩ := fun heq ↦ by
      have hval : (0 : ℤ) = (n : ℤ) := congrArg StarInt.val heq
      omega
    simp [hne0] at hmem

/-- Concrete zero-hypothesis instantiation of `erratum_prop_cc_fails` over `ZMod 2`. -/
theorem erratum_prop_cc_fails_zmod2 :
    let 𝔊 : Filter StarInt := Filter.cofinite
    let ℌ : Filter StarInt := coDcc StarInt
    let Φ : ℕ → Matrix StarInt StarInt (ZMod 2) := propCCMatrix (ZMod 2)
    let a : FunctSpace StarInt (ZMod 2) 𝔊 := colDeltaFunct le_rfl ⟨0⟩
    let γ : FunctSpace StarInt (ZMod 2) (filterAdjoint ℌ) :=
      rowDeltaFunct filterAdjoint_coDcc_starInt_le_cofinite ⟨0⟩
    𝔊.NeBot ∧ IsBalanced 𝔊 ∧ 𝔊 ≤ Filter.cofinite ∧
      ℌ.NeBot ∧ IsBalanced ℌ ∧ ℌ ≤ Filter.cofinite ∧
      (∀ n, IsLeftMulContinuous 𝔊 ℌ (Φ n)) ∧
      Tendsto
        (fun n ↦ (⟨Function.uncurry (Φ n), propCCMatrix_zeroSet_mem_dekFilter (ZMod 2) n⟩ :
          FunctSpace (StarInt × StarInt) (ZMod 2) (dekFilter ℌ (filterAdjoint 𝔊))))
        atTop (𝓝 0) ∧
      ¬ Tendsto
        (fun n ↦ (⟨matMulVec (Φ n) (a : StarInt → ZMod 2),
          matMulVec_propCCMatrix_zeroSet_mem (ZMod 2) n⟩ : FunctSpace StarInt (ZMod 2) 𝔊))
        atTop (𝓝 0) ∧
      ¬ Tendsto
        (fun n ↦ (⟨vecMulMat (γ : StarInt → ZMod 2) (Φ n),
          vecMulMat_propCCMatrix_zeroSet_mem (ZMod 2) n⟩ :
          FunctSpace StarInt (ZMod 2) (filterAdjoint ℌ)))
        atTop (𝓝 0) :=
  erratum_prop_cc_fails (ZMod 2)

/-- Concrete zero-hypothesis instantiation of `erratum_prop_cc_fails` over `ℚ`. -/
theorem erratum_prop_cc_fails_rat :
    let 𝔊 : Filter StarInt := Filter.cofinite
    let ℌ : Filter StarInt := coDcc StarInt
    let Φ : ℕ → Matrix StarInt StarInt ℚ := propCCMatrix ℚ
    let a : FunctSpace StarInt ℚ 𝔊 := colDeltaFunct le_rfl ⟨0⟩
    let γ : FunctSpace StarInt ℚ (filterAdjoint ℌ) :=
      rowDeltaFunct filterAdjoint_coDcc_starInt_le_cofinite ⟨0⟩
    𝔊.NeBot ∧ IsBalanced 𝔊 ∧ 𝔊 ≤ Filter.cofinite ∧
      ℌ.NeBot ∧ IsBalanced ℌ ∧ ℌ ≤ Filter.cofinite ∧
      (∀ n, IsLeftMulContinuous 𝔊 ℌ (Φ n)) ∧
      Tendsto
        (fun n ↦ (⟨Function.uncurry (Φ n), propCCMatrix_zeroSet_mem_dekFilter ℚ n⟩ :
          FunctSpace (StarInt × StarInt) ℚ (dekFilter ℌ (filterAdjoint 𝔊))))
        atTop (𝓝 0) ∧
      ¬ Tendsto
        (fun n ↦ (⟨matMulVec (Φ n) (a : StarInt → ℚ),
          matMulVec_propCCMatrix_zeroSet_mem ℚ n⟩ : FunctSpace StarInt ℚ 𝔊))
        atTop (𝓝 0) ∧
      ¬ Tendsto
        (fun n ↦ (⟨vecMulMat (γ : StarInt → ℚ) (Φ n),
          vecMulMat_propCCMatrix_zeroSet_mem ℚ n⟩ :
          FunctSpace StarInt ℚ (filterAdjoint ℌ)))
        atTop (𝓝 0) :=
  erratum_prop_cc_fails ℚ

end Erratum4

/-! ### Non-degenerate joint-hypothesis witnesses -/

section NonVacuityWitnesses

/-- The filter `coDcc StarInt` is strictly finer than `Filter.cofinite`. -/
theorem coDcc_starInt_ne_cofinite : coDcc StarInt ≠ Filter.cofinite := by
  intro heq
  let S : Set StarInt := {x : StarInt | x.val < 0}
  have hS_dcc : S ∈ coDcc StarInt := by
    rw [mem_coDcc_iff, Set.isWF_iff_no_descending_seq]
    intro f hf hmem
    choose k hk using fun n ↦
      Int.eq_ofNat_of_zero_le (not_lt.mp (show ¬ (f n).val < 0 from hmem n))
    have hk_anti : StrictAnti k := fun m n hmn ↦ by
      have hlt : (f n).val < (f m).val := hf hmn
      rw [hk m, hk n] at hlt
      exact Int.ofNat_lt.mp hlt
    exact not_strictAnti_of_wellFoundedLT k hk_anti
  rw [heq, Filter.mem_cofinite] at hS_dcc
  have hsub : Set.range (fun n : ℕ ↦ (⟨(n : ℤ)⟩ : StarInt)) ⊆ Sᶜ := by
    rintro _ ⟨n, rfl⟩
    change ¬ ((n : ℤ) < 0)
    omega
  exact (Set.infinite_range_of_injective fun m n h ↦
    Int.ofNat.inj (congrArg StarInt.val h)) (hS_dcc.subset hsub)

/-- Non-degenerate witness for `Proposition \ref{left-right}` on `Multiplicative ℤ`. -/
theorem nonvacuity_left_ordered_group :
    MulRightMono (Multiplicative ℤ) ∧
      IsInvSelfAdjoint (coDcc (Multiplicative ℤ)) ∧
      (coDcc (Multiplicative ℤ)).NeBot := by
  refine ⟨inferInstance, mulRightMono_iff_isInvSelfAdjoint_coDcc.mp inferInstance, ?_⟩
  refine coDcc_neBot_iff_exists_strictAnti.mpr ⟨fun n ↦ Multiplicative.ofAdd (-(n : ℤ)), ?_⟩
  intro m n hmn
  change -(n : ℤ) < -(m : ℤ)
  omega

/-- Non-degenerate joint-hypothesis witness across the main spaces, duality, operator
classification, and operator-ring theorems on `G = StarInt`, `𝔊 = coDcc StarInt`,
and `K = ZMod 2`. -/
theorem nonvacuity_headline_theorems :
    let 𝔊 : Filter StarInt := coDcc StarInt
    let h𝔊 : IsBalanced 𝔊 := coDcc_starInt_isBalanced
    let Φ₀ : FinitaryOpMatrix StarInt (ZMod 2) 𝔊 :=
      FinitaryOpMatrix.ofColMulRow
        (colDeltaFunct coDcc_starInt_le_cofinite ⟨0⟩)
        (rowDeltaFunct filterAdjoint_coDcc_starInt_le_cofinite ⟨0⟩)
    let Φ : ContinuousOpMatrix StarInt (ZMod 2) h𝔊 :=
      finitaryToContinuousHom h𝔊 Φ₀
    𝔊.NeBot ∧ IsBalanced 𝔊 ∧ IsSelfAdjoint 𝔊 ∧
      𝔊 ≠ Filter.cofinite ∧ 𝔊 ≠ ⊥ ∧
      IsDualPair (functSubmodule StarInt (ZMod 2) (filterAdjoint 𝔊) : Set (StarInt → ZMod 2))
        (functSubmodule StarInt (ZMod 2) 𝔊 : Set (StarInt → ZMod 2)) ∧
      CompleteSpace (FunctSpace StarInt (ZMod 2) 𝔊) ∧
      IsBalanced (dekFilter 𝔊 (filterAdjoint 𝔊)) ∧
      (dekFilter 𝔊 (filterAdjoint 𝔊)).NeBot ∧
      Φ₀ ≠ 0 ∧ Φ ≠ 0 ∧ Φ ≠ 1 ∧
      IsLeftMulContinuous 𝔊 𝔊 Φ.toMatrix ∧
      SatisfiesM1 𝔊 𝔊 Φ.toMatrix ∧
      SatisfiesM2 𝔊 𝔊 Φ.toMatrix ∧
      SatisfiesThmEndoC 𝔊 𝔊 Φ.toMatrix ∧
      IsLeftMulFilterLinear 𝔊 𝔊 Φ.toMatrix ∧
      IsRightMulContinuous (filterAdjoint 𝔊) (filterAdjoint 𝔊) Φ.toMatrix ∧
      continuousOpRingEquiv (K := ZMod 2) h𝔊 Φ ≠ 0 ∧
      pairing
          ((rowDeltaFunct filterAdjoint_coDcc_starInt_le_cofinite ⟨0⟩ :
            FunctSpace StarInt (ZMod 2) (filterAdjoint 𝔊)) : StarInt → ZMod 2)
          ((colDeltaFunct coDcc_starInt_le_cofinite ⟨0⟩ :
            FunctSpace StarInt (ZMod 2) 𝔊) : StarInt → ZMod 2) ≠ 0 := by
  intro 𝔊 h𝔊 Φ₀ Φ
  have hdek_ne : (dekFilter 𝔊 (filterAdjoint 𝔊)).NeBot := by
    rw [neBot_iff_empty_notMem, mem_dekFilter_iff]
    rintro ⟨h1, _⟩
    obtain ⟨B', hB', hsub⟩ := h1 ({(⟨0⟩ : StarInt)}ᶜ)
      (filterPerp_le_cofinite _ (by simp [Filter.mem_cofinite]))
    obtain ⟨h, hh⟩ := coDcc_starInt_neBot.nonempty_of_mem hB'
    exact hsub (show (h, (⟨0⟩ : StarInt)) ∈ B' ×ˢ ({(⟨0⟩ : StarInt)}ᶜ)ᶜ from ⟨hh, by simp⟩)
  have hΦ₀_ne : Φ₀ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun M : FinitaryOpMatrix StarInt (ZMod 2) 𝔊 ↦ M.toMatrix ⟨0⟩ ⟨0⟩) h0
    simp [Φ₀, colMulRow_apply] at h1
  have hΦ_ne : Φ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun M : ContinuousOpMatrix StarInt (ZMod 2) h𝔊 ↦ M.toMatrix ⟨0⟩ ⟨0⟩) h0
    simp [Φ, Φ₀, colMulRow_apply] at h1
  have hΦ_ne_one : Φ ≠ 1 := by
    intro h1
    have h0 := congrArg (fun M : ContinuousOpMatrix StarInt (ZMod 2) h𝔊 ↦ M.toMatrix ⟨1⟩ ⟨-1⟩) h1
    have hL : Φ.toMatrix ⟨1⟩ ⟨-1⟩ = 0 := by
      have hne : (⟨1⟩ : StarInt) ≠ ⟨0⟩ := fun h ↦ by
        have hv : (1 : ℤ) = 0 := congrArg StarInt.val h
        omega
      simp [Φ, Φ₀, colMulRow_apply, hne]
    have hR : (1 : ContinuousOpMatrix StarInt (ZMod 2) h𝔊).toMatrix ⟨1⟩ ⟨-1⟩ = 1 := by
      rw [ContinuousOpMatrix.toMatrix_one]
      exact matUnit_apply_star (by simp)
    rw [hL, hR] at h0
    exact zero_ne_one h0
  have hmem : zeroSet (Function.uncurry Φ.toMatrix) ∈ dekFilter 𝔊 (filterAdjoint 𝔊) :=
    Φ.zeroSet_mem
  have hm12 := satisfiesM1_and_m2_of_mem_dekFilter hmem
  have h_adj : IsBalanced (filterAdjoint 𝔊) := by
    change IsBalanced (filterAdjoint (coDcc StarInt))
    rw [filterAdjoint_coDcc_starInt]
    exact coDcc_starInt_isBalanced
  have hmem_adj : zeroSet (Function.uncurry Φ.toMatrix) ∈
      dekFilter (filterAdjoint (filterAdjoint 𝔊)) (filterAdjoint 𝔊) := by
    have heq : filterAdjoint (filterAdjoint 𝔊) = 𝔊 := by
      change filterAdjoint (filterAdjoint (coDcc StarInt)) = coDcc StarInt
      rw [filterAdjoint_coDcc_starInt, filterAdjoint_coDcc_starInt]
    rwa [heq]
  have hpair : pairing
      ((rowDeltaFunct filterAdjoint_coDcc_starInt_le_cofinite ⟨0⟩ :
        FunctSpace StarInt (ZMod 2) (filterAdjoint 𝔊)) : StarInt → ZMod 2)
      ((colDeltaFunct coDcc_starInt_le_cofinite ⟨0⟩ :
        FunctSpace StarInt (ZMod 2) 𝔊) : StarInt → ZMod 2) ≠ 0 := by
    rw [pairing_apply, finsum_eq_single _ (⟨0⟩ : StarInt)]
    · simp
    · intro x hx
      rw [rowDeltaFunct_apply_ne filterAdjoint_coDcc_starInt_le_cofinite hx, zero_mul]
  refine ⟨coDcc_starInt_neBot, h𝔊, coDcc_starInt_isSelfAdjoint, coDcc_starInt_ne_cofinite,
    coDcc_starInt_neBot.ne, isDualPair_filterAdjoint h𝔊, completeSpace_of_isBalanced h𝔊,
    isBalanced_dekFilter h𝔊 h_adj, hdek_ne, hΦ₀_ne, hΦ_ne, hΦ_ne_one,
    (isLeftMulContinuous_iff_mem_dekFilter h𝔊 h𝔊 Φ.toMatrix).mpr hmem, hm12.1, hm12.2,
    (mem_dekFilter_iff_satisfiesThmEndoC h𝔊 h𝔊 Φ.toMatrix).mp hmem,
    (mem_dekFilter_iff_isLeftMulFilterLinear h𝔊 h𝔊 Φ.toMatrix).mp hmem,
    (isRightMulContinuous_iff_mem_dekFilter h_adj h_adj Φ.toMatrix).mpr hmem_adj, ?_, hpair⟩
  intro heq
  apply hΦ_ne
  exact (continuousOpRingEquiv (K := ZMod 2) h𝔊).injective (heq.trans (map_zero _).symm)

end NonVacuityWitnesses

end Papers.arxiv_1907_00404

end

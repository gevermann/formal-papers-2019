module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bläser and Christian Engels,
   "Parameterized Valiant's Classes", lipics-ipec-2019-3, DOI:
   https://doi.org/10.4230/LIPIcs.IPEC.2019.3. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ipec_2019_3.KasteleynHomology
import Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# Sub-Ribbon-Graph Sign Identity for Kasteleyn Signings

Proves that the Kasteleyn parity of the symmetric difference of two homologically
equivalent perfect matchings equals the relative permutation sign.
-/

open TauCeti

public section

namespace Papers.lipics_ipec_2019_3

/-! ### Kasteleyn sign identity via the sub-ribbon-graph `Γ_R` -/

section SubRibbonGraph

variable {n : ℕ} (Γ : BipartiteRibbonGraph.{0})
  (eB : Γ.B ≃ Fin n) (eW : Γ.W ≃ Fin n)

/-- `ZMod 2` indicator function of a set of edges `S` in the ribbon graph `Γ`. -/
@[expose] def edgeInd (S : Finset Γ.E) : Γ.E → ZMod 2 :=
  fun e => if e ∈ S then 1 else 0

@[simp]
theorem edgeInd_apply (S : Finset Γ.E) (e : Γ.E) :
    edgeInd Γ S e = if e ∈ S then 1 else 0 := rfl

/-- `ZMod 2` indicator function of a set of faces `R` in the ribbon graph `Γ`. -/
@[expose] noncomputable def faceInd (R : Finset Γ.Face) : Γ.Face → ZMod 2 :=
  fun f => by
    classical
    exact if f ∈ R then 1 else 0

theorem faceInd_apply (R : Finset Γ.Face) (f : Γ.Face) :
    faceInd Γ R f = by
      classical
      exact if f ∈ R then 1 else 0 := rfl

/-- Predicate that permutation `σ` is realized by a perfect matching of the bipartite graph `Γ`. -/
@[expose] def IsMatchingPerm (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, ∃ e : Γ.E, eB (Γ.blackEnd e) = i ∧ eW (Γ.whiteEnd e) = σ i

theorem isMatchingPerm_iff (σ : Equiv.Perm (Fin n)) :
    IsMatchingPerm Γ eB eW σ ↔
      ∀ i : Fin n, ∃ e : Γ.E, eB (Γ.blackEnd e) = i ∧ eW (Γ.whiteEnd e) = σ i := Iff.rfl

/-- The unique edge matching black vertex `i` to white vertex `σ i` under a matching permutation
`σ`. -/
@[expose] noncomputable def matchingEdge {σ : Equiv.Perm (Fin n)}
    (hσ : IsMatchingPerm Γ eB eW σ) (i : Fin n) : Γ.E :=
  Classical.choose (hσ i)

theorem matchingEdge_black {σ : Equiv.Perm (Fin n)} (hσ : IsMatchingPerm Γ eB eW σ)
    (i : Fin n) : eB (Γ.blackEnd (matchingEdge Γ eB eW hσ i)) = i :=
  (Classical.choose_spec (hσ i)).1

theorem matchingEdge_white {σ : Equiv.Perm (Fin n)} (hσ : IsMatchingPerm Γ eB eW σ)
    (i : Fin n) : eW (Γ.whiteEnd (matchingEdge Γ eB eW hσ i)) = σ i :=
  (Classical.choose_spec (hσ i)).2

theorem matchingEdge_eq_iff {σ : Equiv.Perm (Fin n)} (hσ : IsMatchingPerm Γ eB eW σ)
    (hSimp : Function.Injective fun e => (Γ.blackEnd e, Γ.whiteEnd e))
    (i : Fin n) (e : Γ.E) :
    e = matchingEdge Γ eB eW hσ i ↔
      eB (Γ.blackEnd e) = i ∧ eW (Γ.whiteEnd e) = σ i := by
  constructor
  · rintro rfl; exact ⟨matchingEdge_black Γ eB eW hσ i, matchingEdge_white Γ eB eW hσ i⟩
  · rintro ⟨hb, hw⟩
    apply hSimp
    exact Prod.ext (eB.injective (hb.trans (matchingEdge_black Γ eB eW hσ i).symm))
      (eW.injective (hw.trans (matchingEdge_white Γ eB eW hσ i).symm))

/-- Edge set of the perfect matching of `Γ` corresponding to permutation `σ`. -/
@[expose] noncomputable def matchingSet {σ : Equiv.Perm (Fin n)}
    (hσ : IsMatchingPerm Γ eB eW σ) : Finset Γ.E :=
  Finset.univ.image (matchingEdge Γ eB eW hσ)

theorem matchingSet_eq_image {σ : Equiv.Perm (Fin n)} (hσ : IsMatchingPerm Γ eB eW σ) :
    matchingSet Γ eB eW hσ = Finset.univ.image (matchingEdge Γ eB eW hσ) := rfl

theorem mem_matchingSet_iff {σ : Equiv.Perm (Fin n)} (hσ : IsMatchingPerm Γ eB eW σ)
    (hSimp : Function.Injective fun e => (Γ.blackEnd e, Γ.whiteEnd e)) (e : Γ.E) :
    e ∈ matchingSet Γ eB eW hσ ↔ eW (Γ.whiteEnd e) = σ (eB (Γ.blackEnd e)) := by
  simp only [matchingSet, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    rw [matchingEdge_black, matchingEdge_white]
  · intro h
    refine ⟨eB (Γ.blackEnd e), ?_⟩
    exact ((matchingEdge_eq_iff Γ eB eW hσ hSimp (eB (Γ.blackEnd e)) e).mpr ⟨rfl, h⟩).symm

theorem matchingEdge_inj {σ : Equiv.Perm (Fin n)} (hσ : IsMatchingPerm Γ eB eW σ) :
    Function.Injective (matchingEdge Γ eB eW hσ) := fun i j h => by
  have hb := congrArg (fun e => eB (Γ.blackEnd e)) h
  simpa [matchingEdge_black] using hb

theorem matching_diff_mem_ker_d1 {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (h₁ : IsMatchingPerm Γ eB eW σ₁) (h₂ : IsMatchingPerm Γ eB eW σ₂)
    (hSimp : Function.Injective fun e => (Γ.blackEnd e, Γ.whiteEnd e)) :
    edgeInd Γ (matchingSet Γ eB eW h₁) + edgeInd Γ (matchingSet Γ eB eW h₂) ∈
      LinearMap.ker (d1 Γ) := by
  rw [LinearMap.mem_ker]
  ext v
  have hsingleB : ∀ {σ : Equiv.Perm (Fin n)} (hσ : IsMatchingPerm Γ eB eW σ) (b : Γ.B),
      ∑ e ∈ Finset.univ.filter (fun e => Γ.blackEnd e = b),
        edgeInd Γ (matchingSet Γ eB eW hσ) e = 1 := by
    intro σ hσ b
    have hmem : matchingEdge Γ eB eW hσ (eB b) ∈
        Finset.univ.filter (fun e => Γ.blackEnd e = b) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        eB.injective (matchingEdge_black Γ eB eW hσ (eB b))⟩
    rw [Finset.sum_eq_single (matchingEdge Γ eB eW hσ (eB b))]
    · have hin : matchingEdge Γ eB eW hσ (eB b) ∈ matchingSet Γ eB eW hσ :=
        Finset.mem_image.mpr ⟨eB b, Finset.mem_univ _, rfl⟩
      simp [edgeInd, hin]
    · intro e he hne
      have hnotin : e ∉ matchingSet Γ eB eW hσ := by
        intro hm
        rw [mem_matchingSet_iff Γ eB eW hσ hSimp] at hm
        have hb := (Finset.mem_filter.mp he).2
        apply hne
        rw [matchingEdge_eq_iff Γ eB eW hσ hSimp]
        exact ⟨congrArg eB hb, by rw [hm, hb]⟩
      simp [edgeInd, hnotin]
    · intro h; exact absurd hmem h
  have hsingleW : ∀ {σ : Equiv.Perm (Fin n)} (hσ : IsMatchingPerm Γ eB eW σ) (w : Γ.W),
      ∑ e ∈ Finset.univ.filter (fun e => Γ.whiteEnd e = w),
        edgeInd Γ (matchingSet Γ eB eW hσ) e = 1 := by
    intro σ hσ w
    have hmem : matchingEdge Γ eB eW hσ (σ⁻¹ (eW w)) ∈
        Finset.univ.filter (fun e => Γ.whiteEnd e = w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        eW.injective ((matchingEdge_white Γ eB eW hσ (σ⁻¹ (eW w))).trans (by simp))⟩
    rw [Finset.sum_eq_single (matchingEdge Γ eB eW hσ (σ⁻¹ (eW w)))]
    · have hin : matchingEdge Γ eB eW hσ (σ⁻¹ (eW w)) ∈ matchingSet Γ eB eW hσ :=
        Finset.mem_image.mpr ⟨σ⁻¹ (eW w), Finset.mem_univ _, rfl⟩
      simp only [edgeInd, hin, ↓reduceIte]
    · intro e he hne
      have hnotin : e ∉ matchingSet Γ eB eW hσ := by
        intro hm
        rw [mem_matchingSet_iff Γ eB eW hσ hSimp] at hm
        have hw := (Finset.mem_filter.mp he).2
        apply hne
        rw [matchingEdge_eq_iff Γ eB eW hσ hSimp]
        have hbi : eB (Γ.blackEnd e) = σ⁻¹ (eW w) := by
          apply σ.injective
          simp [← hm, hw]
        exact ⟨hbi, by simp [hw]⟩
      simp only [edgeInd, hnotin, ↓reduceIte]
    · intro h; exact absurd hmem h
  cases v with
  | inl b =>
    simp only [d1_apply_inl, Pi.add_apply, Pi.zero_apply]
    rw [Finset.sum_add_distrib, hsingleB h₁ b, hsingleB h₂ b]
    exact zmod2_add_self 1
  | inr w =>
    simp only [d1_apply_inr, Pi.add_apply, Pi.zero_apply]
    rw [Finset.sum_add_distrib, hsingleW h₁ w, hsingleW h₂ w]
    exact zmod2_add_self 1

/-- Sign parity of a permutation `π : Equiv.Perm (Fin n)`:
`(π.sign : ℤ) = (-1) ^ (π.support.card + π.cycleFactorsFinset.card)`. -/
theorem perm_sign_eq_neg_one_pow (π : Equiv.Perm (Fin n)) :
    (π.sign : ℤ) = (-1 : ℤ) ^ (π.support.card + π.cycleFactorsFinset.card) := by
  classical
  have hprod := Equiv.Perm.cycleFactorsFinset_noncommProd π
  have hsign : (π.sign : ℤ) = ∏ c ∈ π.cycleFactorsFinset, (c.sign : ℤ) := by
    have h1 := congrArg (fun p : Equiv.Perm (Fin n) => (p.sign : ℤ)) hprod.symm
    rw [h1]
    have hhom : ∀ (s : Finset (Equiv.Perm (Fin n))) (hs),
        ((s.noncommProd id hs).sign : ℤ) = ∏ c ∈ s, (c.sign : ℤ) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro hs
        rw [Finset.noncommProd_empty, map_one, Finset.prod_empty]
        rfl
      | insert a s ha ih =>
        intro hs
        rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Finset.prod_insert ha]
        simp only [id_eq, map_mul, Units.val_mul]
        exact congrArg ((a.sign : ℤ) * ·) (ih _)
    exact hhom _ _
  rw [hsign]
  have hterm : ∀ c ∈ π.cycleFactorsFinset,
      (c.sign : ℤ) = (-1 : ℤ) ^ (c.support.card + 1) := by
    intro c hc
    have hcyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
    rw [hcyc.sign]
    have : ((-(-1 : ℤˣ) ^ c.support.card : ℤˣ) : ℤ) = -((-1 : ℤ) ^ c.support.card) := by
      simp
    rw [this, pow_succ]
    ring
  rw [Finset.prod_congr rfl hterm, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib,
    Finset.sum_const, smul_eq_mul, mul_one]
  congr 1
  have hsupp : π.support = π.cycleFactorsFinset.biUnion Equiv.Perm.support := by
    ext x
    simp only [Equiv.Perm.mem_support, Finset.mem_biUnion]
    constructor
    · intro hx
      refine ⟨π.cycleOf x,
        Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hx), ?_⟩
      simpa [Equiv.Perm.cycleOf_apply_self] using hx
    · rintro ⟨c, hc, hxc⟩
      have hagree := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 x
        (Equiv.Perm.mem_support.mpr hxc)
      rw [← hagree]
      exact hxc
  rw [hsupp, Finset.card_biUnion]
  intro c₁ hc₁ c₂ hc₂ hne
  have hdisj := Equiv.Perm.cycleFactorsFinset_pairwise_disjoint π hc₁ hc₂ hne
  change Disjoint c₁.support c₂.support
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [Equiv.Perm.mem_support] at hx₁ hx₂
  rcases hdisj x with h1 | h2
  · exact hx₁ h1
  · exact hx₂ h2

/-- The number of orbits of `π` on `π.support` equals `π.cycleFactorsFinset.card`. -/
private lemma card_support_sameCycle_quot (π : Equiv.Perm (Fin n))
    [Fintype (Quotient (Setoid.comap (Subtype.val : π.support → Fin n)
      (Equiv.Perm.SameCycle.setoid π)))] :
    Fintype.card (Quotient (Setoid.comap (Subtype.val : π.support → Fin n)
      (Equiv.Perm.SameCycle.setoid π))) = π.cycleFactorsFinset.card := by
  classical
  let s := Setoid.comap (Subtype.val : π.support → Fin n) (Equiv.Perm.SameCycle.setoid π)
  refine (Fintype.card_congr (Equiv.ofBijective
    (Quotient.lift (s := s) (fun x : π.support =>
        (⟨π.cycleOf x.1, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr x.2⟩ :
          π.cycleFactorsFinset))
      (fun x y (hxy : π.SameCycle x.1 y.1) =>
        Subtype.ext (Equiv.Perm.SameCycle.cycleOf_eq hxy))) ?_)).trans (Fintype.card_coe _)
  constructor
  · intro q₁ q₂ h
    induction q₁ using Quotient.ind with
    | _ x =>
      induction q₂ using Quotient.ind with
      | _ y =>
        apply Quotient.sound
        have hcyc : π.cycleOf x.1 = π.cycleOf y.1 := congrArg Subtype.val h
        have hy : y.1 ∈ (π.cycleOf x.1).support := by
          rw [hcyc, Equiv.Perm.mem_support, Equiv.Perm.cycleOf_apply_self]
          exact Equiv.Perm.mem_support.mp y.2
        exact (Equiv.Perm.mem_support_cycleOf_iff.mp hy).1
  · rintro ⟨c, hc⟩
    have hcyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
    have hagree : ∀ y ∈ c.support, c y = π y := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2
    obtain ⟨x, hx⟩ := hcyc.nonempty_support
    have hxπ : x ∈ π.support := by
      rw [Equiv.Perm.mem_support, ← hagree x hx]
      exact Equiv.Perm.mem_support.mp hx
    refine ⟨Quotient.mk s ⟨x, hxπ⟩, Subtype.ext ?_⟩
    have hpow : ∀ k : ℕ, (c ^ k) x = (π ^ k) x ∧ (c ^ k) x ∈ c.support := by
      intro k
      induction k with
      | zero => exact ⟨rfl, hx⟩
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih.1]
        have hne : c ((c ^ k) x) ≠ (c ^ k) x := Equiv.Perm.mem_support.mp ih.2
        refine ⟨hagree _ ih.2, ?_⟩
        rw [Equiv.Perm.mem_support]
        intro hfix
        exact hne (c.injective hfix)
    change π.cycleOf x = c
    apply Equiv.ext
    intro y
    by_cases hy : y ∈ c.support
    · have hsc_c : c.SameCycle x y :=
        hcyc.sameCycle (Equiv.Perm.mem_support.mp hx) (Equiv.Perm.mem_support.mp hy)
      obtain ⟨m, hm⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hsc_c
      have hsc_π : π.SameCycle x y :=
        ⟨(m : ℤ), by rw [zpow_natCast, ← (hpow m).1, hm]⟩
      rw [Equiv.Perm.cycleOf_apply, ite_eq_left_iff.mpr fun h => absurd hsc_π h]
      exact (hagree y hy).symm
    · have hnot : ¬ π.SameCycle x y := by
        intro hsc_π
        obtain ⟨m, hm⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hsc_π
        rw [← (hpow m).1] at hm
        exact hy (hm ▸ (hpow m).2)
      rw [Equiv.Perm.cycleOf_apply, ite_eq_right_iff.mpr fun h => absurd h hnot]
      exact (Equiv.Perm.notMem_support.mp hy).symm

/-- **Core Kasteleyn sign identity**: If `ε` is a Kasteleyn signing of `Γ` and two perfect
matchings `M₁, M₂` satisfy `edgeInd M₁ + edgeInd M₂ = d2 Γ (faceInd R)`, then
`∑ e ∈ M₁ Δ M₂, ε e` has the same parity as `((σ₁⁻¹ * σ₂).sign)`. -/
theorem kasteleyn_sign_of_boundary
    (hSimp : Function.Injective fun e => (Γ.blackEnd e, Γ.whiteEnd e))
    {ε : Γ.E → ZMod 2} (hε : d2Dual Γ ε = kasteleynTarget Γ)
    {σ₁ σ₂ : Equiv.Perm (Fin n)}
    (h₁ : IsMatchingPerm Γ eB eW σ₁) (h₂ : IsMatchingPerm Γ eB eW σ₂)
    (R : Finset Γ.Face)
    (hR : d2 Γ (faceInd Γ R) =
      edgeInd Γ (matchingSet Γ eB eW h₁) + edgeInd Γ (matchingSet Γ eB eW h₂)) :
    (∑ e : Γ.E, ε e * (edgeInd Γ (matchingSet Γ eB eW h₁) e +
        edgeInd Γ (matchingSet Γ eB eW h₂) e)) =
      (((σ₁⁻¹ * σ₂).support.card + (σ₁⁻¹ * σ₂).cycleFactorsFinset.card : ℕ) : ZMod 2) := by
  classical
  set M₁ := matchingSet Γ eB eW h₁
  set M₂ := matchingSet Γ eB eW h₂
  set π : Equiv.Perm (Fin n) := σ₁⁻¹ * σ₂
  -- Edge partition with respect to `R`
  let E₂ : Finset Γ.E := Finset.univ.filter fun e => facePlus Γ e ∈ R ∧ faceMinus Γ e ∈ R
  let E₁ : Finset Γ.E := Finset.univ.filter fun e => (facePlus Γ e ∈ R) ≠ (faceMinus Γ e ∈ R)
  let E₁P : Finset Γ.E := Finset.univ.filter fun e => facePlus Γ e ∈ R ∧ faceMinus Γ e ∉ R
  let E₁M : Finset Γ.E := Finset.univ.filter fun e => facePlus Γ e ∉ R ∧ faceMinus Γ e ∈ R
  let ER : Finset Γ.E := Finset.univ.filter fun e => facePlus Γ e ∈ R ∨ faceMinus Γ e ∈ R
  -- Characterize `E₁` as `M₁ Δ M₂`
  have hE₁_iff : ∀ e : Γ.E, e ∈ E₁ ↔ (e ∈ M₁) ≠ (e ∈ M₂) := fun e => by
    have he := congrFun hR e
    simp only [d2_apply, faceInd, edgeInd, Pi.add_apply] at he
    simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hp : facePlus Γ e ∈ R <;> by_cases hm : faceMinus Γ e ∈ R <;>
      by_cases h1 : e ∈ M₁ <;> by_cases h2 : e ∈ M₂ <;>
      simp [hp, hm, h1, h2] at he ⊢
  -- Compute LHS via `d2Dual Γ ε = kasteleynTarget Γ`
  have hLHS : (∑ e : Γ.E, ε e * (edgeInd Γ M₁ e + edgeInd Γ M₂ e)) =
      ((R.card + ∑ f ∈ R, faceHalfDeg Γ f : ℕ) : ZMod 2) := by
    have hstep : (∑ e : Γ.E, ε e * (edgeInd Γ M₁ e + edgeInd Γ M₂ e)) =
        ∑ e : Γ.E, ε e * d2 Γ (faceInd Γ R) e := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hR]; rfl
    rw [hstep, dot_d2_eq_dot_d2Dual, hε]
    simp only [faceInd, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
    simp only [kasteleynTarget_apply, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one, Nat.cast_add, Nat.cast_sum, add_comm]
  -- Double counting `2 * ∑ f ∈ R, faceHalfDeg Γ f = 2 * E₂.card + E₁.card`
  have hHalfDeg : 2 * ∑ f ∈ R, faceHalfDeg Γ f = 2 * E₂.card + E₁.card := by
    have hP : ∑ f ∈ R, faceHalfDeg Γ f =
        (Finset.univ.filter fun e : Γ.E => facePlus Γ e ∈ R).card := by
      simp only [faceHalfDeg_eq]
      rw [← Finset.card_biUnion]
      · refine congrArg Finset.card ?_
        ext e; simp
      · intro f₁ _ f₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro e h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hM : (Finset.univ.filter fun e : Γ.E => faceMinus Γ e ∈ R).card =
        (Finset.univ.filter fun e : Γ.E => facePlus Γ e ∈ R).card := by
      refine Finset.card_bij (fun e _ => Γ.rotW e) ?_ ?_ ?_
      · intro e he
        rw [Finset.mem_filter] at he ⊢
        exact ⟨Finset.mem_univ _, he.2⟩
      · intro e₁ _ e₂ _ h; exact Γ.rotW.injective h
      · intro e he
        rw [Finset.mem_filter] at he
        exact ⟨Γ.rotW⁻¹ e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [faceMinus_rotW_inv]; exact he.2⟩, by simp⟩
    have hsplitP : (Finset.univ.filter fun e : Γ.E => facePlus Γ e ∈ R).card =
        E₂.card + E₁P.card := by
      rw [← Finset.card_union_of_disjoint]
      · refine congrArg Finset.card ?_
        ext e; simp only [E₂, E₁P, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      · rw [Finset.disjoint_left]
        intro e h1 h2
        exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
    have hsplitM : (Finset.univ.filter fun e : Γ.E => faceMinus Γ e ∈ R).card =
        E₂.card + E₁M.card := by
      rw [← Finset.card_union_of_disjoint]
      · refine congrArg Finset.card ?_
        ext e; simp only [E₂, E₁M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      · rw [Finset.disjoint_left]
        intro e h1 h2
        exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
    have hsplitE₁ : E₁.card = E₁P.card + E₁M.card := by
      rw [← Finset.card_union_of_disjoint]
      · refine congrArg Finset.card ?_
        ext e; simp only [E₁, E₁P, E₁M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]
        by_cases hp : facePlus Γ e ∈ R <;> by_cases hm : faceMinus Γ e ∈ R <;> simp [hp, hm]
      · rw [Finset.disjoint_left]
        intro e h1 h2
        exact (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).2.1
    omega
  -- `E₁.card = 2 * π.support.card`
  have hE₁_card : E₁.card = 2 * π.support.card := by
    have h1 : E₁ = (π.support.image (matchingEdge Γ eB eW h₁)) ∪
        (π.support.image (matchingEdge Γ eB eW h₂)) := by
      ext e
      rw [hE₁_iff, Finset.mem_union, Finset.mem_image, Finset.mem_image]
      simp only [Equiv.Perm.mem_support, ne_eq, Equiv.Perm.mul_apply, π]
      constructor
      · intro h
        by_cases h1m : e ∈ M₁
        · have h2m : e ∉ M₂ := fun h2 => h (by simp [h1m, h2])
          rw [mem_matchingSet_iff Γ eB eW h₁ hSimp] at h1m
          rw [mem_matchingSet_iff Γ eB eW h₂ hSimp] at h2m
          refine Or.inl ⟨eB (Γ.blackEnd e), ?_,
            ((matchingEdge_eq_iff Γ eB eW h₁ hSimp _ e).mpr ⟨rfl, h1m⟩).symm⟩
          intro heq
          apply h2m
          rw [h1m]
          exact (Equiv.Perm.inv_eq_iff_eq.mp heq).symm
        · have h2m : e ∈ M₂ := by by_contra h2; exact h (by simp [h1m, h2])
          rw [mem_matchingSet_iff Γ eB eW h₁ hSimp] at h1m
          rw [mem_matchingSet_iff Γ eB eW h₂ hSimp] at h2m
          refine Or.inr ⟨eB (Γ.blackEnd e), ?_,
            ((matchingEdge_eq_iff Γ eB eW h₂ hSimp _ e).mpr ⟨rfl, h2m⟩).symm⟩
          intro heq
          apply h1m
          rw [h2m]
          exact Equiv.Perm.inv_eq_iff_eq.mp heq
      · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
        · have h1m : matchingEdge Γ eB eW h₁ i ∈ M₁ :=
            Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
          have h2m : matchingEdge Γ eB eW h₁ i ∉ M₂ := by
            rw [mem_matchingSet_iff Γ eB eW h₂ hSimp, matchingEdge_black, matchingEdge_white]
            intro heq; apply hi; simp [← heq]
          simp [h1m, h2m]
        · have h2m : matchingEdge Γ eB eW h₂ i ∈ M₂ :=
            Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
          have h1m : matchingEdge Γ eB eW h₂ i ∉ M₁ := by
            rw [mem_matchingSet_iff Γ eB eW h₁ hSimp, matchingEdge_black, matchingEdge_white]
            intro heq; apply hi; simp [heq]
          simp [h1m, h2m]
    rw [h1, Finset.card_union_of_disjoint]
    · rw [Finset.card_image_of_injective _ (matchingEdge_inj Γ eB eW h₁),
        Finset.card_image_of_injective _ (matchingEdge_inj Γ eB eW h₂)]
      omega
    · rw [Finset.disjoint_left]
      intro e h1m h2m
      rcases Finset.mem_image.mp h1m with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp h2m with ⟨j, _, hj⟩
      have hij : i = j := by
        have := congrArg (fun x => eB (Γ.blackEnd x)) hj
        simpa [matchingEdge_black] using this.symm
      subst hij
      have hw := congrArg (fun x => eW (Γ.whiteEnd x)) hj
      simp only [matchingEdge_white] at hw
      exact (Equiv.Perm.mem_support.mp hi) (by simp [π, hw])
  -- Reduce LHS to `(R.card + E₂.card + π.support.card : ZMod 2)`
  have hSumDeg : ∑ f ∈ R, faceHalfDeg Γ f = E₂.card + π.support.card := by omega
  rw [hLHS, hSumDeg]
  -- So it suffices to show
  -- `((R.card + E₂.card : ℕ) : ZMod 2) = (π.cycleFactorsFinset.card : ZMod 2)`!
  suffices hMod : ((R.card + E₂.card : ℕ) : ZMod 2) = (π.cycleFactorsFinset.card : ZMod 2) by
    have hcast : ((R.card + (E₂.card + π.support.card) : ℕ) : ZMod 2) =
        ((R.card + E₂.card : ℕ) : ZMod 2) + (π.support.card : ZMod 2) := by push_cast; ring
    rw [hcast, hMod]
    push_cast; ring
  -- Local boundary structure at every black vertex `b` and white vertex `w`:
  -- Every `b` with `eB b ∈ π.support` has exactly 1 edge in `E₁P` and 1 edge in `E₁M`;
  -- every `b` with `eB b ∉ π.support` has 0 edges in `E₁` (all in `E₂` or none in `ER`).
  have hBlackE₁ : ∀ b : Γ.B,
      (Finset.univ.filter fun e : Γ.E => Γ.blackEnd e = b ∧ e ∈ E₁).card =
        if eB b ∈ π.support then 2 else 0 := fun b => by
    split_ifs with hb
    · have heq : Finset.univ.filter (fun e : Γ.E => Γ.blackEnd e = b ∧ e ∈ E₁) =
          {matchingEdge Γ eB eW h₁ (eB b), matchingEdge Γ eB eW h₂ (eB b)} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hE₁_iff, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨rfl, hdiff⟩
          by_cases h1m : e ∈ M₁
          · rw [mem_matchingSet_iff Γ eB eW h₁ hSimp] at h1m
            exact Or.inl ((matchingEdge_eq_iff Γ eB eW h₁ hSimp _ e).mpr ⟨rfl, h1m⟩)
          · have h2m : e ∈ M₂ := by by_contra h2; exact hdiff (by simp [h1m, h2])
            rw [mem_matchingSet_iff Γ eB eW h₂ hSimp] at h2m
            exact Or.inr ((matchingEdge_eq_iff Γ eB eW h₂ hSimp _ e).mpr ⟨rfl, h2m⟩)
        · rintro (rfl | rfl)
          · refine ⟨eB.injective (matchingEdge_black Γ eB eW h₁ (eB b)), ?_⟩
            have h1m : matchingEdge Γ eB eW h₁ (eB b) ∈ M₁ :=
              Finset.mem_image.mpr ⟨eB b, Finset.mem_univ _, rfl⟩
            have h2m : matchingEdge Γ eB eW h₁ (eB b) ∉ M₂ := by
              rw [mem_matchingSet_iff Γ eB eW h₂ hSimp, matchingEdge_black, matchingEdge_white]
              intro heq; exact (Equiv.Perm.mem_support.mp hb) (by simp [π, ← heq])
            simp [h1m, h2m]
          · refine ⟨eB.injective (matchingEdge_black Γ eB eW h₂ (eB b)), ?_⟩
            have h2m : matchingEdge Γ eB eW h₂ (eB b) ∈ M₂ :=
              Finset.mem_image.mpr ⟨eB b, Finset.mem_univ _, rfl⟩
            have h1m : matchingEdge Γ eB eW h₂ (eB b) ∉ M₁ := by
              rw [mem_matchingSet_iff Γ eB eW h₁ hSimp, matchingEdge_black, matchingEdge_white]
              intro heq; exact (Equiv.Perm.mem_support.mp hb) (by simp [π, heq])
            simp [h1m, h2m]
      rw [heq, Finset.card_pair]
      intro hEq
      have hw := congrArg (fun x => eW (Γ.whiteEnd x)) hEq
      simp only [matchingEdge_white] at hw
      exact (Equiv.Perm.mem_support.mp hb) (by simp [π, ← hw])
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _ ⟨hbe, he1⟩
      rw [hE₁_iff] at he1
      have hσeq : σ₁ (eB b) = σ₂ (eB b) := by
        have hfix : π (eB b) = eB b := Equiv.Perm.notMem_support.mp hb
        exact (Equiv.Perm.inv_eq_iff_eq.mp hfix).symm
      apply he1
      exact propext (by
        change (e ∈ matchingSet Γ eB eW h₁) ↔ (e ∈ matchingSet Γ eB eW h₂)
        simp only [mem_matchingSet_iff Γ eB eW h₁ hSimp, mem_matchingSet_iff Γ eB eW h₂ hSimp,
          hbe, hσeq])
  have hWhiteE₁ : ∀ w : Γ.W,
      (Finset.univ.filter fun e : Γ.E => Γ.whiteEnd e = w ∧ e ∈ E₁).card =
        if σ₁⁻¹ (eW w) ∈ π.support then 2 else 0 := fun w => by
    split_ifs with hw
    · have hw2 : σ₂⁻¹ (eW w) ∈ π.support := by
        rw [Equiv.Perm.mem_support] at hw ⊢
        intro heq
        apply hw
        have h1 : σ₁ (σ₂⁻¹ (eW w)) = σ₂ (σ₂⁻¹ (eW w)) :=
          (Equiv.Perm.inv_eq_iff_eq.mp (show σ₁⁻¹ (σ₂ (σ₂⁻¹ (eW w))) = σ₂⁻¹ (eW w) from heq)).symm
        have h2 : σ₁⁻¹ (eW w) = σ₂⁻¹ (eW w) := by
          apply σ₁.injective
          rw [h1]
          simp
        rw [h2, heq]
      have heq : Finset.univ.filter (fun e : Γ.E => Γ.whiteEnd e = w ∧ e ∈ E₁) =
          {matchingEdge Γ eB eW h₁ (σ₁⁻¹ (eW w)), matchingEdge Γ eB eW h₂ (σ₂⁻¹ (eW w))} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hE₁_iff, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨rfl, hdiff⟩
          by_cases h1m : e ∈ M₁
          · rw [mem_matchingSet_iff Γ eB eW h₁ hSimp] at h1m
            refine Or.inl ((matchingEdge_eq_iff Γ eB eW h₁ hSimp _ e).mpr ⟨?_, by simp⟩)
            simp [h1m]
          · have h2m : e ∈ M₂ := by by_contra h2; exact hdiff (by simp [h1m, h2])
            rw [mem_matchingSet_iff Γ eB eW h₂ hSimp] at h2m
            refine Or.inr ((matchingEdge_eq_iff Γ eB eW h₂ hSimp _ e).mpr ⟨?_, by simp⟩)
            simp [h2m]
        · rintro (rfl | rfl)
          · refine ⟨eW.injective (by simp [matchingEdge_white]), ?_⟩
            have h1m : matchingEdge Γ eB eW h₁ (σ₁⁻¹ (eW w)) ∈ M₁ :=
              Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
            have h2m : matchingEdge Γ eB eW h₁ (σ₁⁻¹ (eW w)) ∉ M₂ := by
              rw [mem_matchingSet_iff Γ eB eW h₂ hSimp, matchingEdge_black, matchingEdge_white]
              intro heq
              apply Equiv.Perm.mem_support.mp hw
              change σ₁⁻¹ (σ₂ (σ₁⁻¹ (eW w))) = σ₁⁻¹ (eW w)
              rw [← heq]
              simp
            exact fun h => h2m (h.mp h1m)
          · refine ⟨eW.injective (by simp [matchingEdge_white]), ?_⟩
            have h2m : matchingEdge Γ eB eW h₂ (σ₂⁻¹ (eW w)) ∈ M₂ :=
              Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
            have h1m : matchingEdge Γ eB eW h₂ (σ₂⁻¹ (eW w)) ∉ M₁ := by
              rw [mem_matchingSet_iff Γ eB eW h₁ hSimp, matchingEdge_black, matchingEdge_white]
              intro heq
              apply Equiv.Perm.mem_support.mp hw2
              change σ₁⁻¹ (σ₂ (σ₂⁻¹ (eW w))) = σ₂⁻¹ (eW w)
              rw [heq]
              simp
            exact fun h => h1m (h.mpr h2m)
      rw [heq, Finset.card_pair]
      intro hEq
      have hb := congrArg (fun x => eB (Γ.blackEnd x)) hEq
      simp only [matchingEdge_black] at hb
      apply Equiv.Perm.mem_support.mp hw
      change σ₁⁻¹ (σ₂ (σ₁⁻¹ (eW w))) = σ₁⁻¹ (eW w)
      rw [hb]
      simpa using hb
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _ ⟨hwe, he1⟩
      rw [hE₁_iff] at he1
      have hfix : σ₂ (σ₁⁻¹ (eW w)) = eW w := by
        have h0 : σ₁⁻¹ (σ₂ (σ₁⁻¹ (eW w))) = σ₁⁻¹ (eW w) := Equiv.Perm.notMem_support.mp hw
        exact σ₁⁻¹.injective h0
      apply he1
      apply propext
      change (e ∈ matchingSet Γ eB eW h₁) ↔ (e ∈ matchingSet Γ eB eW h₂)
      simp only [mem_matchingSet_iff Γ eB eW h₁ hSimp, mem_matchingSet_iff Γ eB eW h₂ hSimp, hwe]
      constructor <;> intro h
      · have hbi : eB (Γ.blackEnd e) = σ₁⁻¹ (eW w) := by
          apply σ₁.injective; simp [← h]
        rw [hbi, hfix]
      · have hbi : eB (Γ.blackEnd e) = σ₁⁻¹ (eW w) := by
          apply σ₂.injective; rw [hfix, ← h]
        rw [hbi]; simp
  -- At every black vertex `b`, `N_B^+(b) = N_B^-(b)` (double counting via `rotB`)
  have hBlackPM : ∀ b : Γ.B,
      (Finset.univ.filter fun e : Γ.E => Γ.blackEnd e = b ∧ e ∈ E₁P).card =
        (Finset.univ.filter fun e : Γ.E => Γ.blackEnd e = b ∧ e ∈ E₁M).card := fun b => by
    have hrot : (Finset.univ.filter fun e : Γ.E => Γ.blackEnd e = b ∧ facePlus Γ e ∈ R).card =
        (Finset.univ.filter fun e : Γ.E => Γ.blackEnd e = b ∧ faceMinus Γ e ∈ R).card := by
      refine Finset.card_bij (fun e _ => Γ.rotB e) ?_ ?_ ?_
      · intro e he
        rw [Finset.mem_filter] at he ⊢
        exact ⟨Finset.mem_univ _, by simp [he.2.1], by rw [faceMinus_rotB]; exact he.2.2⟩
      · intro e₁ _ e₂ _ h; exact Γ.rotB.injective h
      · intro e he
        rw [Finset.mem_filter] at he
        have hb' : Γ.blackEnd (Γ.rotB⁻¹ e) = b := by
          have := Γ.blackEnd_rotB (Γ.rotB⁻¹ e)
          simp at this
          exact this.symm.trans he.2.1
        refine ⟨Γ.rotB⁻¹ e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb', ?_⟩, by simp⟩
        rw [← faceMinus_rotB]; simpa using he.2.2
    have hsp1 : (Finset.univ.filter fun e : Γ.E => Γ.blackEnd e = b ∧ facePlus Γ e ∈ R).card =
        (Finset.univ.filter fun e : Γ.E => Γ.blackEnd e = b ∧ e ∈ E₂).card +
        (Finset.univ.filter fun e : Γ.E => Γ.blackEnd e = b ∧ e ∈ E₁P).card := by
      rw [← Finset.card_union_of_disjoint]
      · refine congrArg Finset.card ?_; ext e
        simp only [E₂, E₁P, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      · rw [Finset.disjoint_left]; intro e h1 h2
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp h2).2.2).2.2
          (Finset.mem_filter.mp (Finset.mem_filter.mp h1).2.2).2.2
    have hsp2 : (Finset.univ.filter fun e : Γ.E => Γ.blackEnd e = b ∧ faceMinus Γ e ∈ R).card =
        (Finset.univ.filter fun e : Γ.E => Γ.blackEnd e = b ∧ e ∈ E₂).card +
        (Finset.univ.filter fun e : Γ.E => Γ.blackEnd e = b ∧ e ∈ E₁M).card := by
      rw [← Finset.card_union_of_disjoint]
      · refine congrArg Finset.card ?_; ext e
        simp only [E₂, E₁M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      · rw [Finset.disjoint_left]; intro e h1 h2
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp h2).2.2).2.1
          (Finset.mem_filter.mp (Finset.mem_filter.mp h1).2.2).2.1
    omega
  -- Similarly at every white vertex `w`, `N_W^+(w) = N_W^-(w)` (double counting via `rotW⁻¹`)
  have hWhitePM : ∀ w : Γ.W,
      (Finset.univ.filter fun e : Γ.E => Γ.whiteEnd e = w ∧ e ∈ E₁P).card =
        (Finset.univ.filter fun e : Γ.E => Γ.whiteEnd e = w ∧ e ∈ E₁M).card := fun w => by
    have hrot : (Finset.univ.filter fun e : Γ.E => Γ.whiteEnd e = w ∧ facePlus Γ e ∈ R).card =
        (Finset.univ.filter fun e : Γ.E => Γ.whiteEnd e = w ∧ faceMinus Γ e ∈ R).card := by
      refine Finset.card_bij (fun e _ => Γ.rotW⁻¹ e) ?_ ?_ ?_
      · intro e he
        rw [Finset.mem_filter] at he ⊢
        have hw' : Γ.whiteEnd (Γ.rotW⁻¹ e) = w := by
          have := Γ.whiteEnd_rotW (Γ.rotW⁻¹ e)
          simp at this
          exact this.symm.trans he.2.1
        exact ⟨Finset.mem_univ _, hw', by rw [faceMinus_rotW_inv]; exact he.2.2⟩
      · intro e₁ _ e₂ _ h; exact Γ.rotW⁻¹.injective h
      · intro e he
        rw [Finset.mem_filter] at he
        exact ⟨Γ.rotW e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [he.2.1], he.2.2⟩,
          by simp⟩
    have hsp1 : (Finset.univ.filter fun e : Γ.E => Γ.whiteEnd e = w ∧ facePlus Γ e ∈ R).card =
        (Finset.univ.filter fun e : Γ.E => Γ.whiteEnd e = w ∧ e ∈ E₂).card +
        (Finset.univ.filter fun e : Γ.E => Γ.whiteEnd e = w ∧ e ∈ E₁P).card := by
      rw [← Finset.card_union_of_disjoint]
      · refine congrArg Finset.card ?_; ext e
        simp only [E₂, E₁P, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      · rw [Finset.disjoint_left]; intro e h1 h2
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp h2).2.2).2.2
          (Finset.mem_filter.mp (Finset.mem_filter.mp h1).2.2).2.2
    have hsp2 : (Finset.univ.filter fun e : Γ.E => Γ.whiteEnd e = w ∧ faceMinus Γ e ∈ R).card =
        (Finset.univ.filter fun e : Γ.E => Γ.whiteEnd e = w ∧ e ∈ E₂).card +
        (Finset.univ.filter fun e : Γ.E => Γ.whiteEnd e = w ∧ e ∈ E₁M).card := by
      rw [← Finset.card_union_of_disjoint]
      · refine congrArg Finset.card ?_; ext e
        simp only [E₂, E₁M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      · rw [Finset.disjoint_left]; intro e h1 h2
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp h2).2.2).2.1
          (Finset.mem_filter.mp (Finset.mem_filter.mp h1).2.2).2.1
    omega
  -- Split `E₁` at each vertex into `E₁P` and `E₁M`
  have hBlackCard : ∀ b : Γ.B,
      (Finset.univ.filter fun e : Γ.E => Γ.blackEnd e = b ∧ e ∈ E₁P).card =
        (if eB b ∈ π.support then 1 else 0) ∧
      (Finset.univ.filter fun e : Γ.E => Γ.blackEnd e = b ∧ e ∈ E₁M).card =
        (if eB b ∈ π.support then 1 else 0) := fun b => by
    have hsum : (Finset.univ.filter fun e : Γ.E => Γ.blackEnd e = b ∧ e ∈ E₁).card =
        (Finset.univ.filter fun e : Γ.E => Γ.blackEnd e = b ∧ e ∈ E₁P).card +
        (Finset.univ.filter fun e : Γ.E => Γ.blackEnd e = b ∧ e ∈ E₁M).card := by
      rw [← Finset.card_union_of_disjoint]
      · refine congrArg Finset.card ?_; ext e
        simp only [E₁, E₁P, E₁M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hp : facePlus Γ e ∈ R <;> by_cases hm : faceMinus Γ e ∈ R <;> simp [hp, hm]
      · rw [Finset.disjoint_left]; intro e h1 h2
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp h2).2.2).2.1
          (Finset.mem_filter.mp (Finset.mem_filter.mp h1).2.2).2.1
    have htot := hBlackE₁ b
    have hpm := hBlackPM b
    split_ifs at htot ⊢ <;> omega
  have hWhiteCard : ∀ w : Γ.W,
      (Finset.univ.filter fun e : Γ.E => Γ.whiteEnd e = w ∧ e ∈ E₁P).card =
        (if σ₁⁻¹ (eW w) ∈ π.support then 1 else 0) ∧
      (Finset.univ.filter fun e : Γ.E => Γ.whiteEnd e = w ∧ e ∈ E₁M).card =
        (if σ₁⁻¹ (eW w) ∈ π.support then 1 else 0) := fun w => by
    have hsum : (Finset.univ.filter fun e : Γ.E => Γ.whiteEnd e = w ∧ e ∈ E₁).card =
        (Finset.univ.filter fun e : Γ.E => Γ.whiteEnd e = w ∧ e ∈ E₁P).card +
        (Finset.univ.filter fun e : Γ.E => Γ.whiteEnd e = w ∧ e ∈ E₁M).card := by
      rw [← Finset.card_union_of_disjoint]
      · refine congrArg Finset.card ?_; ext e
        simp only [E₁, E₁P, E₁M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hp : facePlus Γ e ∈ R <;> by_cases hm : faceMinus Γ e ∈ R <;> simp [hp, hm]
      · rw [Finset.disjoint_left]; intro e h1 h2
        exact (Finset.mem_filter.mp (Finset.mem_filter.mp h2).2.2).2.1
          (Finset.mem_filter.mp (Finset.mem_filter.mp h1).2.2).2.1
    have htot := hWhiteE₁ w
    have hpm := hWhitePM w
    split_ifs at htot ⊢ <;> omega
  -- Construct the sub-ribbon-graph `ΓR` on edges `ER`
  let BR : Finset Γ.B := Finset.univ.filter fun b => ∃ e ∈ ER, Γ.blackEnd e = b
  let WR : Finset Γ.W := Finset.univ.filter fun w => ∃ e ∈ ER, Γ.whiteEnd e = w
  let rotBR : Equiv.Perm ER := firstReturn Γ.rotB ER
  let rotWR : Equiv.Perm ER := firstReturn Γ.rotW ER
  let bEndR : ER → BR := fun e =>
    ⟨Γ.blackEnd e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.1, e.2, rfl⟩⟩
  let wEndR : ER → WR := fun e =>
    ⟨Γ.whiteEnd e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.1, e.2, rfl⟩⟩
  let ΓR : BipartiteRibbonGraph.{0} :=
    { E := ER
      B := BR
      W := WR
      fintypeE := inferInstance
      fintypeB := inferInstance
      fintypeW := inferInstance
      decidableEqE := inferInstance
      decidableEqB := inferInstance
      decidableEqW := inferInstance
      blackEnd := bEndR
      whiteEnd := wEndR
      rotB := rotBR
      rotW := rotWR
      blackEnd_surjective := fun b => by
        obtain ⟨e, he, hbe⟩ := (Finset.mem_filter.mp b.2).2
        exact ⟨⟨e, he⟩, Subtype.ext hbe⟩
      whiteEnd_surjective := fun w => by
        obtain ⟨e, he, hwe⟩ := (Finset.mem_filter.mp w.2).2
        exact ⟨⟨e, he⟩, Subtype.ext hwe⟩
      isCycleOn_rotB := fun b => by
        have h := firstReturn_isCycleOn Γ.rotB ER (Γ.isCycleOn_rotB b.1)
        convert h using 1
        ext e; simp [bEndR, Subtype.ext_iff]
      isCycleOn_rotW := fun w => by
        have h := firstReturn_isCycleOn Γ.rotW ER (Γ.isCycleOn_rotW w.1)
        convert h using 1
        ext e; simp [wEndR, Subtype.ext_iff] }
  -- 1. Edge count of `ΓR`: `|ER| = E₁.card + E₂.card`
  have hCardER : Fintype.card ΓR.E = E₁.card + E₂.card := by
    rw [show Fintype.card ΓR.E = ER.card from Fintype.card_coe ER]
    rw [← Finset.card_union_of_disjoint]
    · refine congrArg Finset.card ?_; ext e
      simp only [ER, E₁, E₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hp : facePlus Γ e ∈ R <;> by_cases hm : faceMinus Γ e ∈ R <;> simp [hp, hm]
    · rw [Finset.disjoint_left]; intro e h1 h2
      simp only [E₁, E₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact h1 (by simp [h2.1, h2.2])
  -- 2. Vertex count of `ΓR`: `|BR| + |WR| = 2 * |B_int| + E₁.card`
  let BInt : Finset Γ.B := BR.filter fun b => eB b ∉ π.support
  let WInt : Finset Γ.W := WR.filter fun w => σ₁⁻¹ (eW w) ∉ π.support
  have hBInt_all : ∀ b ∈ BInt, ∀ e : Γ.E, Γ.blackEnd e = b → e ∈ E₂ := by
    intro b hb e hbe
    obtain ⟨hbR, hbNot⟩ := Finset.mem_filter.mp hb
    obtain ⟨e₀, he₀R, he₀b⟩ := (Finset.mem_filter.mp hbR).2
    have hnoE₁ : ∀ x : Γ.E, Γ.blackEnd x = b → x ∉ E₁ := fun x hxb hx1 => by
      have hc := hBlackE₁ b
      rw [ite_eq_right_iff.mpr fun h => absurd h hbNot, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff] at hc
      exact hc (Finset.mem_univ x) ⟨hxb, hx1⟩
    have hinv : ∀ x : Γ.E, Γ.blackEnd x = b →
        (facePlus Γ (Γ.rotB x) ∈ R ↔ facePlus Γ x ∈ R) := fun x hxb => by
      have hx1 : Γ.rotB x ∉ E₁ := hnoE₁ (Γ.rotB x) (by simp [hxb])
      simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and, not_ne_iff] at hx1
      rw [faceMinus_rotB] at hx1
      exact iff_of_eq hx1
    have he₀P : facePlus Γ e₀ ∈ R := by
      have h0 := hnoE₁ e₀ he₀b
      simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and, not_ne_iff] at h0
      rcases (Finset.mem_filter.mp he₀R).2 with hp | hm
      · exact hp
      · exact (iff_of_eq h0).mpr hm
    have hsc : Γ.rotB.SameCycle e₀ e :=
      (Γ.blackEnd_eq_blackEnd_iff).mp (he₀b.trans hbe.symm)
    obtain ⟨m, hm⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hsc
    have hpow : ∀ k : ℕ, Γ.blackEnd ((Γ.rotB ^ k) e₀) = b ∧
        facePlus Γ ((Γ.rotB ^ k) e₀) ∈ R := by
      intro k
      induction k with
      | zero => exact ⟨he₀b, he₀P⟩
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact ⟨by simp [ih.1], (hinv _ ih.1).mpr ih.2⟩
    have heP : facePlus Γ e ∈ R := hm ▸ (hpow m).2
    have he0 := hnoE₁ e hbe
    simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and, not_ne_iff] at he0
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heP, (iff_of_eq he0).mp heP⟩
  have hWInt_all : ∀ w ∈ WInt, ∀ e : Γ.E, Γ.whiteEnd e = w → e ∈ E₂ := by
    intro w hw e hwe
    obtain ⟨hwR, hwNot⟩ := Finset.mem_filter.mp hw
    obtain ⟨e₀, he₀R, he₀w⟩ := (Finset.mem_filter.mp hwR).2
    have hnoE₁ : ∀ x : Γ.E, Γ.whiteEnd x = w → x ∉ E₁ := fun x hxw hx1 => by
      have hc := hWhiteE₁ w
      rw [ite_eq_right_iff.mpr fun h => absurd h hwNot, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff] at hc
      exact hc (Finset.mem_univ x) ⟨hxw, hx1⟩
    have hinv : ∀ x : Γ.E, Γ.whiteEnd x = w →
        (facePlus Γ (Γ.rotW x) ∈ R ↔ facePlus Γ x ∈ R) := fun x hxw => by
      have hx1 : x ∉ E₁ := hnoE₁ x hxw
      simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and, not_ne_iff] at hx1
      exact (iff_of_eq hx1).symm
    have he₀P : facePlus Γ e₀ ∈ R := by
      have h0 := hnoE₁ e₀ he₀w
      simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and, not_ne_iff] at h0
      rcases (Finset.mem_filter.mp he₀R).2 with hp | hm
      · exact hp
      · exact (iff_of_eq h0).mpr hm
    have hsc : Γ.rotW.SameCycle e₀ e :=
      (Γ.whiteEnd_eq_whiteEnd_iff).mp (he₀w.trans hwe.symm)
    obtain ⟨m, hm⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hsc
    have hpow : ∀ k : ℕ, Γ.whiteEnd ((Γ.rotW ^ k) e₀) = w ∧
        facePlus Γ ((Γ.rotW ^ k) e₀) ∈ R := by
      intro k
      induction k with
      | zero => exact ⟨he₀w, he₀P⟩
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        exact ⟨by simp [ih.1], (hinv _ ih.1).mpr ih.2⟩
    have heP : facePlus Γ e ∈ R := hm ▸ (hpow m).2
    have he0 := hnoE₁ e hwe
    simp only [E₁, Finset.mem_filter, Finset.mem_univ, true_and, not_ne_iff] at he0
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heP, (iff_of_eq he0).mp heP⟩
  have hIntEq : BInt.card = WInt.card := by
    refine Finset.card_bij (fun b _ => eW.symm (σ₁ (eB b))) ?_ ?_ ?_
    · intro b hb
      obtain ⟨hbR, hbNot⟩ := Finset.mem_filter.mp hb
      have he2 : matchingEdge Γ eB eW h₁ (eB b) ∈ E₂ :=
        hBInt_all b hb _ (eB.injective (matchingEdge_black Γ eB eW h₁ (eB b)))
      have heR : matchingEdge Γ eB eW h₁ (eB b) ∈ ER :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp he2).2.1⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        matchingEdge Γ eB eW h₁ (eB b), heR,
        eW.injective (by simp [matchingEdge_white])⟩, ?_⟩
      simpa using hbNot
    · intro b₁ _ b₂ _ h
      exact eB.injective (σ₁.injective (eW.symm.injective h))
    · intro w hw
      obtain ⟨hwR, hwNot⟩ := Finset.mem_filter.mp hw
      have he2 : matchingEdge Γ eB eW h₁ (σ₁⁻¹ (eW w)) ∈ E₂ :=
        hWInt_all w hw _ (eW.injective (by simp [matchingEdge_white]))
      have heR : matchingEdge Γ eB eW h₁ (σ₁⁻¹ (eW w)) ∈ ER :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp he2).2.1⟩
      refine ⟨eB.symm (σ₁⁻¹ (eW w)), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, matchingEdge Γ eB eW h₁ (σ₁⁻¹ (eW w)), heR,
          eB.injective (by simp [matchingEdge_black])⟩, by simpa using hwNot⟩, by simp⟩
  have hCardBR : Fintype.card ΓR.B = BInt.card + π.support.card := by
    rw [show Fintype.card ΓR.B = BR.card from Fintype.card_coe BR]
    rw [← Finset.card_filter_add_card_filter_not (s := BR) (fun b => eB b ∉ π.support)]
    congr 1
    refine Finset.card_bij (fun b _ => eB b) ?_ ?_ ?_
    · intro b hb
      simpa using (Finset.mem_filter.mp hb).2
    · intro b₁ _ b₂ _ h; exact eB.injective h
    · intro i hi
      refine ⟨eB.symm i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        by simpa using hi⟩, by simp⟩
      have hpos : 0 < (Finset.univ.filter fun e : Γ.E =>
          Γ.blackEnd e = eB.symm i ∧ e ∈ E₁).card := by
        rw [hBlackE₁]; simp [hi]
      obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
      obtain ⟨hbe, he1⟩ := (Finset.mem_filter.mp he).2
      refine ⟨e, ?_, hbe⟩
      have h1 := (Finset.mem_filter.mp he1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_cases hp : facePlus Γ e ∈ R
      · exact Or.inl hp
      · refine Or.inr ?_; by_contra hm; exact h1 (by simp [hp, hm])
  have hCardWR : Fintype.card ΓR.W = WInt.card + π.support.card := by
    rw [show Fintype.card ΓR.W = WR.card from Fintype.card_coe WR]
    rw [← Finset.card_filter_add_card_filter_not (s := WR) (fun w => σ₁⁻¹ (eW w) ∉ π.support)]
    congr 1
    refine Finset.card_bij (fun w _ => σ₁⁻¹ (eW w)) ?_ ?_ ?_
    · intro w hw; simpa using (Finset.mem_filter.mp hw).2
    · intro w₁ _ w₂ _ h; exact eW.injective (σ₁⁻¹.injective h)
    · intro i hi
      refine ⟨eW.symm (σ₁ i), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        by simpa using hi⟩, by simp⟩
      have hpos : 0 < (Finset.univ.filter fun e : Γ.E =>
          Γ.whiteEnd e = eW.symm (σ₁ i) ∧ e ∈ E₁).card := by
        rw [hWhiteE₁]; simp [hi]
      obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
      obtain ⟨hwe, he1⟩ := (Finset.mem_filter.mp he).2
      refine ⟨e, ?_, hwe⟩
      have h1 := (Finset.mem_filter.mp he1).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_cases hp : facePlus Γ e ∈ R
      · exact Or.inl hp
      · refine Or.inr ?_; by_contra hm; exact h1 (by simp [hp, hm])
  -- 3. Explicit action of `rotBR⁻¹` and `rotWR⁻¹` on `ER`
  have hrotBR_inv_of_minus : ∀ e : ER, faceMinus Γ e.1 ∈ R →
      (rotBR⁻¹ e).1 = Γ.rotB⁻¹ e.1 := fun e hm => by
    have hmem : Γ.rotB⁻¹ e.1 ∈ ER := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ?_⟩
      rw [← faceMinus_rotB]; simpa using hm
    rw [firstReturn_inv]
    exact firstReturn_eq_of_mem Γ.rotB⁻¹ ER e hmem
  have hrotWR_inv_of_plus : ∀ e : ER, facePlus Γ e.1 ∈ R →
      (rotWR⁻¹ e).1 = Γ.rotW⁻¹ e.1 := fun e hp => by
    have hmem : Γ.rotW⁻¹ e.1 ∈ ER := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ?_⟩
      rw [faceMinus_rotW_inv]
      exact hp
    rw [firstReturn_inv]
    exact firstReturn_eq_of_mem Γ.rotW⁻¹ ER e hmem
  -- For `e ∈ E₁P`, `(rotBR⁻¹ e).1` is the unique `E₁M` edge at `blackEnd e`
  have hrotBR_inv_E₁P : ∀ e : ER, e.1 ∈ E₁P →
      (rotBR⁻¹ e).1 ∈ E₁M ∧ Γ.blackEnd (rotBR⁻¹ e).1 = Γ.blackEnd e.1 := fun e heP => by
    have hsameB : Γ.blackEnd (rotBR⁻¹ e).1 = Γ.blackEnd e.1 := by
      have h0 : ΓR.blackEnd (rotBR (rotBR⁻¹ e)) = ΓR.blackEnd (rotBR⁻¹ e) :=
        ΓR.blackEnd_rotB (rotBR⁻¹ e)
      have h1 : rotBR (rotBR⁻¹ e) = e := by simp
      rw [h1] at h0
      exact (congrArg Subtype.val h0).symm
    refine ⟨?_, hsameB⟩
    have hnotP : facePlus Γ (rotBR⁻¹ e).1 ∉ R := fun hp => by
      have hmem : Γ.rotB (rotBR⁻¹ e).1 ∈ ER :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (by rw [faceMinus_rotB]; exact hp)⟩
      have hstep : (rotBR (rotBR⁻¹ e)).1 = Γ.rotB (rotBR⁻¹ e).1 :=
        firstReturn_eq_of_mem Γ.rotB ER (rotBR⁻¹ e) hmem
      rw [show rotBR (rotBR⁻¹ e) = e by simp] at hstep
      have hm : faceMinus Γ e.1 ∈ R := by
        rw [hstep, faceMinus_rotB]; exact hp
      exact (Finset.mem_filter.mp heP).2.2 hm
    have hm : faceMinus Γ (rotBR⁻¹ e).1 ∈ R := by
      rcases (Finset.mem_filter.mp (rotBR⁻¹ e).2).2 with hp | hm
      · exact absurd hp hnotP
      · exact hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotP, hm⟩
  -- For `e ∈ E₁M`, `(rotWR⁻¹ e).1` is the unique `E₁P` edge at `whiteEnd e`
  have hrotWR_inv_E₁M : ∀ e : ER, e.1 ∈ E₁M →
      (rotWR⁻¹ e).1 ∈ E₁P ∧ Γ.whiteEnd (rotWR⁻¹ e).1 = Γ.whiteEnd e.1 := fun e heM => by
    have hsameW : Γ.whiteEnd (rotWR⁻¹ e).1 = Γ.whiteEnd e.1 := by
      have h0 : ΓR.whiteEnd (rotWR (rotWR⁻¹ e)) = ΓR.whiteEnd (rotWR⁻¹ e) :=
        ΓR.whiteEnd_rotW (rotWR⁻¹ e)
      have h1 : rotWR (rotWR⁻¹ e) = e := by simp
      rw [h1] at h0
      exact (congrArg Subtype.val h0).symm
    refine ⟨?_, hsameW⟩
    have hnotM : faceMinus Γ (rotWR⁻¹ e).1 ∉ R := fun hm => by
      have hmem : Γ.rotW (rotWR⁻¹ e).1 ∈ ER :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hm⟩
      have hstep : (rotWR (rotWR⁻¹ e)).1 = Γ.rotW (rotWR⁻¹ e).1 :=
        firstReturn_eq_of_mem Γ.rotW ER (rotWR⁻¹ e) hmem
      rw [show rotWR (rotWR⁻¹ e) = e by simp] at hstep
      have hp : facePlus Γ e.1 ∈ R := by
        rw [hstep]; exact hm
      exact (Finset.mem_filter.mp heM).2.1 hp
    have hp : facePlus Γ (rotWR⁻¹ e).1 ∈ R := by
      rcases (Finset.mem_filter.mp (rotWR⁻¹ e).2).2 with hp | hm
      · exact hp
      · exact absurd hm hnotM
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hnotM⟩
  -- 4. Explicit action of `ΓR.facePerm` on `ER`
  have hfacePerm_R_of_plus : ∀ e : ER, facePlus Γ e.1 ∈ R →
      (ΓR.facePerm e).1 = Γ.facePerm e.1 := fun e hp => by
    change (rotBR⁻¹ (rotWR⁻¹ e)).1 = Γ.rotB⁻¹ (Γ.rotW⁻¹ e.1)
    have hw : (rotWR⁻¹ e).1 = Γ.rotW⁻¹ e.1 := hrotWR_inv_of_plus e hp
    have hm : faceMinus Γ (rotWR⁻¹ e).1 ∈ R := by
      rw [hw, faceMinus_rotW_inv]; exact hp
    rw [hrotBR_inv_of_minus _ hm, hw]
  have hfacePerm_R_of_E₁M : ∀ e : ER, e.1 ∈ E₁M →
      (ΓR.facePerm e).1 ∈ E₁M ∧
      (rotWR⁻¹ e).1 ∈ E₁P ∧ Γ.whiteEnd (rotWR⁻¹ e).1 = Γ.whiteEnd e.1 ∧
      Γ.blackEnd (ΓR.facePerm e).1 = Γ.blackEnd (rotWR⁻¹ e).1 := fun e heM => by
    obtain ⟨he'P, he'W⟩ := hrotWR_inv_E₁M e heM
    obtain ⟨he''M, he''B⟩ := hrotBR_inv_E₁P (rotWR⁻¹ e) he'P
    exact ⟨he''M, he'P, he'W, he''B⟩
  -- 5. Face count of `ΓR`: `ΓR.faceCount = R.card + π.cycleFactorsFinset.card`
  -- Split `ΓR.Face` into faces represented by `facePlus ∈ R` (bijection with `R`)
  -- and faces represented by `e ∈ E₁M` (bijection with `π`-cycles on `π.support`).
  have hface_preserves_plus : ∀ e : ER, facePlus Γ (ΓR.facePerm e).1 ∈ R ↔
      facePlus Γ e.1 ∈ R := fun e => by
    by_cases hp : facePlus Γ e.1 ∈ R
    · rw [hfacePerm_R_of_plus e hp, facePlus_facePerm]
    · have heM : e.1 ∈ E₁M := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, ?_⟩
        rcases (Finset.mem_filter.mp e.2).2 with h | h
        · exact absurd h hp
        · exact h
      have hnextM := (hfacePerm_R_of_E₁M e heM).1
      simp only [hp, (Finset.mem_filter.mp hnextM).2.1]
  have hSameCycle_preserves_plus : ∀ e₁ e₂ : ER, ΓR.facePerm.SameCycle e₁ e₂ →
      (facePlus Γ e₁.1 ∈ R ↔ facePlus Γ e₂.1 ∈ R) := by
    intro e₁ e₂ hsc
    obtain ⟨m, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hsc
    clear hsc
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, hface_preserves_plus]
      exact ih
  -- For `e₁, e₂` with `facePlus ∈ R`:
  -- `ΓR.facePerm.SameCycle e₁ e₂ ↔ facePlus Γ e₁.1 = facePlus Γ e₂.1`
  have hSC_plus : ∀ e₁ e₂ : ER, facePlus Γ e₁.1 ∈ R →
      (ΓR.facePerm.SameCycle e₁ e₂ ↔ facePlus Γ e₁.1 = facePlus Γ e₂.1) := by
    intro e₁ e₂ hp1
    constructor
    · intro hsc
      obtain ⟨m, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hsc
      clear hsc
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        have hpm : facePlus Γ ((ΓR.facePerm ^ m) e₁).1 ∈ R := by
          rw [← ih]; exact hp1
        rw [hfacePerm_R_of_plus _ hpm, facePlus_facePerm]
        exact ih
    · intro hfeq
      have hsc : Γ.facePerm.SameCycle e₁.1 e₂.1 := Quotient.exact hfeq
      obtain ⟨m, hm⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hsc
      have hpow : ∀ k : ℕ, ((ΓR.facePerm ^ k) e₁).1 = (Γ.facePerm ^ k) e₁.1 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
          have hpk : facePlus Γ ((ΓR.facePerm ^ k) e₁).1 ∈ R := by
            rw [ih]
            have hsc_k : Γ.facePerm.SameCycle e₁.1 ((Γ.facePerm ^ k) e₁.1) :=
              ⟨(k : ℤ), by rw [zpow_natCast]⟩
            have : facePlus Γ ((Γ.facePerm ^ k) e₁.1) = facePlus Γ e₁.1 :=
              (Quotient.sound hsc_k).symm
            rw [this]; exact hp1
          rw [hfacePerm_R_of_plus _ hpk, ih]
      refine ⟨(m : ℤ), ?_⟩
      rw [zpow_natCast]
      exact Subtype.ext ((hpow m).trans hm)
  -- For `e ∈ E₁M`, analyze `ΓR.facePerm e` in terms of `π = σ₁⁻¹ * σ₂`
  have hE₁M_step : ∀ e : ER, e.1 ∈ E₁M →
      ((e.1 ∈ M₁ → (ΓR.facePerm e).1 ∈ M₁ ∧
          eB (Γ.blackEnd (ΓR.facePerm e).1) = π⁻¹ (eB (Γ.blackEnd e.1))) ∧
       (e.1 ∈ M₂ → (ΓR.facePerm e).1 ∈ M₂ ∧
          eB (Γ.blackEnd (ΓR.facePerm e).1) = π (eB (Γ.blackEnd e.1)))) := by
    intro e heM
    obtain ⟨he''M, he'P, he'W, he''B⟩ := hfacePerm_R_of_E₁M e heM
    set e' := (rotWR⁻¹ e).1
    set e'' := (ΓR.facePerm e).1
    have he1 : e.1 ∈ E₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have := (Finset.mem_filter.mp heM).2; simp [this.1, this.2]⟩
    have he'1 : e' ∈ E₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have := (Finset.mem_filter.mp he'P).2; simp [this.1, this.2]⟩
    have he''1 : e'' ∈ E₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have := (Finset.mem_filter.mp he''M).2; simp [this.1, this.2]⟩
    have hne1 : e' ≠ e.1 := fun h =>
      (Finset.mem_filter.mp heM).2.1 (h ▸ (Finset.mem_filter.mp he'P).2.1)
    have hne2 : e'' ≠ e' := fun h =>
      (Finset.mem_filter.mp he''M).2.1 (h ▸ (Finset.mem_filter.mp he'P).2.1)
    constructor
    · intro hm1
      have he'notM1 : e' ∉ M₁ := fun h => by
        rw [mem_matchingSet_iff Γ eB eW h₁ hSimp] at hm1 h
        have hbi : eB (Γ.blackEnd e') = eB (Γ.blackEnd e.1) :=
          σ₁.injective (h.symm.trans ((congrArg eW he'W).trans hm1))
        exact hne1 (hSimp (Prod.ext (eB.injective hbi) he'W))
      have he'M2 : e' ∈ M₂ := by
        rw [hE₁_iff] at he'1; by_contra h; exact he'1 (by simp [he'notM1, h])
      have he''notM2 : e'' ∉ M₂ := fun h => by
        rw [mem_matchingSet_iff Γ eB eW h₂ hSimp] at he'M2 h
        have hwi : eW (Γ.whiteEnd e'') = eW (Γ.whiteEnd e') :=
          h.trans ((congrArg (fun b => σ₂ (eB b)) he''B).trans he'M2.symm)
        exact hne2 (hSimp (Prod.ext he''B (eW.injective hwi)))
      have he''M1 : e'' ∈ M₁ := by
        rw [hE₁_iff] at he''1; by_contra h; exact he''1 (by simp [h, he''notM2])
      refine ⟨he''M1, ?_⟩
      rw [mem_matchingSet_iff Γ eB eW h₁ hSimp] at hm1
      rw [mem_matchingSet_iff Γ eB eW h₂ hSimp] at he'M2
      have h1 : σ₂ (eB (Γ.blackEnd e')) = σ₁ (eB (Γ.blackEnd e.1)) :=
        he'M2.symm.trans ((congrArg eW he'W).trans hm1)
      have h2 : eB (Γ.blackEnd e') = σ₂⁻¹ (σ₁ (eB (Γ.blackEnd e.1))) := by
        apply σ₂.injective; simp [h1]
      rw [he''B, h2]
      simp [π, mul_inv_rev]
    · intro hm2
      have he'notM2 : e' ∉ M₂ := fun h => by
        rw [mem_matchingSet_iff Γ eB eW h₂ hSimp] at hm2 h
        have hbi : eB (Γ.blackEnd e') = eB (Γ.blackEnd e.1) :=
          σ₂.injective (h.symm.trans ((congrArg eW he'W).trans hm2))
        exact hne1 (hSimp (Prod.ext (eB.injective hbi) he'W))
      have he'M1 : e' ∈ M₁ := by
        rw [hE₁_iff] at he'1; by_contra h; exact he'1 (by simp [h, he'notM2])
      have he''notM1 : e'' ∉ M₁ := fun h => by
        rw [mem_matchingSet_iff Γ eB eW h₁ hSimp] at he'M1 h
        have hwi : eW (Γ.whiteEnd e'') = eW (Γ.whiteEnd e') :=
          h.trans ((congrArg (fun b => σ₁ (eB b)) he''B).trans he'M1.symm)
        exact hne2 (hSimp (Prod.ext he''B (eW.injective hwi)))
      have he''M2 : e'' ∈ M₂ := by
        rw [hE₁_iff] at he''1; by_contra h; exact he''1 (by simp [he''notM1, h])
      refine ⟨he''M2, ?_⟩
      rw [mem_matchingSet_iff Γ eB eW h₂ hSimp] at hm2
      rw [mem_matchingSet_iff Γ eB eW h₁ hSimp] at he'M1
      have h1 : σ₁ (eB (Γ.blackEnd e')) = σ₂ (eB (Γ.blackEnd e.1)) :=
        he'M1.symm.trans ((congrArg eW he'W).trans hm2)
      have h2 : eB (Γ.blackEnd e') = σ₁⁻¹ (σ₂ (eB (Γ.blackEnd e.1))) := by
        apply σ₁.injective; simp [h1]
      rw [he''B, h2]
      rfl
  -- Unique `E₁M` edge at each `i ∈ π.support`
  have hE₁M_uniq : ∀ (e₁ e₂ : ER), e₁.1 ∈ E₁M → e₂.1 ∈ E₁M →
      eB (Γ.blackEnd e₁.1) = eB (Γ.blackEnd e₂.1) → e₁ = e₂ := by
    intro e₁ e₂ h1M h2M hbeq
    have hb : Γ.blackEnd e₁.1 = Γ.blackEnd e₂.1 := eB.injective hbeq
    have hc := (hBlackCard (Γ.blackEnd e₁.1)).2
    have hmem1 : e₁.1 ∈ Finset.univ.filter (fun e => Γ.blackEnd e = Γ.blackEnd e₁.1 ∧ e ∈ E₁M) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, h1M⟩
    have hmem2 : e₂.1 ∈ Finset.univ.filter (fun e => Γ.blackEnd e = Γ.blackEnd e₁.1 ∧ e ∈ E₁M) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb.symm, h2M⟩
    have hle :
        (Finset.univ.filter (fun e => Γ.blackEnd e = Γ.blackEnd e₁.1 ∧ e ∈ E₁M)).card ≤ 1 := by
      rw [hc]; split_ifs <;> omega
    exact Subtype.ext (Finset.card_le_one.mp hle e₁.1 hmem1 e₂.1 hmem2)
  have hE₁M_supp : ∀ e : ER, e.1 ∈ E₁M → eB (Γ.blackEnd e.1) ∈ π.support := fun e heM => by
    by_contra hnot
    have hc := (hBlackCard (Γ.blackEnd e.1)).2
    rw [ite_eq_right_iff.mpr fun h => absurd h hnot, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff] at hc
    exact hc (Finset.mem_univ e.1) ⟨rfl, heM⟩
  have hSC_E₁M : ∀ e₁ e₂ : ER, e₁.1 ∈ E₁M → e₂.1 ∈ E₁M →
      (ΓR.facePerm.SameCycle e₁ e₂ ↔
        π.SameCycle (eB (Γ.blackEnd e₁.1)) (eB (Γ.blackEnd e₂.1))) := by
    intro e₁ e₂ h1M h2M
    have hpow_dir : ∀ (e : ER), e.1 ∈ E₁M →
        (e.1 ∈ M₁ → ∀ m : ℕ, ((ΓR.facePerm ^ m) e).1 ∈ E₁M ∧ ((ΓR.facePerm ^ m) e).1 ∈ M₁ ∧
          eB (Γ.blackEnd ((ΓR.facePerm ^ m) e).1) = (π⁻¹ ^ m) (eB (Γ.blackEnd e.1))) ∧
        (e.1 ∈ M₂ → ∀ m : ℕ, ((ΓR.facePerm ^ m) e).1 ∈ E₁M ∧ ((ΓR.facePerm ^ m) e).1 ∈ M₂ ∧
          eB (Γ.blackEnd ((ΓR.facePerm ^ m) e).1) = (π ^ m) (eB (Γ.blackEnd e.1))) := by
      intro e heM
      constructor
      · intro hm1 m
        induction m with
        | zero => exact ⟨heM, hm1, by simp⟩
        | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
          have hstep := (hE₁M_step _ ih.1).1 ih.2.1
          exact ⟨(hfacePerm_R_of_E₁M _ ih.1).1, hstep.1,
            hstep.2.trans (congrArg (fun x => π⁻¹ x) ih.2.2)⟩
      · intro hm2 m
        induction m with
        | zero => exact ⟨heM, hm2, by simp⟩
        | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
          have hstep := (hE₁M_step _ ih.1).2 ih.2.1
          exact ⟨(hfacePerm_R_of_E₁M _ ih.1).1, hstep.1, hstep.2.trans (congrArg π ih.2.2)⟩
    have h1_in : e₁.1 ∈ M₁ ∨ e₁.1 ∈ M₂ := by
      have he1 : e₁.1 ∈ E₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := (Finset.mem_filter.mp h1M).2; simp [this.1, this.2]⟩
      rw [hE₁_iff] at he1
      by_cases h : e₁.1 ∈ M₁
      · exact Or.inl h
      · exact Or.inr (by by_contra h2; exact he1 (by simp [h, h2]))
    constructor
    · intro hsc
      obtain ⟨m, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hsc
      rcases h1_in with hm1 | hm2
      · have h := ((hpow_dir e₁ h1M).1 hm1 m).2.2
        refine ⟨-(m : ℤ), ?_⟩
        rw [zpow_neg, zpow_natCast, ← inv_pow, ← h]
      · have h := ((hpow_dir e₁ h1M).2 hm2 m).2.2
        exact ⟨(m : ℤ), by rw [zpow_natCast, ← h]⟩
    · intro hsc
      rcases h1_in with hm1 | hm2
      · have hsc_inv : π⁻¹.SameCycle (eB (Γ.blackEnd e₁.1)) (eB (Γ.blackEnd e₂.1)) := by
          obtain ⟨z, hz⟩ := hsc
          exact ⟨-z, by rw [inv_zpow', neg_neg, hz]⟩
        obtain ⟨m, hm⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hsc_inv
        have hstep := (hpow_dir e₁ h1M).1 hm1 m
        have heq : (ΓR.facePerm ^ m) e₁ = e₂ :=
          hE₁M_uniq _ e₂ hstep.1 h2M (hstep.2.2.trans hm)
        exact ⟨(m : ℤ), by rw [zpow_natCast, heq]⟩
      · obtain ⟨m, hm⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hsc
        have hstep := (hpow_dir e₁ h1M).2 hm2 m
        have heq : (ΓR.facePerm ^ m) e₁ = e₂ :=
          hE₁M_uniq _ e₂ hstep.1 h2M (hstep.2.2.trans hm)
        exact ⟨(m : ℤ), by rw [zpow_natCast, heq]⟩
  -- Now count `ΓR.Face` via an explicit bijection `ΓR.Face ≃ R ⊕ (π.support / π.SameCycle)`
  let sπ := Setoid.comap (Subtype.val : π.support → Fin n) (Equiv.Perm.SameCycle.setoid π)
  have hCardFaceR : ΓR.faceCount = R.card + π.cycleFactorsFinset.card := by
    rw [BipartiteRibbonGraph.faceCount_def, ← card_support_sameCycle_quot π, ← Fintype.card_coe R,
      ← Fintype.card_sum]
    let fFaceRaw : ER → R ⊕ Quotient sπ := fun e =>
      if hp : facePlus Γ e.1 ∈ R then Sum.inl ⟨facePlus Γ e.1, hp⟩
      else Sum.inr (Quotient.mk sπ ⟨eB (Γ.blackEnd e.1),
        hE₁M_supp e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp,
          (Finset.mem_filter.mp e.2).2.resolve_left hp⟩)⟩)
    let fFace : ΓR.Face → R ⊕ Quotient sπ := Quotient.lift fFaceRaw (fun e₁ e₂ hsc => by
      dsimp only [fFaceRaw]
      have hiff := hSameCycle_preserves_plus e₁ e₂ hsc
      by_cases hp1 : facePlus Γ e₁.1 ∈ R
      · have hp2 : facePlus Γ e₂.1 ∈ R := hiff.mp hp1
        simp only [hp1, hp2, ↓reduceDIte]
        exact congrArg Sum.inl (Subtype.ext ((hSC_plus e₁ e₂ hp1).mp hsc))
      · have hp2 : facePlus Γ e₂.1 ∉ R := fun h => hp1 (hiff.mpr h)
        simp only [hp1, hp2, ↓reduceDIte]
        have h1M : e₁.1 ∈ E₁M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1,
          (Finset.mem_filter.mp e₁.2).2.resolve_left hp1⟩
        have h2M : e₂.1 ∈ E₁M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2,
          (Finset.mem_filter.mp e₂.2).2.resolve_left hp2⟩
        exact congrArg Sum.inr (Quotient.sound ((hSC_E₁M e₁ e₂ h1M h2M).mp hsc)))
    have hbij : Function.Bijective fFace := ⟨by
      intro q₁ q₂ h
      induction q₁ using Quotient.ind with
      | _ e₁ =>
        induction q₂ using Quotient.ind with
        | _ e₂ =>
          simp only [fFace, Quotient.lift_mk, fFaceRaw] at h
          by_cases hp1 : facePlus Γ e₁.1 ∈ R <;> by_cases hp2 : facePlus Γ e₂.1 ∈ R
          · simp only [hp1, hp2, ↓reduceDIte] at h
            exact Quotient.sound ((hSC_plus e₁ e₂ hp1).mpr (congrArg Subtype.val (Sum.inl.inj h)))
          · simp only [hp1, hp2, ↓reduceDIte] at h
            exact absurd h (by simp)
          · simp only [hp1, hp2, ↓reduceDIte] at h
            exact absurd h (by simp)
          · simp only [hp1, hp2, ↓reduceDIte] at h
            have h1M : e₁.1 ∈ E₁M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1,
              (Finset.mem_filter.mp e₁.2).2.resolve_left hp1⟩
            have h2M : e₂.1 ∈ E₁M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2,
              (Finset.mem_filter.mp e₂.2).2.resolve_left hp2⟩
            exact Quotient.sound ((hSC_E₁M e₁ e₂ h1M h2M).mpr (Quotient.exact (Sum.inr.inj h))),
      by
      intro y
      rcases y with ⟨f, hf⟩ | q
      · induction f using Quotient.ind with
        | _ e =>
          have heR : e ∈ ER := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hf⟩
          refine ⟨Quotient.mk _ ⟨e, heR⟩, ?_⟩
          change fFaceRaw ⟨e, heR⟩ = _
          simp only [fFaceRaw, facePlus_eq, hf, ↓reduceDIte]
      · induction q using Quotient.ind with
        | _ i =>
          have hpos : 0 < (Finset.univ.filter fun e : Γ.E =>
              Γ.blackEnd e = eB.symm i.1 ∧ e ∈ E₁M).card := by
            rw [(hBlackCard (eB.symm i.1)).2]; simp [i.2]
          obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
          obtain ⟨hbe, heM⟩ := (Finset.mem_filter.mp he).2
          have heR : e ∈ ER := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Or.inr (Finset.mem_filter.mp heM).2.2⟩
          refine ⟨Quotient.mk _ ⟨e, heR⟩, ?_⟩
          have hnp : facePlus Γ e ∉ R := (Finset.mem_filter.mp heM).2.1
          simp only [fFace, Quotient.lift_mk, fFaceRaw, hnp, ↓reduceDIte]
          congr 1
          apply Quotient.sound
          change π.SameCycle (eB (Γ.blackEnd e)) i.1
          rw [hbe, Equiv.apply_symm_apply]⟩
    have hcard := Fintype.card_congr (Equiv.ofBijective fFace hbij)
    convert hcard
  -- 6. Apply `ΓR.even_eulerChar`!
  have hev := ΓR.even_eulerChar
  rw [BipartiteRibbonGraph.eulerChar_def, hCardBR, hCardWR, hCardFaceR, hCardER, hIntEq,
    hE₁_card] at hev
  obtain ⟨m, hm⟩ := hev
  have hcast : ((R.card + E₂.card : ℕ) : ℤ) + (π.cycleFactorsFinset.card : ℤ) =
      2 * (m + E₂.card - WInt.card) := by omega
  have hmod : ((R.card + E₂.card + π.cycleFactorsFinset.card : ℕ) : ℤ) % 2 = 0 := by omega
  have hnat : (R.card + E₂.card + π.cycleFactorsFinset.card) % 2 = 0 := by omega
  have hz : ((R.card + E₂.card + π.cycleFactorsFinset.card : ℕ) : ZMod 2) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero hnat
  push_cast at hz
  have hadd : ((R.card : ZMod 2) + (E₂.card : ZMod 2)) + (π.cycleFactorsFinset.card : ZMod 2) +
      (π.cycleFactorsFinset.card : ZMod 2) = (π.cycleFactorsFinset.card : ZMod 2) := by
    rw [hz, zero_add]
  rw [add_assoc, zmod2_add_self, add_zero] at hadd
  push_cast
  exact hadd

end SubRibbonGraph

end Papers.lipics_ipec_2019_3

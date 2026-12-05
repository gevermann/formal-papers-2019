module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthé van der Lee, "Elementary Proof of a
   Theorem of Hawkes, Isaacs and Özaydın", arXiv:1907.00513, https://arxiv.org/abs/1907.00513.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1907_00513.GroupAction
public import Papers.arxiv_1907_00513.SubgroupMobius

import Mathlib.GroupTheory.GroupAction.Pointwise

/-!
# Exact Stabilizer Sets, Conjugacy Classes, and Inversion on $\mathcal{F}$

This module formalizes the group-action stabilizer partition and convex-subposet Möbius inversion
steps from Matthé van der Lee, *Elementary Proof of a Theorem of Hawkes, Isaacs and Özaydın*
(`arXiv:1907.00513`, `main.tex`, Section 5 lines 291–345):
subgroup conjugacy classes $\mathcal{C}$, the exact stabilizer loci
$\Lambda(K) = \{T \in \mathrm{CardSubset}(G, t) \mid G_T = K\}$, the orbit-partition divisibility
congruence Equation (3), the fixed-point partition identity Equation (4), and Möbius
inversion over the convex super-conjugate subposet $\mathcal{F}$.

## Main declarations

* **Subgroup conjugacy classes $\mathcal{C}$ and basic invariance**:
  - `Papers.arxiv_1907_00513.subgroupConjClass`,
    `Papers.arxiv_1907_00513.subgroupConjClassFinset`,
    `Papers.arxiv_1907_00513.subgroupConjClass_eq_orbit_conjAct`,
    `Papers.arxiv_1907_00513.card_subgroupConjClassFinset_eq_natCard_orbit`.
* **Exact stabilizer sets $\Lambda(K)$ and Wielandt partition identities**:
  - `Papers.arxiv_1907_00513.exactStabilizerSet`,
    `Papers.arxiv_1907_00513.exactStabilizerCard`,
    `Papers.arxiv_1907_00513.stabilizer_smul_cardSubset`,
    `Papers.arxiv_1907_00513.exactStabilizerCard_conj_smul`,
    `Papers.arxiv_1907_00513.pairwiseDisjoint_exactStabilizerSet`.
  - `Papers.arxiv_1907_00513.dvd_sum_exactStabilizerCard`,
    `Papers.arxiv_1907_00513.sum_exactStabilizerCard_modEq_zero` (Equation (3)).
  - `Papers.arxiv_1907_00513.wielandtBinom_mul_eq_sum_filter_exactStabilizerCard`,
    `Papers.arxiv_1907_00513.wielandtBinom_mul_eq_sum_Icc_exactStabilizerCard`
    (Equation (4)).
* **Super-conjugate subposet $\mathcal{F}$ and inversion in $\mathcal{W}_{\mathcal{F}}$**:
  - `Papers.arxiv_1907_00513.superConjSet`,
    `Papers.arxiv_1907_00513.ordConnected_superConjSet`,
    `Papers.arxiv_1907_00513.mem_superConjSet_and_natCard_eq_iff_mem_subgroupConjClass`.
  - `Papers.arxiv_1907_00513.superConjAlpha`,
    `Papers.arxiv_1907_00513.superConjBeta`,
    `Papers.arxiv_1907_00513.zeta_mul_superConjAlpha`,
    `Papers.arxiv_1907_00513.superConjAlpha_eq_smul_mu_mul_superConjBeta`,
    `Papers.arxiv_1907_00513.exactStabilizerCard_eq_mul_sum_subgroupMu_mul_wielandtBinom`.

## Source correspondence

All references are to `main.tex`, Section 5:
* **Exact stabilizers, conjugacy invariance, Equation (3), and Equation (4) (lines 291–314)**:
  `exactStabilizerSet`, `exactStabilizerCard`, `stabilizer_smul_cardSubset`,
  `exactStabilizerCard_conj_smul`, `pairwiseDisjoint_exactStabilizerSet`,
  `dvd_sum_exactStabilizerCard`, `sum_exactStabilizerCard_modEq_zero`,
  `wielandtBinom_mul_eq_sum_filter_exactStabilizerCard`.
* **Convex subposet $\mathcal{F}$ and Möbius inversion for $\lambda(H)$ (lines 315–345)**:
  `subgroupConjClass`, `subgroupConjClassFinset`, `superConjSet`, `ordConnected_superConjSet`,
  `superConjAlpha`, `superConjBeta`, `zeta_mul_superConjAlpha`,
  `superConjAlpha_eq_smul_mu_mul_superConjBeta`,
  `exactStabilizerCard_eq_mul_sum_subgroupMu_mul_wielandtBinom`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1907_00513

open scoped Pointwise SubgroupOrder

/-! ### 1. Subgroup Conjugacy Classes $\mathcal{C}$ and Basic Invariance -/

section SubgroupConjClass

private lemma relIndex_mul_natCard_of_le {G : Type*} [Group G] {H K : Subgroup G} (hHK : H ≤ K) :
    H.relIndex K * Nat.card H = Nat.card K := by
  simpa [inf_of_le_left hHK] using H.relIndex_mul_card (K := K)

private lemma natCard_map_of_injective {G G' : Type*} [Group G] [Group G'] (f : G →* G')
    (hf : Function.Injective f) (H : Subgroup G) :
    Nat.card ↥(H.map f) = Nat.card H :=
  Nat.card_congr (H.equivMapOfInjective f hf).symm.toEquiv

private lemma conj_smul_mono {G : Type*} [Group G] (g : G) {H K : Subgroup G} (hHK : H ≤ K) :
    MulAut.conj g • H ≤ MulAut.conj g • K := by
  rw [Subgroup.pointwise_smul_def, Subgroup.pointwise_smul_def]
  exact Subgroup.map_mono hHK

private lemma conjAct_smul_subgroup_eq {G : Type*} [Group G] (x : ConjAct G) (F : Subgroup G) :
    x • F = MulAut.conj (ConjAct.ofConjAct x) • F := by
  ext y; simp [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def, MulAut.smul_def]

/-- The conjugacy class $\mathcal{C} = \{g F g^{-1} \mid g \in G\}$ of a subgroup $F \le G$. -/
def subgroupConjClass {G : Type*} [Group G] (F : Subgroup G) : Set (Subgroup G) :=
  {H : Subgroup G | ∃ g : G, MulAut.conj g • F = H}

/-- Definitional formula for `subgroupConjClass`. -/
theorem subgroupConjClass_def {G : Type*} [Group G] (F : Subgroup G) :
    subgroupConjClass F = {H : Subgroup G | ∃ g : G, MulAut.conj g • F = H} := by rfl

/-- Membership characterization for `subgroupConjClass F`. -/
@[simp, grind =]
theorem mem_subgroupConjClass_iff {G : Type*} [Group G] {F H : Subgroup G} :
    H ∈ subgroupConjClass F ↔ ∃ g : G, MulAut.conj g • F = H := by exact Iff.rfl

/-- `subgroupConjClass F` coincides with the `ConjAct G`-orbit of $F$. -/
theorem subgroupConjClass_eq_orbit_conjAct {G : Type*} [Group G] (F : Subgroup G) :
    subgroupConjClass F = MulAction.orbit (ConjAct G) F := by
  ext H; simp only [mem_subgroupConjClass_iff, MulAction.mem_orbit_iff]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨ConjAct.toConjAct g,
      (conjAct_smul_subgroup_eq (ConjAct.toConjAct g) F).trans (by simpa using hg)⟩,
    fun ⟨x, hx⟩ ↦ ⟨ConjAct.ofConjAct x, (conjAct_smul_subgroup_eq x F).symm.trans hx⟩⟩

/-- Equivalence between `H ∈ subgroupConjClass F` and `H ∈ MulAction.orbit (ConjAct G) F`. -/
theorem mem_subgroupConjClass_iff_mem_orbit_conjAct {G : Type*} [Group G] {F H : Subgroup G} :
    H ∈ subgroupConjClass F ↔ H ∈ MulAction.orbit (ConjAct G) F := by
  rw [subgroupConjClass_eq_orbit_conjAct]

/-- Every subgroup $F \le G$ belongs to its own conjugacy class `subgroupConjClass F`. -/
theorem self_mem_subgroupConjClass {G : Type*} [Group G] (F : Subgroup G) :
    F ∈ subgroupConjClass F := ⟨1, by simp⟩

/-- The conjugacy class `subgroupConjClass F` is closed under subgroup conjugation. -/
theorem conj_smul_mem_subgroupConjClass {G : Type*} [Group G] {F H : Subgroup G}
    (hH : H ∈ subgroupConjClass F) (g : G) : MulAut.conj g • H ∈ subgroupConjClass F := by
  rcases hH with ⟨x, rfl⟩; exact ⟨g * x, by rw [map_mul, mul_smul]⟩

/-- Conjugating a subgroup $F \le G$ by $g \in G$ preserves `Nat.card`. -/
theorem natCard_conj_smul {G : Type*} [Group G] (g : G) (F : Subgroup G) :
    Nat.card ↥(MulAut.conj g • F) = Nat.card F := by
  rw [Subgroup.pointwise_smul_def]
  exact natCard_map_of_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective F

private lemma index_conj_smul {G : Type*} [Group G] (g : G) (F : Subgroup G) :
    (MulAut.conj g • F).index = F.index := by
  rw [Subgroup.pointwise_smul_def]; exact Subgroup.index_map_equiv F (MulAut.conj g)

/-- Every conjugate $H \in \mathrm{subgroupConjClass}(F)$ has the same cardinality as $F$. -/
theorem natCard_eq_of_mem_subgroupConjClass {G : Type*} [Group G] {F H : Subgroup G}
    (hH : H ∈ subgroupConjClass F) : Nat.card H = Nat.card F := by
  rcases hH with ⟨g, rfl⟩; exact natCard_conj_smul g F

/-- Every conjugate $H \in \mathrm{subgroupConjClass}(F)$ has the same index in $G$ as $F$. -/
theorem index_eq_of_mem_subgroupConjClass {G : Type*} [Group G] {F H : Subgroup G}
    (hH : H ∈ subgroupConjClass F) : H.index = F.index := by
  rcases hH with ⟨g, rfl⟩; exact index_conj_smul g F

/-- Classical decidability of membership in `subgroupConjClass F`. -/
noncomputable scoped instance instDecidablePredMemSubgroupConjClass {G : Type*} [Group G]
    (F : Subgroup G) : DecidablePred (· ∈ subgroupConjClass F) := Classical.decPred _

/-- The finite set of all conjugates of a subgroup $F$ in a finite group $G$. -/
noncomputable def subgroupConjClassFinset {G : Type*} [Group G] [Finite G] (F : Subgroup G) :
    Finset (Subgroup G) := (subgroupFinset G).filter (· ∈ subgroupConjClass F)

/-- Definitional formula for `subgroupConjClassFinset`. -/
theorem subgroupConjClassFinset_def {G : Type*} [Group G] [Finite G] (F : Subgroup G) :
    subgroupConjClassFinset F = (subgroupFinset G).filter (· ∈ subgroupConjClass F) := by rfl

/-- Explicit membership characterization for `subgroupConjClassFinset F`. -/
@[simp, grind =]
theorem mem_subgroupConjClassFinset_iff {G : Type*} [Group G] [Finite G] {F H : Subgroup G} :
    H ∈ subgroupConjClassFinset F ↔ ∃ g : G, MulAut.conj g • F = H := by
  simp [subgroupConjClassFinset_def]

/-- Equivalence between `H ∈ subgroupConjClassFinset F` and `H ∈ subgroupConjClass F`. -/
theorem mem_subgroupConjClassFinset_iff_mem_subgroupConjClass {G : Type*} [Group G] [Finite G]
    {F H : Subgroup G} : H ∈ subgroupConjClassFinset F ↔ H ∈ subgroupConjClass F := by simp

/-- Equivalence between `H ∈ subgroupConjClassFinset F` and `H ∈ MulAction.orbit (ConjAct G) F`. -/
theorem mem_subgroupConjClassFinset_iff_mem_orbit_conjAct {G : Type*} [Group G] [Finite G]
    {F H : Subgroup G} : H ∈ subgroupConjClassFinset F ↔ H ∈ MulAction.orbit (ConjAct G) F := by
  rw [mem_subgroupConjClassFinset_iff_mem_subgroupConjClass,
    mem_subgroupConjClass_iff_mem_orbit_conjAct]

/-- Coercing `subgroupConjClassFinset F` to `Set (Subgroup G)` recovers `subgroupConjClass F`. -/
@[simp]
theorem coe_subgroupConjClassFinset {G : Type*} [Group G] [Finite G] (F : Subgroup G) :
    (subgroupConjClassFinset F : Set (Subgroup G)) = subgroupConjClass F := by ext H; simp

/-- `(subgroupConjClassFinset F).card` equals `Nat.card (MulAction.orbit (ConjAct G) F)`. -/
theorem card_subgroupConjClassFinset_eq_natCard_orbit {G : Type*} [Group G] [Finite G]
    (F : Subgroup G) :
    (subgroupConjClassFinset F).card = Nat.card (MulAction.orbit (ConjAct G) F) := by
  rw [← subgroupConjClass_eq_orbit_conjAct, ← coe_subgroupConjClassFinset, Nat.card_coe_set_eq,
    Set.ncard_coe_finset]

/-- The conjugacy class of the trivial subgroup $\bot \le G$ is $\{\bot\}$. -/
@[simp]
theorem subgroupConjClassFinset_bot (G : Type*) [Group G] [Finite G] :
    subgroupConjClassFinset (⊥ : Subgroup G) = {⊥} := by
  ext H; simp only [mem_subgroupConjClassFinset_iff, Finset.mem_singleton]
  exact ⟨fun ⟨_, hg⟩ ↦ by simpa using hg.symm, fun h ↦ ⟨1, by simp [h]⟩⟩

end SubgroupConjClass

/-! ### 2. Exact Stabilizer Sets $\Lambda(K)$ and Wielandt Partition Identities -/

section ExactStabilizers

/-- The exact-stabilizer locus $\Lambda(K) = \{T \in \mathrm{CardSubset}(G, t) \mid G_T = K\}$. -/
def exactStabilizerSet (G : Type*) [Group G] (t : ℕ) (K : Subgroup G) : Set (CardSubset G t) :=
  {T : CardSubset G t | MulAction.stabilizer G T = K}

/-- Definitional formula for `exactStabilizerSet`. -/
theorem exactStabilizerSet_def (G : Type*) [Group G] (t : ℕ) (K : Subgroup G) :
    exactStabilizerSet G t K = {T : CardSubset G t | MulAction.stabilizer G T = K} := by rfl

/-- Membership characterization for `exactStabilizerSet G t K`. -/
@[simp, grind =]
theorem mem_exactStabilizerSet_iff {G : Type*} [Group G] {t : ℕ} {K : Subgroup G}
    {T : CardSubset G t} :
    T ∈ exactStabilizerSet G t K ↔ MulAction.stabilizer G T = K := by exact Iff.rfl

/-- The cardinality $\lambda(K) = |\Lambda(K)|$ of `exactStabilizerSet G t K`. -/
noncomputable def exactStabilizerCard (G : Type*) [Group G] (t : ℕ) (K : Subgroup G) : ℕ :=
  Nat.card (exactStabilizerSet G t K)

/-- Definitional formula for `exactStabilizerCard`. -/
theorem exactStabilizerCard_def (G : Type*) [Group G] (t : ℕ) (K : Subgroup G) :
    exactStabilizerCard G t K = Nat.card (exactStabilizerSet G t K) := by rfl

/-- Equivariance of stabilizers on `CardSubset G t`: $G_{g \cdot T} = g G_T g^{-1}$. -/
theorem stabilizer_smul_cardSubset {G : Type*} [Group G] {t : ℕ} (g : G) (T : CardSubset G t) :
    MulAction.stabilizer G (g • T) = MulAut.conj g • MulAction.stabilizer G T := by
  ext x
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
    MulAut.smul_def, MulAut.conj_inv_apply, MulAction.mem_stabilizer_iff]
  refine ⟨fun hx ↦ by rw [mul_smul, mul_smul, hx, inv_smul_smul], fun hx ↦ ?_⟩
  calc
    x • (g • T) = g • ((g⁻¹ * x * g) • T) := by simp [mul_smul]
    _ = g • T := by rw [hx]

/-- Left translation by $g \in G$ maps $\Lambda(K)$ bijectively onto $\Lambda(g K g^{-1})$. -/
theorem smul_mem_exactStabilizerSet_iff {G : Type*} [Group G] {t : ℕ} (g : G)
    (T : CardSubset G t) (K : Subgroup G) :
    g • T ∈ exactStabilizerSet G t (MulAut.conj g • K) ↔ T ∈ exactStabilizerSet G t K := by
  rw [mem_exactStabilizerSet_iff, mem_exactStabilizerSet_iff, stabilizer_smul_cardSubset]
  exact ⟨fun h ↦ smul_left_cancel (MulAut.conj g) h, fun h ↦ congrArg (MulAut.conj g • ·) h⟩

/-- Conjugating $K \le G$ preserves the exact-stabilizer count $\lambda(K)$. -/
@[simp, grind =]
theorem exactStabilizerCard_conj_smul {G : Type*} [Group G] (t : ℕ) (g : G) (K : Subgroup G) :
    exactStabilizerCard G t (MulAut.conj g • K) = exactStabilizerCard G t K := by
  rw [exactStabilizerCard_def, exactStabilizerCard_def]
  exact Nat.card_congr
    { toFun := fun x ↦ ⟨g⁻¹ • x.1,
        (smul_mem_exactStabilizerSet_iff g (g⁻¹ • x.1) K).mp (by simp [x.2])⟩
      invFun := fun y ↦ ⟨g • y.1, (smul_mem_exactStabilizerSet_iff g y.1 K).mpr y.2⟩
      left_inv := fun x ↦ Subtype.ext (smul_inv_smul g x.1)
      right_inv := fun y ↦ Subtype.ext (inv_smul_smul g y.1) }

/-- The exact-stabilizer sets $\Lambda(K)$ ($K \le G$) are pairwise disjoint. -/
theorem pairwiseDisjoint_exactStabilizerSet (G : Type*) [Group G] (t : ℕ) :
    (Set.univ : Set (Subgroup G)).PairwiseDisjoint (exactStabilizerSet G t) :=
  fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)

/-- In a finite group $G$, if $|K| \nmid t$, then $\lambda(K) = 0$. -/
theorem exactStabilizerCard_eq_zero_of_not_dvd {G : Type*} [Group G] [Finite G] {t : ℕ}
    {K : Subgroup G} (hndvd : ¬ Nat.card K ∣ t) : exactStabilizerCard G t K = 0 := by
  rw [exactStabilizerCard_def]
  have hemp : IsEmpty (exactStabilizerSet G t K) :=
    ⟨fun ⟨T, hT⟩ ↦ hndvd (hT ▸ natCard_stabilizer_cardSubset_dvd T)⟩
  exact Nat.card_of_isEmpty

private lemma exactStabilizerCard_eq_card_filter {G : Type*} [Group G] {t : ℕ}
    [Fintype (CardSubset G t)] [DecidableEq (Subgroup G)] (K : Subgroup G) :
    exactStabilizerCard G t K =
      (Finset.univ.filter fun T : CardSubset G t ↦ MulAction.stabilizer G T = K).card := by
  rw [exactStabilizerCard_def, exactStabilizerSet_def]; classical
  rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]; exact Fintype.card_congr (Equiv.refl _)

/-- Orbit-partition divisibility for conjugation-closed subgroup families: if $|G| = t \cdot m$ with
$m, t > 0$, $d \mid t$, and $\mathcal{E}$ is a finite set of subgroups of $G$ of order $t / d$
closed under conjugation, then $d \cdot m \mid \sum_{H \in \mathcal{E}} \lambda(H)$. -/
theorem dvd_sum_exactStabilizerCard {G : Type*} [Group G] {m t d : ℕ} (hm : 0 < m) (ht : 0 < t)
    (hG : Nat.card G = t * m) (hd : d ∣ t) (ℰ : Finset (Subgroup G))
    (hord : ∀ H ∈ ℰ, Nat.card H = t / d)
    (hconj : ∀ H ∈ ℰ, ∀ g : G, MulAut.conj g • H ∈ ℰ) :
    d * m ∣ ∑ H ∈ ℰ, exactStabilizerCard G t H := by
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ (Nat.mul_pos ht hm).ne')
  classical
  let _ := Fintype.ofFinite (CardSubset G t)
  let r := MulAction.orbitRel G (CardSubset G t)
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient G (CardSubset G t))
  let U := Finset.univ.filter fun T : CardSubset G t ↦ MulAction.stabilizer G T ∈ ℰ
  have hsum_U : U.card = ∑ H ∈ ℰ, exactStabilizerCard G t H := by
    rw [Finset.card_eq_sum_card_fiberwise (s := U) (f := MulAction.stabilizer G) (t := ℰ)
      (fun T hT ↦ (Finset.mem_filter.mp hT).2)]
    refine Finset.sum_congr rfl fun H hH ↦ ?_
    rw [exactStabilizerCard_eq_card_filter]; congr 1; ext T
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact fun hTH ↦ hTH ▸ hH
  rw [← hsum_U, Finset.card_eq_sum_card_fiberwise (s := U) (f := Quotient.mk r)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.dvd_sum fun q _ ↦ ?_
  by_cases hne : (U.filter fun T ↦ Quotient.mk r T = q).Nonempty
  · obtain ⟨T₀, hT₀⟩ := hne
    obtain ⟨hT₀U, hπ₀⟩ := Finset.mem_filter.mp hT₀
    have hH₀ : MulAction.stabilizer G T₀ ∈ ℰ := (Finset.mem_filter.mp hT₀U).2
    have hfib_eq : U.filter (fun T ↦ Quotient.mk r T = q) =
        Finset.univ.filter (fun T : CardSubset G t ↦ Quotient.mk r T = Quotient.mk r T₀) := by
      ext T; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, ← hπ₀]
      refine ⟨fun h ↦ h.2, fun hq ↦ ⟨?_, hq⟩⟩
      obtain ⟨g, rfl⟩ := MulAction.orbitRel_apply.mp (Quotient.exact hq)
      rw [stabilizer_smul_cardSubset]; exact hconj _ hH₀ g
    have horb_card :
        (Finset.univ.filter fun T : CardSubset G t ↦ Quotient.mk r T = Quotient.mk r T₀).card =
          Nat.card (MulAction.orbit G T₀) := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun T ↦
        ⟨fun h ↦ MulAction.orbitRel_apply.mp (Quotient.exact (Finset.mem_filter.mp h).2),
          fun h ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Quotient.sound (MulAction.orbitRel_apply.mpr h)⟩⟩)
    rw [hfib_eq, horb_card, natCard_orbit_cardSubset hm ht hG T₀, hord _ hH₀,
      Nat.div_div_self hd ht.ne']
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact dvd_zero _

/-- Modular congruence form of `dvd_sum_exactStabilizerCard`: under the same hypotheses,
$\sum_{H \in \mathcal{E}} \lambda(H) \equiv 0 \pmod{d \cdot m}$. -/
theorem sum_exactStabilizerCard_modEq_zero {G : Type*} [Group G] {m t d : ℕ} (hm : 0 < m)
    (ht : 0 < t) (hG : Nat.card G = t * m) (hd : d ∣ t) (ℰ : Finset (Subgroup G))
    (hord : ∀ H ∈ ℰ, Nat.card H = t / d)
    (hconj : ∀ H ∈ ℰ, ∀ g : G, MulAut.conj g • H ∈ ℰ) :
    (∑ H ∈ ℰ, exactStabilizerCard G t H) ≡ 0 [MOD d * m] :=
  Nat.modEq_zero_iff_dvd.mpr (dvd_sum_exactStabilizerCard hm ht hG hd ℰ hord hconj)

/-- Fixed-point partition identity on `CardSubset G t`: if $G$ is a finite group of order
$t \cdot m$ ($m, t > 0$) and $H \le G$ satisfies $|H| \mid t$, then
$b_m(t / |H|) \cdot m = \sum_{H \le K \le G,\, |K| \mid t} \lambda(K)$. -/
theorem wielandtBinom_mul_eq_sum_filter_exactStabilizerCard {G : Type*} [Group G] [Finite G]
    {m t : ℕ} (hm : 0 < m) (ht : 0 < t) (hG : Nat.card G = t * m) {H : Subgroup G}
    (hdvd : Nat.card H ∣ t) :
    wielandtBinom m (t / Nat.card H) * m =
      ∑ K ∈ (Finset.Icc H ⊤).filter (fun K : Subgroup G ↦ Nat.card K ∣ t),
        exactStabilizerCard G t K := by
  classical
  let _ := Fintype.ofFinite (CardSubset G t)
  rw [← natCard_subtype_le_stabilizer_cardSubset hm ht hG hdvd, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  let S : Finset (Subgroup G) := (Finset.Icc H ⊤).filter (fun K : Subgroup G ↦ Nat.card K ∣ t)
  rw [Finset.card_eq_sum_card_fiberwise (f := MulAction.stabilizer G) (t := S)
    (fun T hT ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hT).2, le_top⟩,
        natCard_stabilizer_cardSubset_dvd T⟩)]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  have hHK : H ≤ K := (Finset.mem_Icc.mp (Finset.mem_filter.mp hK).1).1
  rw [exactStabilizerCard_eq_card_filter]
  congr 1; ext T
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  exact fun hTK ↦ hTK.symm ▸ hHK

/-- Unfiltered interval form of `wielandtBinom_mul_eq_sum_filter_exactStabilizerCard`:
$b_m(t / |H|) \cdot m = \sum_{H \le K \le G} \lambda(K)$ whenever $|H| \mid t$. -/
theorem wielandtBinom_mul_eq_sum_Icc_exactStabilizerCard {G : Type*} [Group G] [Finite G]
    {m t : ℕ} (hm : 0 < m) (ht : 0 < t) (hG : Nat.card G = t * m) {H : Subgroup G}
    (hdvd : Nat.card H ∣ t) :
    wielandtBinom m (t / Nat.card H) * m =
      ∑ K ∈ Finset.Icc H ⊤, exactStabilizerCard G t K := by
  classical
  rw [wielandtBinom_mul_eq_sum_filter_exactStabilizerCard hm ht hG hdvd, Finset.sum_filter]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  split_ifs with hK
  · rfl
  · exact (exactStabilizerCard_eq_zero_of_not_dvd hK).symm

end ExactStabilizers

/-! ### 3. Super-Conjugate Subposet $\mathcal{F}$ and Inversion in $\mathcal{W}_{\mathcal{F}}$ -/

section SuperConjIncidence

/-- The upper-convex collection $\mathcal{F} = \{H \le G \mid \exists g \in G,\, gFg^{-1} \le H\}$
of subgroups of $G$ containing at least one conjugate of $F$. -/
def superConjSet {G : Type*} [Group G] (F : Subgroup G) : Set (Subgroup G) :=
  {H : Subgroup G | ∃ g : G, MulAut.conj g • F ≤ H}

/-- Definitional formula for `superConjSet`. -/
theorem superConjSet_def {G : Type*} [Group G] (F : Subgroup G) :
    superConjSet F = {H : Subgroup G | ∃ g : G, MulAut.conj g • F ≤ H} := by rfl

/-- Membership characterization for `superConjSet F`. -/
@[simp, grind =]
theorem mem_superConjSet_iff {G : Type*} [Group G] {F H : Subgroup G} :
    H ∈ superConjSet F ↔ ∃ g : G, MulAut.conj g • F ≤ H := by exact Iff.rfl

/-- Classical decidability of membership in `superConjSet F`. -/
noncomputable scoped instance instDecidablePredMemSuperConjSet {G : Type*} [Group G]
    (F : Subgroup G) : DecidablePred (· ∈ superConjSet F) := Classical.decPred _

/-- Every subgroup $F \le G$ belongs to `superConjSet F`. -/
theorem self_mem_superConjSet {G : Type*} [Group G] (F : Subgroup G) :
    F ∈ superConjSet F := ⟨1, by simp⟩

/-- The top subgroup $\top \le G$ belongs to `superConjSet F`. -/
theorem top_mem_superConjSet {G : Type*} [Group G] (F : Subgroup G) :
    (⊤ : Subgroup G) ∈ superConjSet F := ⟨1, le_top⟩

/-- `superConjSet F` is upward closed in the subgroup lattice: if $H \in \mathcal{F}$ and
$H \le K$, then $K \in \mathcal{F}$. -/
theorem mem_superConjSet_of_le {G : Type*} [Group G] {F H K : Subgroup G}
    (hH : H ∈ superConjSet F) (hHK : H ≤ K) : K ∈ superConjSet F :=
  let ⟨g, hg⟩ := hH; ⟨g, hg.trans hHK⟩

/-- `superConjSet F` is an upper set in `Subgroup G`. -/
theorem isUpperSet_superConjSet {G : Type*} [Group G] (F : Subgroup G) :
    IsUpperSet (superConjSet F) := fun _ _ hHK hH ↦ mem_superConjSet_of_le hH hHK

/-- Order-convexity (`Set.OrdConnected`) of `superConjSet F` in `Subgroup G`. -/
theorem ordConnected_superConjSet {G : Type*} [Group G] (F : Subgroup G) :
    (superConjSet F).OrdConnected := (isUpperSet_superConjSet F).ordConnected

/-- `superConjSet F` is closed under subgroup conjugation. -/
theorem conj_smul_mem_superConjSet {G : Type*} [Group G] {F H : Subgroup G}
    (hH : H ∈ superConjSet F) (g : G) : MulAut.conj g • H ∈ superConjSet F := by
  rcases hH with ⟨x, hx⟩
  exact ⟨g * x, by rw [map_mul, mul_smul]; exact conj_smul_mono g hx⟩

private lemma eq_of_le_of_natCard_eq {G : Type*} [Group G] [Finite G] {A B : Subgroup G}
    (hle : A ≤ B) (hcard : Nat.card A = Nat.card B) : A = B := by
  have hrel : A.relIndex B = 1 :=
    Nat.eq_of_mul_eq_mul_right Nat.card_pos
      (by rw [relIndex_mul_natCard_of_le hle, one_mul, hcard])
  exact le_antisymm hle (Subgroup.relIndex_eq_one.mp hrel)

/-- In a finite group $G$, the elements of `superConjSet F` having order $|F|$ are precisely the
conjugates of $F$ (`subgroupConjClass F`). -/
theorem mem_superConjSet_and_natCard_eq_iff_mem_subgroupConjClass {G : Type*} [Group G] [Finite G]
    (F H : Subgroup G) :
    H ∈ superConjSet F ∧ Nat.card H = Nat.card F ↔ H ∈ subgroupConjClass F := by
  refine ⟨?_, fun ⟨g, hg⟩ ↦ hg ▸ ⟨⟨g, le_rfl⟩, natCard_conj_smul g F⟩⟩
  rintro ⟨⟨g, hg⟩, hcard⟩
  exact ⟨g, eq_of_le_of_natCard_eq hg (by rw [natCard_conj_smul, hcard])⟩

/-- The auxiliary element $\alpha \in \mathcal{W}_{\mathcal{F}}$ assigning $\lambda(K)$ when
$|K| \mid t$ and $L = \top$, and $0$ otherwise. -/
noncomputable def superConjAlpha {G : Type*} [Group G] (F : Subgroup G) (t : ℕ) :
    IncidenceAlgebra ℤ (superConjSet F) where
  toFun K L := if Nat.card K.1 ∣ t ∧ L.1 = ⊤ then (exactStabilizerCard G t K.1 : ℤ) else 0
  eq_zero_of_not_le' K L hnot :=
    ite_eq_right (fun h : Nat.card K.1 ∣ t ∧ L.1 = ⊤ ↦ hnot (show K.1 ≤ L.1 from h.2 ▸ le_top))

/-- Definitional formula for `superConjAlpha`. -/
theorem superConjAlpha_def {G : Type*} [Group G] (F : Subgroup G) (t : ℕ) :
    ⇑(superConjAlpha F t) = fun K L : superConjSet F ↦
      if Nat.card K.1 ∣ t ∧ L.1 = ⊤ then (exactStabilizerCard G t K.1 : ℤ) else 0 := by rfl

/-- Pointwise evaluation of `superConjAlpha`. -/
@[simp, grind =]
theorem superConjAlpha_apply {G : Type*} [Group G] (F : Subgroup G) (t : ℕ)
    (K L : superConjSet F) :
    superConjAlpha F t K L =
      if Nat.card K.1 ∣ t ∧ L.1 = ⊤ then (exactStabilizerCard G t K.1 : ℤ) else 0 := by rfl

/-- The auxiliary element $\beta \in \mathcal{W}_{\mathcal{F}}$ assigning $b_m(t / |K|)$ when
$|K| \mid t$ and $L = \top$, and $0$ otherwise. -/
noncomputable def superConjBeta {G : Type*} [Group G] (F : Subgroup G) (m t : ℕ) :
    IncidenceAlgebra ℤ (superConjSet F) where
  toFun K L := if Nat.card K.1 ∣ t ∧ L.1 = ⊤ then (wielandtBinom m (t / Nat.card K.1) : ℤ) else 0
  eq_zero_of_not_le' K L hnot :=
    ite_eq_right (fun h : Nat.card K.1 ∣ t ∧ L.1 = ⊤ ↦ hnot (show K.1 ≤ L.1 from h.2 ▸ le_top))

/-- Definitional formula for `superConjBeta`. -/
theorem superConjBeta_def {G : Type*} [Group G] (F : Subgroup G) (m t : ℕ) :
    ⇑(superConjBeta F m t) = fun K L : superConjSet F ↦
      if Nat.card K.1 ∣ t ∧ L.1 = ⊤ then (wielandtBinom m (t / Nat.card K.1) : ℤ) else 0 := by rfl

/-- Pointwise evaluation of `superConjBeta`. -/
@[simp, grind =]
theorem superConjBeta_apply {G : Type*} [Group G] (F : Subgroup G) (m t : ℕ)
    (K L : superConjSet F) :
    superConjBeta F m t K L =
      if Nat.card K.1 ∣ t ∧ L.1 = ⊤ then (wielandtBinom m (t / Nat.card K.1) : ℤ) else 0 := by rfl

private lemma sum_Icc_superConjSet_eq {G M : Type*} [Group G] [Finite G] [AddCommMonoid M]
    {F : Subgroup G} (H L : superConjSet F) (f : Subgroup G → M) :
    ∑ K ∈ Finset.Icc H L, f K.1 = ∑ K' ∈ Finset.Icc H.1 L.1, f K' :=
  Finset.sum_bij (fun K _ ↦ K.1)
    (fun _ hK ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hK).1, (Finset.mem_Icc.mp hK).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun K' hK' ↦ ⟨⟨K', mem_superConjSet_of_le H.2 (Finset.mem_Icc.mp hK').1⟩,
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hK').1, (Finset.mem_Icc.mp hK').2⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma zsmul_incidenceAlgebra_apply {α : Type*} [Preorder α] (n : ℤ)
    (f : IncidenceAlgebra ℤ α) (a b : α) : (n • f) a b = n * f a b := by
  change n • f a b = n * f a b; simp

/-- Incidence-algebra reformulation of the Wielandt fixed-point partition in
$\mathcal{W}_{\mathcal{F}}$: $\zeta * \alpha = m \cdot \beta$. -/
theorem zeta_mul_superConjAlpha {G : Type*} [Group G] [Finite G] {m t : ℕ} (hm : 0 < m)
    (ht : 0 < t) (hG : Nat.card G = t * m) (F : Subgroup G) :
    (IncidenceAlgebra.zeta ℤ : IncidenceAlgebra ℤ (superConjSet F)) * superConjAlpha F t =
      (m : ℤ) • superConjBeta F m t := by
  refine IncidenceAlgebra.ext fun H L _ ↦ ?_
  rw [IncidenceAlgebra.mul_apply, zsmul_incidenceAlgebra_apply, superConjBeta_apply,
    Finset.sum_congr rfl fun K hK ↦ by
      rw [IncidenceAlgebra.zeta_of_le (Finset.mem_Icc.mp hK).1, one_mul]]
  by_cases hL : L.1 = ⊤
  · by_cases hdvd : Nat.card H.1 ∣ t
    · rw [ite_eq_left ⟨hdvd, hL⟩, Finset.sum_congr rfl fun K _ ↦
          (by simp [hL] : superConjAlpha F t K L =
            if Nat.card K.1 ∣ t then (exactStabilizerCard G t K.1 : ℤ) else 0),
        sum_Icc_superConjSet_eq H L (fun K' : Subgroup G ↦
          if Nat.card K' ∣ t then (exactStabilizerCard G t K' : ℤ) else 0),
        hL, ← Finset.sum_filter, ← Nat.cast_sum,
        ← wielandtBinom_mul_eq_sum_filter_exactStabilizerCard hm ht hG hdvd, Nat.cast_mul, mul_comm]
    · rw [ite_eq_right (fun h : Nat.card H.1 ∣ t ∧ L.1 = ⊤ ↦ hdvd h.1), mul_zero]
      refine Finset.sum_eq_zero fun K hK ↦ ?_
      have hndvdK : ¬ Nat.card K.1 ∣ t := fun hKt ↦
        hdvd ((Subgroup.card_dvd_of_le (Finset.mem_Icc.mp hK).1).trans hKt)
      simp [hndvdK]
  · rw [ite_eq_right (fun h : Nat.card H.1 ∣ t ∧ L.1 = ⊤ ↦ hL h.2), mul_zero]
    exact Finset.sum_eq_zero fun K _ ↦ by simp [hL]

/-- Möbius inversion in $\mathcal{W}_{\mathcal{F}}$: $\alpha = m \cdot (\mu * \beta)$. -/
theorem superConjAlpha_eq_smul_mu_mul_superConjBeta {G : Type*} [Group G] [Finite G] {m t : ℕ}
    (hm : 0 < m) (ht : 0 < t) (hG : Nat.card G = t * m) (F : Subgroup G) :
    superConjAlpha F t = (m : ℤ) •
      ((IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (superConjSet F)) * superConjBeta F m t) := by
  calc
    superConjAlpha F t = 1 * superConjAlpha F t := (one_mul _).symm
    _ = ((IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (superConjSet F)) *
          IncidenceAlgebra.zeta ℤ) * superConjAlpha F t := by rw [IncidenceAlgebra.mu_mul_zeta]
    _ = (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (superConjSet F)) *
          (IncidenceAlgebra.zeta ℤ * superConjAlpha F t) := mul_assoc _ _ _
    _ = (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (superConjSet F)) *
          ((m : ℤ) • superConjBeta F m t) := by rw [zeta_mul_superConjAlpha hm ht hG F]
    _ = (m : ℤ) • ((IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (superConjSet F)) *
          superConjBeta F m t) := mul_smul_comm _ _ _

/-- Möbius inversion formula for $\lambda(H)$ over $\mathcal{F}$: for $H \in \mathcal{F}$ with
$|H| \mid t$ in a group $G$ of order $t \cdot m$ ($m, t > 0$),
$\lambda(H) = m \cdot \sum_{H \le K \le G,\, |K| \mid t} \mu_G(H, K) \, b_m(t / |K|)$. -/
theorem exactStabilizerCard_eq_mul_sum_subgroupMu_mul_wielandtBinom {G : Type*} [Group G]
    [Finite G] {m t : ℕ} (hm : 0 < m) (ht : 0 < t) (hG : Nat.card G = t * m) {F H : Subgroup G}
    (hH : H ∈ superConjSet F) (hdvd : Nat.card H ∣ t) :
    (exactStabilizerCard G t H : ℤ) =
      (m : ℤ) * ∑ K ∈ (Finset.Icc H ⊤).filter (fun K : Subgroup G ↦ Nat.card K ∣ t),
        subgroupMu G H K * (wielandtBinom m (t / Nat.card K) : ℤ) := by
  let H' : superConjSet F := ⟨H, hH⟩
  let T' : superConjSet F := ⟨⊤, top_mem_superConjSet F⟩
  have hinv := congr_fun
    (DFunLike.congr_fun (superConjAlpha_eq_smul_mu_mul_superConjBeta hm ht hG F) H') T'
  rw [superConjAlpha_apply, ite_eq_left ⟨hdvd, rfl⟩, zsmul_incidenceAlgebra_apply,
    IncidenceAlgebra.mul_apply] at hinv
  rw [hinv]; congr 1
  have hmu_eq : ∑ K ∈ Finset.Icc H' T',
      (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ (superConjSet F)) H' K *
        superConjBeta F m t K T' =
      ∑ K ∈ Finset.Icc H' T', (if Nat.card K.1 ∣ t then
        subgroupMu G H K.1 * (wielandtBinom m (t / Nat.card K.1) : ℤ) else 0) := by
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [mu_subtype_eq_subgroupMu_of_ordConnected (ordConnected_superConjSet F) H' K,
      superConjBeta_apply]
    by_cases hKt : Nat.card K.1 ∣ t <;> simp [H', T', hKt]
  rw [hmu_eq, sum_Icc_superConjSet_eq H' T' (fun K' : Subgroup G ↦ if Nat.card K' ∣ t then
    subgroupMu G H K' * (wielandtBinom m (t / Nat.card K') : ℤ) else 0), ← Finset.sum_filter]

end SuperConjIncidence

end Papers.arxiv_1907_00513

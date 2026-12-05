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

public import Papers.arxiv_1907_00513.HawkesIsaacsOzaydin
public import Papers.arxiv_1907_00513.SubgroupTotient

import Mathlib.GroupTheory.GroupAction.Pointwise

/-!
# Generalized Frobenius Theorem for $\gamma(H, K)$ and $|\langle F, g \rangle| \mid n$

This module formalizes the generalized Frobenius divisibility theorem on single-generator counts
$\gamma(H, K)$ and $|\{g \in G \mid |\langle F, g \rangle| \mid n\}|$ (along with the $F = 1$
specialization and a concrete non-abelian non-normal check on $S_3$) from Matthé van der Lee,
*Elementary Proof of a Theorem of Hawkes, Isaacs and Özaydın* (`arXiv:1907.00513`,
`main.tex`, Section 6 lines 450–472, Theorem 6.1).

## Main declarations

* **Generalized Frobenius theorem**:
  - `Papers.arxiv_1907_00513.dvd_sum_subgroupConjClassFinset_singleGenCountElem`,
    `Papers.arxiv_1907_00513.sum_subgroupConjClassFinset_singleGenCountElem_modEq_zero`:
    $n \mid \sum_{H \in \mathcal{C}} \sum_{H \le K \le G,\, |K| \mid n} \gamma(H, K)$.
  - `Papers.arxiv_1907_00513.sum_filter_dvd_singleGenCountElem_eq`,
    `Papers.arxiv_1907_00513.sum_subgroupConjClassFinset_singleGenCountElem_eq`:
    combinatorial evaluation $|\mathcal{C}| \cdot |\{g \in G \mid |\langle F, g \rangle| \mid n\}|$.
  - `Papers.arxiv_1907_00513.dvd_card_conjClass_mul_natCard_sup_zpowers_dvd`,
    `Papers.arxiv_1907_00513.dvd_natCard_orbit_mul_natCard_closure_union_dvd`,
    `Papers.arxiv_1907_00513.dvd_natCard_orderOf_dvd_of_bot`: explicit solution-count form
    (Theorem 6.1) and $F = \bot$ specialization.
* **Non-vacuity check**:
  - `Papers.arxiv_1907_00513.perm_fin_three_hawkes_isaacs_ozaydin_nonvacuity`: joint
    intended-domain witness on $S_3$ with non-normal $F = \langle (0\ 1) \rangle$.

## Source correspondence

All references are to `main.tex`, Section 6 (lines 450–472,
Theorem 6.1):
* `dvd_sum_subgroupConjClassFinset_singleGenCountElem`,
  `sum_subgroupConjClassFinset_singleGenCountElem_modEq_zero`,
  `sum_filter_dvd_singleGenCountElem_eq`, `sum_subgroupConjClassFinset_singleGenCountElem_eq`,
  `dvd_card_conjClass_mul_natCard_sup_zpowers_dvd`,
  `dvd_natCard_orbit_mul_natCard_closure_union_dvd`, `dvd_natCard_orderOf_dvd_of_bot`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1907_00513

open scoped Pointwise SubgroupOrder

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

private lemma eq_of_le_of_natCard_eq {G : Type*} [Group G] [Finite G] {A B : Subgroup G}
    (hle : A ≤ B) (hcard : Nat.card A = Nat.card B) : A = B := by
  have hrel : A.relIndex B = 1 :=
    Nat.eq_of_mul_eq_mul_right Nat.card_pos
      (by rw [relIndex_mul_natCard_of_le hle, one_mul, hcard])
  exact le_antisymm hle (Subgroup.relIndex_eq_one.mp hrel)

/-! ### 1. Generalized Frobenius Theorem for $\gamma(H, K)$ and $|\langle F, g \rangle| \mid n$ -/

section GeneralizedFrobenius

private lemma card_conjClass_le_invar {G : Type*} [Group G] [Finite G] (F L : Subgroup G) (x : G) :
    ((subgroupConjClassFinset F).filter (· ≤ MulAut.conj x • L)).card =
      ((subgroupConjClassFinset F).filter (· ≤ L)).card := by
  have hinv_smul : ∀ (g : G) (A : Subgroup G), MulAut.conj g⁻¹ • (MulAut.conj g • A) = A :=
    fun g A ↦ by rw [← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  refine Finset.card_bij (fun H _ ↦ MulAut.conj x⁻¹ • H) ?_ ?_ ?_
  · intro H hH
    obtain ⟨hHC, hHL⟩ := Finset.mem_filter.mp hH
    refine Finset.mem_filter.mpr ⟨mem_subgroupConjClassFinset_iff_mem_subgroupConjClass.mpr
      (conj_smul_mem_subgroupConjClass (mem_subgroupConjClassFinset_iff_mem_subgroupConjClass.mp
        hHC) x⁻¹), (conj_smul_mono x⁻¹ hHL).trans_eq (hinv_smul x L)⟩
  · intro H₁ _ H₂ _ hEq
    simpa [hinv_smul x⁻¹] using congrArg (MulAut.conj x • ·) hEq
  · intro H hH
    obtain ⟨hHC, hHL⟩ := Finset.mem_filter.mp hH
    exact ⟨MulAut.conj x • H, Finset.mem_filter.mpr
      ⟨mem_subgroupConjClassFinset_iff_mem_subgroupConjClass.mpr
        (conj_smul_mem_subgroupConjClass
          (mem_subgroupConjClassFinset_iff_mem_subgroupConjClass.mp hHC) x), conj_smul_mono x hHL⟩,
      hinv_smul x H⟩

/-- Generalized Frobenius theorem (single-generator divisibility form): for any finite group $G$,
subgroup $F \le G$, and divisor $n \mid |G|$, $(n : \mathbb{Z})$ divides
$\sum_{H \in \mathcal{C}} \sum_{H \le K \le G,\, |K| \mid n} \gamma(H, K)$. -/
theorem dvd_sum_subgroupConjClassFinset_singleGenCountElem {G : Type*} [Group G] [Finite G]
    (F : Subgroup G) {n : ℕ} (hn : n ∣ Nat.card G) :
    (n : ℤ) ∣ ∑ H ∈ subgroupConjClassFinset F,
      ∑ K ∈ (Finset.Icc H ⊤).filter (fun K : Subgroup G ↦ Nat.card K ∣ n),
        singleGenCountElem G H K := by
  have hperH : ∀ H ∈ subgroupConjClassFinset F,
      ∑ K ∈ (Finset.Icc H ⊤).filter (fun K : Subgroup G ↦ Nat.card K ∣ n),
        singleGenCountElem G H K =
      ∑ L ∈ (Finset.Icc H ⊤).filter (fun L : Subgroup G ↦ Nat.card L ∣ n), (Nat.card L : ℤ) *
        ∑ K ∈ (Finset.Icc L ⊤).filter (fun K : Subgroup G ↦ Nat.card K ∣ n), subgroupMu G L K := by
    intro H _
    let S_K := (Finset.Icc H ⊤).filter (fun K : Subgroup G ↦ Nat.card K ∣ n)
    have hexpand : ∑ K ∈ S_K, singleGenCountElem G H K =
        ∑ K ∈ S_K, ∑ L ∈ Finset.Icc H K, (Nat.card L : ℤ) * subgroupMu G L K := by
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      rw [singleGenCountElem_eq_card_mul_subgroupTotientElem, subgroupTotientElem_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun L hL ↦ ?_
      rw [← mul_assoc, mul_comm (Nat.card H : ℤ), ← Nat.cast_mul,
        relIndex_mul_natCard_of_le (Finset.mem_Icc.mp hL).1]
    have hpad1 : ∑ K ∈ S_K, ∑ L ∈ Finset.Icc H K, (Nat.card L : ℤ) * subgroupMu G L K =
        ∑ K ∈ S_K, ∑ L ∈ S_K, if L ≤ K then (Nat.card L : ℤ) * subgroupMu G L K else 0 := by
      refine Finset.sum_congr rfl fun K hK ↦ ?_
      obtain ⟨_, hKdvd⟩ := Finset.mem_filter.mp hK
      rw [← Finset.sum_filter]; congr 1; ext L
      simp only [S_K, Finset.mem_Icc, Finset.mem_filter, le_top, and_true]
      exact ⟨fun ⟨hHL, hLK⟩ ↦ ⟨⟨hHL, (Subgroup.card_dvd_of_le hLK).trans hKdvd⟩, hLK⟩,
        fun ⟨⟨hHL, _⟩, hLK⟩ ↦ ⟨hHL, hLK⟩⟩
    rw [hexpand, hpad1, Finset.sum_comm]; refine Finset.sum_congr rfl fun L hL ↦ ?_
    rw [← Finset.sum_filter, Finset.mul_sum]; congr 1; ext K
    simp only [S_K, Finset.mem_filter, Finset.mem_Icc, le_top, and_true]
    have hHL : H ≤ L := (Finset.mem_Icc.mp (Finset.mem_filter.mp hL).1).1
    exact ⟨fun ⟨⟨_, hKdvd⟩, hLK⟩ ↦ ⟨hLK, hKdvd⟩, fun ⟨hLK, hKdvd⟩ ↦ ⟨⟨hHL.trans hLK, hKdvd⟩, hLK⟩⟩
  rw [Finset.sum_congr rfl hperH]
  let AllL := (subgroupFinset G).filter (fun L : Subgroup G ↦ Nat.card L ∣ n)
  let term : Subgroup G → ℤ := fun L ↦ (Nat.card L : ℤ) *
    ∑ K ∈ (Finset.Icc L ⊤).filter (fun K : Subgroup G ↦ Nat.card K ∣ n), subgroupMu G L K
  have hswap : (∑ H ∈ subgroupConjClassFinset F,
      ∑ L ∈ (Finset.Icc H ⊤).filter (fun L : Subgroup G ↦ Nat.card L ∣ n), term L) =
      ∑ L ∈ AllL, (((subgroupConjClassFinset F).filter (· ≤ L)).card : ℤ) * term L := by
    have hpad : (∑ H ∈ subgroupConjClassFinset F,
        ∑ L ∈ (Finset.Icc H ⊤).filter (fun L : Subgroup G ↦ Nat.card L ∣ n), term L) =
        ∑ H ∈ subgroupConjClassFinset F, ∑ L ∈ AllL, if H ≤ L then term L else 0 := by
      refine Finset.sum_congr rfl fun H _ ↦ ?_
      rw [← Finset.sum_filter]; congr 1; ext L; simp [AllL, and_comm]
    rw [hpad, Finset.sum_comm]; refine Finset.sum_congr rfl fun L _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  refine dvd_sum_conjClosed_of_conjClass AllL
    (fun L hL g ↦ Finset.mem_filter.mpr ⟨mem_subgroupFinset _,
      by rw [natCard_conj_smul]; exact (Finset.mem_filter.mp hL).2⟩) _ fun L₀ hL₀ ↦ ?_
  have hL₀_dvd : Nat.card L₀ ∣ n := (Finset.mem_filter.mp hL₀).2
  have hL₀_pos : 0 < Nat.card L₀ := Nat.card_pos
  let d₀ := n / Nat.card L₀
  have hd₀_mul : Nat.card L₀ * d₀ = n := Nat.mul_div_cancel' hL₀_dvd
  have hd₀_idx : d₀ ∣ L₀.index := (mul_dvd_mul_iff_left hL₀_pos.ne').mp
    (by rw [hd₀_mul, mul_comm (Nat.card L₀), L₀.index_mul_card]; exact hn)
  let mult0 : ℤ := ((subgroupConjClassFinset F).filter (· ≤ L₀)).card
  have hpull : ∑ L ∈ subgroupConjClassFinset L₀,
      (((subgroupConjClassFinset F).filter (· ≤ L)).card : ℤ) * term L =
      mult0 * ((Nat.card L₀ : ℤ) * ∑ L ∈ subgroupConjClassFinset L₀,
        ∑ K ∈ (Finset.Icc L ⊤).filter (fun K ↦ L.relIndex K ∣ d₀), subgroupMu G L K) := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun L hL ↦ ?_
    rcases mem_subgroupConjClassFinset_iff.mp hL with ⟨x, rfl⟩
    have hmult : (((subgroupConjClassFinset F).filter (· ≤ MulAut.conj x • L₀)).card : ℤ) =
        mult0 := congrArg Nat.cast (card_conjClass_le_invar F L₀ x)
    have hLcard := natCard_conj_smul x L₀
    have hKfilt : (Finset.Icc (MulAut.conj x • L₀) ⊤).filter (fun K : Subgroup G ↦ Nat.card K ∣ n) =
        (Finset.Icc (MulAut.conj x • L₀) ⊤).filter
          (fun K ↦ (MulAut.conj x • L₀).relIndex K ∣ d₀) := by
      ext K; simp only [Finset.mem_filter]; refine and_congr_right fun hKIcc ↦ ?_
      rw [← relIndex_mul_natCard_of_le (Finset.mem_Icc.mp hKIcc).1, hLcard, mul_comm, ← hd₀_mul,
        mul_dvd_mul_iff_left hL₀_pos.ne']
    simp only [term, hmult, hLcard, hKfilt]
  rw [hpull]
  have hprod_dvd : ((Nat.card L₀ : ℤ) * (d₀ : ℤ)) ∣
      ((Nat.card L₀ : ℤ) * ∑ L ∈ subgroupConjClassFinset L₀,
        ∑ K ∈ (Finset.Icc L ⊤).filter (fun K ↦ L.relIndex K ∣ d₀), subgroupMu G L K) :=
    mul_dvd_mul_left (Nat.card L₀ : ℤ) (dvd_sum_subgroupConjClassFinset_subgroupMu L₀ hd₀_idx)
  rw [← Nat.cast_mul, hd₀_mul] at hprod_dvd
  exact dvd_mul_of_dvd_right hprod_dvd mult0

/-- Generalized Frobenius theorem (`Int.ModEq` form): for any finite group $G$, subgroup $F \le G$,
and divisor $n \mid |G|$,
$\sum_{H \in \mathcal{C}} \sum_{H \le K \le G,\, |K| \mid n} \gamma(H, K) \equiv 0 \pmod{n}$. -/
theorem sum_subgroupConjClassFinset_singleGenCountElem_modEq_zero {G : Type*} [Group G] [Finite G]
    (F : Subgroup G) {n : ℕ} (hn : n ∣ Nat.card G) :
    (∑ H ∈ subgroupConjClassFinset F,
      ∑ K ∈ (Finset.Icc H ⊤).filter (fun K : Subgroup G ↦ Nat.card K ∣ n),
        singleGenCountElem G H K) ≡ 0 [ZMOD (n : ℤ)] :=
  Int.modEq_zero_iff_dvd.mpr (dvd_sum_subgroupConjClassFinset_singleGenCountElem F hn)

/-- For any subgroup $H \le G$ of a finite group $G$ and any $n \in \mathbb{N}$,
$\sum_{H \le K \le G,\, |K| \mid n} \gamma(H, K)
= |\{g \in G \mid |\langle H, g \rangle| \mid n\}|$. -/
theorem sum_filter_dvd_singleGenCountElem_eq {G : Type*} [Group G] [Finite G]
    (H : Subgroup G) (n : ℕ) :
    ∑ K ∈ (Finset.Icc H ⊤).filter (fun K : Subgroup G ↦ Nat.card K ∣ n),
      singleGenCountElem G H K =
      (Nat.card {g : G // Nat.card ↥(H ⊔ Subgroup.zpowers g) ∣ n} : ℤ) := by
  classical
  let _ := Fintype.ofFinite G
  let S_K := (Finset.Icc H ⊤).filter (fun K : Subgroup G ↦ Nat.card K ∣ n)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
    Finset.card_eq_sum_card_fiberwise (f := fun g : G ↦ H ⊔ Subgroup.zpowers g) (t := S_K)
      (fun g hg ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨le_sup_left, le_top⟩, (Finset.mem_filter.mp hg).2⟩), Nat.cast_sum]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  have hKdvd : Nat.card K ∣ n := (Finset.mem_filter.mp hK).2
  rw [singleGenCountElem_apply, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 2; ext g; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨h.symm ▸ hKdvd, h⟩,
    fun ⟨_, h⟩ ↦ ⟨h ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers g), h⟩⟩

/-- Combinatorial evaluation of the generalized Frobenius sum: for any finite group $G$, subgroup
$F \le G$, and $n \in \mathbb{N}$,
$\sum_{H \in \mathcal{C}} \sum_{H \le K \le G,\, |K| \mid n} \gamma(H, K)
= |\mathcal{C}| \cdot |\{g \in G \mid |\langle F, g \rangle| \mid n\}|$. -/
theorem sum_subgroupConjClassFinset_singleGenCountElem_eq {G : Type*} [Group G] [Finite G]
    (F : Subgroup G) (n : ℕ) :
    ∑ H ∈ subgroupConjClassFinset F,
      ∑ K ∈ (Finset.Icc H ⊤).filter (fun K : Subgroup G ↦ Nat.card K ∣ n),
        singleGenCountElem G H K =
      ((subgroupConjClassFinset F).card *
        Nat.card {g : G // Nat.card ↥(F ⊔ Subgroup.zpowers g) ∣ n} : ℤ) := by
  have hconst : ∀ H ∈ subgroupConjClassFinset F,
      ∑ K ∈ (Finset.Icc H ⊤).filter (fun K : Subgroup G ↦ Nat.card K ∣ n),
        singleGenCountElem G H K =
      (Nat.card {g : G // Nat.card ↥(F ⊔ Subgroup.zpowers g) ∣ n} : ℤ) := by
    intro H hH
    rcases mem_subgroupConjClassFinset_iff.mp hH with ⟨x, rfl⟩
    rw [sum_filter_dvd_singleGenCountElem_eq]; congr 1
    let e := MulAut.conj x
    refine Nat.card_congr (Equiv.subtypeEquiv e.symm.toEquiv fun g ↦ ?_)
    have hFmap : F.map e.toMonoidHom = MulAut.conj x • F := rfl
    have hmap : (F ⊔ Subgroup.zpowers (e.symm g)).map e.toMonoidHom =
        (MulAut.conj x • F) ⊔ Subgroup.zpowers g := by
      rw [Subgroup.map_sup, hFmap, MonoidHom.map_zpowers, MulEquiv.coe_toMonoidHom,
        e.apply_symm_apply]
    have hcard : Nat.card ↥((MulAut.conj x • F) ⊔ Subgroup.zpowers g) =
        Nat.card ↥(F ⊔ Subgroup.zpowers (e.symm g)) := by
      rw [← hmap]; exact natCard_map_of_injective e.toMonoidHom e.injective _
    change Nat.card ↥((MulAut.conj x • F) ⊔ Subgroup.zpowers g) ∣ n ↔
      Nat.card ↥(F ⊔ Subgroup.zpowers (e.symm g)) ∣ n
    rw [hcard]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

/-- Generalized Frobenius theorem (explicit solution-count form): for any finite group $G$,
subgroup $F \le G$, and divisor $n \mid |G|$, $n$ divides $|\mathcal{C}|$ times the number of
$g \in G$ satisfying $|\langle F, g \rangle| \mid n$. -/
theorem dvd_card_conjClass_mul_natCard_sup_zpowers_dvd {G : Type*} [Group G] [Finite G]
    (F : Subgroup G) {n : ℕ} (hn : n ∣ Nat.card G) :
    n ∣ (subgroupConjClassFinset F).card *
      Nat.card {g : G // Nat.card ↥(F ⊔ Subgroup.zpowers g) ∣ n} := by
  have hdvd := dvd_sum_subgroupConjClassFinset_singleGenCountElem F hn
  rw [sum_subgroupConjClassFinset_singleGenCountElem_eq, ← Nat.cast_mul] at hdvd
  exact Int.ofNat_dvd.mp hdvd

/-- Orbit and `Subgroup.closure` formulation of the generalized Frobenius theorem: for any finite
group $G$, subgroup $F \le G$, and divisor $n \mid |G|$, $n$ divides
$|\mathrm{orbit}_{\mathrm{ConjAct}(G)}(F)| \cdot |\{g \in G \mid |\langle F \cup \{g\} \rangle|
\mid n\}|$. -/
theorem dvd_natCard_orbit_mul_natCard_closure_union_dvd {G : Type*} [Group G] [Finite G]
    (F : Subgroup G) {n : ℕ} (hn : n ∣ Nat.card G) :
    n ∣ Nat.card (MulAction.orbit (ConjAct G) F) *
      Nat.card {g : G // Nat.card ↥(Subgroup.closure ((F : Set G) ∪ {g})) ∣ n} := by
  rw [← card_subgroupConjClassFinset_eq_natCard_orbit]; simp_rw [← sup_zpowers_eq_closure_union]
  exact dvd_card_conjClass_mul_natCard_sup_zpowers_dvd F hn

/-- Specializing the generalized Frobenius theorem to $F = \bot$ recovers $n \mid |\{g \in G \mid
\mathrm{ord}(g) \mid n\}|$ for every $n \mid |G|$. -/
theorem dvd_natCard_orderOf_dvd_of_bot {G : Type*} [Group G] [Finite G] {n : ℕ}
    (hn : n ∣ Nat.card G) : n ∣ Nat.card {g : G // orderOf g ∣ n} := by
  have hdvd := dvd_card_conjClass_mul_natCard_sup_zpowers_dvd (⊥ : Subgroup G) hn
  rw [subgroupConjClassFinset_bot, Finset.card_singleton, one_mul] at hdvd
  rwa [Nat.card_congr (Equiv.subtypeEquivRight fun g ↦ by rw [bot_sup_eq, Nat.card_zpowers])]
    at hdvd

end GeneralizedFrobenius

/-! ### 2. Non-Abelian Non-Normal Intended-Domain Non-Vacuity Check on $S_3$ -/

section NonVacuity

/-- Concrete non-vacuity witness on the non-abelian symmetric group `Equiv.Perm (Fin 3)` of order
$6$ with the non-normal subgroup $F = \langle (0\ 1) \rangle$ of order $2$ and index $3$: verifies
simultaneously that $F$ has a $3$-element conjugacy class, the Hawkes–Isaacs–Özaydın congruence
holds at $d = 3 \mid [S_3 : F]$, the generalized Frobenius count
$|\mathcal{C}| \cdot |\{g \in S_3 \mid |\langle F, g \rangle| \mid n\}|$ evaluates to $6$ at
$n = 2$ and $18$ at $n = 6$, and $\psi_{S_3}(2) \equiv 1 \pmod{2}$. -/
theorem perm_fin_three_hawkes_isaacs_ozaydin_nonvacuity :
    let G := Equiv.Perm (Fin 3)
    let F : Subgroup G := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
    Nat.card G = 6 ∧ (¬ ∀ a b : G, a * b = b * a) ∧ Nat.card F = 2 ∧ F.index = 3 ∧ ¬ F.Normal ∧
      (subgroupConjClassFinset F).card = 3 ∧
      ((3 : ℤ) ∣ ∑ H ∈ subgroupConjClassFinset F,
        ∑ K ∈ (Finset.Icc H ⊤).filter (fun K ↦ H.relIndex K ∣ 3), subgroupMu G H K) ∧
      (subgroupConjClassFinset F).card *
          Nat.card {g : G // Nat.card ↥(F ⊔ Subgroup.zpowers g) ∣ 2} = 6 ∧
      (subgroupConjClassFinset F).card *
          Nat.card {g : G // Nat.card ↥(F ⊔ Subgroup.zpowers g) ∣ 6} = 18 ∧
      subgroupOrderCount G 2 ≡ 1 [MOD 2] := by
  let G := Equiv.Perm (Fin 3)
  let s01 : G := Equiv.swap (0 : Fin 3) 1
  let s12 : G := Equiv.swap (1 : Fin 3) 2
  let s02 : G := Equiv.swap (0 : Fin 3) 2
  let F : Subgroup G := Subgroup.zpowers s01
  have hcardG : Nat.card G = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  have hnonab : ¬ ∀ a b : G, a * b = b * a := fun hab ↦ absurd (hab s01 s12) (by decide)
  have hord_s01 : orderOf s01 = 2 := orderOf_eq_prime (by decide) (by decide)
  have hcardF : Nat.card F = 2 := by rw [Nat.card_zpowers, hord_s01]
  have hidxF : F.index = 3 := by
    have hmul : F.index * Nat.card F = Nat.card G := F.index_mul_card
    rw [hcardF, hcardG] at hmul; omega
  have hmemF_iff : ∀ g : G, g ∈ F ↔ g = 1 ∨ g = s01 := fun g ↦ by
    refine ⟨fun hg ↦ ?_, fun h ↦ h.elim (· ▸ F.one_mem) (· ▸ Subgroup.mem_zpowers s01)⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    rw [← zpow_mod_orderOf, hord_s01, Nat.cast_ofNat]
    rcases (by omega : k % (2 : ℤ) = 0 ∨ k % (2 : ℤ) = 1) with hk0 | hk1
    · left; rw [hk0, zpow_zero]
    · right; rw [hk1, zpow_one]
  have hnotNormal : ¬ F.Normal := fun hN ↦ by
    rcases (hmemF_iff _).mp (hN.conj_mem s01 (Subgroup.mem_zpowers s01) s12) with _ | _ <;>
      exact absurd ‹_› (by decide)
  have hmem_conj : ∀ x y : G, y ∈ MulAut.conj x • F ↔ x⁻¹ * y * x = 1 ∨ x⁻¹ * y * x = s01 := by
    intro x y
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.conj_inv_apply,
      hmemF_iff]
  have hconjCard : (subgroupConjClassFinset F).card = 3 := by
    let F₂ := MulAut.conj s12 • F
    let F₃ := MulAut.conj s02 • F
    have hne12 : F ≠ F₂ := fun h ↦ by
      have hm : s12 * s01 * s12⁻¹ ∈ F := by rw [h]; exact (hmem_conj s12 _).mpr (by decide)
      rcases (hmemF_iff _).mp hm with _ | _ <;> exact absurd ‹_› (by decide)
    have hne13 : F ≠ F₃ := fun h ↦ by
      have hm : s02 * s01 * s02⁻¹ ∈ F := by rw [h]; exact (hmem_conj s02 _).mpr (by decide)
      rcases (hmemF_iff _).mp hm with _ | _ <;> exact absurd ‹_› (by decide)
    have hne23 : F₂ ≠ F₃ := fun h ↦ by
      have hm : s02 * s01 * s02⁻¹ ∈ F₂ := by rw [h]; exact (hmem_conj s02 _).mpr (by decide)
      rcases (hmem_conj s12 _).mp hm with _ | _ <;> exact absurd ‹_› (by decide)
    have hge3 : 3 ≤ (subgroupConjClassFinset F).card := by
      have hsub : ({F, F₂, F₃} : Finset (Subgroup G)) ⊆ subgroupConjClassFinset F := fun H hH ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hH
        rcases hH with rfl | rfl | rfl
        · exact mem_subgroupConjClassFinset_iff.mpr ⟨1, by simp⟩
        · exact mem_subgroupConjClassFinset_iff.mpr ⟨s12, rfl⟩
        · exact mem_subgroupConjClassFinset_iff.mpr ⟨s02, rfl⟩
      have hc3 := Finset.card_eq_three.mpr ⟨F, F₂, F₃, hne12, hne13, hne23, rfl⟩
      exact le_trans (by rw [hc3]) (Finset.card_le_card hsub)
    let S := MulAction.stabilizer (ConjAct G) F
    have horb : (subgroupConjClassFinset F).card = S.index := by
      rw [card_subgroupConjClassFinset_eq_natCard_orbit,
        Nat.card_congr (MulAction.orbitEquivQuotientStabilizer (ConjAct G) F), Subgroup.index]
    have hlag : S.index * Nat.card S = 6 := by
      rw [S.index_mul_card, Nat.card_congr ConjAct.ofConjAct.toEquiv, hcardG]
    have hs01_S : ConjAct.toConjAct s01 ∈ S := by
      rw [MulAction.mem_stabilizer_iff]
      ext x
      simp only [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ConjAct.smul_def,
        ConjAct.ofConjAct_toConjAct, inv_inv, map_inv, hmemF_iff]
      fin_cases x <;> decide
    have hge2 : 2 ≤ Nat.card S := by
      let u1 : S := ⟨1, S.one_mem⟩
      let u2 : S := ⟨ConjAct.toConjAct s01, hs01_S⟩
      have hu_ne : u1 ≠ u2 := fun h ↦
        absurd (ConjAct.toConjAct.injective (congrArg Subtype.val h) : (1 : G) = s01) (by decide)
      have hinj : Function.Injective (fun b : Bool ↦ if b then u1 else u2) := by
        intro b₁ b₂ hb; cases b₁ <;> cases b₂ <;> simp_all
      simpa using Nat.card_le_card_of_injective _ hinj
    rw [horb] at hge3 ⊢; nlinarith
  have hhio3 := dvd_sum_subgroupConjClassFinset_subgroupMu F (d := 3) (by rw [hidxF])
  have hsup2 : Nat.card {g : G // Nat.card ↥(F ⊔ Subgroup.zpowers g) ∣ 2} = 2 := by
    have heq : ∀ g : G, (Nat.card ↥(F ⊔ Subgroup.zpowers g) ∣ 2) ↔ g ∈ F := fun g ↦ by
      refine ⟨fun hdvd ↦ ?_, fun hg ↦ by rw [sup_eq_left.mpr (Subgroup.zpowers_le.mpr hg), hcardF]⟩
      have hle2 : Nat.card ↥(F ⊔ Subgroup.zpowers g) ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      have hge2 : 2 ≤ Nat.card ↥(F ⊔ Subgroup.zpowers g) := by
        rw [← hcardF]; exact Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le le_sup_left)
      have hEqCard : Nat.card F = Nat.card ↥(F ⊔ Subgroup.zpowers g) := by omega
      exact (eq_of_le_of_natCard_eq le_sup_left hEqCard).symm ▸
        Subgroup.mem_sup_right (Subgroup.mem_zpowers g)
    exact (Nat.card_congr (Equiv.subtypeEquivRight heq)).trans hcardF
  have hsup6 : Nat.card {g : G // Nat.card ↥(F ⊔ Subgroup.zpowers g) ∣ 6} = 6 := by
    have hall : ∀ g : G, Nat.card ↥(F ⊔ Subgroup.zpowers g) ∣ 6 := fun g ↦ by
      rw [← hcardG, ← Subgroup.card_top (G := G)]; exact Subgroup.card_dvd_of_le le_top
    exact (Nat.card_congr (Equiv.subtypeUnivEquiv hall)).trans hcardG
  have hsylow2 : subgroupOrderCount G 2 ≡ 1 [MOD 2] := by
    simpa using subgroupOrderCount_pow_prime_modEq_one (G := G) Nat.prime_two 1
      (by rw [pow_one, hcardG]; decide)
  exact ⟨hcardG, hnonab, hcardF, hidxF, hnotNormal, hconjCard, hhio3,
    by rw [hconjCard, hsup2], by rw [hconjCard, hsup6], hsylow2⟩

end NonVacuity

end Papers.arxiv_1907_00513

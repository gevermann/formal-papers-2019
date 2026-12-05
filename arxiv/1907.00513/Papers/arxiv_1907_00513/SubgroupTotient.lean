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

public import PaperLib.GroupTheory.Finite.Gaschutz.EulerianFunction
public import Papers.arxiv_1907_00513.SubgroupMobius

/-!
# Subgroup Index, Subgroup Euler Totient, and Generating Tuple Counts

This module formalizes the subgroup incidence elements $i$, $\varphi = i * \mu_G$, and $\gamma$,
together with Hall's generating-$n$-tuple evaluation $\gamma^n(1, G) = \varphi_G(n)$, the cyclic
evaluation of $\varphi(K) = \varphi(1, K)$, non-negativity of $\varphi^n(H, L)$, and the minimal
relative generator-rank threshold from Matthé van der Lee, *Elementary Proof of a Theorem of Hawkes,
Isaacs and Özaydın* (`arXiv:1907.00513`, `main.tex`, Section 6
lines 421–449 and 474–478).

## Main declarations

* **Subgroup index, Euler totient, and single-generator elements ($i$, $\varphi$, $\gamma$)**:
  - `Papers.arxiv_1907_00513.subgroupIndexElem`,
    `Papers.arxiv_1907_00513.subgroupTotientElem`,
    `Papers.arxiv_1907_00513.singleGenCountElem`: the elements $i$, $\varphi = i * \mu$, and
    $\gamma$ of $\mathcal{W}(G)$.
  - `Papers.arxiv_1907_00513.relIndex_eq_sum_Icc_subgroupTotientElem`,
    `Papers.arxiv_1907_00513.card_eq_card_mul_sum_Icc_subgroupTotientElem`,
    `Papers.arxiv_1907_00513.singleGenCountElem_eq_card_mul_subgroupTotientElem`:
    $[L : H] = \sum_{H \le K \le L} \varphi(H, K)$, $|L| = |H| \sum_{H \le K \le L} \varphi(H, K)$,
    and $\gamma(H, K) = |H| \cdot \varphi(H, K)$.
* **Convolution powers, generating $n$-tuples, cyclic $\varphi(K)$, and minimal generators**:
  - `Papers.arxiv_1907_00513.singleGenCountElem_pow_apply_of_le`,
    `Papers.arxiv_1907_00513.singleGenCountElem_pow_bot_top`: enumeration of generating $n$-tuples
    over $H$ and Hall's $\gamma^n(1, G) = \varphi_G(n)$.
  - `Papers.arxiv_1907_00513.subgroupEulerPhi`,
    `Papers.arxiv_1907_00513.card_eq_sum_subgroupEulerPhi`,
    `Papers.arxiv_1907_00513.card_eq_sum_Icc_bot_top_subgroupEulerPhi`,
    `Papers.arxiv_1907_00513.subgroupEulerPhi_of_isCyclic`,
    `Papers.arxiv_1907_00513.subgroupEulerPhi_of_not_isCyclic`: $|G| = \sum_{K \le G} \varphi(K)$
    and $\varphi(K) = \varphi(|K|)$ for cyclic $K$ ($0$ otherwise).
  - `Papers.arxiv_1907_00513.subgroupTotientElem_nonneg`,
    `Papers.arxiv_1907_00513.subgroupTotientElem_pow_nonneg`,
    `Papers.arxiv_1907_00513.subgroupTotientElem_pow_pos_iff`,
    `Papers.arxiv_1907_00513.subgroupTotientElem_pow_eq_zero_of_lt_sInf`,
    `Papers.arxiv_1907_00513.sInf_subgroupTotientElem_pow_pos_eq`,
    `Papers.arxiv_1907_00513.sInf_subgroupTotientElem_pow_bot_top_pos_eq_rank`: non-negativity
    of $\varphi^n(H, L)$ and the minimal-generator characterization via `sInf` and `Group.rank`.

## Source correspondence

All references are to `main.tex`, Section 6:
* **Definitions of $i$, $\varphi$, $\gamma$ (lines 421–428)**:
  `Papers.arxiv_1907_00513.subgroupIndexElem`,
  `Papers.arxiv_1907_00513.subgroupTotientElem`,
  `Papers.arxiv_1907_00513.singleGenCountElem`,
  `Papers.arxiv_1907_00513.sup_zpowers_eq_closure_union`.
* **Equation (7) (lines 430–434)**:
  `Papers.arxiv_1907_00513.subgroupTotientElem_mul_subgroupZetaElem`,
  `Papers.arxiv_1907_00513.relIndex_eq_sum_Icc_subgroupTotientElem`,
  `Papers.arxiv_1907_00513.card_eq_card_mul_sum_Icc_subgroupTotientElem`.
* **Equation (8) (lines 436–448)**:
  `Papers.arxiv_1907_00513.singleGenCountElem_eq_card_mul_subgroupTotientElem`.
* **Generating $n$-tuples $\varphi_G(n) = \gamma^n(1, G)$, cyclic $\varphi(K)$, and minimal
  relative generators (lines 474–478)**:
  `Papers.arxiv_1907_00513.singleGenCountElem_pow_apply_of_le`,
  `Papers.arxiv_1907_00513.singleGenCountElem_pow_bot_top`,
  `Papers.arxiv_1907_00513.subgroupEulerPhi`,
  `Papers.arxiv_1907_00513.card_eq_sum_subgroupEulerPhi`,
  `Papers.arxiv_1907_00513.subgroupEulerPhi_of_isCyclic`,
  `Papers.arxiv_1907_00513.subgroupEulerPhi_of_not_isCyclic`,
  `Papers.arxiv_1907_00513.subgroupTotientElem_nonneg`,
  `Papers.arxiv_1907_00513.subgroupTotientElem_pow_nonneg`,
  `Papers.arxiv_1907_00513.subgroupTotientElem_pow_pos_iff`,
  `Papers.arxiv_1907_00513.subgroupTotientElem_pow_bot_top_pos_iff_rank_le`,
  `Papers.arxiv_1907_00513.sInf_subgroupTotientElem_pow_pos_eq`,
  `Papers.arxiv_1907_00513.sInf_subgroupTotientElem_pow_bot_top_pos_eq_rank`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1907_00513

open scoped Pointwise SubgroupOrder

/-! ### 1. Subgroup index, Euler totient, and single-generator elements -/

section TotientAndSingleGenerators

/-- The subgroup index element `i ∈ W(G)`, assigning `[K : H]` (`H.relIndex K`) when `H ≤ K` and
`0` otherwise. -/
noncomputable def subgroupIndexElem (G : Type*) [Group G] : IncidenceAlgebra ℤ (Subgroup G) where
  toFun H K := if H ≤ K then (H.relIndex K : ℤ) else 0
  eq_zero_of_not_le' _ _ h := ite_eq_right h

/-- Definitional unfolding of `subgroupIndexElem`. -/
theorem subgroupIndexElem_def (G : Type*) [Group G] :
    ⇑(subgroupIndexElem G) = fun H K : Subgroup G ↦ if H ≤ K then (H.relIndex K : ℤ) else 0 := by
  rfl

/-- Pointwise evaluation of `subgroupIndexElem`. -/
@[simp, grind =]
theorem subgroupIndexElem_apply {G : Type*} [Group G] (H K : Subgroup G) :
    subgroupIndexElem G H K = if H ≤ K then (H.relIndex K : ℤ) else 0 := by rfl

/-- On comparable subgroups `H ≤ K`, `subgroupIndexElem G H K = (H.relIndex K : ℤ)`. -/
theorem subgroupIndexElem_of_le {G : Type*} [Group G] {H K : Subgroup G} (h : H ≤ K) :
    subgroupIndexElem G H K = (H.relIndex K : ℤ) :=
  ite_eq_left h

/-- When `¬ H ≤ K`, `subgroupIndexElem G H K = 0`. -/
theorem subgroupIndexElem_of_not_le {G : Type*} [Group G] {H K : Subgroup G} (h : ¬ H ≤ K) :
    subgroupIndexElem G H K = 0 :=
  ite_eq_right h

/-- Diagonal value `i(H, H) = 1` of `subgroupIndexElem`. -/
theorem subgroupIndexElem_self {G : Type*} [Group G] (H : Subgroup G) :
    subgroupIndexElem G H H = 1 := by simp

/-- Bottom-row evaluation `i(⊥, K) = |K|` of `subgroupIndexElem`. -/
theorem subgroupIndexElem_bot_left {G : Type*} [Group G] (K : Subgroup G) :
    subgroupIndexElem G ⊥ K = (Nat.card K : ℤ) := by simp

/-- Top-column evaluation `i(H, ⊤) = [G : H]` of `subgroupIndexElem`. -/
theorem subgroupIndexElem_top_right {G : Type*} [Group G] (H : Subgroup G) :
    subgroupIndexElem G H ⊤ = (H.index : ℤ) := by simp

/-- The subgroup Euler totient element `φ = i * μ_G` in `IncidenceAlgebra ℤ (Subgroup G)`. -/
noncomputable def subgroupTotientElem (G : Type*) [Group G] [Finite G] :
    IncidenceAlgebra ℤ (Subgroup G) :=
  subgroupIndexElem G * subgroupMuElem G

/-- Definitional unfolding of `subgroupTotientElem`. -/
theorem subgroupTotientElem_def (G : Type*) [Group G] [Finite G] :
    subgroupTotientElem G = subgroupIndexElem G * subgroupMuElem G := by rfl

/-- Pointwise convolution expansion of `subgroupTotientElem G H K`. -/
@[simp, grind =]
theorem subgroupTotientElem_apply {G : Type*} [Group G] [Finite G] (H K : Subgroup G) :
    subgroupTotientElem G H K =
      ∑ L ∈ Finset.Icc H K, (H.relIndex L : ℤ) * subgroupMu G L K := by
  rw [subgroupTotientElem_def, IncidenceAlgebra.mul_apply]
  refine Finset.sum_congr rfl fun L hL ↦ ?_
  rw [subgroupIndexElem_of_le (Finset.mem_Icc.mp hL).1, subgroupMuElem_apply]

/-- Diagonal value `φ(H, H) = 1` of `subgroupTotientElem`. -/
theorem subgroupTotientElem_self {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    subgroupTotientElem G H H = 1 := by simp

/-- The subgroup join `H ⊔ Subgroup.zpowers g` equals `Subgroup.closure ((H : Set G) ∪ {g})`. -/
theorem sup_zpowers_eq_closure_union {G : Type*} [Group G] (H : Subgroup G) (g : G) :
    H ⊔ Subgroup.zpowers g = Subgroup.closure ((H : Set G) ∪ {g}) := by
  rw [Subgroup.closure_union, Subgroup.closure_eq, Subgroup.zpowers_eq_closure]

/-- The single-generator counting element `γ ∈ W(G)`, whose `(H, K)` entry counts elements `g ∈ K`
generating `K` over `H` (`H ⊔ Subgroup.zpowers g = K`). -/
noncomputable def singleGenCountElem (G : Type*) [Group G] : IncidenceAlgebra ℤ (Subgroup G) where
  toFun H K := (Nat.card {g : G // g ∈ K ∧ H ⊔ Subgroup.zpowers g = K} : ℤ)
  eq_zero_of_not_le' H K hnot := by
    have emp : IsEmpty {g : G // g ∈ K ∧ H ⊔ Subgroup.zpowers g = K} :=
      ⟨fun ⟨_, _, hsup⟩ ↦ hnot (hsup ▸ le_sup_left)⟩
    exact Nat.cast_eq_zero.mpr (Nat.card_eq_zero.mpr (Or.inl emp))

/-- Definitional unfolding of `singleGenCountElem`. -/
theorem singleGenCountElem_def (G : Type*) [Group G] :
    ⇑(singleGenCountElem G) =
      fun H K : Subgroup G ↦ (Nat.card {g : G // g ∈ K ∧ H ⊔ Subgroup.zpowers g = K} : ℤ) := by
  rfl

/-- Pointwise evaluation of `singleGenCountElem G H K` for all `H, K ≤ G`. -/
@[simp, grind =]
theorem singleGenCountElem_apply {G : Type*} [Group G] (H K : Subgroup G) :
    singleGenCountElem G H K =
      (Nat.card {g : G // g ∈ K ∧ H ⊔ Subgroup.zpowers g = K} : ℤ) := by rfl

/-- Closure-union formulation of `singleGenCountElem G H K` as the number of `g ∈ K` with
`Subgroup.closure ((H : Set G) ∪ {g}) = K`. -/
theorem singleGenCountElem_eq_card_closure_union {G : Type*} [Group G] (H K : Subgroup G) :
    singleGenCountElem G H K =
      (Nat.card {g : G // g ∈ K ∧ Subgroup.closure ((H : Set G) ∪ {g}) = K} : ℤ) := by
  simp_rw [← sup_zpowers_eq_closure_union]
  rfl

/-- Subtype formulation of `singleGenCountElem G H K` over `g : K`. -/
theorem singleGenCountElem_eq_card_subgroup {G : Type*} [Group G] (H K : Subgroup G) :
    singleGenCountElem G H K = (Nat.card {g : K // H ⊔ Subgroup.zpowers (g : G) = K} : ℤ) := by
  rw [singleGenCountElem_apply]
  exact congr_arg Nat.cast (Nat.card_congr
    { toFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩, invFun := fun y ↦ ⟨y.1.1, y.1.2, y.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl })

/-- Inversion identity `φ * ζ = i` in `IncidenceAlgebra ℤ (Subgroup G)`. -/
@[simp]
theorem subgroupTotientElem_mul_subgroupZetaElem (G : Type*) [Group G] [Finite G] :
    subgroupTotientElem G * subgroupZetaElem G = subgroupIndexElem G := by
  rw [subgroupTotientElem_def, mul_assoc, subgroupMuElem_mul_subgroupZetaElem, mul_one]

/-- Interval-sum decomposition `[L : H] = ∑_{H ≤ K ≤ L} φ(H, K)` for `H ≤ L`. -/
theorem relIndex_eq_sum_Icc_subgroupTotientElem {G : Type*} [Group G] [Finite G]
    {H L : Subgroup G} (hHL : H ≤ L) :
    (H.relIndex L : ℤ) = ∑ K ∈ Finset.Icc H L, subgroupTotientElem G H K := by
  have h := congr_fun (DFunLike.congr_fun (subgroupTotientElem_mul_subgroupZetaElem G) H) L
  rw [IncidenceAlgebra.mul_apply, subgroupIndexElem_of_le hHL] at h
  rw [← h]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  rw [subgroupZetaElem_of_le (Finset.mem_Icc.mp hK).2, mul_one]

/-- Subgroup-order totient identity `|L| = |H| * ∑_{H ≤ K ≤ L} φ(H, K)` for `H ≤ L`. -/
theorem card_eq_card_mul_sum_Icc_subgroupTotientElem {G : Type*} [Group G] [Finite G]
    {H L : Subgroup G} (hHL : H ≤ L) :
    (Nat.card L : ℤ) = (Nat.card H : ℤ) * ∑ K ∈ Finset.Icc H L, subgroupTotientElem G H K := by
  rw [← relIndex_eq_sum_Icc_subgroupTotientElem hHL]
  have hmul : H.relIndex L * Nat.card H = Nat.card L := by
    simpa [inf_of_le_left hHL] using H.relIndex_mul_card (K := L)
  exact_mod_cast ((mul_comm (Nat.card H) (H.relIndex L)).trans hmul).symm

private lemma singleGenCountElem_mul_subgroupZetaElem_of_le {G : Type*} [Group G] [Finite G]
    {H L : Subgroup G} (hHL : H ≤ L) :
    (singleGenCountElem G * subgroupZetaElem G) H L = (Nat.card L : ℤ) := by
  classical
  cases nonempty_fintype G
  let _ : Fintype L := Fintype.ofFinite L
  let _ : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  rw [IncidenceAlgebra.mul_apply]
  have hsum : ∑ K ∈ Finset.Icc H L, singleGenCountElem G H K * subgroupZetaElem G K L =
      ∑ K ∈ Finset.Icc H L, (Nat.card {g : L // H ⊔ Subgroup.zpowers (g : G) = K} : ℤ) := by
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    obtain ⟨_, hKL⟩ := Finset.mem_Icc.mp hK
    rw [subgroupZetaElem_of_le hKL, mul_one, singleGenCountElem_eq_card_subgroup]
    congr 1
    exact Nat.card_congr
      { toFun := fun x ↦ ⟨⟨x.1.1, hKL x.1.2⟩, x.2⟩
        invFun := fun y ↦
          let g0 : G := y.1.1
          have hg0 : H ⊔ Subgroup.zpowers g0 = K := y.2
          ⟨⟨g0, hg0 ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers g0)⟩, hg0⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hsum, ← Nat.cast_sum]
  congr 1
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := fun g : L ↦ H ⊔ Subgroup.zpowers (g : G))
      (t := Finset.Icc H L) fun g _ ↦
        Finset.mem_Icc.mpr ⟨le_sup_left, sup_le hHL (Subgroup.zpowers_le.mpr g.2)⟩]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
      invFun := fun y ↦ ⟨y.1, (Finset.mem_filter.mp y.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Exact proportionality `γ(H, K) = |H| * φ(H, K)` between the single-generator count and the
subgroup Euler totient function for all `H, K ≤ G`. -/
theorem singleGenCountElem_eq_card_mul_subgroupTotientElem {G : Type*} [Group G] [Finite G]
    (H K : Subgroup G) :
    singleGenCountElem G H K = (Nat.card H : ℤ) * subgroupTotientElem G H K := by
  let leftCard : IncidenceAlgebra ℤ (Subgroup G) :=
    ⟨fun A B ↦ if A = B then (Nat.card A : ℤ) else 0,
      fun _ _ hab ↦ ite_eq_right fun h ↦ (hab h.le).elim⟩
  have hzeta : singleGenCountElem G * subgroupZetaElem G = leftCard * subgroupIndexElem G := by
    refine IncidenceAlgebra.ext fun A B hAB ↦ ?_
    rw [singleGenCountElem_mul_subgroupZetaElem_of_le hAB, IncidenceAlgebra.mul_apply,
      Finset.sum_eq_single A (fun C _ hCA ↦ by simp [leftCard, hCA.symm])
        (fun hA ↦ (hA (Finset.mem_Icc.mpr ⟨le_rfl, hAB⟩)).elim)]
    simp only [leftCard, IncidenceAlgebra.coe_mk, ↓reduceIte, subgroupIndexElem_of_le hAB]
    have hmul : A.relIndex B * Nat.card A = Nat.card B := by
      simpa [inf_of_le_left hAB] using A.relIndex_mul_card (K := B)
    exact_mod_cast ((mul_comm (Nat.card A) (A.relIndex B)).trans hmul).symm
  have heq : singleGenCountElem G = leftCard * subgroupTotientElem G := by
    calc
      singleGenCountElem G
        = singleGenCountElem G * (subgroupZetaElem G * subgroupMuElem G) := by
            rw [subgroupZetaElem_mul_subgroupMuElem, mul_one]
      _ = (singleGenCountElem G * subgroupZetaElem G) * subgroupMuElem G :=
            (mul_assoc _ _ _).symm
      _ = (leftCard * subgroupIndexElem G) * subgroupMuElem G := by rw [hzeta]
      _ = leftCard * subgroupTotientElem G := by rw [mul_assoc, subgroupTotientElem_def]
  by_cases hHK : H ≤ K
  · rw [heq, IncidenceAlgebra.mul_apply,
      Finset.sum_eq_single H (fun C _ hCH ↦ by simp [leftCard, hCH.symm])
        (fun hH ↦ (hH (Finset.mem_Icc.mpr ⟨le_rfl, hHK⟩)).elim)]
    simp [leftCard]
  · rw [IncidenceAlgebra.apply_eq_zero_of_not_le hHK,
      IncidenceAlgebra.apply_eq_zero_of_not_le hHK, mul_zero]

end TotientAndSingleGenerators

/-! ### 2. Convolution powers, generating `n`-tuples, cyclic `φ(K)`, and minimal generators -/

section GeneratingTuplesAndCyclicPhi

private lemma range_snoc_subgroup_coe {G : Type*} [Group G] {L : Subgroup G} {n : ℕ}
    (y : Fin n → L) (g : L) :
    Set.range (fun j : Fin (n + 1) ↦ (Fin.snoc (α := fun _ ↦ L) y g j : G)) =
      Set.range (fun i : Fin n ↦ (y i : G)) ∪ {(g : G)} := by
  ext x
  simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl⟩
    exact Fin.lastCases (Or.inr (by simp [Fin.snoc_last]))
      (fun i ↦ Or.inl ⟨i, by simp [Fin.snoc_castSucc]⟩) j
  · rintro (⟨i, rfl⟩ | rfl)
    · exact ⟨i.castSucc, by simp [Fin.snoc_castSucc]⟩
    · exact ⟨Fin.last n, by simp [Fin.snoc_last]⟩

/-- For all `n : ℕ` and `H ≤ L`, the `n`-th convolution power `(singleGenCountElem G ^ n) H L`
counts `n`-tuples `x : Fin n → L` generating `L` over `H`. -/
theorem singleGenCountElem_pow_apply_of_le {G : Type*} [Group G] [Finite G] (n : ℕ)
    {H L : Subgroup G} (hHL : H ≤ L) :
    ((singleGenCountElem G) ^ n) H L =
      (Nat.card {x : Fin n → L //
        H ⊔ Subgroup.closure (Set.range (fun j ↦ (x j : G))) = L} : ℤ) := by
  classical
  cases nonempty_fintype G
  induction n generalizing L with
  | zero =>
    rw [pow_zero, IncidenceAlgebra.one_apply]
    split_ifs with hEq
    · subst hEq
      have : Unique {x : Fin 0 → H //
          H ⊔ Subgroup.closure (Set.range (fun j ↦ (x j : G))) = H} :=
        { default := ⟨Fin.elim0, by simp⟩
          uniq := fun ⟨x, _⟩ ↦ Subtype.ext (funext fun j ↦ Fin.elim0 j) }
      rw [Nat.card_unique, Nat.cast_one]
    · have emp : IsEmpty {x : Fin 0 → L //
          H ⊔ Subgroup.closure (Set.range (fun j ↦ (x j : G))) = L} :=
        ⟨fun ⟨_, hx⟩ ↦ hEq (by simpa using hx)⟩
      exact (Nat.cast_eq_zero.mpr (Nat.card_eq_zero.mpr (Or.inl emp))).symm
  | succ n ih =>
    let _ : Fintype L := Fintype.ofFinite L
    let _ : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
    rw [pow_succ, IncidenceAlgebra.mul_apply]
    let Ω := {x : Fin (n + 1) → L //
      H ⊔ Subgroup.closure (Set.range (fun j ↦ (x j : G))) = L}
    let proj : Ω → Subgroup G := fun x ↦
      H ⊔ Subgroup.closure (Set.range (fun i : Fin n ↦ ((Fin.init x.1 i : L) : G)))
    have hproj_mem : ∀ x : Ω, proj x ∈ Finset.Icc H L := fun x ↦ by
      refine Finset.mem_Icc.mpr ⟨le_sup_left, sup_le hHL ?_⟩
      rw [Subgroup.closure_le, Set.range_subset_iff]
      exact fun i ↦ (Fin.init x.1 i).2
    have hcard : Nat.card Ω =
        ∑ K ∈ Finset.Icc H L, (Finset.univ.filter fun x : Ω ↦ proj x = K).card := by
      rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise (f := proj) (t := Finset.Icc H L)
        fun x _ ↦ hproj_mem x
    rw [hcard, Nat.cast_sum]
    refine Finset.sum_congr rfl fun K hK ↦ ?_
    obtain ⟨hHK, hKL⟩ := Finset.mem_Icc.mp hK
    rw [ih hHK, singleGenCountElem_eq_card_subgroup, ← Nat.cast_mul, ← Nat.card_prod]
    congr 1
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr
      { toFun := fun p ↦
          let y : Fin n → L := fun i ↦ ⟨(p.1.1 i : G), hKL (p.1.1 i).2⟩
          let g0 : G := p.2.1
          have hg0 : K ⊔ Subgroup.zpowers g0 = L := p.2.2
          let g : L := ⟨g0, hg0 ▸ Subgroup.mem_sup_right (Subgroup.mem_zpowers g0)⟩
          ⟨⟨Fin.snoc (α := fun _ ↦ L) y g, by
            rw [range_snoc_subgroup_coe, Subgroup.closure_union, ← Subgroup.zpowers_eq_closure,
              ← sup_assoc]
            change (H ⊔ Subgroup.closure (Set.range (fun i ↦ (p.1.1 i : G)))) ⊔
              Subgroup.zpowers g0 = L
            rw [p.1.2, hg0]⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              dsimp only [proj]
              rw [Fin.init_snoc]
              exact p.1.2⟩⟩
        invFun := fun z ↦
          let x0 : Fin (n + 1) → L := z.1.1
          let K0 : Subgroup G :=
            H ⊔ Subgroup.closure (Set.range (fun i : Fin n ↦ ((Fin.init x0 i : L) : G)))
          have hproj : K0 = K := (Finset.mem_filter.mp z.2).2
          have hmemK : ∀ i : Fin n, ((Fin.init x0 i : L) : G) ∈ K := fun i ↦
            hproj ▸ Subgroup.mem_sup_right (Subgroup.subset_closure (Set.mem_range_self i))
          have hlast_eq : K ⊔ Subgroup.zpowers ((x0 (Fin.last n) : L) : G) = L := by
            have hz : H ⊔ Subgroup.closure (Set.range (fun j ↦ (x0 j : G))) = L := z.1.2
            have hsnoc : x0 = Fin.snoc (α := fun _ ↦ L) (Fin.init x0) (x0 (Fin.last n)) :=
              (Fin.snoc_init_self x0).symm
            rw [hsnoc, range_snoc_subgroup_coe, Subgroup.closure_union,
              ← Subgroup.zpowers_eq_closure, ← sup_assoc] at hz
            exact hproj ▸ hz
          (⟨fun i ↦ ⟨((Fin.init x0 i : L) : G), hmemK i⟩, hproj⟩,
            ⟨x0 (Fin.last n), hlast_eq⟩)
        left_inv := fun ⟨⟨y, _⟩, ⟨g, _⟩⟩ ↦ by
          ext i
          · simp [Fin.init_snoc]
          · simp [Fin.snoc_last]
        right_inv := fun ⟨⟨x, _⟩, _⟩ ↦ by
          apply Subtype.ext
          apply Subtype.ext
          ext j
          exact Fin.lastCases (by simp [Fin.snoc_last])
            (fun i ↦ by simp [Fin.snoc_castSucc, Fin.init]) j }

/-- At `(⊥, ⊤)`, the `n`-th convolution power `(singleGenCountElem G ^ n) ⊥ ⊤` equals Hall's
Eulerian generating-tuple number `(Group.eulerianRank G n : ℤ)`. -/
theorem singleGenCountElem_pow_bot_top {G : Type*} [Group G] [Finite G] (n : ℕ) :
    ((singleGenCountElem G) ^ n) ⊥ ⊤ = (PaperLib.Group.eulerianRank G n : ℤ) := by
  rw [singleGenCountElem_pow_apply_of_le n (bot_le : (⊥ : Subgroup G) ≤ ⊤),
    PaperLib.Group.eulerianRank_def, PaperLib.Group.eulerianCard_def]
  exact congr_arg Nat.cast (Nat.card_congr
    { toFun := fun x ↦ ⟨fun j ↦ (x.1 j : G), by simpa using x.2⟩
      invFun := fun y ↦ ⟨fun j ↦ ⟨y.1 j, Subgroup.mem_top _⟩, by simpa using y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl })

/-- The one-argument subgroup totient `φ(K) := φ(⊥, K)` for `K ≤ G`. -/
noncomputable def subgroupEulerPhi (G : Type*) [Group G] [Finite G] (K : Subgroup G) : ℤ :=
  subgroupTotientElem G ⊥ K

/-- Definitional unfolding of `subgroupEulerPhi`. -/
theorem subgroupEulerPhi_def (G : Type*) [Group G] [Finite G] (K : Subgroup G) :
    subgroupEulerPhi G K = subgroupTotientElem G ⊥ K := by rfl

/-- `subgroupEulerPhi G K` equals the number of single generators of `K`, i.e.
`singleGenCountElem G ⊥ K`. -/
theorem subgroupEulerPhi_eq_singleGenCountElem {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) :
    subgroupEulerPhi G K = singleGenCountElem G ⊥ K := by
  rw [subgroupEulerPhi_def, singleGenCountElem_eq_card_mul_subgroupTotientElem,
    Subgroup.card_bot, Nat.cast_one, one_mul]

/-- Explicit single-generator count formula `φ(K) = |{g ∈ G | ⟨g⟩ = K}|`. -/
theorem subgroupEulerPhi_eq_card_zpowers {G : Type*} [Group G] [Finite G] (K : Subgroup G) :
    subgroupEulerPhi G K = (Nat.card {g : G // Subgroup.zpowers g = K} : ℤ) := by
  rw [subgroupEulerPhi_eq_singleGenCountElem, singleGenCountElem_apply]
  congr 1
  exact Nat.card_congr
    { toFun := fun x ↦ ⟨x.1, by simpa using x.2.2⟩
      invFun := fun y ↦
        let g0 : G := y.1
        have hg0 : Subgroup.zpowers g0 = K := y.2
        ⟨g0, hg0 ▸ Subgroup.mem_zpowers g0, by simpa using hg0⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Group-order decomposition `|G| = ∑_{K ≤ G} φ(K)` over `subgroupFinset G`. -/
theorem card_eq_sum_subgroupEulerPhi (G : Type*) [Group G] [Finite G] :
    (Nat.card G : ℤ) = ∑ K ∈ subgroupFinset G, subgroupEulerPhi G K := by
  have h := card_eq_card_mul_sum_Icc_subgroupTotientElem (G := G) (bot_le : (⊥ : Subgroup G) ≤ ⊤)
  simpa [Subgroup.card_top, Subgroup.card_bot, subgroupFinset_def, subgroupEulerPhi_def] using h

/-- `Finset.Icc ⊥ ⊤` form of `card_eq_sum_subgroupEulerPhi`. -/
theorem card_eq_sum_Icc_bot_top_subgroupEulerPhi (G : Type*) [Group G] [Finite G] :
    (Nat.card G : ℤ) = ∑ K ∈ Finset.Icc (⊥ : Subgroup G) ⊤, subgroupEulerPhi G K := by
  rw [← subgroupFinset_def]
  exact card_eq_sum_subgroupEulerPhi G

private lemma zpowers_coe_eq_iff_orderOf_eq_card {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) (g : K) :
    (⊥ : Subgroup G) ⊔ Subgroup.zpowers (g : G) = K ↔ orderOf g = Nat.card K := by
  rw [bot_sup_eq]
  have hmap : Subgroup.map K.subtype (Subgroup.zpowers g) = Subgroup.zpowers (g : G) :=
    K.subtype.map_zpowers g
  have hrange : Subgroup.map K.subtype (⊤ : Subgroup K) = K := by
    rw [← MonoidHom.range_eq_map, K.range_subtype]
  have heq : (Subgroup.zpowers (g : G) = K) ↔ (Subgroup.zpowers g = ⊤) := by
    refine ⟨fun h ↦ Subgroup.map_injective K.subtype_injective ?_,
      fun h ↦ by rw [← hmap, h, hrange]⟩
    rw [hmap, h, hrange]
  rw [heq]
  exact ⟨fun htop ↦ by rw [← Nat.card_zpowers, htop, Subgroup.card_top],
    fun hord ↦ Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord])⟩

/-- For a cyclic subgroup `K ≤ G`, `subgroupEulerPhi G K` equals Euler's arithmetic totient
`((Nat.card K).totient : ℤ)`. -/
theorem subgroupEulerPhi_of_isCyclic {G : Type*} [Group G] [Finite G] {K : Subgroup G}
    (hK : IsCyclic K) :
    subgroupEulerPhi G K = ((Nat.card K).totient : ℤ) := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  rw [subgroupEulerPhi_eq_singleGenCountElem, singleGenCountElem_eq_card_subgroup]
  congr 1
  have htot := @IsCyclic.card_orderOf_eq_totient K _ hK _ (Fintype.card K) dvd_rfl
  simp only [Nat.card_eq_fintype_card]
  rw [← htot, ← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [← Nat.card_eq_fintype_card]
        exact (zpowers_coe_eq_iff_orderOf_eq_card K x.1).mp x.2⟩⟩
      invFun := fun y ↦ ⟨y.1, (zpowers_coe_eq_iff_orderOf_eq_card K y.1).mpr <| by
        rw [Nat.card_eq_fintype_card]
        exact (Finset.mem_filter.mp y.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- For a non-cyclic subgroup `K ≤ G`, `subgroupEulerPhi G K = 0`. -/
theorem subgroupEulerPhi_of_not_isCyclic {G : Type*} [Group G] [Finite G] {K : Subgroup G}
    (hK : ¬ IsCyclic K) :
    subgroupEulerPhi G K = 0 := by
  rw [subgroupEulerPhi_eq_singleGenCountElem, singleGenCountElem_eq_card_subgroup]
  have emp : IsEmpty {g : K // (⊥ : Subgroup G) ⊔ Subgroup.zpowers (g : G) = K} := by
    refine ⟨fun ⟨g, hg⟩ ↦ hK ⟨g, fun x ↦ ?_⟩⟩
    have hg' : Subgroup.zpowers (g : G) = K := by simpa using hg
    let x0 : G := x.1
    have hx0 : x0 ∈ K := x.2
    rw [← hg'] at hx0
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hx0
    exact ⟨m, Subtype.ext hm⟩
  exact Nat.cast_eq_zero.mpr (Nat.card_eq_zero.mpr (Or.inl emp))

/-- Every entry `subgroupTotientElem G H K` of the subgroup Euler totient element is
non-negative. -/
theorem subgroupTotientElem_nonneg {G : Type*} [Group G] [Finite G] (H K : Subgroup G) :
    0 ≤ subgroupTotientElem G H K := by
  have hpos : (0 : ℤ) < Nat.card H := Nat.cast_pos.mpr Nat.card_pos
  have hmul : 0 ≤ (Nat.card H : ℤ) * subgroupTotientElem G H K := by
    rw [← singleGenCountElem_eq_card_mul_subgroupTotientElem]
    exact Nat.cast_nonneg _
  exact nonneg_of_mul_nonneg_right hmul hpos

/-- Every entry `(subgroupTotientElem G ^ n) H L` of any convolution power `φ^n` is
non-negative. -/
theorem subgroupTotientElem_pow_nonneg {G : Type*} [Group G] [Finite G] (n : ℕ)
    (H L : Subgroup G) :
    0 ≤ ((subgroupTotientElem G) ^ n) H L := by
  induction n generalizing H with
  | zero =>
    rw [pow_zero, IncidenceAlgebra.one_apply]
    split_ifs <;> omega
  | succ n ih =>
    rw [pow_succ', IncidenceAlgebra.mul_apply]
    exact Finset.sum_nonneg fun K _ ↦ mul_nonneg (subgroupTotientElem_nonneg H K) (ih K)

private lemma int_mul_pos_iff_of_nonneg {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 < a * b ↔ 0 < a ∧ 0 < b :=
  ⟨fun h ↦ ⟨lt_of_le_of_ne ha fun h0 ↦ by simp [← h0] at h,
      lt_of_le_of_ne hb fun h0 ↦ by simp [← h0] at h⟩,
    fun ⟨h1, h2⟩ ↦ mul_pos h1 h2⟩

/-- For `H ≤ L`, `(subgroupTotientElem G ^ n) H L > 0` holds if and only if `L` can be generated
over `H` by `n` elements. -/
theorem subgroupTotientElem_pow_pos_iff {G : Type*} [Group G] [Finite G] (n : ℕ)
    {H L : Subgroup G} (hHL : H ≤ L) :
    0 < ((subgroupTotientElem G) ^ n) H L ↔
      ∃ x : Fin n → L, H ⊔ Subgroup.closure (Set.range (fun j ↦ (x j : G))) = L := by
  have hpos_iff : ∀ (m : ℕ) {A B : Subgroup G}, A ≤ B →
      (0 < ((subgroupTotientElem G) ^ m) A B ↔ 0 < ((singleGenCountElem G) ^ m) A B) := by
    intro m
    induction m with
    | zero =>
      intro A B _
      simp
    | succ m ih =>
      intro A B hAB
      rw [pow_succ', pow_succ', IncidenceAlgebra.mul_apply, IncidenceAlgebra.mul_apply]
      have hnn₁ : ∀ K ∈ Finset.Icc A B,
          0 ≤ subgroupTotientElem G A K * ((subgroupTotientElem G) ^ m) K B :=
        fun K _ ↦ mul_nonneg (subgroupTotientElem_nonneg A K) (subgroupTotientElem_pow_nonneg m K B)
      have hnn₂ : ∀ K ∈ Finset.Icc A B,
          0 ≤ singleGenCountElem G A K * ((singleGenCountElem G) ^ m) K B := fun K hK ↦ by
        rw [singleGenCountElem_apply,
          singleGenCountElem_pow_apply_of_le m (Finset.mem_Icc.mp hK).2]
        exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      rw [Finset.sum_pos_iff_of_nonneg hnn₁, Finset.sum_pos_iff_of_nonneg hnn₂]
      refine exists_congr fun K ↦ and_congr_right fun hK ↦ ?_
      obtain ⟨_, hKB⟩ := Finset.mem_Icc.mp hK
      have hcardA : (0 : ℤ) < Nat.card A := Nat.cast_pos.mpr Nat.card_pos
      rw [int_mul_pos_iff_of_nonneg (subgroupTotientElem_nonneg A K)
          (subgroupTotientElem_pow_nonneg m K B),
        int_mul_pos_iff_of_nonneg (by rw [singleGenCountElem_apply]; exact Nat.cast_nonneg _)
          (by rw [singleGenCountElem_pow_apply_of_le m hKB]; exact Nat.cast_nonneg _),
        singleGenCountElem_eq_card_mul_subgroupTotientElem, mul_pos_iff_of_pos_left hcardA,
        ih hKB]
  rw [hpos_iff n hHL, singleGenCountElem_pow_apply_of_le n hHL, Nat.cast_pos, Nat.card_pos_iff]
  exact ⟨fun ⟨⟨x, hx⟩, _⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨⟨⟨x, hx⟩⟩, inferInstance⟩⟩

/-- Minimal generator rank threshold at `(⊥, ⊤)`: `0 < (φ^n)(⊥, ⊤)` holds if and only if
`Group.rank G ≤ n`. -/
theorem subgroupTotientElem_pow_bot_top_pos_iff_rank_le {G : Type*} [Group G] [Finite G]
    (n : ℕ) :
    0 < ((subgroupTotientElem G) ^ n) ⊥ ⊤ ↔ Group.rank G ≤ n := by
  rw [subgroupTotientElem_pow_pos_iff n (bot_le : (⊥ : Subgroup G) ≤ ⊤),
    ← PaperLib.Group.eulerianRank_pos_iff_rank_le G n, PaperLib.Group.eulerianRank_def,
    PaperLib.Group.eulerianCard_def, Nat.card_pos_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨⟨⟨fun j ↦ (x j : G), by simpa using hx⟩⟩, inferInstance⟩,
    fun ⟨⟨y, hy⟩, _⟩ ↦ ⟨fun j ↦ ⟨y j, Subgroup.mem_top _⟩, by simpa using hy⟩⟩

/-- For `H ≤ L` in a finite group `G`, `L` is generated over `H` by `Nat.card L` elements (so the
set `{n : ℕ | 0 < (φ^n)(H, L)}` is nonempty and `sInf` is its genuine minimum). -/
theorem exists_natCard_tuple_sup_closure_eq_of_le {G : Type*} [Group G] [Finite G]
    {H L : Subgroup G} (hHL : H ≤ L) :
    ∃ x : Fin (Nat.card L) → L, H ⊔ Subgroup.closure (Set.range (fun j ↦ (x j : G))) = L := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  let e : L ≃ Fin (Nat.card L) := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm)
  refine ⟨e.symm, le_antisymm (sup_le hHL ?_) (le_trans (fun g hg ↦ ?_) le_sup_right)⟩
  · rw [Subgroup.closure_le, Set.range_subset_iff]
    exact fun j ↦ (e.symm j).2
  · refine Subgroup.subset_closure ⟨e ⟨g, hg⟩, ?_⟩
    simp

/-- At the least `n := sInf {n : ℕ | 0 < (φ^n)(H, L)}` (`H ≤ L`), `(φ^n)(H, L) > 0` holds. -/
theorem subgroupTotientElem_pow_sInf_pos {G : Type*} [Group G] [Finite G]
    {H L : Subgroup G} (hHL : H ≤ L) :
    0 < ((subgroupTotientElem G) ^
      (sInf {n : ℕ | 0 < ((subgroupTotientElem G) ^ n) H L})) H L := by
  have hne : {n : ℕ | 0 < ((subgroupTotientElem G) ^ n) H L}.Nonempty :=
    ⟨Nat.card L, (subgroupTotientElem_pow_pos_iff (Nat.card L) hHL).mpr
      (exists_natCard_tuple_sup_closure_eq_of_le hHL)⟩
  exact Nat.sInf_mem hne

/-- For every `m < sInf {n : ℕ | 0 < (φ^n)(H, L)}`, the non-negative entry `(φ^m)(H, L)` vanishes.
-/
theorem subgroupTotientElem_pow_eq_zero_of_lt_sInf {G : Type*} [Group G] [Finite G]
    {H L : Subgroup G} {m : ℕ}
    (hm : m < sInf {n : ℕ | 0 < ((subgroupTotientElem G) ^ n) H L}) :
    ((subgroupTotientElem G) ^ m) H L = 0 := by
  have hnot : ¬ 0 < ((subgroupTotientElem G) ^ m) H L := by
    intro hlt
    exact absurd (Nat.sInf_le hlt) (not_le.mpr hm)
  exact le_antisymm (not_lt.mp hnot) (subgroupTotientElem_pow_nonneg m H L)

/-- For `H ≤ L` in a finite group `G`, the least `n` with `0 < (φ^n)(H, L)` equals the minimal
number of generators of `L` over `H`. -/
theorem sInf_subgroupTotientElem_pow_pos_eq {G : Type*} [Group G] [Finite G]
    {H L : Subgroup G} (hHL : H ≤ L) :
    sInf {n : ℕ | 0 < ((subgroupTotientElem G) ^ n) H L} =
      sInf {n : ℕ | ∃ x : Fin n → L, H ⊔ Subgroup.closure (Set.range (fun j ↦ (x j : G))) = L} :=
  congrArg sInf (Set.ext fun n ↦ subgroupTotientElem_pow_pos_iff n hHL)

/-- At `(⊥, ⊤)`, the least `n` with `0 < (φ^n)(⊥, ⊤)` equals `Group.rank G`. -/
theorem sInf_subgroupTotientElem_pow_bot_top_pos_eq_rank (G : Type*) [Group G] [Finite G] :
    sInf {n : ℕ | 0 < ((subgroupTotientElem G) ^ n) ⊥ ⊤} = Group.rank G := by
  have hset : {n : ℕ | 0 < ((subgroupTotientElem G) ^ n) ⊥ ⊤} = {n : ℕ | Group.rank G ≤ n} :=
    Set.ext (subgroupTotientElem_pow_bot_top_pos_iff_rank_le (G := G))
  rw [hset]
  exact le_antisymm (Nat.sInf_le (Set.mem_ofPred.mpr le_rfl))
    (le_csInf ⟨Group.rank G, Set.mem_ofPred.mpr le_rfl⟩ fun _ hn ↦ hn)

end GeneratingTuplesAndCyclicPhi

end Papers.arxiv_1907_00513

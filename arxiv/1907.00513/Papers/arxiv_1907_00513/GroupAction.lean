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

public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import Mathlib.GroupTheory.GroupAction.Pointwise

/-!
# Wielandt Subset Action, Fixed-Point Formulas, and Element-Order Congruences

This module formalizes the Wielandt action of a group $G$ by left translation on the collection
`CardSubset G t` of subsets $T \subseteq G$ of cardinality $t$, the binomial coefficients
$b_m(d) = \binom{dm - 1}{d - 1}$ (`wielandtBinom`), subgroup and element fixed-point counts, the
element-order counting function $\chi_G(n)$ (`elementOrderCount`), and the resulting Burnside
orbit-counting congruence modulo $t$.

## Main declarations

- `Papers.arxiv_1907_00513.wielandtBinom`: the binomial coefficient
  $b_m(d) = \binom{dm - 1}{d - 1}$, together with `wielandtBinom_def`, `wielandtBinom_one_right`,
  `wielandtBinom_one_left`, `wielandtBinom_pos`, and `choose_mul_eq_wielandtBinom_mul`.
- `Papers.arxiv_1907_00513.CardSubset`: the type `{T : Set G // T.ncard = t}` of subsets of $G$
  of cardinality $t$, equipped with `SetLike`, `Finite`, and left-translation `MulAction G`.
- `Papers.arxiv_1907_00513.natCard_stabilizer_cardSubset_dvd`,
  `Papers.arxiv_1907_00513.index_stabilizer_cardSubset`,
  `Papers.arxiv_1907_00513.natCard_orbit_cardSubset`: stabilizer-order divisibility and
  orbit-size formulas for `CardSubset G t`.
- `Papers.arxiv_1907_00513.natCard_fixedPoints_cardSubset_of_not_dvd`,
  `Papers.arxiv_1907_00513.natCard_fixedPoints_cardSubset_eq_choose`,
  `Papers.arxiv_1907_00513.natCard_fixedPoints_cardSubset`,
  `Papers.arxiv_1907_00513.natCard_subtype_le_stabilizer_cardSubset_of_not_dvd`,
  `Papers.arxiv_1907_00513.natCard_subtype_le_stabilizer_cardSubset`: exact subgroup fixed-point
  counts on `CardSubset G t`.
- `Papers.arxiv_1907_00513.natCard_fixedBy_cardSubset_of_not_dvd`,
  `Papers.arxiv_1907_00513.natCard_fixedBy_cardSubset`,
  `Papers.arxiv_1907_00513.natCard_fixedBy_cardSubset_of_orderOf_eq_div`: exact element
  fixed-point counts on `CardSubset G t`.
- `Papers.arxiv_1907_00513.elementOrderCount`: the number $\chi_G(n)$ of elements of order $n$
  in $G$, together with isomorphism invariance, divisor-sum partition of $|G|$, and cyclic-group
  evaluation $\chi_G(d) = \varphi(d)$.
- `Papers.arxiv_1907_00513.natCard_orbits_cardSubset_mul_card`,
  `Papers.arxiv_1907_00513.natCard_orbits_cardSubset_mul`,
  `Papers.arxiv_1907_00513.sum_wielandtBinom_mul_elementOrderCount_modEq_zero`,
  `Papers.arxiv_1907_00513.dvd_sum_wielandtBinom_mul_elementOrderCount`,
  `Papers.arxiv_1907_00513.dvd_sum_elementOrderCount_mul_wielandtBinom`: Burnside orbit-count
  identities and divisibility modulo $t$.

## Source correspondence

All references are to `main.tex`:
- Section 2 (lines 72–78): `wielandtBinom`, `wielandtBinom_def`,
  `wielandtBinom_one_right`, `wielandtBinom_one_left`, `wielandtBinom_pos`,
  `choose_mul_eq_wielandtBinom_mul`.
- Section 2 (lines 80–96) and Section 5 (lines 291–314):
  `CardSubset`, `instSetLikeCardSubset`, `instFiniteCardSubset`, `natCard_cardSubset`,
  `instMulActionCardSubset`, `mem_fixedPoints_cardSubset_iff`, `mem_fixedBy_cardSubset_iff`,
  `natCard_dvd_of_le_stabilizer_cardSubset`, `natCard_stabilizer_cardSubset_dvd`,
  `index_eq_div_mul_of_dvd`, `index_stabilizer_cardSubset`, `natCard_orbit_cardSubset`,
  `natCard_fixedPoints_cardSubset_of_not_dvd`,
  `natCard_subtype_le_stabilizer_cardSubset_of_not_dvd`,
  `natCard_fixedPoints_cardSubset_eq_choose`, `natCard_fixedPoints_cardSubset`,
  `natCard_subtype_le_stabilizer_cardSubset`, `natCard_fixedBy_cardSubset_of_not_dvd`,
  `natCard_fixedBy_cardSubset`, `natCard_fixedBy_cardSubset_of_orderOf_eq_div`.
- Section 2 (lines 98–104): `elementOrderCount`, `elementOrderCount_def`,
  `elementOrderCount_zero`, `elementOrderCount_one`, `elementOrderCount_eq_zero_of_not_dvd`,
  `elementOrderCount_congr`, `sum_divisors_elementOrderCount`,
  `elementOrderCount_eq_totient_of_isCyclic`, `natCard_orbits_cardSubset_mul_card`,
  `natCard_orbits_cardSubset_mul`.
- Proposition 2.1 (lines 106–111):
  `sum_wielandtBinom_mul_elementOrderCount_modEq_zero`,
  `dvd_sum_wielandtBinom_mul_elementOrderCount`,
  `dvd_sum_elementOrderCount_mul_wielandtBinom`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_1907_00513

open scoped Pointwise

/-! ### 1. Wielandt Binomial Coefficients -/

section WielandtBinom

/-- The Wielandt binomial coefficient $b_m(d) = \binom{dm - 1}{d - 1}$. -/
def wielandtBinom (m d : ℕ) : ℕ :=
  (d * m - 1).choose (d - 1)

/-- Definitional formula for `wielandtBinom`. -/
theorem wielandtBinom_def (m d : ℕ) :
    wielandtBinom m d = (d * m - 1).choose (d - 1) :=
  rfl

/-- At $d = 1$, the Wielandt binomial coefficient equals $1$ for every $m \in \mathbb{N}$. -/
@[simp, grind =]
theorem wielandtBinom_one_right (m : ℕ) : wielandtBinom m 1 = 1 := by
  simp [wielandtBinom_def]

/-- At $m = 1$, the Wielandt binomial coefficient equals $1$ for every $d \in \mathbb{N}$. -/
@[simp, grind =]
theorem wielandtBinom_one_left (d : ℕ) : wielandtBinom 1 d = 1 := by
  rw [wielandtBinom_def, mul_one, Nat.choose_self]

/-- For positive $m$ and $d$, the Wielandt binomial coefficient $b_m(d)$ is strictly positive. -/
theorem wielandtBinom_pos {m d : ℕ} (hm : 0 < m) (hd : 0 < d) : 0 < wielandtBinom m d := by
  rw [wielandtBinom_def]
  apply Nat.choose_pos
  have hle : d ≤ d * m := Nat.le_mul_of_pos_right d hm
  omega

/-- Absorption identity $\binom{dm}{d} = \binom{dm - 1}{d - 1} \cdot m = b_m(d) \cdot m$ for
positive integers $m$ and $d$. -/
theorem choose_mul_eq_wielandtBinom_mul {m d : ℕ} (hm : 0 < m) (hd : 0 < d) :
    (d * m).choose d = wielandtBinom m d * m := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, (Nat.sub_add_cancel hd).symm⟩
  have hdm_pos : 0 < (k + 1) * m := Nat.mul_pos (Nat.succ_pos k) hm
  have hdm_succ : (k + 1) * m - 1 + 1 = (k + 1) * m := Nat.sub_add_cancel hdm_pos
  have habs := Nat.add_one_mul_choose_eq ((k + 1) * m - 1) k
  rw [hdm_succ] at habs
  rw [wielandtBinom_def, Nat.add_sub_cancel]
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k)
  calc
    ((k + 1) * m).choose (k + 1) * (k + 1)
      = (k + 1) * m * ((k + 1) * m - 1).choose k := habs.symm
    _ = ((k + 1) * m - 1).choose k * m * (k + 1) := by ring

end WielandtBinom

/-! ### 2. Fixed-Cardinality Subsets and the Wielandt Group Action -/

section CardSubset

/-- The type of subsets $T \subseteq \alpha$ having `Set.ncard` equal to $t$. -/
def CardSubset (α : Type*) (t : ℕ) : Type _ :=
  {T : Set α // T.ncard = t}

/-- Construct an element of `CardSubset α t` from a subset $s \subseteq \alpha$ and a proof of
`s.ncard = t`. -/
def CardSubset.mk {α : Type*} {t : ℕ} (s : Set α) (hs : s.ncard = t) : CardSubset α t :=
  ⟨s, hs⟩

/-- Coercion and membership from `CardSubset α t` to subsets of $\alpha$. -/
instance instSetLikeCardSubset (α : Type*) (t : ℕ) : SetLike (CardSubset α t) α :=
  ⟨Subtype.val, Subtype.val_injective⟩

/-- Extensionality for `CardSubset α t` via element membership. -/
@[ext]
theorem CardSubset.ext {α : Type*} {t : ℕ} {S T : CardSubset α t} (h : ∀ x, x ∈ S ↔ x ∈ T) :
    S = T :=
  SetLike.ext h

/-- The underlying set of any `T : CardSubset α t` has `Set.ncard` equal to $t$. -/
@[simp, grind =]
theorem CardSubset.ncard_coe {α : Type*} {t : ℕ} (T : CardSubset α t) :
    (T : Set α).ncard = t :=
  T.2

/-- Coercing `CardSubset.mk s hs` to `Set α` recovers $s$. -/
@[simp, grind =]
theorem CardSubset.coe_mk {α : Type*} {t : ℕ} (s : Set α) (hs : s.ncard = t) :
    (CardSubset.mk s hs : Set α) = s :=
  rfl

/-- Membership in `CardSubset.mk s hs` agrees with membership in $s$. -/
@[simp, grind =]
theorem CardSubset.mem_mk {α : Type*} {t : ℕ} {s : Set α} {hs : s.ncard = t} {x : α} :
    x ∈ CardSubset.mk s hs ↔ x ∈ s :=
  Iff.rfl

/-- Over a finite carrier $\alpha$, the type `CardSubset α t` of $t$-element subsets is finite. -/
instance instFiniteCardSubset (α : Type*) [Finite α] (t : ℕ) : Finite (CardSubset α t) :=
  Subtype.finite

/-- For a finite type $\alpha$, the number of $t$-element subsets of $\alpha$ is
$\binom{|\alpha|}{t}$. -/
theorem natCard_cardSubset (α : Type*) [Finite α] (t : ℕ) :
    Nat.card (CardSubset α t) = (Nat.card α).choose t := by
  classical
  let _ := Fintype.ofFinite α
  let e₁ : CardSubset α t ≃ {s : Finset α // s.card = t} :=
    { toFun := fun T ↦ ⟨(T : Set α).toFinset, by rw [← Set.ncard_eq_toFinset_card', T.ncard_coe]⟩
      invFun := fun s ↦ CardSubset.mk (s.1 : Set α) (by rw [Set.ncard_coe_finset, s.2])
      left_inv := fun T ↦ CardSubset.ext fun x ↦ Set.mem_toFinset
      right_inv := fun s ↦ Subtype.ext (Finset.ext fun x ↦ Set.mem_toFinset.trans Finset.mem_coe) }
  let e₂ : {s : Finset α // s.card = t} ≃ ↥(Finset.powersetCard t (Finset.univ : Finset α)) :=
    Equiv.subtypeEquivRight fun s ↦ by simp [Finset.mem_powersetCard]
  rw [Nat.card_congr (e₁.trans e₂), Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ]

/-- Left-translation action $g \cdot T = \{g x \mid x \in T\}$ of a group $G$ on its subsets of
cardinality $t$. -/
instance instMulActionCardSubset (G : Type*) [Group G] (t : ℕ) :
    MulAction G (CardSubset G t) where
  smul g T :=
    CardSubset.mk (g • (T : Set G)) <| by
      rw [← Set.image_smul, Set.ncard_image_of_injective _ (MulAction.injective g), T.ncard_coe]
  one_smul T := CardSubset.ext fun x ↦ by
    change x ∈ (1 : G) • (T : Set G) ↔ x ∈ (T : Set G)
    rw [one_smul]
  mul_smul g₁ g₂ T := CardSubset.ext fun x ↦ by
    change x ∈ (g₁ * g₂) • (T : Set G) ↔ x ∈ g₁ • (g₂ • (T : Set G))
    rw [mul_smul]

/-- Coercion of `g • T` to `Set G` is pointwise left translation `g • (T : Set G)`. -/
@[simp, grind =]
theorem CardSubset.coe_smul {G : Type*} [Group G] {t : ℕ} (g : G) (T : CardSubset G t) :
    ((g • T : CardSubset G t) : Set G) = g • (T : Set G) :=
  rfl

/-- Membership characterization for `g • T` in `CardSubset G t`. -/
@[simp, grind =]
theorem CardSubset.mem_smul_iff {G : Type*} [Group G] {t : ℕ} {g x : G} {T : CardSubset G t} :
    x ∈ g • T ↔ g⁻¹ * x ∈ T := by
  change x ∈ ((g • T : CardSubset G t) : Set G) ↔ g⁻¹ * x ∈ (T : Set G)
  rw [CardSubset.coe_smul, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul]

/-- Left multiplication by $g$ preserves membership under the action on `CardSubset G t`. -/
@[grind =]
theorem CardSubset.mul_mem_smul_iff {G : Type*} [Group G] {t : ℕ} (g x : G)
    (T : CardSubset G t) :
    g * x ∈ g • T ↔ x ∈ T := by
  rw [CardSubset.mem_smul_iff, inv_mul_cancel_left]

end CardSubset

/-! ### 3. Subgroup and Element Fixed-Point Counts -/

section FixedPoints

/-- Bijection between the preimage of a set $U$ of right cosets of $H$ in $G$ and $H \times U$. -/
private noncomputable def preimageRightRelEquiv {G : Type*} [Group G] (H : Subgroup G)
    (U : Set (Quotient (QuotientGroup.rightRel H))) :
    Quotient.mk (QuotientGroup.rightRel H) ⁻¹' U ≃ H × U where
  toFun x :=
    ⟨⟨x.1 * (Quotient.out (Quotient.mk (QuotientGroup.rightRel H) x.1))⁻¹,
        QuotientGroup.rightRel_apply.mp
          (Quotient.exact (Quotient.out_eq (Quotient.mk (QuotientGroup.rightRel H) x.1)))⟩,
      ⟨Quotient.mk (QuotientGroup.rightRel H) x.1, x.2⟩⟩
  invFun p :=
    ⟨(p.1 : G) * Quotient.out p.2.1, by
      have hrel : (QuotientGroup.rightRel H) (Quotient.out p.2.1)
          ((p.1 : G) * Quotient.out p.2.1) := by
        rw [QuotientGroup.rightRel_apply, mul_inv_cancel_right]
        exact p.1.2
      change Quotient.mk (QuotientGroup.rightRel H) ((p.1 : G) * Quotient.out p.2.1) ∈ U
      rw [← Quotient.sound hrel, Quotient.out_eq]
      exact p.2.2⟩
  left_inv x := Subtype.ext (inv_mul_cancel_right x.1 (Quotient.out _))
  right_inv p := by
    have hrel : (QuotientGroup.rightRel H) (Quotient.out p.2.1)
        ((p.1 : G) * Quotient.out p.2.1) := by
      rw [QuotientGroup.rightRel_apply, mul_inv_cancel_right]
      exact p.1.2
    have hmk : Quotient.mk (QuotientGroup.rightRel H) ((p.1 : G) * Quotient.out p.2.1) = p.2.1 :=
      (Quotient.sound hrel).symm.trans (Quotient.out_eq p.2.1)
    ext
    · simp only [hmk, mul_inv_cancel_right]
    · exact hmk

private lemma ncard_preimage_rightRel {G : Type*} [Group G] [Finite G] (H : Subgroup G)
    (U : Set (Quotient (QuotientGroup.rightRel H))) :
    (Quotient.mk (QuotientGroup.rightRel H) ⁻¹' U).ncard = Nat.card H * U.ncard := by
  let _ : Finite (Quotient (QuotientGroup.rightRel H)) := Quotient.finite (QuotientGroup.rightRel H)
  rw [← Nat.card_coe_set_eq, Nat.card_congr (preimageRightRelEquiv H U), Nat.card_prod,
    Nat.card_coe_set_eq]

private lemma forall_smul_eq_iff_preimage_image_rightRel {G : Type*} [Group G] (H : Subgroup G)
    (S : Set G) :
    (∀ h : H, (h : G) • S = S) ↔
      Quotient.mk (QuotientGroup.rightRel H) ⁻¹'
        (Quotient.mk (QuotientGroup.rightRel H) '' S) = S := by
  let π : G → Quotient (QuotientGroup.rightRel H) := Quotient.mk (QuotientGroup.rightRel H)
  constructor
  · intro hS
    refine Set.Subset.antisymm (fun y hy ↦ ?_) (Set.subset_preimage_image π S)
    rcases hy with ⟨x, hx, hxy⟩
    have hmem : y * x⁻¹ ∈ H := QuotientGroup.rightRel_apply.mp (Quotient.exact hxy)
    have hy' : y = (⟨y * x⁻¹, hmem⟩ : H) • x := by
      change y = y * x⁻¹ * x
      rw [inv_mul_cancel_right]
    rw [hy', ← hS ⟨y * x⁻¹, hmem⟩]
    exact Set.smul_mem_smul_set hx
  · intro hpre h
    have hmul : ∀ (k : H) {x : G}, x ∈ S → (k : G) * x ∈ S := by
      intro k x hx
      rw [← hpre]
      refine ⟨x, hx, Quotient.sound ?_⟩
      change (QuotientGroup.rightRel H) x ((k : G) * x)
      rw [QuotientGroup.rightRel_apply, mul_inv_cancel_right]
      exact k.2
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hmul h hx
    · intro hy
      refine ⟨(h⁻¹ : H) * y, hmul h⁻¹ hy, ?_⟩
      change (h : G) * ((h : G)⁻¹ * y) = y
      exact mul_inv_cancel_left (h : G) y

/-- A subset $T \in \mathrm{CardSubset}(G, t)$ is fixed by a subgroup $H \le G$ if and only if $H$
is contained in the stabilizer of $T$. -/
theorem mem_fixedPoints_cardSubset_iff {G : Type*} [Group G] {t : ℕ} {H : Subgroup G}
    {T : CardSubset G t} :
    T ∈ MulAction.fixedPoints H (CardSubset G t) ↔ H ≤ MulAction.stabilizer G T := by
  constructor
  · intro hT g hg
    exact hT ⟨g, hg⟩
  · intro hle h
    exact hle h.2

/-- A subset $T \in \mathrm{CardSubset}(G, t)$ is fixed by $g \in G$ if and only if the cyclic
subgroup $\langle g \rangle$ is contained in the stabilizer of $T$. -/
theorem mem_fixedBy_cardSubset_iff {G : Type*} [Group G] {t : ℕ} {g : G} {T : CardSubset G t} :
    T ∈ MulAction.fixedBy (CardSubset G t) g ↔ Subgroup.zpowers g ≤ MulAction.stabilizer G T := by
  rw [MulAction.mem_fixedBy, Subgroup.zpowers_le, MulAction.mem_stabilizer_iff]

/-- In a finite group $G$, if a subgroup $H \le G$ stabilizes $T \in \mathrm{CardSubset}(G, t)$,
then $|H|$ divides $t$. -/
theorem natCard_dvd_of_le_stabilizer_cardSubset {G : Type*} [Group G] [Finite G] {t : ℕ}
    {H : Subgroup G} {T : CardSubset G t} (hH : H ≤ MulAction.stabilizer G T) :
    Nat.card H ∣ t := by
  have hsmul : ∀ h : H, (h : G) • (T : Set G) = (T : Set G) := fun h ↦ by
    simpa only [CardSubset.coe_smul] using congrArg SetLike.coe (hH h.2)
  have hpre := (forall_smul_eq_iff_preimage_image_rightRel H (T : Set G)).mp hsmul
  refine ⟨(Quotient.mk (QuotientGroup.rightRel H) '' (T : Set G)).ncard, ?_⟩
  rw [← ncard_preimage_rightRel H, hpre, T.ncard_coe]

/-- In a finite group $G$, the order of the stabilizer $G_T$ of any
$T \in \mathrm{CardSubset}(G, t)$ divides $t$. -/
theorem natCard_stabilizer_cardSubset_dvd {G : Type*} [Group G] [Finite G] {t : ℕ}
    (T : CardSubset G t) :
    Nat.card (MulAction.stabilizer G T) ∣ t :=
  natCard_dvd_of_le_stabilizer_cardSubset le_rfl

/-- If $|G| = t \cdot m$ with $t, m > 0$ and $H \le G$ satisfies $|H| \mid t$, then
$[G : H] = (t / |H|) \cdot m$. -/
theorem index_eq_div_mul_of_dvd {G : Type*} [Group G] {m t : ℕ} (hm : 0 < m) (ht : 0 < t)
    (hG : Nat.card G = t * m) {H : Subgroup G} (hdvd : Nat.card H ∣ t) :
    H.index = t / Nat.card H * m := by
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ (Nat.mul_pos ht hm).ne')
  have hHpos : 0 < Nat.card H := Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_right hHpos
  rw [H.index_mul_card, hG]
  calc
    t * m = t / Nat.card H * Nat.card H * m := by rw [Nat.div_mul_cancel hdvd]
    _ = t / Nat.card H * m * Nat.card H := by ring

/-- If $|G| = t \cdot m$ with $t, m > 0$, the stabilizer $G_T$ of $T \in \mathrm{CardSubset}(G, t)$
has index $(t / |G_T|) \cdot m$ in $G$. -/
theorem index_stabilizer_cardSubset {G : Type*} [Group G] {m t : ℕ} (hm : 0 < m) (ht : 0 < t)
    (hG : Nat.card G = t * m) (T : CardSubset G t) :
    (MulAction.stabilizer G T).index = t / Nat.card (MulAction.stabilizer G T) * m := by
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ (Nat.mul_pos ht hm).ne')
  exact index_eq_div_mul_of_dvd hm ht hG (natCard_stabilizer_cardSubset_dvd T)

/-- If $|G| = t \cdot m$ with $t, m > 0$, the orbit of $T \in \mathrm{CardSubset}(G, t)$ under $G$
has cardinality $(t / |G_T|) \cdot m$. -/
theorem natCard_orbit_cardSubset {G : Type*} [Group G] {m t : ℕ} (hm : 0 < m) (ht : 0 < t)
    (hG : Nat.card G = t * m) (T : CardSubset G t) :
    Nat.card (MulAction.orbit G T) = t / Nat.card (MulAction.stabilizer G T) * m := by
  rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G T), ← Subgroup.index,
    index_stabilizer_cardSubset hm ht hG T]

/-- If $|H| \nmid t$ in a finite group $G$, then $H$ has no fixed points in `CardSubset G t`. -/
theorem natCard_fixedPoints_cardSubset_of_not_dvd {G : Type*} [Group G] [Finite G] {t : ℕ}
    {H : Subgroup G} (hndvd : ¬ Nat.card H ∣ t) :
    Nat.card (MulAction.fixedPoints H (CardSubset G t)) = 0 := by
  have hemp : IsEmpty (MulAction.fixedPoints H (CardSubset G t)) :=
    ⟨fun ⟨T, hT⟩ ↦ hndvd (natCard_dvd_of_le_stabilizer_cardSubset
      (mem_fixedPoints_cardSubset_iff.mp hT))⟩
  exact Nat.card_of_isEmpty

/-- If $|H| \nmid t$ in a finite group $G$, no subset $T \in \mathrm{CardSubset}(G, t)$ satisfies
$H \le G_T$. -/
theorem natCard_subtype_le_stabilizer_cardSubset_of_not_dvd {G : Type*} [Group G] [Finite G]
    {t : ℕ} {H : Subgroup G} (hndvd : ¬ Nat.card H ∣ t) :
    Nat.card {T : CardSubset G t // H ≤ MulAction.stabilizer G T} = 0 := by
  have hemp : IsEmpty {T : CardSubset G t // H ≤ MulAction.stabilizer G T} :=
    ⟨fun ⟨T, hT⟩ ↦ hndvd (natCard_dvd_of_le_stabilizer_cardSubset hT)⟩
  exact Nat.card_of_isEmpty

/-- Bijection between $H$-fixed subsets of $G$ of cardinality $t$ (when $|H| \mid t$) and subsets
of the right-coset space $H \backslash G$ of cardinality $t / |H|$. -/
private noncomputable def fixedPointsCardSubsetEquiv {G : Type*} [Group G] [Finite G] {t : ℕ}
    {H : Subgroup G} (hdvd : Nat.card H ∣ t) :
    MulAction.fixedPoints H (CardSubset G t) ≃
      CardSubset (Quotient (QuotientGroup.rightRel H)) (t / Nat.card H) := by
  let π : G → Quotient (QuotientGroup.rightRel H) := Quotient.mk (QuotientGroup.rightRel H)
  have hHpos : 0 < Nat.card H := Nat.card_pos
  refine
    { toFun := fun ⟨T, hT⟩ ↦
        CardSubset.mk (π '' (T : Set G)) <| by
          have hsmul : ∀ h : H, (h : G) • (T : Set G) = (T : Set G) := fun h ↦ by
            have hh : (h : G) • T = T := by
              rw [← Subgroup.smul_def]
              exact hT h
            simpa only [CardSubset.coe_smul] using congrArg SetLike.coe hh
          have hpre := (forall_smul_eq_iff_preimage_image_rightRel H (T : Set G)).mp hsmul
          apply Nat.eq_of_mul_eq_mul_left hHpos
          rw [← ncard_preimage_rightRel H, hpre, T.ncard_coe, Nat.mul_div_cancel' hdvd]
      invFun := fun U ↦
        ⟨CardSubset.mk (π ⁻¹' (U : Set (Quotient (QuotientGroup.rightRel H))))
            (by rw [ncard_preimage_rightRel H, U.ncard_coe, Nat.mul_div_cancel' hdvd]),
          by
            rw [mem_fixedPoints_cardSubset_iff]
            intro g hg
            apply CardSubset.ext
            intro x
            change x ∈ g • (π ⁻¹' (U : Set _)) ↔ x ∈ π ⁻¹' (U : Set _)
            have hsmul := (forall_smul_eq_iff_preimage_image_rightRel H
              (π ⁻¹' (U : Set _))).mpr
              (by rw [Set.image_preimage_eq _ Quotient.mk_surjective]) ⟨g, hg⟩
            rw [hsmul]⟩
      left_inv := fun ⟨T, hT⟩ ↦ by
        apply Subtype.ext
        apply CardSubset.ext
        intro x
        have hsmul : ∀ h : H, (h : G) • (T : Set G) = (T : Set G) := fun h ↦ by
          have hh : (h : G) • T = T := by
            rw [← Subgroup.smul_def]
            exact hT h
          simpa only [CardSubset.coe_smul] using congrArg SetLike.coe hh
        have hpre := (forall_smul_eq_iff_preimage_image_rightRel H (T : Set G)).mp hsmul
        change x ∈ π ⁻¹' (π '' (T : Set G)) ↔ x ∈ (T : Set G)
        rw [hpre]
      right_inv := fun U ↦ by
        apply CardSubset.ext
        intro q
        change q ∈ π '' (π ⁻¹' (U : Set _)) ↔ q ∈ (U : Set _)
        rw [Set.image_preimage_eq _ Quotient.mk_surjective] }

/-- In any finite group $G$, if $H \le G$ satisfies $|H| \mid t$, then the number of $H$-fixed
points in `CardSubset G t` equals $\binom{[G : H]}{t / |H|}$. -/
theorem natCard_fixedPoints_cardSubset_eq_choose {G : Type*} [Group G] [Finite G] {t : ℕ}
    {H : Subgroup G} (hdvd : Nat.card H ∣ t) :
    Nat.card (MulAction.fixedPoints H (CardSubset G t)) = H.index.choose (t / Nat.card H) := by
  let _ : Finite (Quotient (QuotientGroup.rightRel H)) := Quotient.finite (QuotientGroup.rightRel H)
  rw [Nat.card_congr (fixedPointsCardSubsetEquiv hdvd), natCard_cardSubset,
    Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel H), Subgroup.index]

/-- If $|G| = t \cdot m$ with $t, m > 0$ and $H \le G$ satisfies $|H| \mid t$, then $H$ has
$b_m(t / |H|) \cdot m$ fixed points in `CardSubset G t`. -/
theorem natCard_fixedPoints_cardSubset {G : Type*} [Group G] {m t : ℕ} (hm : 0 < m) (ht : 0 < t)
    (hG : Nat.card G = t * m) {H : Subgroup G} (hdvd : Nat.card H ∣ t) :
    Nat.card (MulAction.fixedPoints H (CardSubset G t)) =
      wielandtBinom m (t / Nat.card H) * m := by
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ (Nat.mul_pos ht hm).ne')
  have hd_pos : 0 < t / Nat.card H := by
    rcases hdvd with ⟨d, hd⟩
    have hHpos : 0 < Nat.card H := Nat.card_pos
    have hd' : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero] at hd
      exact ht.ne' hd
    rw [hd, Nat.mul_div_cancel_left d hHpos]
    exact hd'
  rw [natCard_fixedPoints_cardSubset_eq_choose hdvd, index_eq_div_mul_of_dvd hm ht hG hdvd,
    choose_mul_eq_wielandtBinom_mul hm hd_pos]

/-- If $|G| = t \cdot m$ with $t, m > 0$ and $H \le G$ satisfies $|H| \mid t$, then the number of
$T \in \mathrm{CardSubset}(G, t)$ with $H \le G_T$ equals $b_m(t / |H|) \cdot m$. -/
theorem natCard_subtype_le_stabilizer_cardSubset {G : Type*} [Group G] {m t : ℕ} (hm : 0 < m)
    (ht : 0 < t) (hG : Nat.card G = t * m) {H : Subgroup G} (hdvd : Nat.card H ∣ t) :
    Nat.card {T : CardSubset G t // H ≤ MulAction.stabilizer G T} =
      wielandtBinom m (t / Nat.card H) * m := by
  rw [← natCard_fixedPoints_cardSubset hm ht hG hdvd]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun T ↦ mem_fixedPoints_cardSubset_iff.symm)

/-- In a finite group $G$, if $\mathrm{ord}(g) \nmid t$, then $g$ has no fixed points in
`CardSubset G t`. -/
theorem natCard_fixedBy_cardSubset_of_not_dvd {G : Type*} [Group G] [Finite G] {t : ℕ} {g : G}
    (hndvd : ¬ orderOf g ∣ t) :
    Nat.card (MulAction.fixedBy (CardSubset G t) g) = 0 := by
  have hndvd' : ¬ Nat.card (Subgroup.zpowers g) ∣ t := by rwa [Nat.card_zpowers]
  rw [← natCard_subtype_le_stabilizer_cardSubset_of_not_dvd hndvd']
  exact Nat.card_congr (Equiv.subtypeEquivRight fun T ↦ mem_fixedBy_cardSubset_iff)

/-- If $|G| = t \cdot m$ with $t, m > 0$ and $\mathrm{ord}(g) \mid t$, then $g$ fixes
$b_m(t / \mathrm{ord}(g)) \cdot m$ subsets in `CardSubset G t`. -/
theorem natCard_fixedBy_cardSubset {G : Type*} [Group G] {m t : ℕ} (hm : 0 < m) (ht : 0 < t)
    (hG : Nat.card G = t * m) {g : G} (hdvd : orderOf g ∣ t) :
    Nat.card (MulAction.fixedBy (CardSubset G t) g) =
      wielandtBinom m (t / orderOf g) * m := by
  have hdvd' : Nat.card (Subgroup.zpowers g) ∣ t := by rwa [Nat.card_zpowers]
  have heq : Nat.card (MulAction.fixedBy (CardSubset G t) g) =
      Nat.card {T : CardSubset G t // Subgroup.zpowers g ≤ MulAction.stabilizer G T} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun T ↦ mem_fixedBy_cardSubset_iff)
  rw [heq, natCard_subtype_le_stabilizer_cardSubset hm ht hG hdvd', Nat.card_zpowers]

/-- If $|G| = t \cdot m$ with $t, m > 0$, $d \mid t$, and $\mathrm{ord}(g) = t / d$, then $g$ fixes
$b_m(d) \cdot m$ subsets in `CardSubset G t`. -/
theorem natCard_fixedBy_cardSubset_of_orderOf_eq_div {G : Type*} [Group G] {m t d : ℕ}
    (hm : 0 < m) (ht : 0 < t) (hG : Nat.card G = t * m) {g : G} (hd : d ∣ t)
    (hg : orderOf g = t / d) :
    Nat.card (MulAction.fixedBy (CardSubset G t) g) = wielandtBinom m d * m := by
  have hdvd : orderOf g ∣ t := hg ▸ Nat.div_dvd_of_dvd hd
  rw [natCard_fixedBy_cardSubset hm ht hG hdvd, hg, Nat.div_div_self hd ht.ne']

end FixedPoints

/-! ### 4. Element-Order Counting Function $\chi_G(n)$ -/

section ElementOrderCount

/-- The number $\chi_G(n)$ of elements in a group $G$ whose order equals $n$. -/
noncomputable def elementOrderCount (G : Type*) [Group G] (n : ℕ) : ℕ :=
  Nat.card {g : G // orderOf g = n}

/-- Definitional formula for `elementOrderCount`. -/
theorem elementOrderCount_def (G : Type*) [Group G] (n : ℕ) :
    elementOrderCount G n = Nat.card {g : G // orderOf g = n} :=
  rfl

/-- In a finite group $G$, every element has positive order, so $\chi_G(0) = 0$. -/
@[simp, grind =]
theorem elementOrderCount_zero (G : Type*) [Group G] [Finite G] :
    elementOrderCount G 0 = 0 := by
  rw [elementOrderCount_def]
  have hemp : IsEmpty {g : G // orderOf g = 0} := ⟨fun ⟨g, hg⟩ ↦ (orderOf_pos g).ne' hg⟩
  exact Nat.card_of_isEmpty

/-- Every group $G$ has a unique element of order $1$, namely the identity, so $\chi_G(1) = 1$. -/
@[simp, grind =]
theorem elementOrderCount_one (G : Type*) [Group G] :
    elementOrderCount G 1 = 1 := by
  rw [elementOrderCount_def]
  let _ : Unique {g : G // orderOf g = 1} :=
    { default := ⟨1, orderOf_one⟩
      uniq := fun ⟨g, hg⟩ ↦ Subtype.ext (orderOf_eq_one_iff.mp hg) }
  exact Nat.card_unique

/-- In any group $G$, $\chi_G(n) = 0$ whenever $n \nmid \mathrm{Nat.card}(G)$ (in particular, in any
finite group when $n \nmid |G|$). -/
theorem elementOrderCount_eq_zero_of_not_dvd {G : Type*} [Group G] {n : ℕ}
    (hndvd : ¬ n ∣ Nat.card G) :
    elementOrderCount G n = 0 := by
  rw [elementOrderCount_def]
  have hemp : IsEmpty {g : G // orderOf g = n} :=
    ⟨fun ⟨g, hg⟩ ↦ hndvd (hg ▸ orderOf_dvd_natCard g)⟩
  exact Nat.card_of_isEmpty

/-- Isomorphic groups have identical element-order counts $\chi_G(n) = \chi_{G'}(n)$. -/
theorem elementOrderCount_congr {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') (n : ℕ) :
    elementOrderCount G n = elementOrderCount G' n := by
  rw [elementOrderCount_def, elementOrderCount_def]
  exact Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun g ↦ by
    change orderOf g = n ↔ orderOf (e g) = n
    rw [e.orderOf_eq])

private lemma elementOrderCount_eq_card_filter (G : Type*) [Group G] [Fintype G]
    [DecidableEq ℕ] (n : ℕ) :
    elementOrderCount G n = (Finset.univ.filter fun g : G ↦ orderOf g = n).card := by
  rw [elementOrderCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- In a finite group $G$, the element-order counts over the divisors of $|G|$ sum to $|G|$. -/
theorem sum_divisors_elementOrderCount (G : Type*) [Group G] [Finite G] :
    ∑ d ∈ (Nat.card G).divisors, elementOrderCount G d = Nat.card G := by
  classical
  let _ := Fintype.ofFinite G
  have hpos : 0 < Nat.card G := Nat.card_pos
  simp_rw [elementOrderCount_eq_card_filter]
  have hpart := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset G))
    (t := (Nat.card G).divisors) (f := orderOf)
    (fun g _ ↦ Nat.mem_divisors.mpr ⟨orderOf_dvd_natCard g, hpos.ne'⟩)
  simpa only [Finset.card_univ, Nat.card_eq_fintype_card] using hpart.symm

/-- In a finite cyclic group $G$, for every divisor $d \mid |G|$, the number of elements of order
$d$ equals Euler's totient $\varphi(d)$. -/
theorem elementOrderCount_eq_totient_of_isCyclic {G : Type*} [Group G] [IsCyclic G] [Finite G]
    {d : ℕ} (hd : d ∣ Nat.card G) :
    elementOrderCount G d = d.totient := by
  classical
  let _ := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at hd
  rw [elementOrderCount_eq_card_filter]
  exact IsCyclic.card_orderOf_eq_totient hd

end ElementOrderCount

/-! ### 5. Burnside Orbit-Counting Identity and Congruence Modulo $t$ -/

section BurnsideCongruence

/-- Burnside's lemma applied to `CardSubset G t` when $|G| = t \cdot m$ ($t, m > 0$): the orbit
count multiplied by $t \cdot m$ equals $\sum_{d \mid t} b_m(d) \cdot m \cdot \chi_G(t / d)$. -/
theorem natCard_orbits_cardSubset_mul_card {G : Type*} [Group G] {m t : ℕ} (hm : 0 < m)
    (ht : 0 < t) (hG : Nat.card G = t * m) :
    Nat.card (MulAction.orbitRel.Quotient G (CardSubset G t)) * (t * m) =
      ∑ d ∈ t.divisors, wielandtBinom m d * m * elementOrderCount G (t / d) := by
  have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ (Nat.mul_pos ht hm).ne')
  classical
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (CardSubset G t)
  let _ := Fintype.ofFinite (MulAction.orbitRel.Quotient G (CardSubset G t))
  have hburn :
      ∑ g : G, Nat.card (MulAction.fixedBy (CardSubset G t) g) =
        Nat.card (MulAction.orbitRel.Quotient G (CardSubset G t)) * (t * m) := by
    rw [← hG]
    simpa only [← Nat.card_eq_fintype_card] using
      MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (CardSubset G t)
  rw [← hburn]
  have hfilter :
      ∑ g : G, Nat.card (MulAction.fixedBy (CardSubset G t) g) =
        ∑ g ∈ Finset.univ.filter (fun x : G ↦ orderOf x ∈ t.divisors),
          Nat.card (MulAction.fixedBy (CardSubset G t) g) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    split_ifs with hg
    · rfl
    · have hndvd : ¬ orderOf g ∣ t := fun hdvd ↦ hg (Nat.mem_divisors.mpr ⟨hdvd, ht.ne'⟩)
      exact natCard_fixedBy_cardSubset_of_not_dvd hndvd
  rw [hfilter, ← Finset.sum_fiberwise_of_maps_to (t := t.divisors) (g := orderOf)
    (fun g hg ↦ (Finset.mem_filter.mp hg).2)]
  have hfib :
      (∑ k ∈ t.divisors,
          ∑ g ∈ (Finset.univ.filter fun x : G ↦ orderOf x ∈ t.divisors).filter
              (fun g ↦ orderOf g = k),
            Nat.card (MulAction.fixedBy (CardSubset G t) g)) =
        ∑ k ∈ t.divisors, wielandtBinom m (t / k) * m * elementOrderCount G k := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_dvd : k ∣ t := Nat.dvd_of_mem_divisors hk
    have hset :
        (Finset.univ.filter fun x : G ↦ orderOf x ∈ t.divisors).filter (fun g ↦ orderOf g = k) =
          Finset.univ.filter (fun g : G ↦ orderOf g = k) := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hgk
      rwa [hgk]
    rw [hset]
    have hconst :
        (∑ g ∈ Finset.univ.filter (fun g : G ↦ orderOf g = k),
            Nat.card (MulAction.fixedBy (CardSubset G t) g)) =
          ∑ _g ∈ Finset.univ.filter (fun g : G ↦ orderOf g = k),
            (wielandtBinom m (t / k) * m) := by
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      have hgk : orderOf g = k := (Finset.mem_filter.mp hg).2
      rw [natCard_fixedBy_cardSubset hm ht hG (hgk ▸ hk_dvd), hgk]
    rw [hconst, Finset.sum_const, smul_eq_mul, ← elementOrderCount_eq_card_filter, mul_comm]
  rw [hfib, ← Nat.sum_div_divisors t (fun k ↦ wielandtBinom m (t / k) * m * elementOrderCount G k)]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) ht.ne']

/-- Cancelling $m > 0$ from the Burnside identity yields
$|\mathrm{CardSubset}(G, t) / G| \cdot t = \sum_{d \mid t} b_m(d) \, \chi_G(t / d)$. -/
theorem natCard_orbits_cardSubset_mul {G : Type*} [Group G] {m t : ℕ} (hm : 0 < m) (ht : 0 < t)
    (hG : Nat.card G = t * m) :
    Nat.card (MulAction.orbitRel.Quotient G (CardSubset G t)) * t =
      ∑ d ∈ t.divisors, wielandtBinom m d * elementOrderCount G (t / d) := by
  apply Nat.eq_of_mul_eq_mul_right hm
  rw [mul_assoc, natCard_orbits_cardSubset_mul_card hm ht hG, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  ring

/-- For positive integers $m$ and $t$ and a group $G$ of order $t \cdot m$,
$\sum_{d \mid t} b_m(d) \, \chi_G(t / d) \equiv 0 \pmod{t}$. -/
theorem sum_wielandtBinom_mul_elementOrderCount_modEq_zero {G : Type*} [Group G] {m t : ℕ}
    (hm : 0 < m) (ht : 0 < t) (hG : Nat.card G = t * m) :
    (∑ d ∈ t.divisors, wielandtBinom m d * elementOrderCount G (t / d)) ≡ 0 [MOD t] := by
  rw [← natCard_orbits_cardSubset_mul hm ht hG, Nat.modEq_zero_iff_dvd]
  exact dvd_mul_left t _

/-- Divisibility form of the Wielandt subset-action congruence: if $m, t > 0$ and $|G| = t \cdot m$,
then $t \mid \sum_{d \mid t} b_m(d) \, \chi_G(t / d)$. -/
theorem dvd_sum_wielandtBinom_mul_elementOrderCount {G : Type*} [Group G] {m t : ℕ} (hm : 0 < m)
    (ht : 0 < t) (hG : Nat.card G = t * m) :
    t ∣ ∑ d ∈ t.divisors, wielandtBinom m d * elementOrderCount G (t / d) :=
  Nat.modEq_zero_iff_dvd.mp (sum_wielandtBinom_mul_elementOrderCount_modEq_zero hm ht hG)

/-- Reindexed divisibility form: if $m, t > 0$ and $|G| = t \cdot m$, then
$t \mid \sum_{d \mid t} \chi_G(d) \, b_m(t / d)$. -/
theorem dvd_sum_elementOrderCount_mul_wielandtBinom {G : Type*} [Group G] {m t : ℕ} (hm : 0 < m)
    (ht : 0 < t) (hG : Nat.card G = t * m) :
    t ∣ ∑ d ∈ t.divisors, elementOrderCount G d * wielandtBinom m (t / d) := by
  rw [← Nat.sum_div_divisors t (fun d ↦ elementOrderCount G d * wielandtBinom m (t / d))]
  have heq :
      (∑ d ∈ t.divisors, elementOrderCount G (t / d) * wielandtBinom m (t / (t / d))) =
        ∑ d ∈ t.divisors, wielandtBinom m d * elementOrderCount G (t / d) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hd) ht.ne', mul_comm]
  rw [heq]
  exact dvd_sum_wielandtBinom_mul_elementOrderCount hm ht hG

end BurnsideCongruence

end Papers.arxiv_1907_00513

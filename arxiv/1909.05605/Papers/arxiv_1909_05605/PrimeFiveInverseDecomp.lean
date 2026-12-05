module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Myunghyun Jung, Donggyun Kim, "Dynamic
   Structures of Monomials on $p$-adic Integers for Small Primes $p$", arXiv:1909.05605,
   https://arxiv.org/abs/1909.05605. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1909_05605.PrimeFiveInverse

import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Minimal Decompositions on $\mathbb{Z}_5$ ($m \equiv -1 \pmod 5$)

This module formalizes under standard Lean axioms the $m \equiv -1 \pmod 5$ Fan--Liao minimal
decompositions and the Theorem 5.5(2) counterexample from Section 5 of Myunghyun Jung and Donggyun
Kim, *Dynamic Structures of Monomials on $p$-adic Integers for Small Primes $p$*
(`arXiv:1909.05605`).

## Main declarations

- `Papers.arxiv_1909_05605.minCompZ5Mod10Eq4`,
  `Papers.arxiv_1909_05605.isUnit_center_minCompZ5Mod10Eq4`,
  `Papers.arxiv_1909_05605.mul_inverse_center_minCompZ5Mod10Eq4`,
  `Papers.arxiv_1909_05605.thm_Z5_mod10_eq_4`: minimal decomposition for $m \equiv 4 \pmod{10}$.
- `Papers.arxiv_1909_05605.minCompZ5Mod20Eq9`,
  `Papers.arxiv_1909_05605.isUnit_center_minCompZ5Mod20Eq9`,
  `Papers.arxiv_1909_05605.thm_Z5_mod20_eq_9`,
  `Papers.arxiv_1909_05605.counterexample_thm_Z5_mod20_eq_9_printed`: repaired minimal
  decomposition for $m \equiv 9 \pmod{20}$ and counterexample to the printed $+c^{-1}$ sign.
- `Papers.arxiv_1909_05605.minCompZ5Mod20Eq19`,
  `Papers.arxiv_1909_05605.isUnit_center_minCompZ5Mod20Eq19`,
  `Papers.arxiv_1909_05605.minCompZ5Mod20Eq19I`,
  `Papers.arxiv_1909_05605.isUnit_center_minCompZ5Mod20Eq19I`,
  `Papers.arxiv_1909_05605.thm_Z5_mod20_eq_19`: minimal decomposition for $m \equiv 19 \pmod{20}$.

## Source correspondence

- Section 5, Theorem 5.5 (1)--(3): `thm_Z5_mod10_eq_4`,
  `thm_Z5_mod20_eq_9`, `thm_Z5_mod20_eq_19` and their `minCompZ5*` component definitions.

## Formalization Notes

In `arXiv:1909.05605`, Section 5, Theorem 5.5(2) ($m \equiv 9 \pmod{20}$), the displayed formulas
for $M_{l,a,i,3}$ and $M_{l,a,i,4}$ pair $c = \pm\mathfrak{i} + 5^{l+1}i + 5^{l+2}a$ with
$+c^{-1}$ rather than $-c^{-1}$ (whereas the accompanying proof writes $-c^{-1}$ for $M_{l,a,i,3}$
and $+c^{-1}$ for $M_{l,a,i,4}$). Because $(\pm\mathfrak{i})^{m+1} = -1$ when
$m \equiv 9 \pmod{20}$, the monomial map sends $c$ modulo $5^{t+l+1}$ to $-c^{-1}$ (in
$\pm\mathfrak{i} + 5\mathbb{Z}_5$), while $+c^{-1}$ lies in $\mp\mathfrak{i} + 5\mathbb{Z}_5$.
`counterexample_thm_Z5_mod20_eq_9_printed` verifies for $m = 9$ that the printed sets
$M_{0,0,1,3}$ and $M_{0,0,1,4}$ coincide, are not disjoint, and are neither $f$-invariant nor
minimal; `minCompZ5Mod20Eq9` and `thm_Z5_mod20_eq_9` formalize the repaired statement with
$-c^{-1}$ for both $j = 2$ and $j = 3$.
-/

@[expose] public section

open Filter Set Polynomial
open scoped Topology

namespace Papers.arxiv_1909_05605

private lemma five_dvd_iff_toZMod_zero (x : ℤ_[5]) : (5 : ℤ_[5]) ∣ x ↔ PadicInt.toZMod x = 0 :=
  (PadicInt.toZMod_eq_zero_iff_dvd (p := 5) x).symm

private lemma zmod_five_pow_four_inv {r : ZMod 5} (hr : r ≠ 0) : r ^ 4 = 1 := by revert r hr; decide

private lemma neg_padicFiveI_pow_four : (-padicFiveI) ^ 4 = 1 := by
  rw [show (-padicFiveI) ^ 4 = padicFiveI ^ 4 by ring, padicFiveI_pow_four]

private lemma cycleCylinder_pair_toZModPow_inv (L : ℕ) (c₁ c₂ : ℤ_[5]) :
    cycleCylinder L {PadicInt.toZModPow L c₁, PadicInt.toZModPow L c₂} =
      padicBall 5 c₁ L ∪ padicBall 5 c₂ L := by
  ext x
  simp only [mem_cycleCylinder_iff, Finset.mem_insert, Finset.mem_singleton, Set.mem_union,
    mem_padicBall_iff_toZModPow]
/-! ### Minimal Decompositions for $m \equiv -1 \pmod 5$ and Sign-Discrepancy Counterexample -/

section ThmModFiveInverse

private lemma range_iterate_of_isFixedPt_inv {f : ℤ_[5] → ℤ_[5]} {z : ℤ_[5]}
    (hfix : Function.IsFixedPt f z) : (Set.range fun n : ℕ ↦ f^[n] z) = {z} := by
  ext y; simp only [Set.mem_range, Set.mem_singleton_iff]
  exact ⟨fun ⟨n, hn⟩ ↦ hn ▸ hfix.iterate n, fun hy ↦ ⟨0, hy.symm⟩⟩

private lemma fixedPts_eq_of_isMinimalDecomposition_inv {ι : Type*} {f : ℤ_[5] → ℤ_[5]}
    {P : Set ℤ_[5]} {M : ι → Set ℤ_[5]} {B : Set ℤ_[5]}
    (hdec : IsMinimalDecomposition f P M B) (hPfix : ∀ y ∈ P, Function.IsFixedPt f y) :
    {x : ℤ_[5] | Function.IsFixedPt f x} = P :=
  Subset.antisymm (fun _ hx ↦ hdec.2.2.2.1.1 ▸ ⟨1, Nat.one_pos, hx⟩) hPfix

private lemma isMinimalDecomposition_roots_five {ι : Type*} {m : ℕ} (hm : 2 ≤ m)
    {M : ι → Set ℤ_[5]}
    (hunion : (⋃ idx, M idx) = (padicBall 5 1 1 \ {1}) ∪ (padicBall 5 (-1) 1 \ {-1}) ∪
      (padicBall 5 padicFiveI 1 \ {padicFiveI}) ∪ (padicBall 5 (-padicFiveI) 1 \ {-padicFiveI}))
    (hMpair : Pairwise fun p q ↦ Disjoint (M p) (M q))
    (hPper : ({0, 1, -1, padicFiveI, -padicFiveI} : Set ℤ_[5]) ⊆
      Function.periodicPts (monomialMap 5 m))
    (hPmaps : Set.MapsTo (monomialMap 5 m) {0, 1, -1, padicFiveI, -padicFiveI}
      {0, 1, -1, padicFiveI, -padicFiveI})
    (hM : ∀ idx, IsClopen (M idx) ∧
      (∃ S : Finset (ℤ_[5] × ℕ), M idx = ⋃ cl ∈ S, padicBall 5 cl.1 cl.2) ∧
      Dynamics.IsMinimalSubset (monomialMap 5 m) (M idx)) :
    IsMinimalDecomposition (monomialMap 5 m) ({0, 1, -1, padicFiveI, -padicFiveI} : Set ℤ_[5])
      M (padicBall 5 0 1 \ {0}) := by
  let P : Set ℤ_[5] := {0, 1, -1, padicFiveI, -padicFiveI}
  let B : Set ℤ_[5] := padicBall 5 0 1 \ {0}
  rcases roots_five_partition with ⟨huniv, hdisj⟩
  have hU_rw : (⋃ idx, M idx) = (padicBall 5 1 1 \ {1}) ∪ (padicBall 5 4 1 \ {-1}) ∪
      (padicBall 5 2 1 \ {padicFiveI}) ∪ (padicBall 5 3 1 \ {-padicFiveI}) := by
    rw [hunion, padicBall_neg_one_five_one, padicBall_padicFiveI_one, padicBall_neg_padicFiveI_one]
  have hfix0 : Function.IsFixedPt (monomialMap 5 m) 0 := zero_pow (by omega)
  refine isMinimalDecomposition_of_components
    (by rw [← huniv, hU_rw]; ext x; simp only [Set.mem_union]; tauto)
    (by rw [hU_rw]; exact hdisj.mono_right (fun _ hx ↦ by simp only [Set.mem_union] at hx ⊢; tauto))
    (hdisj.mono_right (fun _ hx ↦ by simp only [Set.mem_union] at hx ⊢; tauto))
    (?_) hMpair hPper hPmaps (Set.toFinite _) hM
    (fun x hxB ↦ Or.inl ⟨0, by simp, by
      rw [range_iterate_of_isFixedPt_inv hfix0, attractingBasin_monomialMap_zero 5 hm]
      exact hxB.1⟩)
  rw [hU_rw, Set.disjoint_left]
  rintro x (((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) | ⟨hx, _⟩) ⟨hx0, _⟩
  · exact Set.disjoint_left.mp
      (disjoint_padicBall_five_one (by rw [map_zero, map_one]; decide)) hx0 hx
  all_goals
    exact Set.disjoint_left.mp
      (disjoint_padicBall_five_one (by rw [map_zero, map_ofNat]; decide)) hx0 hx

private lemma isMinimalComponent_of_growsAtLevel_pair {m L : ℕ} (hL : 2 ≤ L) {c₁ c₂ : ℤ_[5]}
    (hg : GrowsAtLevel (monomialPoly 5 m) L 2
      {PadicInt.toZModPow L c₁, PadicInt.toZModPow L c₂}) :
    let M : Set ℤ_[5] := padicBall 5 c₁ L ∪ padicBall 5 c₂ L
    IsClopen M ∧ (∃ S : Finset (ℤ_[5] × ℕ), M = ⋃ cl ∈ S, padicBall 5 cl.1 cl.2) ∧
      Dynamics.IsMinimalSubset (monomialMap 5 m) M := by
  classical
  have hmin := isMinimalSubset_of_growsAtLevel (by decide : 3 ≤ 5) hL hg
  rw [eval_monomialPoly, cycleCylinder_pair_toZModPow_inv] at hmin
  exact ⟨(isClopen_padicBall 5 c₁ L).union (isClopen_padicBall 5 c₂ L),
    ⟨{(c₁, L), (c₂, L)}, by ext x; simp⟩, hmin⟩

/-- Minimal component
$M_{l,a,i} = (c + 5^{t+l+1}\mathbb{Z}_5) \cup (c^{-1} + 5^{t+l+1}\mathbb{Z}_5)$
(with $c = 1 + 5^{l+1}(i + 1) + 5^{l+2} a$) of $x \mapsto x^m$ on $\mathbb{Z}_5$ when
$m \equiv 4 \pmod{10}$ and $t = \nu_5(m + 1)$. -/
noncomputable def minCompZ5Mod10Eq4 (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 2) : Set ℤ_[5] :=
  let c : ℤ_[5] :=
    1 + (5 : ℤ_[5]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[5]) +
      (5 : ℤ_[5]) ^ (l + 2) * (a.val : ℤ_[5])
  padicBall 5 c (t + l + 1) ∪ padicBall 5 (Ring.inverse c) (t + l + 1)

lemma minCompZ5Mod10Eq4_def (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 2) :
    minCompZ5Mod10Eq4 t l a i =
      let c : ℤ_[5] :=
        1 + (5 : ℤ_[5]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[5]) +
          (5 : ℤ_[5]) ^ (l + 2) * (a.val : ℤ_[5])
      padicBall 5 c (t + l + 1) ∪ padicBall 5 (Ring.inverse c) (t + l + 1) := rfl

private lemma minCompZ5Mod10Eq4_eq_paired (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 2) :
    minCompZ5Mod10Eq4 t l a i = pairedSameBall5 1 t l a i := by
  simp [minCompZ5Mod10Eq4_def, pairedSameBall5_def, invCenter5_def, fin2ToFin4_def]

/-- Every center $c = 1 + 5^{l+1}(i + 1) + 5^{l+2} a \in \mathbb{Z}_5$ appearing in
`minCompZ5Mod10Eq4` is a $5$-adic unit, ensuring `Ring.inverse c` is its genuine multiplicative
inverse in $\mathbb{Z}_5$. -/
theorem isUnit_center_minCompZ5Mod10Eq4 (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 2) :
    IsUnit (1 + (5 : ℤ_[5]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[5]) +
      (5 : ℤ_[5]) ^ (l + 2) * (a.val : ℤ_[5])) :=
  isUnit_invCenter5 (one_pow 4) t l a (fin2ToFin4 i)

/-- Explicit multiplicative-inverse identities $c \cdot c^{-1} = 1$ and $c^{-1} \cdot c = 1$ for
every center $c$ appearing in `minCompZ5Mod10Eq4`. -/
theorem mul_inverse_center_minCompZ5Mod10Eq4 (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 2) :
    let c : ℤ_[5] :=
      1 + (5 : ℤ_[5]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[5]) +
        (5 : ℤ_[5]) ^ (l + 2) * (a.val : ℤ_[5])
    c * Ring.inverse c = 1 ∧ Ring.inverse c * c = 1 :=
  let hc := isUnit_center_minCompZ5Mod10Eq4 t l a i
  ⟨Ring.mul_inverse_cancel _ hc, Ring.inverse_mul_cancel _ hc⟩

/-- Minimal decomposition of $x \mapsto x^m$ on $\mathbb{Z}_5$ for $m \ge 2$ with
$m \equiv 4 \pmod{10}$: with $t = \nu_5(m + 1)$, $\mathbb{Z}_5$ decomposes into the fixed-point
set $\{0, 1\}$, the pairwise-disjoint minimal two-ball unions `minCompZ5Mod10Eq4 t l a i`, and
the attracting-basin remainder $(5\mathbb{Z}_5 \setminus \{0\}) \cup (2 + 5\mathbb{Z}_5) \cup
(3 + 5\mathbb{Z}_5) \cup (4 + 5\mathbb{Z}_5)$, where $5\mathbb{Z}_5$ is the attracting basin of
$\{0\}$ and $(2 + 5\mathbb{Z}_5) \cup (3 + 5\mathbb{Z}_5) \cup (4 + 5\mathbb{Z}_5)$ lies in the
attracting basin of $1 + 5\mathbb{Z}_5$. -/
theorem thm_Z5_mod10_eq_4 {m : ℕ} (hm : 2 ≤ m) (hm10 : m % 10 = 4) :
    let t := padicValNat 5 (m + 1)
    IsMinimalDecomposition (monomialMap 5 m) ({0, 1} : Set ℤ_[5])
      (fun idx : ℕ × Fin (5 ^ (t - 1)) × Fin 2 ↦
        minCompZ5Mod10Eq4 t idx.1 idx.2.1 idx.2.2)
      ((padicBall 5 0 1 \ {0}) ∪ padicBall 5 2 1 ∪ padicBall 5 3 1 ∪ padicBall 5 4 1) ∧
    {x : ℤ_[5] | Function.IsFixedPt (monomialMap 5 m) x} = {0, 1} ∧
    attractingBasin (monomialMap 5 m) {0} = padicBall 5 0 1 ∧
    padicBall 5 2 1 ∪ padicBall 5 3 1 ∪ padicBall 5 4 1 ⊆
      attractingBasin (monomialMap 5 m) (padicBall 5 1 1) := by
  intro t
  have hm5 : m % 5 = 4 := by omega
  have ht1 : 1 ≤ t := one_le_padicValNat_five_inv (by omega) (by omega)
  have hfix0 : Function.IsFixedPt (monomialMap 5 m) 0 := zero_pow (by omega)
  have hfix1 : Function.IsFixedPt (monomialMap 5 m) 1 := one_pow m
  have hbas0 := attractingBasin_monomialMap_zero 5 hm
  have hmaps1 : Set.MapsTo (monomialMap 5 m) (padicBall 5 1 1) (padicBall 5 1 1) := fun x hx ↦ by
    rw [mem_padicBall_five_one_iff_toZMod] at hx ⊢
    rw [monomialMap_apply, map_pow, hx, map_one, one_pow]
  have hiter2 : ∀ x ∈ padicBall 5 2 1 ∪ padicBall 5 3 1 ∪ padicBall 5 4 1,
      (monomialMap 5 m)^[2] x ∈ padicBall 5 1 1 := fun x hx ↦ by
    rw [mem_padicBall_five_one_iff_toZMod, map_one, monomialMap_iterate, map_pow]
    rcases (by omega : 2 ∣ m) with ⟨k, hk⟩
    have hx0 : PadicInt.toZMod x ≠ 0 := by
      rcases hx with (hx | hx) | hx <;>
        (rw [mem_padicBall_five_one_iff_toZMod.mp hx, map_ofNat]; decide)
    rw [hk, show (2 * k) ^ 2 = 4 * k ^ 2 by ring, pow_mul, zmod_five_pow_four_inv hx0, one_pow]
  have hbas234 : padicBall 5 2 1 ∪ padicBall 5 3 1 ∪ padicBall 5 4 1 ⊆
      attractingBasin (monomialMap 5 m) (padicBall 5 1 1) := fun x hx ↦
    mem_attractingBasin_of_mapsTo_of_mem_iterate (n₀ := 2) hmaps1 (hiter2 x hx)
  let P : Set ℤ_[5] := {0, 1}
  let M : ℕ × Fin (5 ^ (t - 1)) × Fin 2 → Set ℤ_[5] :=
    fun idx ↦ minCompZ5Mod10Eq4 t idx.1 idx.2.1 idx.2.2
  let B : Set ℤ_[5] :=
    (padicBall 5 0 1 \ {0}) ∪ padicBall 5 2 1 ∪ padicBall 5 3 1 ∪ padicBall 5 4 1
  have hunionM : (⋃ idx, M idx) = padicBall 5 1 1 \ {1} := by
    simp only [M, minCompZ5Mod10Eq4_eq_paired]; exact biUnion_pairedSameBall5 (one_pow 4) ht1
  have huniv : P ∪ (⋃ idx, M idx) ∪ B = Set.univ := by
    rw [hunionM, ← univ_eq_union_padicBall_five_one]; ext x
    simp only [P, B, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff]
    have h0 : x = 0 → x ∈ padicBall 5 0 1 := fun h ↦ h ▸ center_mem_padicBall 5 0 1
    have h1 : x = 1 → x ∈ padicBall 5 1 1 := fun h ↦ h ▸ center_mem_padicBall 5 1 1
    tauto
  have hPM : Disjoint P (⋃ idx, M idx) := by
    rw [hunionM, Set.disjoint_left]; rintro x (rfl | rfl) ⟨hx1, hne1⟩
    · exact (by decide : (0 : ZMod 5) ≠ 1) (by simpa using mem_padicBall_five_one_iff_toZMod.mp hx1)
    · exact hne1 rfl
  have hPB : Disjoint P B := by
    rw [Set.disjoint_left]; rintro x (rfl | rfl) (((⟨hx, hne⟩ | hx) | hx) | hx)
    · exact hne rfl
    all_goals
      have h := mem_padicBall_five_one_iff_toZMod.mp hx
      try rw [map_zero] at h
      try rw [map_one] at h
      try rw [map_ofNat] at h
      revert h; decide
  have hMB : Disjoint (⋃ idx, M idx) B := by
    rw [hunionM, Set.disjoint_left]; rintro x ⟨hx1, _⟩ (((⟨hx, _⟩ | hx) | hx) | hx)
    all_goals
      have h := (mem_padicBall_five_one_iff_toZMod.mp hx1).symm.trans
        (mem_padicBall_five_one_iff_toZMod.mp hx)
      rw [map_one] at h
      try rw [map_zero] at h
      try rw [map_ofNat] at h
      revert h; decide
  have hMpair : Pairwise (fun p q ↦ Disjoint (M p) (M q)) := by
    simp only [M, minCompZ5Mod10Eq4_eq_paired]
    exact pairwise_disjoint_pairedSameBall5 (one_pow 4) ht1
  have hPfix : ∀ y ∈ P, Function.IsFixedPt (monomialMap 5 m) y := by
    rintro y (rfl | rfl); exacts [hfix0, hfix1]
  have hM : ∀ idx, IsClopen (M idx) ∧
      (∃ S : Finset (ℤ_[5] × ℕ), M idx = ⋃ cl ∈ S, padicBall 5 cl.1 cl.2) ∧
      Dynamics.IsMinimalSubset (monomialMap 5 m) (M idx) := fun ⟨l, a, i⟩ ↦ by
    have hg := growsAtLevel_two_of_pairCycleSame5 hm hm5 (one_pow 4) (by norm_num) (one_pow _)
      l a i
    rw [pairCycleSame5_def] at hg
    simpa only [M, minCompZ5Mod10Eq4_eq_paired, pairedSameBall5_def, one_pow, one_mul] using
      isMinimalComponent_of_growsAtLevel_pair (by omega : 2 ≤ t + l + 1) hg
  have hdec : IsMinimalDecomposition (monomialMap 5 m) P M B :=
    isMinimalDecomposition_of_components huniv hPM hPB hMB hMpair
      (fun y hy ↦ ⟨1, Nat.one_pos, hPfix y hy⟩)
      (fun y hy ↦ by rw [(hPfix y hy).eq]; exact hy) (Set.toFinite _) hM
      (fun x hxB ↦ by
        rcases hxB with ((⟨hx0, _⟩ | hx2) | hx3) | hx4
        · exact Or.inl ⟨0, by simp [P], by
            rw [range_iterate_of_isFixedPt_inv hfix0, hbas0]; exact hx0⟩
        all_goals
          have hx234 : x ∈ padicBall 5 2 1 ∪ padicBall 5 3 1 ∪ padicBall 5 4 1 := by
            first | exact Or.inl (Or.inl hx2) | exact Or.inl (Or.inr hx3) | exact Or.inr hx4
          have hfx := hiter2 x hx234
          by_cases hfx1 : (monomialMap 5 m)^[2] x = 1
          · refine Or.inl ⟨1, by simp [P], ?_⟩
            rw [range_iterate_of_isFixedPt_inv hfix1]
            exact mem_attractingBasin_of_mapsTo_of_mem_iterate (n₀ := 2)
              (fun y hy ↦ by rw [Set.mem_singleton_iff] at hy ⊢; rw [hy]; exact hfix1.eq) hfx1
          · rcases Set.mem_iUnion.mp (show (monomialMap 5 m)^[2] x ∈ ⋃ idx, M idx by
              rw [hunionM]; exact ⟨hfx, hfx1⟩) with ⟨idx, hidx⟩
            exact Or.inr ⟨idx, mem_attractingBasin_of_mapsTo_of_mem_iterate (n₀ := 2)
              (hM idx).2.2.mapsTo hidx⟩)
  exact ⟨hdec, fixedPts_eq_of_isMinimalDecomposition_inv hdec hPfix, hbas0, hbas234⟩

/-- Minimal component $M_{l,a,i,j}$ of $x \mapsto x^m$ on $\mathbb{Z}_5$ when
$m \equiv 9 \pmod{20}$ and $t = \nu_5(m + 1)$ (repaired sign for $j = 2, 3$):
with $c_j = \zeta_j + 5^{l+1}(i + 1) + 5^{l+2} a$ ($\zeta_0 = 1$, $\zeta_1 = -1$,
$\zeta_2 = \mathfrak{i}$, $\zeta_3 = -\mathfrak{i}$), $c_j$ is paired with $+c_j^{-1}$ for
$j = 0, 1$ and with $-c_j^{-1}$ for $j = 2, 3$. -/
noncomputable def minCompZ5Mod20Eq9 (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 2)
    (j : Fin 4) : Set ℤ_[5] :=
  let ζ : ℤ_[5] := match j.val with | 0 => 1 | 1 => -1 | 2 => padicFiveI | _ => -padicFiveI
  let c : ℤ_[5] :=
    ζ + (5 : ℤ_[5]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[5]) +
      (5 : ℤ_[5]) ^ (l + 2) * (a.val : ℤ_[5])
  padicBall 5 c (t + l + 1) ∪
    padicBall 5 (if j.val < 2 then Ring.inverse c else -Ring.inverse c) (t + l + 1)

lemma minCompZ5Mod20Eq9_def (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 2) (j : Fin 4) :
    minCompZ5Mod20Eq9 t l a i j =
      let ζ : ℤ_[5] := match j.val with | 0 => 1 | 1 => -1 | 2 => padicFiveI | _ => -padicFiveI
      let c : ℤ_[5] :=
        ζ + (5 : ℤ_[5]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[5]) +
          (5 : ℤ_[5]) ^ (l + 2) * (a.val : ℤ_[5])
      padicBall 5 c (t + l + 1) ∪
        padicBall 5 (if j.val < 2 then Ring.inverse c else -Ring.inverse c) (t + l + 1) := rfl

private lemma minCompZ5Mod20Eq9_eq_paired (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 2)
    (j : Fin 4) : minCompZ5Mod20Eq9 t l a i j = pairedSameBall5 (rootInv5 j) t l a i := by
  rcases j with ⟨_ | _ | _ | _ | k, hk⟩
  · simp [minCompZ5Mod20Eq9_def, pairedSameBall5_def, rootInv5_def, invCenter5_def, fin2ToFin4_def]
  · simp [minCompZ5Mod20Eq9_def, pairedSameBall5_def, rootInv5_def, invCenter5_def, fin2ToFin4_def]
  · simp [minCompZ5Mod20Eq9_def, pairedSameBall5_def, rootInv5_def, invCenter5_def, fin2ToFin4_def]
  · simp [minCompZ5Mod20Eq9_def, pairedSameBall5_def, rootInv5_def, invCenter5_def, fin2ToFin4_def,
      show (-padicFiveI) ^ 2 = -1 by rw [neg_sq, padicFiveI_sq]]
  · omega

/-- Every center $c_j = \zeta_j + 5^{l+1}(i + 1) + 5^{l+2} a \in \mathbb{Z}_5$ appearing in
`minCompZ5Mod20Eq9` is a $5$-adic unit, ensuring `Ring.inverse c_j` is its genuine multiplicative
inverse in $\mathbb{Z}_5$. -/
theorem isUnit_center_minCompZ5Mod20Eq9 (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 2)
    (j : Fin 4) :
    let ζ : ℤ_[5] := match j.val with
      | 0 => 1 | 1 => -1 | 2 => padicFiveI | _ => -padicFiveI
    IsUnit (ζ + (5 : ℤ_[5]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[5]) +
      (5 : ℤ_[5]) ^ (l + 2) * (a.val : ℤ_[5])) :=
  isUnit_invCenter5 (rootInv5_pow_four j) t l a (fin2ToFin4 i)

/-- Repaired minimal decomposition of $x \mapsto x^m$ on $\mathbb{Z}_5$ for $m \ge 2$ with
$m \equiv 9 \pmod{20}$: with $t = \nu_5(m + 1)$, $\mathbb{Z}_5$ decomposes into the fixed-point
set $\{0, 1, -1, \mathfrak{i}, -\mathfrak{i}\}$, the pairwise-disjoint minimal two-ball unions
`minCompZ5Mod20Eq9 t l a i j` (pairing $c$ with $+c^{-1}$ around $\pm 1$ and with $-c^{-1}$
around $\pm \mathfrak{i}$), and the attracting-basin remainder $5\mathbb{Z}_5 \setminus \{0\}$
of $\{0\}$. -/
theorem thm_Z5_mod20_eq_9 {m : ℕ} (hm : 2 ≤ m) (hm20 : m % 20 = 9) :
    let t := padicValNat 5 (m + 1)
    IsMinimalDecomposition (monomialMap 5 m) ({0, 1, -1, padicFiveI, -padicFiveI} : Set ℤ_[5])
      (fun idx : ℕ × Fin (5 ^ (t - 1)) × Fin 2 × Fin 4 ↦
        minCompZ5Mod20Eq9 t idx.1 idx.2.1 idx.2.2.1 idx.2.2.2)
      (padicBall 5 0 1 \ {0}) ∧
    {x : ℤ_[5] | Function.IsFixedPt (monomialMap 5 m) x} =
      {0, 1, -1, padicFiveI, -padicFiveI} ∧
    attractingBasin (monomialMap 5 m) {0} = padicBall 5 0 1 := by
  intro t
  have hm5 : m % 5 = 4 := by omega
  have hm4 : m % 4 = 1 := by omega
  have hm2 : m % 2 = 1 := by omega
  have ht1 : 1 ≤ t := one_le_padicValNat_five_inv (by omega) (by omega)
  have hPfix : ∀ y ∈ ({0, 1, -1, padicFiveI, -padicFiveI} : Set ℤ_[5]),
      Function.IsFixedPt (monomialMap 5 m) y := by
    rintro y (rfl | rfl | rfl | rfl | rfl)
    · exact zero_pow (by omega)
    · exact one_pow m
    · exact (Nat.odd_iff.mpr hm2).neg_one_pow
    · change padicFiveI ^ m = padicFiveI; rw [padicFiveI_pow_mod_four, hm4, pow_one]
    · change (-padicFiveI) ^ m = -padicFiveI; rw [neg_padicFiveI_pow_mod_four, hm4, pow_one]
  let M : ℕ × Fin (5 ^ (t - 1)) × Fin 2 × Fin 4 → Set ℤ_[5] :=
    fun idx ↦ minCompZ5Mod20Eq9 t idx.1 idx.2.1 idx.2.2.1 idx.2.2.2
  have hunionM : (⋃ idx, M idx) =
      (padicBall 5 1 1 \ {1}) ∪ (padicBall 5 (-1) 1 \ {-1}) ∪
        (padicBall 5 padicFiveI 1 \ {padicFiveI}) ∪
        (padicBall 5 (-padicFiveI) 1 \ {-padicFiveI}) := by
    have h4n1 : (-1 : ℤ_[5]) ^ 4 = 1 := by norm_num
    rw [← biUnion_pairedSameBall5 (one_pow 4) ht1, ← biUnion_pairedSameBall5 h4n1 ht1,
      ← biUnion_pairedSameBall5 padicFiveI_pow_four ht1,
      ← biUnion_pairedSameBall5 neg_padicFiveI_pow_four ht1]
    ext x; simp only [M, minCompZ5Mod20Eq9_eq_paired, Set.mem_iUnion, Set.mem_union, Prod.exists]
    constructor
    · rintro ⟨l, a, i, ⟨_ | _ | _ | _ | k, hk⟩, hx⟩
      · exact Or.inl (Or.inl (Or.inl ⟨l, a, i, hx⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨l, a, i, hx⟩))
      · exact Or.inl (Or.inr ⟨l, a, i, hx⟩)
      · exact Or.inr ⟨l, a, i, hx⟩
      · omega
    · rintro (((⟨l, a, i, hx⟩ | ⟨l, a, i, hx⟩) | ⟨l, a, i, hx⟩) | ⟨l, a, i, hx⟩)
      exacts [⟨l, a, i, 0, hx⟩, ⟨l, a, i, 1, hx⟩, ⟨l, a, i, 2, hx⟩, ⟨l, a, i, 3, hx⟩]
  have hdec := isMinimalDecomposition_roots_five hm hunionM
    (by simp only [M, minCompZ5Mod20Eq9_eq_paired]; exact pairwise_disjoint_rootInv5_paired ht1)
    (fun y hy ↦ ⟨1, Nat.one_pos, hPfix y hy⟩) (fun y hy ↦ by rw [(hPfix y hy).eq]; exact hy)
    (fun ⟨l, a, i, j⟩ ↦ by
      have hg := growsAtLevel_two_of_pairCycleSame5 hm hm5 (rootInv5_pow_four j)
        (rootInv5_pow_m_add_one hm20 j) (pow_m_sq_sub_one_of_odd_Z5 hm hm2 (rootInv5_pow_four j))
        l a i
      rw [pairCycleSame5_def] at hg
      simpa only [M, minCompZ5Mod20Eq9_eq_paired, pairedSameBall5_def] using
        isMinimalComponent_of_growsAtLevel_pair (by omega : 2 ≤ t + l + 1) hg)
  exact ⟨hdec, fixedPts_eq_of_isMinimalDecomposition_inv hdec hPfix,
    attractingBasin_monomialMap_zero 5 hm⟩

/-- Counterexample showing that for $m = 9$ ($2 \le 9$, $9 \equiv 9 \pmod{20}$,
$t = \nu_5(10) = 1$), the printed $+c^{-1}$ sets at $(l, a, i) = (0, 0, 1)$,
$M_3 = (\mathfrak{i} + 5 + 25\mathbb{Z}_5) \cup ((\mathfrak{i} + 5)^{-1} + 25\mathbb{Z}_5)$ and
$M_4 = (-\mathfrak{i} + 5 + 25\mathbb{Z}_5) \cup ((-\mathfrak{i} + 5)^{-1} + 25\mathbb{Z}_5)$,
are equal (hence not disjoint), fail to be $x \mapsto x^9$-invariant
($(\mathfrak{i} + 5)^9 \notin M_3$), and fail to be minimal subsets. -/
theorem counterexample_thm_Z5_mod20_eq_9_printed :
    let M3 : Set ℤ_[5] :=
      padicBall 5 (padicFiveI + 5) 2 ∪ padicBall 5 (Ring.inverse (padicFiveI + 5)) 2
    let M4 : Set ℤ_[5] :=
      padicBall 5 (-padicFiveI + 5) 2 ∪ padicBall 5 (Ring.inverse (-padicFiveI + 5)) 2
    (2 ≤ 9 ∧ 9 % 20 = 9 ∧ padicValNat 5 (9 + 1) = 1) ∧
    (monomialMap 5 9 (padicFiveI + 5) ∉ M3 ∧ ¬ Set.MapsTo (monomialMap 5 9) M3 M3) ∧
    ¬ Dynamics.IsMinimalSubset (monomialMap 5 9) M3 ∧
    (M3 = M4 ∧ ¬ Disjoint M3 M4) := by
  intro M3 M4
  let c3 : ℤ_[5] := padicFiveI + 5
  let c4 : ℤ_[5] := -padicFiveI + 5
  have hval10 : padicValNat 5 (9 + 1) = 1 := by
    have hv := PadicInt.enatVal_natCast_eq_padicValNat (p := 5) (by decide : 10 ≠ 0)
    have h1 : PadicInt.enatVal ((10 : ℕ) : ℤ_[5]) = ((1 : ℕ) : ℕ∞) :=
      enatVal_eq_natCast_iff_dvd.mpr
        ⟨by simpa using (PadicInt.pow_p_dvd_natCast_iff (p := 5) 1 10).mpr (by decide),
         by simpa using mt (PadicInt.pow_p_dvd_natCast_iff (p := 5) 2 10).mp (by decide)⟩
    exact_mod_cast hv.symm.trans h1
  have huc3 : IsUnit c3 := isUnit_of_toZMod_ne_zero_Z5 (by
    dsimp only [c3]; rw [map_add, toZMod_padicFiveI, map_ofNat]; decide)
  have huc4 : IsUnit c4 := isUnit_of_toZMod_ne_zero_Z5 (by
    dsimp only [c4]; rw [map_add, toZMod_neg_padicFiveI, map_ofNat]; decide)
  have hprod34 : c3 * c4 = 1 + (5 : ℤ_[5]) ^ 2 := by
    dsimp only [c3, c4]
    calc (padicFiveI + 5) * (-padicFiveI + 5) = -(padicFiveI ^ 2) + 25 := by ring
      _ = 1 + (5 : ℤ_[5]) ^ 2 := by rw [padicFiveI_sq]; norm_num
  have hball_inv3 : padicBall 5 (Ring.inverse c3) 2 = padicBall 5 c4 2 :=
    padicBall_eq_of_mem ⟨-Ring.inverse c3, by
      have hmul := Ring.inverse_mul_cancel c3 huc3
      linear_combination -Ring.inverse c3 * hprod34 + c4 * hmul⟩
  have hball_inv4 : padicBall 5 (Ring.inverse c4) 2 = padicBall 5 c3 2 :=
    padicBall_eq_of_mem ⟨-Ring.inverse c4, by
      have hmul := Ring.inverse_mul_cancel c4 huc4
      linear_combination -Ring.inverse c4 * hprod34 + c3 * hmul⟩
  have hM3_eq : M3 = padicBall 5 c3 2 ∪ padicBall 5 c4 2 := by
    dsimp only [M3, c3, c4]; rw [hball_inv3]
  have hM34 : M3 = M4 := by
    dsimp only [M3, M4, c3, c4]; rw [hball_inv3, hball_inv4, Set.union_comm]
  have hnot_mem : monomialMap 5 9 c3 ∉ M3 := by
    rw [hM3_eq, monomialMap_apply]
    rintro (h1 | h2)
    · have hc3_sq : c3 ^ 2 = -1 + 5 * (2 * padicFiveI + 5) := by
        dsimp only [c3]
        calc (padicFiveI + 5) ^ 2 = padicFiveI ^ 2 + 10 * padicFiveI + 25 := by ring
          _ = -1 + 5 * (2 * padicFiveI + 5) := by rw [padicFiveI_sq]; ring
      let w : ℤ_[5] := 2 * padicFiveI + 5
      have hdvd_p10 : (5 : ℤ_[5]) ^ 2 ∣ c3 ^ 10 + 1 :=
        ⟨w - 10 * w ^ 2 + 50 * w ^ 3 - 125 * w ^ 4 + 125 * w ^ 5, by
          rw [show (10 : ℕ) = 2 * 5 by decide, pow_mul, hc3_sq]; dsimp only [w]; ring⟩
      have hdvd_mul : (5 : ℤ_[5]) ^ 2 ∣ c3 ^ 10 - c3 ^ 2 := by
        have hsub : c3 ^ 10 - c3 ^ 2 = c3 * (c3 ^ 9 - c3) := by ring
        rw [hsub]; exact dvd_mul_of_dvd_right h1 c3
      have hdvd_sq1 : (5 : ℤ_[5]) ^ 2 ∣ c3 ^ 2 + 1 := by
        have hsub : c3 ^ 2 + 1 = (c3 ^ 10 + 1) - (c3 ^ 10 - c3 ^ 2) := by ring
        rw [hsub]; exact dvd_sub hdvd_p10 hdvd_mul
      have hdvd_10i : (5 : ℤ_[5]) ^ 2 ∣ 5 * (2 * padicFiveI) := by
        rw [show 5 * (2 * padicFiveI) = (c3 ^ 2 + 1) - (5 : ℤ_[5]) ^ 2 by rw [hc3_sq]; ring]
        exact dvd_sub hdvd_sq1 dvd_rfl
      have hdvd_2i : (5 : ℤ_[5]) ∣ 2 * padicFiveI :=
        (mul_dvd_mul_iff_left (by norm_num : (5 : ℤ_[5]) ≠ 0)).mp (by rwa [sq] at hdvd_10i)
      have h0 := (five_dvd_iff_toZMod_zero _).mp hdvd_2i
      rw [map_mul, map_ofNat, toZMod_padicFiveI] at h0
      exact (by decide : (2 : ZMod 5) * 2 ≠ 0) h0
    · have h0 := (five_dvd_iff_toZMod_zero _).mp
        ((dvd_pow_self (5 : ℤ_[5]) (by decide : 2 ≠ 0)).trans h2)
      dsimp only [c3, c4] at h0
      rw [map_sub, map_pow, map_add, map_add, toZMod_padicFiveI, toZMod_neg_padicFiveI,
        map_ofNat] at h0
      exact (by decide : ((2 : ZMod 5) + 5) ^ 9 - (3 + 5) ≠ 0) h0
  have hnot_maps : ¬ Set.MapsTo (monomialMap 5 9) M3 M3 := fun hm_maps ↦
    hnot_mem (hm_maps (Or.inl (center_mem_padicBall 5 c3 2)))
  exact ⟨⟨by decide, by decide, hval10⟩, ⟨hnot_mem, hnot_maps⟩, fun hmin ↦ hnot_maps hmin.mapsTo,
    ⟨hM34, fun hd ↦ Set.disjoint_left.mp hd (Or.inl (center_mem_padicBall 5 c3 2))
      (hM34 ▸ Or.inl (center_mem_padicBall 5 c3 2))⟩⟩

/-- Minimal component $M_{l,a,i,j} = (c + 5^{t+l+1}\mathbb{Z}_5) \cup (c^{-1} +
5^{t+l+1}\mathbb{Z}_5)$ around $1$ ($j = 0$) and $-1$ ($j = 1$) of $x \mapsto x^m$ on
$\mathbb{Z}_5$ when $m \equiv 19 \pmod{20}$ and $t = \nu_5(m + 1)$. -/
noncomputable def minCompZ5Mod20Eq19 (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 2)
    (j : Fin 2) : Set ℤ_[5] :=
  let ζ : ℤ_[5] := if j.val = 0 then 1 else -1
  let c : ℤ_[5] :=
    ζ + (5 : ℤ_[5]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[5]) +
      (5 : ℤ_[5]) ^ (l + 2) * (a.val : ℤ_[5])
  padicBall 5 c (t + l + 1) ∪ padicBall 5 (Ring.inverse c) (t + l + 1)

lemma minCompZ5Mod20Eq19_def (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 2) (j : Fin 2) :
    minCompZ5Mod20Eq19 t l a i j =
      let ζ : ℤ_[5] := if j.val = 0 then 1 else -1
      let c : ℤ_[5] :=
        ζ + (5 : ℤ_[5]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[5]) +
          (5 : ℤ_[5]) ^ (l + 2) * (a.val : ℤ_[5])
      padicBall 5 c (t + l + 1) ∪ padicBall 5 (Ring.inverse c) (t + l + 1) := rfl

private lemma minCompZ5Mod20Eq19_eq_paired (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 2)
    (j : Fin 2) :
    minCompZ5Mod20Eq19 t l a i j = pairedSameBall5 (rootInv5 (fin2ToFin4 j)) t l a i := by
  rcases j with ⟨_ | _ | k, hk⟩
  · simp [minCompZ5Mod20Eq19_def, pairedSameBall5_def, rootInv5_def, invCenter5_def,
      fin2ToFin4_def]
  · simp [minCompZ5Mod20Eq19_def, pairedSameBall5_def, rootInv5_def, invCenter5_def,
      fin2ToFin4_def]
  · omega

/-- Every center $c = \pm 1 + 5^{l+1}(i + 1) + 5^{l+2} a \in \mathbb{Z}_5$ appearing in
`minCompZ5Mod20Eq19` is a $5$-adic unit, ensuring `Ring.inverse c` is its genuine multiplicative
inverse in $\mathbb{Z}_5$. -/
theorem isUnit_center_minCompZ5Mod20Eq19 (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 2)
    (j : Fin 2) :
    let ζ : ℤ_[5] := if j.val = 0 then 1 else -1
    IsUnit (ζ + (5 : ℤ_[5]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[5]) +
      (5 : ℤ_[5]) ^ (l + 2) * (a.val : ℤ_[5])) := by
  rcases j with ⟨_ | _ | k, hk⟩
  · exact isUnit_invCenter5 (one_pow 4) t l a (fin2ToFin4 i)
  · exact isUnit_invCenter5 (by norm_num : (-1 : ℤ_[5]) ^ 4 = 1) t l a (fin2ToFin4 i)
  · omega

/-- Cross-ball minimal component
$M'_{l,a,i} = (c + 5^{t+l+1}\mathbb{Z}_5) \cup (c^{-1} + 5^{t+l+1}\mathbb{Z}_5)$
(with $c = \mathfrak{i} + 5^{l+1}(i + 1) + 5^{l+2} a$, $i \in \mathrm{Fin}\,4$) of
$x \mapsto x^m$ on $\mathbb{Z}_5$ when $m \equiv 19 \pmod{20}$ and $t = \nu_5(m + 1)$. -/
noncomputable def minCompZ5Mod20Eq19I (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4) : Set ℤ_[5] :=
  let c : ℤ_[5] :=
    padicFiveI + (5 : ℤ_[5]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[5]) +
      (5 : ℤ_[5]) ^ (l + 2) * (a.val : ℤ_[5])
  padicBall 5 c (t + l + 1) ∪ padicBall 5 (Ring.inverse c) (t + l + 1)

lemma minCompZ5Mod20Eq19I_def (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4) :
    minCompZ5Mod20Eq19I t l a i =
      let c : ℤ_[5] :=
        padicFiveI + (5 : ℤ_[5]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[5]) +
          (5 : ℤ_[5]) ^ (l + 2) * (a.val : ℤ_[5])
      padicBall 5 c (t + l + 1) ∪ padicBall 5 (Ring.inverse c) (t + l + 1) := rfl

private lemma minCompZ5Mod20Eq19I_eq_cross (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4) :
    minCompZ5Mod20Eq19I t l a i = pairedCrossBall5 t l a i := by
  rw [minCompZ5Mod20Eq19I_def, pairedCrossBall5_def, invCenter5_def]

/-- Every center $c = \mathfrak{i} + 5^{l+1}(i + 1) + 5^{l+2} a \in \mathbb{Z}_5$ appearing in
`minCompZ5Mod20Eq19I` is a $5$-adic unit, ensuring `Ring.inverse c` is its genuine multiplicative
inverse in $\mathbb{Z}_5$. -/
theorem isUnit_center_minCompZ5Mod20Eq19I (t l : ℕ) (a : Fin (5 ^ (t - 1))) (i : Fin 4) :
    IsUnit (padicFiveI + (5 : ℤ_[5]) ^ (l + 1) * ((i.val + 1 : ℕ) : ℤ_[5]) +
      (5 : ℤ_[5]) ^ (l + 2) * (a.val : ℤ_[5])) :=
  isUnit_invCenter5 padicFiveI_pow_four t l a i

/-- Minimal decomposition of $x \mapsto x^m$ on $\mathbb{Z}_5$ for $m \ge 2$ with
$m \equiv 19 \pmod{20}$: with $t = \nu_5(m + 1)$, $\mathbb{Z}_5$ decomposes into the periodic-point
set $\{0, 1, -1, \mathfrak{i}, -\mathfrak{i}\}$ (consisting of the three fixed points $\{0, 1, -1\}$
and the $2$-cycle $\{\mathfrak{i}, -\mathfrak{i}\}$), the pairwise-disjoint minimal components
`minCompZ5Mod20Eq19` around $\pm 1$ and `minCompZ5Mod20Eq19I` pairing $\mathfrak{i} + 5\mathbb{Z}_5$
with $-\mathfrak{i} + 5\mathbb{Z}_5$, and the attracting-basin remainder
$5\mathbb{Z}_5 \setminus \{0\}$ of $\{0\}$. -/
theorem thm_Z5_mod20_eq_19 {m : ℕ} (hm : 2 ≤ m) (hm20 : m % 20 = 19) :
    let t := padicValNat 5 (m + 1)
    IsMinimalDecomposition (monomialMap 5 m) ({0, 1, -1, padicFiveI, -padicFiveI} : Set ℤ_[5])
      (Sum.elim
        (fun idx : ℕ × Fin (5 ^ (t - 1)) × Fin 2 × Fin 2 ↦
          minCompZ5Mod20Eq19 t idx.1 idx.2.1 idx.2.2.1 idx.2.2.2)
        (fun idx : ℕ × Fin (5 ^ (t - 1)) × Fin 4 ↦
          minCompZ5Mod20Eq19I t idx.1 idx.2.1 idx.2.2))
      (padicBall 5 0 1 \ {0}) ∧
    {x : ℤ_[5] | Function.IsFixedPt (monomialMap 5 m) x} = {0, 1, -1} ∧
    monomialMap 5 m padicFiveI = -padicFiveI ∧
    monomialMap 5 m (-padicFiveI) = padicFiveI ∧
    attractingBasin (monomialMap 5 m) {0} = padicBall 5 0 1 := by
  intro t
  have hm5 : m % 5 = 4 := by omega
  have hm4 : m % 4 = 3 := by omega
  have hm2 : m % 2 = 1 := by omega
  have ht1 : 1 ≤ t := one_le_padicValNat_five_inv (by omega) (by omega)
  have hodd : Odd m := Nat.odd_iff.mpr hm2
  have hfix0 : Function.IsFixedPt (monomialMap 5 m) 0 := zero_pow (by omega)
  have hfix1 : Function.IsFixedPt (monomialMap 5 m) 1 := one_pow m
  have hfixn1 : Function.IsFixedPt (monomialMap 5 m) (-1) := hodd.neg_one_pow
  have hfi : monomialMap 5 m padicFiveI = -padicFiveI := by
    change padicFiveI ^ m = -padicFiveI; rw [padicFiveI_pow_mod_four, hm4, padicFiveI_pow_three]
  have hfni : monomialMap 5 m (-padicFiveI) = padicFiveI := by
    change (-padicFiveI) ^ m = padicFiveI
    rw [hodd.neg_pow, show padicFiveI ^ m = -padicFiveI from hfi, neg_neg]
  let M : (ℕ × Fin (5 ^ (t - 1)) × Fin 2 × Fin 2) ⊕ (ℕ × Fin (5 ^ (t - 1)) × Fin 4) → Set ℤ_[5] :=
    Sum.elim (fun idx ↦ minCompZ5Mod20Eq19 t idx.1 idx.2.1 idx.2.2.1 idx.2.2.2)
      (fun idx ↦ minCompZ5Mod20Eq19I t idx.1 idx.2.1 idx.2.2)
  have hunionM : (⋃ idx, M idx) =
      (padicBall 5 1 1 \ {1}) ∪ (padicBall 5 (-1) 1 \ {-1}) ∪
        (padicBall 5 padicFiveI 1 \ {padicFiveI}) ∪
        (padicBall 5 (-padicFiveI) 1 \ {-padicFiveI}) := by
    have h4n1 : (-1 : ℤ_[5]) ^ 4 = 1 := by norm_num
    rw [← biUnion_pairedSameBall5 (one_pow 4) ht1, ← biUnion_pairedSameBall5 h4n1 ht1,
      Set.union_assoc _ (padicBall 5 padicFiveI 1 \ {padicFiveI}), ← biUnion_pairedCrossBall5 ht1]
    ext x; simp only [M, Set.mem_iUnion, Set.mem_union, Sum.exists, Prod.exists, Sum.elim_inl,
      Sum.elim_inr, minCompZ5Mod20Eq19_eq_paired, minCompZ5Mod20Eq19I_eq_cross]
    constructor
    · rintro (⟨l, a, i, ⟨_ | _ | k, hk⟩, hx⟩ | ⟨l, a, i, hx⟩)
      · exact Or.inl (Or.inl ⟨l, a, i, hx⟩)
      · exact Or.inl (Or.inr ⟨l, a, i, hx⟩)
      · omega
      · exact Or.inr ⟨l, a, i, hx⟩
    · rintro ((⟨l, a, i, hx⟩ | ⟨l, a, i, hx⟩) | ⟨l, a, i, hx⟩)
      exacts [Or.inl ⟨l, a, i, 0, hx⟩, Or.inl ⟨l, a, i, 1, hx⟩, Or.inr ⟨l, a, i, hx⟩]
  have hMpair : Pairwise (fun p q ↦ Disjoint (M p) (M q)) := fun p q hne ↦ by
    have hd := @pairwise_disjoint_mod19_sum t ht1 p q hne
    rcases p with ⟨l₁, a₁, i₁, j₁⟩ | ⟨l₁, a₁, i₁⟩ <;>
      rcases q with ⟨l₂, a₂, i₂, j₂⟩ | ⟨l₂, a₂, i₂⟩ <;>
      simpa only [M, Sum.elim_inl, Sum.elim_inr, minCompZ5Mod20Eq19_eq_paired,
        minCompZ5Mod20Eq19I_eq_cross] using hd
  have hdec := isMinimalDecomposition_roots_five hm hunionM hMpair
    (by rintro z (rfl | rfl | rfl | rfl | rfl)
        · exact ⟨1, Nat.one_pos, hfix0⟩
        · exact ⟨1, Nat.one_pos, hfix1⟩
        · exact ⟨1, Nat.one_pos, hfixn1⟩
        · exact ⟨2, by decide, by change monomialMap 5 m (monomialMap 5 m _) = _; rw [hfi, hfni]⟩
        · exact ⟨2, by decide, by change monomialMap 5 m (monomialMap 5 m _) = _; rw [hfni, hfi]⟩)
    (by rintro z (rfl | rfl | rfl | rfl | rfl)
        exacts [by rw [hfix0.eq]; simp, by rw [hfix1.eq]; simp, by rw [hfixn1.eq]; simp,
          by rw [hfi]; simp, by rw [hfni]; simp])
    (by rintro (⟨l, a, i, j⟩ | ⟨l, a, i⟩)
        · have hg := growsAtLevel_two_of_pairCycleSame5 hm hm5 (rootInv5_pow_four _)
            (rootInv5_fin2_pow_m_add_one hm2 j)
            (pow_m_sq_sub_one_of_odd_Z5 hm hm2 (rootInv5_pow_four _)) l a i
          rw [pairCycleSame5_def] at hg
          simpa only [M, Sum.elim_inl, minCompZ5Mod20Eq19_eq_paired, pairedSameBall5_def] using
            isMinimalComponent_of_growsAtLevel_pair (by omega : 2 ≤ t + l + 1) hg
        · have hg := growsAtLevel_two_of_pairCycleCross5 hm hm20 l a i
          rw [pairCycleCross5_def] at hg
          simpa only [M, Sum.elim_inr, minCompZ5Mod20Eq19I_def, invCenter5_def] using
            isMinimalComponent_of_growsAtLevel_pair (by omega : 2 ≤ t + l + 1) hg)
  have hfix_set : {x : ℤ_[5] | Function.IsFixedPt (monomialMap 5 m) x} = {0, 1, -1} := by
    refine Subset.antisymm (fun x hx ↦ ?_)
      (by rintro x (rfl | rfl | rfl); exacts [hfix0, hfix1, hfixn1])
    have hxP : x ∈ ({0, 1, -1, padicFiveI, -padicFiveI} : Set ℤ_[5]) := by
      rw [hdec.2.2.2.1.1]; exact ⟨1, Nat.one_pos, hx⟩
    rcases hxP with rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · exact False.elim ((by decide : (2 : ZMod 5) ≠ 3)
        (by simpa [toZMod_padicFiveI, toZMod_neg_padicFiveI] using
          congrArg PadicInt.toZMod (hx.eq.symm.trans hfi)))
    · exact False.elim ((by decide : (3 : ZMod 5) ≠ 2)
        (by simpa [toZMod_padicFiveI, toZMod_neg_padicFiveI] using
          congrArg PadicInt.toZMod (hx.eq.symm.trans hfni)))
  exact ⟨hdec, hfix_set, hfi, hfni, attractingBasin_monomialMap_zero 5 hm⟩

end ThmModFiveInverse

end Papers.arxiv_1909_05605

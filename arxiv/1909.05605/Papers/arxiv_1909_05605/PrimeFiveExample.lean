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

public import Papers.arxiv_1909_05605.PrimeFiveConjecture

import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Minimal Decomposition Examples on $\mathbb{Z}_5$ ($m \equiv 17 \pmod{20}$, $t = 1, 2$)

This module formalizes and proves unconditionally under standard Lean axioms the explicit minimal
decompositions and counterexamples from Example 5.7 in Section 5 of Myunghyun Jung and Donggyun
Kim, *Dynamic Structures of Monomials on $p$-adic Integers for Small Primes $p$*
(`arXiv:1909.05605`):

1. **Minimal decomposition for $m \equiv 17 \pmod{20}$ with $t = 1$**: complete Fan--Liao minimal
   decomposition (`minCompZ5ExT1`, `example_Z5_mod20_eq_17_t1`) and concrete non-vacuity witness
   $m = 17$ (`witness_example_Z5_mod20_eq_17_t1`).
2. **Minimal decomposition for $m \equiv 17 \pmod{20}$ with $t = 2$**: complete Fan--Liao minimal
   decomposition (`minCompZ5ExT2`, `example_Z5_mod20_eq_17_t2`) and concrete non-vacuity witness
   $m = 157$ (`witness_example_Z5_mod20_eq_17_t2`).
3. **Counterexamples under the unsharpened hypothesis $m \equiv 7 \pmod{10}$**: explicit witnesses
   $m = 27$ ($t = 1$, `counterexample_example_Z5_mod10_eq_7_t1`) and $m = 7$ ($t = 2$,
   `counterexample_example_Z5_mod10_eq_7_t2`) where $m \equiv 7 \pmod{20}$, $\mathfrak{i}^m =
   -\mathfrak{i} \neq \mathfrak{i}$, and the listed subsets around $\mathfrak{i}$ fail to be
   forward-invariant or minimal.

## Main declarations

- `Papers.arxiv_1909_05605.minCompZ5ExT1`,
  `Papers.arxiv_1909_05605.example_Z5_mod20_eq_17_t1`,
  `Papers.arxiv_1909_05605.witness_example_Z5_mod20_eq_17_t1`.
- `Papers.arxiv_1909_05605.minCompZ5ExT2`,
  `Papers.arxiv_1909_05605.example_Z5_mod20_eq_17_t2`,
  `Papers.arxiv_1909_05605.witness_example_Z5_mod20_eq_17_t2`.
- `Papers.arxiv_1909_05605.counterexample_example_Z5_mod10_eq_7_t1`,
  `Papers.arxiv_1909_05605.counterexample_example_Z5_mod10_eq_7_t2`.

## Source correspondence

- Section 5, Example 5.7: `minCompZ5ExT1`, `example_Z5_mod20_eq_17_t1`,
  `witness_example_Z5_mod20_eq_17_t1`, `minCompZ5ExT2`, `example_Z5_mod20_eq_17_t2`,
  `witness_example_Z5_mod20_eq_17_t2`, `counterexample_example_Z5_mod10_eq_7_t1`,
  `counterexample_example_Z5_mod10_eq_7_t2`.

## Formalization Notes

In Section 5, Example 5.7 of `arXiv:1909.05605`, the stated hypothesis is $m \equiv 7 \pmod{10}$,
under which it is asserted that $\pm 1$ and $\pm \mathfrak{i}$ are fixed points. When
$m \equiv 7 \pmod{20}$ (so $m \equiv 3 \pmod 4$), $\mathfrak{i}^m = -\mathfrak{i} \neq
\mathfrak{i}$, so $\pm \mathfrak{i}$ form a $2$-cycle rather than fixed points and the listed
subsets around $\pm \mathfrak{i}$ are not forward-invariant
(`counterexample_example_Z5_mod10_eq_7_t1` for $m = 27, t = 1$ and
`counterexample_example_Z5_mod10_eq_7_t2` for $m = 7, t = 2$). Under the sharpened hypothesis
$m \equiv 17 \pmod{20}$, both minimal decompositions hold unconditionally.
-/

@[expose] public section

open Filter Set Polynomial
open scoped Topology

namespace Papers.arxiv_1909_05605

private lemma five_dvd_iff_toZMod_eq_zero_conj (x : ℤ_[5]) :
    (5 : ℤ_[5]) ∣ x ↔ PadicInt.toZMod x = 0 :=
  (PadicInt.toZMod_eq_zero_iff_dvd (p := 5) x).symm

private lemma enatVal_eq_zero_of_toZMod_ne_zero {x : ℤ_[5]} (hx : PadicInt.toZMod x ≠ 0) :
    PadicInt.enatVal x = 0 :=
  enatVal_eq_natCast_iff_dvd.mpr ⟨by simp, by
    simpa [pow_one, five_dvd_iff_toZMod_eq_zero_conj] using hx⟩

private lemma fin4_cases (j : Fin 4) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
  rcases j with ⟨_ | _ | _ | _ | k, hk⟩
  exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
    Or.inr (Or.inr (Or.inr rfl)), by omega]

private lemma fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  rcases k with ⟨_ | _ | _ | n, hn⟩
  exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), by omega]

private lemma monomialPoly_eval_iter (m k : ℕ) (x : ℤ_[5]) :
    (fun y ↦ (monomialPoly 5 m).eval y)^[k] x = x ^ (m ^ k) := by
  rw [eval_monomialPoly, monomialMap_iterate]

private lemma zmod_five_pow_four_eq_one {r : ZMod 5} (hr : r ≠ 0) : r ^ 4 = 1 := by
  revert r hr; decide

/-! ### 1. Shared Helpers for Minimal Decompositions at $m \equiv 17 \pmod{20}$ -/

section ExampleHelpers

private lemma roots_five_partition_active :
    ({0, 1, -1, padicFiveI, -padicFiveI} : Set ℤ_[5]) ∪
        ((padicBall 5 1 1 \ {1}) ∪ (padicBall 5 (-1) 1 \ {-1}) ∪
          (padicBall 5 padicFiveI 1 \ {padicFiveI}) ∪
          (padicBall 5 (-padicFiveI) 1 \ {-padicFiveI})) ∪
        (padicBall 5 0 1 \ {0}) = Set.univ ∧
      Disjoint ({0, 1, -1, padicFiveI, -padicFiveI} : Set ℤ_[5])
        ((padicBall 5 1 1 \ {1}) ∪ (padicBall 5 (-1) 1 \ {-1}) ∪
          (padicBall 5 padicFiveI 1 \ {padicFiveI}) ∪
          (padicBall 5 (-padicFiveI) 1 \ {-padicFiveI})) ∧
      Disjoint ({0, 1, -1, padicFiveI, -padicFiveI} : Set ℤ_[5]) (padicBall 5 0 1 \ {0}) ∧
      Disjoint ((padicBall 5 1 1 \ {1}) ∪ (padicBall 5 (-1) 1 \ {-1}) ∪
          (padicBall 5 padicFiveI 1 \ {padicFiveI}) ∪
          (padicBall 5 (-padicFiveI) 1 \ {-padicFiveI}))
        (padicBall 5 0 1 \ {0}) := by
  rcases roots_five_partition with ⟨huniv, hdisj⟩
  rw [← padicBall_padicFiveI_one, ← padicBall_neg_padicFiveI_one,
    ← padicBall_neg_one_five_one] at huniv hdisj
  refine ⟨by rw [← huniv]; ext x; simp only [Set.mem_union]; tauto,
    hdisj.mono_right (fun _ hx ↦ by simp only [Set.mem_union] at hx ⊢; tauto),
    hdisj.mono_right (fun _ hx ↦ by simp only [Set.mem_union]; tauto), Set.disjoint_left.mpr ?_⟩
  rintro x (((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) | ⟨hx, _⟩) ⟨hx0, _⟩
  · exact Set.disjoint_left.mp
      (disjoint_padicBall_five_one (by rw [map_zero, map_one]; decide)) hx0 hx
  · exact Set.disjoint_left.mp
      (disjoint_padicBall_five_one (by rw [map_zero, map_neg, map_one]; decide)) hx0 hx
  · exact Set.disjoint_left.mp
      (disjoint_padicBall_five_one (by rw [map_zero, toZMod_padicFiveI]; decide)) hx0 hx
  · exact Set.disjoint_left.mp
      (disjoint_padicBall_five_one (by rw [map_zero, toZMod_neg_padicFiveI]; decide)) hx0 hx

private lemma iUnion_fin4_activeRoots (F : Fin 4 → Set ℤ_[5])
    (hF : ∀ j, F j = padicBall 5 (activeRootZ5 j) 1 \ {activeRootZ5 j}) :
    (⋃ j : Fin 4, F j) =
      (padicBall 5 1 1 \ {1}) ∪ (padicBall 5 (-1) 1 \ {-1}) ∪
        (padicBall 5 padicFiveI 1 \ {padicFiveI}) ∪
        (padicBall 5 (-padicFiveI) 1 \ {-padicFiveI}) := by
  ext x; simp only [Set.mem_iUnion, Set.mem_union, hF]
  refine ⟨fun ⟨j, hx⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rcases fin4_cases j with rfl | rfl | rfl | rfl
    exacts [Or.inl (Or.inl (Or.inl hx)), Or.inl (Or.inl (Or.inr hx)), Or.inl (Or.inr hx), Or.inr hx]
  · rcases hx with ((hx | hx) | hx) | hx
    exacts [⟨0, hx⟩, ⟨1, hx⟩, ⟨2, hx⟩, ⟨3, hx⟩]

private lemma activeRootZ5_pow_m2_m4 {m : ℕ} (hm : 2 ≤ m) (hm4 : m % 4 = 1) (j : Fin 4) :
    activeRootZ5 j ^ (m ^ 2 - 1) = 1 ∧ activeRootZ5 j ^ (m ^ 4 - 1) = 1 := by
  have hm2_ge : 4 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
  have hm4_ge : 16 ≤ m ^ 4 := Nat.pow_le_pow_left hm 4
  have hm2_mod4 : m ^ 2 % 4 = 1 := by rw [sq, Nat.mul_mod, hm4]
  have hm4_mod4 : m ^ 4 % 4 = 1 := by
    rw [show m ^ 4 = m ^ 2 * m ^ 2 by ring, Nat.mul_mod, hm2_mod4]
  exact ⟨by rcases (by omega : 4 ∣ m ^ 2 - 1) with ⟨q, hq⟩
            rw [hq, pow_mul, activeRootZ5_pow_four j, one_pow],
         by rcases (by omega : 4 ∣ m ^ 4 - 1) with ⟨q, hq⟩
            rw [hq, pow_mul, activeRootZ5_pow_four j, one_pow]⟩

private lemma isMinimalDecomposition_mod20_eq_17 {ι : Type*} {m : ℕ} (hm : 2 ≤ m) (hm4 : m % 4 = 1)
    (M : ι → Set ℤ_[5])
    (hU : (⋃ idx, M idx) =
      (padicBall 5 1 1 \ {1}) ∪ (padicBall 5 (-1) 1 \ {-1}) ∪
        (padicBall 5 padicFiveI 1 \ {padicFiveI}) ∪
        (padicBall 5 (-padicFiveI) 1 \ {-padicFiveI}))
    (hdisj : Pairwise fun p q ↦ Disjoint (M p) (M q))
    (hM : ∀ idx, IsClopen (M idx) ∧
      (∃ S : Finset (ℤ_[5] × ℕ), M idx = ⋃ cl ∈ S, padicBall 5 cl.1 cl.2) ∧
      Dynamics.IsMinimalSubset (monomialMap 5 m) (M idx)) :
    IsMinimalDecomposition (monomialMap 5 m) {0, 1, -1, padicFiveI, -padicFiveI} M
      (padicBall 5 0 1 \ {0}) ∧
    {x : ℤ_[5] | Function.IsFixedPt (monomialMap 5 m) x} =
      {0, 1, -1, padicFiveI, -padicFiveI} ∧
    attractingBasin (monomialMap 5 m) {0} = padicBall 5 0 1 := by
  let f := monomialMap 5 m
  let P : Set ℤ_[5] := {0, 1, -1, padicFiveI, -padicFiveI}
  have hodd : Odd m := Nat.odd_iff.mpr (by omega)
  have hPfix : ∀ y ∈ P, Function.IsFixedPt f y := by
    rintro y (rfl | rfl | rfl | rfl | rfl)
    · exact zero_pow (by omega)
    · exact one_pow m
    · exact hodd.neg_one_pow
    · change padicFiveI ^ m = padicFiveI; rw [padicFiveI_pow_mod_four, hm4, pow_one]
    · change (-padicFiveI) ^ m = -padicFiveI; rw [neg_padicFiveI_pow_mod_four, hm4, pow_one]
  have hfix0 : Function.IsFixedPt f 0 := hPfix 0 (by simp [P])
  have hbas0 : attractingBasin f {0} = padicBall 5 0 1 := attractingBasin_monomialMap_zero 5 hm
  have hrng0 : (Set.range fun n : ℕ ↦ f^[n] 0) = {0} := by
    ext y; simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨n, hn⟩ ↦ hn ▸ hfix0.iterate n, fun hy ↦ ⟨0, hy.symm⟩⟩
  rcases roots_five_partition_active with ⟨huniv, hPU, hPB, hUB⟩
  rw [← hU] at huniv hPU hUB
  have hdec : IsMinimalDecomposition f P M (padicBall 5 0 1 \ {0}) :=
    isMinimalDecomposition_of_components huniv hPU hPB hUB hdisj
      (fun y hy ↦ ⟨1, Nat.one_pos, hPfix y hy⟩)
      (fun y hy ↦ by rw [(hPfix y hy).eq]; exact hy)
      (Set.toFinite _) hM
      (fun x hxB ↦ Or.inl ⟨0, by simp [P], by rw [hrng0, hbas0]; exact hxB.1⟩)
  have hfix_sub : {x : ℤ_[5] | Function.IsFixedPt f x} ⊆ P :=
    fun x hx ↦ hdec.2.2.2.1.1 ▸ (⟨1, Nat.one_pos, hx⟩ : x ∈ Function.periodicPts f)
  exact ⟨hdec, Subset.antisymm hfix_sub hPfix, hbas0⟩

private lemma cycleCylinder_quad_toZModPow (L : ℕ) (c₀ c₁ c₂ c₃ : ℤ_[5]) :
    cycleCylinder L {PadicInt.toZModPow L c₀, PadicInt.toZModPow L c₁,
        PadicInt.toZModPow L c₂, PadicInt.toZModPow L c₃} =
      padicBall 5 c₀ L ∪ padicBall 5 c₁ L ∪ padicBall 5 c₂ L ∪ padicBall 5 c₃ L := by
  ext x
  simp only [mem_cycleCylinder_iff, Finset.mem_insert, Finset.mem_singleton, Set.mem_union,
    mem_padicBall_iff_toZModPow]
  tauto

private lemma orbit_four_image_eq {α : Type*} [DecidableEq α] (g : α → α) (u₀ u₁ u₂ u₃ : α)
    (h1 : g^[1] u₀ = u₁) (h2 : g^[2] u₀ = u₂) (h3 : g^[3] u₀ = u₃) :
    (Finset.range 4).image (fun k ↦ g^[k] u₀) = {u₀, u₁, u₂, u₃} := by
  ext z; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨k, hk, hkz⟩ ↦ ?_, fun hz ↦ ?_⟩
  · subst hkz; interval_cases k
    exacts [Or.inl rfl, Or.inr (Or.inl h1), Or.inr (Or.inr (Or.inl h2)),
      Or.inr (Or.inr (Or.inr h3))]
  · rcases hz with rfl | rfl | rfl | rfl
    exacts [⟨0, by decide, rfl⟩, ⟨1, by decide, h1⟩, ⟨2, by decide, h2⟩, ⟨3, by decide, h3⟩]

private lemma dvd_one_add_pow_sub_quadratic {R : Type*} [CommRing R] (y : R) (r : ℕ) :
    y ^ 3 ∣ (1 + y) ^ r - (1 + (r : R) * y + (r.choose 2 : R) * y ^ 2) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨(r.choose 2 : R) + q + q * y, ?_⟩
    rw [pow_succ, eq_add_of_sub_eq' hq, Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; ring

private lemma two_mul_choose_two (r : ℕ) : 2 * r.choose 2 = r * (r - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    cases r with | zero => simp | succ k => simp only [Nat.add_sub_cancel]; ring

private lemma dvd_pow_sub_linear_mod_five {ζ : ℤ_[5]} (hζ4 : ζ ^ 4 = 1) (l r a : ℕ)
    (hr4 : r % 4 = 1) (hra : r % 5 = a % 5) :
    (5 : ℤ_[5]) ^ (l + 2) ∣
      (ζ + 5 ^ (l + 1)) ^ r - (ζ + 5 ^ (l + 1) * (a : ℤ_[5])) := by
  let y : ℤ_[5] := (5 : ℤ_[5]) ^ (l + 1) * ζ ^ 3
  have hbase : ζ + 5 ^ (l + 1) = ζ * (1 + y) := by
    dsimp only [y]; linear_combination -(5 : ℤ_[5]) ^ (l + 1) * hζ4
  have hζr : ζ ^ r = ζ := by
    conv_lhs => rw [← Nat.div_add_mod r 4, pow_add, pow_mul, hζ4, one_pow, one_mul, hr4, pow_one]
  rcases Ideal.mem_span_singleton.mp
      (Ideal.one_add_mul_pow_sub_mem_span_sq ((5 : ℤ_[5]) ^ (l + 1)) (ζ ^ 3) r) with ⟨q, hq⟩
  have hpow2 : ((5 : ℤ_[5]) ^ (l + 1)) ^ 2 = (5 : ℤ_[5]) ^ (2 * l + 2) := by
    rw [← pow_mul, show (l + 1) * 2 = 2 * l + 2 by omega]
  have hdvd1 : (5 : ℤ_[5]) ^ (l + 2) ∣
      (ζ + 5 ^ (l + 1)) ^ r - (ζ + 5 ^ (l + 1) * (r : ℤ_[5])) := by
    rw [show (ζ + 5 ^ (l + 1)) ^ r - (ζ + 5 ^ (l + 1) * (r : ℤ_[5])) =
        5 ^ (2 * l + 2) * (ζ * q) by
      rw [hbase, mul_pow, hζr, show (1 + y) ^ r = 1 + (r : ℤ_[5]) * y + (5 : ℤ_[5]) ^ (2 * l + 2) *
          q by rw [← hpow2]; simpa only [y] using eq_add_of_sub_eq' hq]
      dsimp only [y]; linear_combination ((r : ℤ_[5]) * (5 : ℤ_[5]) ^ (l + 1)) * hζ4]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (5 : ℤ_[5]) (by omega : l + 2 ≤ 2 * l + 2)) _
  have hdvd2 : (5 : ℤ_[5]) ^ (l + 2) ∣
      (ζ + 5 ^ (l + 1) * (r : ℤ_[5])) - (ζ + 5 ^ (l + 1) * (a : ℤ_[5])) := by
    rw [show (ζ + 5 ^ (l + 1) * (r : ℤ_[5])) - (ζ + 5 ^ (l + 1) * (a : ℤ_[5])) =
        5 ^ (l + 1) * ((r : ℤ_[5]) - (a : ℤ_[5])) by ring,
      show l + 2 = (l + 1) + 1 by omega, pow_succ]
    refine mul_dvd_mul_left _ ?_
    rw [five_dvd_iff_toZMod_eq_zero_conj, map_sub, map_natCast, map_natCast,
      ← ZMod.natCast_mod r 5, ← ZMod.natCast_mod a 5, hra, sub_self]
  convert dvd_add hdvd1 hdvd2 using 1; ring

end ExampleHelpers

/-! ### 2. Minimal Decomposition for $m \equiv 17 \pmod{20}$ with $t = 1$ -/

section ExampleT1

/-- Minimal component $M_{l, j} = \bigcup_{a = 1}^4 (\zeta_j + 5^{l+1} a + 5^{l+2} \mathbb{Z}_5)$
for $x \mapsto x^m$ on $\mathbb{Z}_5$ when $m \equiv 17 \pmod{20}$ and $\nu_5(m^2 + 1) = 1$, where
$\zeta_0 = 1$, $\zeta_1 = -1$, $\zeta_2 = \mathfrak{i}$, and $\zeta_3 = -\mathfrak{i}$. -/
noncomputable def minCompZ5ExT1 (l : ℕ) (j : Fin 4) : Set ℤ_[5] :=
  match j.val with
  | 0 => ⋃ a : Fin 4, padicBall 5 (1 + 5 ^ (l + 1) * ((a.val + 1 : ℕ) : ℤ_[5])) (l + 2)
  | 1 => ⋃ a : Fin 4, padicBall 5 (-1 + 5 ^ (l + 1) * ((a.val + 1 : ℕ) : ℤ_[5])) (l + 2)
  | 2 => ⋃ a : Fin 4, padicBall 5 (padicFiveI + 5 ^ (l + 1) * ((a.val + 1 : ℕ) : ℤ_[5])) (l + 2)
  | _ => ⋃ a : Fin 4, padicBall 5 (-padicFiveI + 5 ^ (l + 1) * ((a.val + 1 : ℕ) : ℤ_[5])) (l + 2)

lemma minCompZ5ExT1_def (l : ℕ) (j : Fin 4) :
    minCompZ5ExT1 l j =
      match j.val with
      | 0 => ⋃ a : Fin 4, padicBall 5 (1 + 5 ^ (l + 1) * ((a.val + 1 : ℕ) : ℤ_[5])) (l + 2)
      | 1 => ⋃ a : Fin 4, padicBall 5 (-1 + 5 ^ (l + 1) * ((a.val + 1 : ℕ) : ℤ_[5])) (l + 2)
      | 2 => ⋃ a : Fin 4, padicBall 5 (padicFiveI + 5 ^ (l + 1) * ((a.val + 1 : ℕ) : ℤ_[5])) (l + 2)
      | _ => ⋃ a : Fin 4,
          padicBall 5 (-padicFiveI + 5 ^ (l + 1) * ((a.val + 1 : ℕ) : ℤ_[5])) (l + 2) := rfl

@[simp, grind =]
lemma minCompZ5ExT1_zero (l : ℕ) :
    minCompZ5ExT1 l 0 =
      ⋃ a : Fin 4, padicBall 5 (1 + 5 ^ (l + 1) * ((a.val + 1 : ℕ) : ℤ_[5])) (l + 2) := rfl

@[simp, grind =]
lemma minCompZ5ExT1_one (l : ℕ) :
    minCompZ5ExT1 l 1 =
      ⋃ a : Fin 4, padicBall 5 (-1 + 5 ^ (l + 1) * ((a.val + 1 : ℕ) : ℤ_[5])) (l + 2) := rfl

@[simp, grind =]
lemma minCompZ5ExT1_two (l : ℕ) :
    minCompZ5ExT1 l 2 =
      ⋃ a : Fin 4, padicBall 5 (padicFiveI + 5 ^ (l + 1) * ((a.val + 1 : ℕ) : ℤ_[5])) (l + 2) :=
  rfl

@[simp, grind =]
lemma minCompZ5ExT1_three (l : ℕ) :
    minCompZ5ExT1 l 3 =
      ⋃ a : Fin 4, padicBall 5 (-padicFiveI + 5 ^ (l + 1) * ((a.val + 1 : ℕ) : ℤ_[5])) (l + 2) :=
  rfl

private lemma minCompZ5ExT1_eq_iUnion_activeRoot (l : ℕ) (j : Fin 4) :
    minCompZ5ExT1 l j =
      ⋃ a : Fin 4,
        padicBall 5 (activeRootZ5 j + 5 ^ (l + 1) * ((a.val + 1 : ℕ) : ℤ_[5])) (l + 2) := by
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;> rfl

private lemma minCompZ5ExT1_eq_iUnion_puncturedSubball (l : ℕ) (j : Fin 4) :
    minCompZ5ExT1 l j = ⋃ i : Fin 4, puncturedSubball (activeRootZ5 j) 1 l 0 i := by
  rw [minCompZ5ExT1_eq_iUnion_activeRoot]
  refine Set.iUnion_congr fun i ↦ ?_
  rw [puncturedSubball_def]; simp [show 1 + l + 1 = l + 2 by omega]

private lemma minCompZ5ExT1_subset_ball_one (l : ℕ) (j : Fin 4) :
    minCompZ5ExT1 l j ⊆ padicBall 5 (activeRootZ5 j) 1 := fun _ hx ↦ by
  rw [minCompZ5ExT1_eq_iUnion_puncturedSubball, Set.mem_iUnion] at hx
  rcases hx with ⟨i, hxi⟩
  rw [mem_padicBall_iff_enatVal, enatVal_sub_eq_of_mem_puncturedSubball le_rfl hxi]
  exact_mod_cast (by omega : 1 ≤ l + 1)

private lemma biUnion_minCompZ5ExT1 :
    (⋃ idx : ℕ × Fin 4, minCompZ5ExT1 idx.1 idx.2) =
      (padicBall 5 1 1 \ {1}) ∪ (padicBall 5 (-1) 1 \ {-1}) ∪
        (padicBall 5 padicFiveI 1 \ {padicFiveI}) ∪
        (padicBall 5 (-padicFiveI) 1 \ {-padicFiveI}) := by
  rw [show (⋃ idx : ℕ × Fin 4, minCompZ5ExT1 idx.1 idx.2) =
      ⋃ j : Fin 4, ⋃ l : ℕ, minCompZ5ExT1 l j by
    ext x; simp only [Set.mem_iUnion, Prod.exists]
    exact ⟨fun ⟨l, j, h⟩ ↦ ⟨j, l, h⟩, fun ⟨j, l, h⟩ ↦ ⟨l, j, h⟩⟩]
  refine iUnion_fin4_activeRoots _ fun j ↦ ?_
  rw [← biUnion_puncturedSubball (activeRootZ5 j) (t := 1) le_rfl]
  ext x; simp only [minCompZ5ExT1_eq_iUnion_puncturedSubball, Set.mem_iUnion]
  refine ⟨fun ⟨l, i, hx⟩ ↦ ⟨l, 0, i, hx⟩, fun ⟨l, a, i, hx⟩ ↦ ⟨l, i, ?_⟩⟩
  have ha0 : a = 0 := Fin.ext (by have := a.isLt; simp at this; omega)
  rwa [ha0] at hx

private lemma pairwise_disjoint_minCompZ5ExT1 :
    Pairwise (fun p q : ℕ × Fin 4 ↦ Disjoint (minCompZ5ExT1 p.1 p.2) (minCompZ5ExT1 q.1 q.2)) := by
  rintro ⟨l₁, j₁⟩ ⟨l₂, j₂⟩ hne
  by_cases hj : j₁ = j₂
  · subst hj; have hl_ne : l₁ ≠ l₂ := fun hl ↦ hne (by subst hl; rfl)
    rw [Set.disjoint_left]; intro _ hx₁ hx₂
    rw [minCompZ5ExT1_eq_iUnion_puncturedSubball, Set.mem_iUnion] at hx₁ hx₂
    rcases hx₁ with ⟨_, hi₁⟩; rcases hx₂ with ⟨_, hi₂⟩
    have heq : l₁ + 1 = l₂ + 1 := by
      exact_mod_cast (enatVal_sub_eq_of_mem_puncturedSubball le_rfl hi₁).symm.trans
        (enatVal_sub_eq_of_mem_puncturedSubball le_rfl hi₂)
    exact hl_ne (by omega)
  · exact (disjoint_padicBall_activeRootZ5 hj).mono
      (minCompZ5ExT1_subset_ball_one l₁ j₁) (minCompZ5ExT1_subset_ball_one l₂ j₂)

private lemma isMinimalSubset_minCompZ5ExT1 {m : ℕ} (hm : 2 ≤ m) (hm20 : m % 20 = 17)
    (ht : padicValNat 5 (m ^ 2 + 1) = 1) (l : ℕ) (j : Fin 4) :
    Dynamics.IsMinimalSubset (monomialMap 5 m) (minCompZ5ExT1 l j) := by
  have hm5 : m % 5 = 2 := by omega
  have hm4 : m % 4 = 1 := by omega
  have hm2_mod4 : m ^ 2 % 4 = 1 := by rw [sq, Nat.mul_mod, hm4]
  have hm3_mod4 : m ^ 3 % 4 = 1 := by rw [pow_succ, Nat.mul_mod, hm2_mod4, hm4]
  have hm2_mod5 : m ^ 2 % 5 = 4 := by rw [sq, Nat.mul_mod, hm5]
  have hm3_mod5 : m ^ 3 % 5 = 3 := by rw [pow_succ, Nat.mul_mod, hm2_mod5, hm5]
  rcases activeRootZ5_pow_m2_m4 hm hm4 j with ⟨hζm2, hζm4⟩
  have hg := (growsAtLevel_four_orbit_of_shellCenter (l := l) hm (Or.inl hm5) ht
    (activeRootZ5_pow_four j) hζm2 hζm4 (0 : Fin (5 ^ (1 - 1))) (0 : Fin 4)).2
  have hmin := isMinimalSubset_of_growsAtLevel (by decide : 3 ≤ 5) (by omega : 2 ≤ 1 + l + 1) hg
  rw [eval_monomialPoly] at hmin
  have hL : 1 + l + 1 = l + 2 := by omega
  let c0 : ℤ_[5] := activeRootZ5 j + 5 ^ (l + 1)
  have hiter : ∀ k a : ℕ, m ^ k % 4 = 1 → m ^ k % 5 = a % 5 →
      (evalModPow (monomialPoly 5 m) (1 + l + 1))^[k] (PadicInt.toZModPow (1 + l + 1) c0) =
        PadicInt.toZModPow (1 + l + 1) (activeRootZ5 j + 5 ^ (l + 1) * (a : ℤ_[5])) := by
    intro k a hk4 hka
    rw [evalModPow_iterate_toZModPow, monomialPoly_eval_iter]
    exact ((PadicInt.toZModPow_eq_iff_dvd_sub (1 + l + 1)).mpr
      (hL ▸ dvd_pow_sub_linear_mod_five (activeRootZ5_pow_four j) l (m ^ k) a hk4 hka)).symm
  have horb : (Finset.range 4).image
        (fun k ↦ (evalModPow (monomialPoly 5 m) (1 + l + 1))^[k]
          (PadicInt.toZModPow (1 + l + 1) (shellCenter5 (activeRootZ5 j) 1 l 0 0))) =
      {PadicInt.toZModPow (1 + l + 1) (activeRootZ5 j + 5 ^ (l + 1) * ((1 : ℕ) : ℤ_[5])),
       PadicInt.toZModPow (1 + l + 1) (activeRootZ5 j + 5 ^ (l + 1) * ((2 : ℕ) : ℤ_[5])),
       PadicInt.toZModPow (1 + l + 1) (activeRootZ5 j + 5 ^ (l + 1) * ((4 : ℕ) : ℤ_[5])),
       PadicInt.toZModPow (1 + l + 1) (activeRootZ5 j + 5 ^ (l + 1) * ((3 : ℕ) : ℤ_[5]))} := by
    rw [show shellCenter5 (activeRootZ5 j) 1 l 0 0 = c0 by simp [shellCenter5_def, c0],
      orbit_four_image_eq (evalModPow (monomialPoly 5 m) (1 + l + 1)) _ _ _ _
        (hiter 1 2 (by simpa using hm4) (by simpa using hm5))
        (hiter 2 4 hm2_mod4 hm2_mod5) (hiter 3 3 hm3_mod4 hm3_mod5)]
    simp [c0]
  rw [horb, cycleCylinder_quad_toZModPow, hL] at hmin
  convert hmin using 1
  rw [minCompZ5ExT1_eq_iUnion_activeRoot]
  ext x; simp only [Set.mem_union, Set.mem_iUnion]
  refine ⟨fun ⟨a, hx⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rcases fin4_cases a with rfl | rfl | rfl | rfl
    exacts [Or.inl (Or.inl (Or.inl hx)), Or.inl (Or.inl (Or.inr hx)), Or.inr hx, Or.inl (Or.inr hx)]
  · rcases hx with ((hx | hx) | hx) | hx
    exacts [⟨0, hx⟩, ⟨1, hx⟩, ⟨3, hx⟩, ⟨2, hx⟩]

/-- Minimal decomposition of $x \mapsto x^m$ on $\mathbb{Z}_5$ for $m \ge 2$ with
$m \equiv 17 \pmod{20}$ and $\nu_5(m^2 + 1) = 1$: the fixed-point set is
$\{0, 1, -1, \mathfrak{i}, -\mathfrak{i}\}$, the minimal components are the four-ball unions
`minCompZ5ExT1 l j`, and $5\mathbb{Z}_5$ is the attracting basin of $\{0\}$. -/
theorem example_Z5_mod20_eq_17_t1 {m : ℕ} (hm : 2 ≤ m) (hm20 : m % 20 = 17)
    (ht : padicValNat 5 (m ^ 2 + 1) = 1) :
    IsMinimalDecomposition (monomialMap 5 m) {0, 1, -1, padicFiveI, -padicFiveI}
      (fun idx : ℕ × Fin 4 ↦ minCompZ5ExT1 idx.1 idx.2) (padicBall 5 0 1 \ {0}) ∧
    {x : ℤ_[5] | Function.IsFixedPt (monomialMap 5 m) x} =
      {0, 1, -1, padicFiveI, -padicFiveI} ∧
    attractingBasin (monomialMap 5 m) {0} = padicBall 5 0 1 := by
  classical
  refine isMinimalDecomposition_mod20_eq_17 hm (by omega)
    (fun idx : ℕ × Fin 4 ↦ minCompZ5ExT1 idx.1 idx.2)
    biUnion_minCompZ5ExT1 pairwise_disjoint_minCompZ5ExT1 ?_
  rintro ⟨l, j⟩
  refine ⟨?_, ?_, isMinimalSubset_minCompZ5ExT1 hm hm20 ht l j⟩
  · rw [minCompZ5ExT1_eq_iUnion_activeRoot]
    exact isClopen_iUnion_of_finite fun _ ↦ isClopen_padicBall 5 _ _
  · rw [minCompZ5ExT1_eq_iUnion_activeRoot]
    refine ⟨Finset.univ.image (fun a : Fin 4 ↦
      (activeRootZ5 j + 5 ^ (l + 1) * ((a.val + 1 : ℕ) : ℤ_[5]), l + 2)), ?_⟩
    ext x; simp only [Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and, exists_prop]
    exact ⟨fun ⟨a, hx⟩ ↦ ⟨_, ⟨a, rfl⟩, hx⟩, fun ⟨_, ⟨a, rfl⟩, hx⟩ ↦ ⟨a, hx⟩⟩

/-- Non-vacuity witness for `example_Z5_mod20_eq_17_t1`: $m = 17$ satisfies $m \ge 2$,
$m \equiv 17 \pmod{20}$, and $\nu_5(17^2 + 1) = \nu_5(290) = 1$. -/
theorem witness_example_Z5_mod20_eq_17_t1 :
    2 ≤ 17 ∧ 17 % 20 = 17 ∧ padicValNat 5 (17 ^ 2 + 1) = 1 :=
  ⟨by decide, by decide,
    padicValNat_five_eq_of_eq_mul (q := 58) (by decide) (by decide) (by decide)⟩

end ExampleT1

/-! ### 3. Minimal Decomposition for $m \equiv 17 \pmod{20}$ with $t = 2$ -/

section ExampleT2

/-- Minimal component $M_{l, i, j}$ for $x \mapsto x^m$ on $\mathbb{Z}_5$ when
$m \equiv 17 \pmod{20}$ and $\nu_5(m^2 + 1) = 2$, indexed by level shift $l \in \mathbb{N}$,
digit $i \in \mathrm{Fin}\,5$, and Teichmüller root index $j \in \mathrm{Fin}\,4$
($\zeta_0 = 1, \zeta_1 = -1, \zeta_2 = \mathfrak{i}, \zeta_3 = -\mathfrak{i}$). -/
noncomputable def minCompZ5ExT2 (l : ℕ) (i : Fin 5) (j : Fin 4) : Set ℤ_[5] :=
  match j.val with
  | 0 =>
    padicBall 5 (1 + 5 ^ (l + 1) + 5 ^ (l + 2) * ↑i.val) (l + 3) ∪
    padicBall 5 (1 + 5 ^ (l + 1) * 7 + 5 ^ (2 * l + 2) + 5 ^ (l + 2) * (2 * ↑i.val)) (l + 3) ∪
    padicBall 5 (1 + 5 ^ (l + 1) * 24 + 5 ^ (2 * l + 2) + 5 ^ (l + 2) * (4 * ↑i.val)) (l + 3) ∪
    padicBall 5 (1 + 5 ^ (l + 1) * 18 + 5 ^ (2 * l + 2) * 3 + 5 ^ (l + 2) * (3 * ↑i.val)) (l + 3)
  | 1 =>
    padicBall 5 (-1 + 5 ^ (l + 1) + 5 ^ (l + 2) * ↑i.val) (l + 3) ∪
    padicBall 5 (-1 + 5 ^ (l + 1) * 7 + 5 ^ (2 * l + 2) * 4 + 5 ^ (l + 2) * (2 * ↑i.val)) (l + 3) ∪
    padicBall 5 (-1 + 5 ^ (l + 1) * 24 + 5 ^ (2 * l + 2) * 4 + 5 ^ (l + 2) * (4 * ↑i.val)) (l + 3)
      ∪
    padicBall 5 (-1 + 5 ^ (l + 1) * 18 + 5 ^ (2 * l + 2) * 2 + 5 ^ (l + 2) * (3 * ↑i.val)) (l + 3)
  | 2 =>
    padicBall 5 (padicFiveI + 5 ^ (l + 1) + 5 ^ (l + 2) * ↑i.val) (l + 3) ∪
    padicBall 5 (padicFiveI + 5 ^ (l + 1) * 7 - 5 ^ (2 * l + 2) * padicFiveI +
      5 ^ (l + 2) * (2 * ↑i.val)) (l + 3) ∪
    padicBall 5 (padicFiveI + 5 ^ (l + 1) * 24 - 5 ^ (2 * l + 2) * padicFiveI +
      5 ^ (l + 2) * (4 * ↑i.val)) (l + 3) ∪
    padicBall 5 (padicFiveI + 5 ^ (l + 1) * 18 + 5 ^ (2 * l + 2) * 2 * padicFiveI +
      5 ^ (l + 2) * (3 * ↑i.val)) (l + 3)
  | _ =>
    padicBall 5 (-padicFiveI + 5 ^ (l + 1) + 5 ^ (l + 2) * ↑i.val) (l + 3) ∪
    padicBall 5 (-padicFiveI + 5 ^ (l + 1) * 7 + 5 ^ (2 * l + 2) * padicFiveI +
      5 ^ (l + 2) * (2 * ↑i.val)) (l + 3) ∪
    padicBall 5 (-padicFiveI + 5 ^ (l + 1) * 24 + 5 ^ (2 * l + 2) * padicFiveI +
      5 ^ (l + 2) * (4 * ↑i.val)) (l + 3) ∪
    padicBall 5 (-padicFiveI + 5 ^ (l + 1) * 18 - 5 ^ (2 * l + 2) * 2 * padicFiveI +
      5 ^ (l + 2) * (3 * ↑i.val)) (l + 3)

lemma minCompZ5ExT2_def (l : ℕ) (i : Fin 5) (j : Fin 4) :
    minCompZ5ExT2 l i j =
      match j.val with
      | 0 =>
        padicBall 5 (1 + 5 ^ (l + 1) + 5 ^ (l + 2) * ↑i.val) (l + 3) ∪
        padicBall 5 (1 + 5 ^ (l + 1) * 7 + 5 ^ (2 * l + 2) + 5 ^ (l + 2) * (2 * ↑i.val)) (l + 3) ∪
        padicBall 5 (1 + 5 ^ (l + 1) * 24 + 5 ^ (2 * l + 2) + 5 ^ (l + 2) * (4 * ↑i.val)) (l + 3)
          ∪
        padicBall 5 (1 + 5 ^ (l + 1) * 18 + 5 ^ (2 * l + 2) * 3 +
          5 ^ (l + 2) * (3 * ↑i.val)) (l + 3)
      | 1 =>
        padicBall 5 (-1 + 5 ^ (l + 1) + 5 ^ (l + 2) * ↑i.val) (l + 3) ∪
        padicBall 5 (-1 + 5 ^ (l + 1) * 7 + 5 ^ (2 * l + 2) * 4 +
          5 ^ (l + 2) * (2 * ↑i.val)) (l + 3) ∪
        padicBall 5 (-1 + 5 ^ (l + 1) * 24 + 5 ^ (2 * l + 2) * 4 +
          5 ^ (l + 2) * (4 * ↑i.val)) (l + 3) ∪
        padicBall 5 (-1 + 5 ^ (l + 1) * 18 + 5 ^ (2 * l + 2) * 2 +
          5 ^ (l + 2) * (3 * ↑i.val)) (l + 3)
      | 2 =>
        padicBall 5 (padicFiveI + 5 ^ (l + 1) + 5 ^ (l + 2) * ↑i.val) (l + 3) ∪
        padicBall 5 (padicFiveI + 5 ^ (l + 1) * 7 - 5 ^ (2 * l + 2) * padicFiveI +
          5 ^ (l + 2) * (2 * ↑i.val)) (l + 3) ∪
        padicBall 5 (padicFiveI + 5 ^ (l + 1) * 24 - 5 ^ (2 * l + 2) * padicFiveI +
          5 ^ (l + 2) * (4 * ↑i.val)) (l + 3) ∪
        padicBall 5 (padicFiveI + 5 ^ (l + 1) * 18 + 5 ^ (2 * l + 2) * 2 * padicFiveI +
          5 ^ (l + 2) * (3 * ↑i.val)) (l + 3)
      | _ =>
        padicBall 5 (-padicFiveI + 5 ^ (l + 1) + 5 ^ (l + 2) * ↑i.val) (l + 3) ∪
        padicBall 5 (-padicFiveI + 5 ^ (l + 1) * 7 + 5 ^ (2 * l + 2) * padicFiveI +
          5 ^ (l + 2) * (2 * ↑i.val)) (l + 3) ∪
        padicBall 5 (-padicFiveI + 5 ^ (l + 1) * 24 + 5 ^ (2 * l + 2) * padicFiveI +
          5 ^ (l + 2) * (4 * ↑i.val)) (l + 3) ∪
        padicBall 5 (-padicFiveI + 5 ^ (l + 1) * 18 - 5 ^ (2 * l + 2) * 2 * padicFiveI +
          5 ^ (l + 2) * (3 * ↑i.val)) (l + 3) := rfl

@[simp, grind =]
lemma minCompZ5ExT2_zero (l : ℕ) (i : Fin 5) :
    minCompZ5ExT2 l i 0 =
      padicBall 5 (1 + 5 ^ (l + 1) + 5 ^ (l + 2) * ↑i.val) (l + 3) ∪
      padicBall 5 (1 + 5 ^ (l + 1) * 7 + 5 ^ (2 * l + 2) + 5 ^ (l + 2) * (2 * ↑i.val)) (l + 3) ∪
      padicBall 5 (1 + 5 ^ (l + 1) * 24 + 5 ^ (2 * l + 2) + 5 ^ (l + 2) * (4 * ↑i.val)) (l + 3) ∪
      padicBall 5 (1 + 5 ^ (l + 1) * 18 + 5 ^ (2 * l + 2) * 3 +
        5 ^ (l + 2) * (3 * ↑i.val)) (l + 3) := rfl

@[simp, grind =]
lemma minCompZ5ExT2_one (l : ℕ) (i : Fin 5) :
    minCompZ5ExT2 l i 1 =
      padicBall 5 (-1 + 5 ^ (l + 1) + 5 ^ (l + 2) * ↑i.val) (l + 3) ∪
      padicBall 5 (-1 + 5 ^ (l + 1) * 7 + 5 ^ (2 * l + 2) * 4 +
        5 ^ (l + 2) * (2 * ↑i.val)) (l + 3) ∪
      padicBall 5 (-1 + 5 ^ (l + 1) * 24 + 5 ^ (2 * l + 2) * 4 +
        5 ^ (l + 2) * (4 * ↑i.val)) (l + 3) ∪
      padicBall 5 (-1 + 5 ^ (l + 1) * 18 + 5 ^ (2 * l + 2) * 2 +
        5 ^ (l + 2) * (3 * ↑i.val)) (l + 3) := rfl

@[simp, grind =]
lemma minCompZ5ExT2_two (l : ℕ) (i : Fin 5) :
    minCompZ5ExT2 l i 2 =
      padicBall 5 (padicFiveI + 5 ^ (l + 1) + 5 ^ (l + 2) * ↑i.val) (l + 3) ∪
      padicBall 5 (padicFiveI + 5 ^ (l + 1) * 7 - 5 ^ (2 * l + 2) * padicFiveI +
        5 ^ (l + 2) * (2 * ↑i.val)) (l + 3) ∪
      padicBall 5 (padicFiveI + 5 ^ (l + 1) * 24 - 5 ^ (2 * l + 2) * padicFiveI +
        5 ^ (l + 2) * (4 * ↑i.val)) (l + 3) ∪
      padicBall 5 (padicFiveI + 5 ^ (l + 1) * 18 + 5 ^ (2 * l + 2) * 2 * padicFiveI +
        5 ^ (l + 2) * (3 * ↑i.val)) (l + 3) := rfl

@[simp, grind =]
lemma minCompZ5ExT2_three (l : ℕ) (i : Fin 5) :
    minCompZ5ExT2 l i 3 =
      padicBall 5 (-padicFiveI + 5 ^ (l + 1) + 5 ^ (l + 2) * ↑i.val) (l + 3) ∪
      padicBall 5 (-padicFiveI + 5 ^ (l + 1) * 7 + 5 ^ (2 * l + 2) * padicFiveI +
        5 ^ (l + 2) * (2 * ↑i.val)) (l + 3) ∪
      padicBall 5 (-padicFiveI + 5 ^ (l + 1) * 24 + 5 ^ (2 * l + 2) * padicFiveI +
        5 ^ (l + 2) * (4 * ↑i.val)) (l + 3) ∪
      padicBall 5 (-padicFiveI + 5 ^ (l + 1) * 18 - 5 ^ (2 * l + 2) * 2 * padicFiveI +
        5 ^ (l + 2) * (3 * ↑i.val)) (l + 3) := rfl

private noncomputable def t2QuadCoeff (j : Fin 4) (k : Fin 3) : ℤ_[5] :=
  match j.val, k.val with
  | 0, 0 | 0, 1 => 1 | 0, _ => 3
  | 1, 0 | 1, 1 => 4 | 1, _ => 2
  | 2, 0 | 2, 1 => -padicFiveI | 2, _ => 2 * padicFiveI
  | _, 0 | _, 1 => padicFiveI | _, _ => -2 * padicFiveI

private noncomputable def t2Center (l : ℕ) (i : Fin 5) (j : Fin 4) (k : Fin 4) : ℤ_[5] :=
  match k.val with
  | 0 => activeRootZ5 j + 5 ^ (l + 1) + 5 ^ (l + 2) * ↑i.val
  | 1 => activeRootZ5 j + 5 ^ (l + 1) * 7 + 5 ^ (2 * l + 2) * t2QuadCoeff j 0 +
      5 ^ (l + 2) * (2 * ↑i.val)
  | 2 => activeRootZ5 j + 5 ^ (l + 1) * 24 + 5 ^ (2 * l + 2) * t2QuadCoeff j 1 +
      5 ^ (l + 2) * (4 * ↑i.val)
  | _ => activeRootZ5 j + 5 ^ (l + 1) * 18 + 5 ^ (2 * l + 2) * t2QuadCoeff j 2 +
      5 ^ (l + 2) * (3 * ↑i.val)

private lemma minCompZ5ExT2_eq_union_t2Center (l : ℕ) (i : Fin 5) (j : Fin 4) :
    minCompZ5ExT2 l i j =
      padicBall 5 (t2Center l i j 0) (l + 3) ∪ padicBall 5 (t2Center l i j 1) (l + 3) ∪
      padicBall 5 (t2Center l i j 2) (l + 3) ∪ padicBall 5 (t2Center l i j 3) (l + 3) := by
  rcases fin4_cases j with rfl | rfl | rfl | rfl
  · simp [minCompZ5ExT2_zero, t2Center, t2QuadCoeff, activeRootZ5_def]
  · simp [minCompZ5ExT2_one, t2Center, t2QuadCoeff, activeRootZ5_def]
  · simp [minCompZ5ExT2_two, t2Center, t2QuadCoeff, activeRootZ5_def, sub_eq_add_neg, mul_assoc]
  · simp [minCompZ5ExT2_three, t2Center, t2QuadCoeff, activeRootZ5_def, sub_eq_add_neg, mul_assoc]

private lemma dvd_pow_sub_t2Center {ζ d : ℤ_[5]} (hζ4 : ζ ^ 4 = 1) (l r a b : ℕ) (i : Fin 5)
    (hr4 : r % 4 = 1) (hra : r % 25 = a % 25) (hrb : r % 5 = b % 5)
    (hd : (5 : ℤ_[5]) ∣ (r.choose 2 : ℤ_[5]) * ζ ^ 3 - d) :
    (5 : ℤ_[5]) ^ (l + 3) ∣
      (ζ + 5 ^ (l + 1) + 5 ^ (l + 2) * ↑i.val) ^ r -
        (ζ + 5 ^ (l + 1) * (a : ℤ_[5]) + 5 ^ (2 * l + 2) * d +
          5 ^ (l + 2) * ((b : ℤ_[5]) * ↑i.val)) := by
  let w : ℤ_[5] := 1 + 5 * ↑i.val
  let y : ℤ_[5] := (5 : ℤ_[5]) ^ (l + 1) * (ζ ^ 3 * w)
  have hp12 : (5 : ℤ_[5]) ^ (l + 2) = (5 : ℤ_[5]) ^ (l + 1) * 5 := pow_succ _ _
  have hp2 : ((5 : ℤ_[5]) ^ (l + 1)) ^ 2 = (5 : ℤ_[5]) ^ (2 * l + 2) := by
    rw [← pow_mul, show (l + 1) * 2 = 2 * l + 2 by omega]
  have hp3 : ((5 : ℤ_[5]) ^ (l + 1)) ^ 3 = (5 : ℤ_[5]) ^ (3 * l + 3) := by
    rw [← pow_mul, show (l + 1) * 3 = 3 * l + 3 by omega]
  have hp23 : (5 : ℤ_[5]) ^ (2 * l + 3) = (5 : ℤ_[5]) ^ (2 * l + 2) * 5 := pow_succ _ _
  have hbase : ζ + 5 ^ (l + 1) + 5 ^ (l + 2) * ↑i.val = ζ * (1 + y) := by
    dsimp only [y, w]; rw [hp12]; linear_combination -(5 : ℤ_[5]) ^ (l + 1) * w * hζ4
  have hζr : ζ ^ r = ζ := by
    conv_lhs => rw [← Nat.div_add_mod r 4, pow_add, pow_mul, hζ4, one_pow, one_mul, hr4, pow_one]
  rcases dvd_one_add_pow_sub_quadratic y r with ⟨q, hq⟩
  have hζ7 : ζ ^ 7 = ζ ^ 3 := by linear_combination ζ ^ 3 * hζ4
  have hterm : (ζ + 5 ^ (l + 1) + 5 ^ (l + 2) * ↑i.val) ^ r -
        (ζ + 5 ^ (l + 1) * (a : ℤ_[5]) + 5 ^ (2 * l + 2) * d +
          5 ^ (l + 2) * ((b : ℤ_[5]) * ↑i.val)) =
      5 ^ (l + 1) * ((r : ℤ_[5]) - (a : ℤ_[5])) +
        5 ^ (l + 2) * (((r : ℤ_[5]) - (b : ℤ_[5])) * ↑i.val) +
        5 ^ (2 * l + 2) * ((r.choose 2 : ℤ_[5]) * ζ ^ 3 - d) +
        5 ^ (2 * l + 3) * ((r.choose 2 : ℤ_[5]) * ζ ^ 3 * (2 * ↑i.val + 5 * (↑i.val) ^ 2)) +
        5 ^ (3 * l + 3) * (ζ * (ζ ^ 3 * w) ^ 3 * q) := by
    rw [hbase, mul_pow, hζr, eq_add_of_sub_eq' hq]
    have hy1 : ζ * ((r : ℤ_[5]) * y) =
        5 ^ (l + 1) * (r : ℤ_[5]) + 5 ^ (l + 2) * ((r : ℤ_[5]) * ↑i.val) := by
      dsimp only [y, w]; rw [hp12]
      linear_combination ((r : ℤ_[5]) * (5 : ℤ_[5]) ^ (l + 1) * (1 + 5 * ↑i.val)) * hζ4
    have hy2 : ζ * ((r.choose 2 : ℤ_[5]) * y ^ 2) =
        5 ^ (2 * l + 2) * ((r.choose 2 : ℤ_[5]) * ζ ^ 3) + 5 ^ (2 * l + 3) *
          ((r.choose 2 : ℤ_[5]) * ζ ^ 3 * (2 * ↑i.val + 5 * (↑i.val) ^ 2)) := by
      dsimp only [y]; rw [mul_pow, hp2, hp23]; dsimp only [w]
      linear_combination ((r.choose 2 : ℤ_[5]) * (5 : ℤ_[5]) ^ (2 * l + 2) *
        (1 + 5 * ↑i.val) ^ 2) * hζ7
    have hy3 : ζ * (y ^ 3 * q) = 5 ^ (3 * l + 3) * (ζ * (ζ ^ 3 * w) ^ 3 * q) := by
      dsimp only [y]; rw [mul_pow, hp3]; ring
    linear_combination hy1 + hy2 + hy3
  rw [hterm]
  have hdvd_ra : (5 : ℤ_[5]) ^ 2 ∣ (r : ℤ_[5]) - (a : ℤ_[5]) := by
    have h2 : ((5 : ℕ) : ℤ_[5]) ^ 2 ∣ (r : ℤ_[5]) - (a : ℤ_[5]) := by
      rw [← PadicInt.toZModPow_eq_iff_dvd_sub 2]; simp only [map_natCast]
      rw [← ZMod.natCast_mod r (5 ^ 2), ← ZMod.natCast_mod a (5 ^ 2)]
      exact congrArg Nat.cast hra.symm
    simpa using h2
  have hdvd_rb : (5 : ℤ_[5]) ∣ (r : ℤ_[5]) - (b : ℤ_[5]) := by
    rw [five_dvd_iff_toZMod_eq_zero_conj, map_sub, map_natCast, map_natCast,
      ← ZMod.natCast_mod r 5, ← ZMod.natCast_mod b 5, hrb, sub_self]
  refine dvd_add (dvd_add (dvd_add (dvd_add ?_ ?_) ?_) ?_) ?_
  · rw [show l + 3 = (l + 1) + 2 by omega, pow_add]; exact mul_dvd_mul_left _ hdvd_ra
  · rw [show l + 3 = (l + 2) + 1 by omega, pow_succ]
    exact mul_dvd_mul_left _ (dvd_mul_of_dvd_left hdvd_rb _)
  · exact (pow_dvd_pow (5 : ℤ_[5]) (by omega : l + 3 ≤ 2 * l + 3)).trans
      (by rw [pow_succ]; exact mul_dvd_mul_left _ hd)
  · exact dvd_mul_of_dvd_left (pow_dvd_pow (5 : ℤ_[5]) (by omega : l + 3 ≤ 2 * l + 3)) _
  · exact dvd_mul_of_dvd_left (pow_dvd_pow (5 : ℤ_[5]) (by omega : l + 3 ≤ 3 * l + 3)) _

private lemma mod25_eq_seven_of_mod20_eq_17_t2 {m : ℕ} (hm20 : m % 20 = 17)
    (ht : padicValNat 5 (m ^ 2 + 1) = 2) : m % 25 = 7 := by
  rcases exists_pow_five_mul_not_dvd (Nat.succ_ne_zero (m ^ 2)) with ⟨q, hq, _⟩
  rw [ht] at hq
  have h25 : (m ^ 2 + 1) % 25 = 0 := by omega
  have hmod : (m % 25 * (m % 25) + 1) % 25 = 0 := by
    rw [Nat.add_mod, ← Nat.mul_mod, ← sq, ← Nat.add_mod]; exact h25
  have hm5 : (m % 25) % 5 = 2 := by omega
  have hlt : m % 25 < 25 := Nat.mod_lt m (by decide)
  generalize m % 25 = r at hmod hm5 hlt ⊢
  have hcases : r = 2 ∨ r = 7 ∨ r = 12 ∨ r = 17 ∨ r = 22 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl <;> omega

private lemma dvd_t2QuadCoeff {r : ℕ} (j : Fin 4) (k : Fin 3)
    (hchoose : r.choose 2 % 5 = if k = 2 then 3 else 1) :
    (5 : ℤ_[5]) ∣ (r.choose 2 : ℤ_[5]) * (activeRootZ5 j) ^ 3 - t2QuadCoeff j k := by
  have hstep : ∀ c : ℕ, r.choose 2 % 5 = c →
      (5 : ℤ_[5]) ∣ (c : ℤ_[5]) * (activeRootZ5 j) ^ 3 - t2QuadCoeff j k →
      (5 : ℤ_[5]) ∣ (r.choose 2 : ℤ_[5]) * (activeRootZ5 j) ^ 3 - t2QuadCoeff j k := by
    intro c hc h2
    have h1 : (5 : ℤ_[5]) ∣ ((r.choose 2 : ℤ_[5]) - (c : ℤ_[5])) * (activeRootZ5 j) ^ 3 :=
      dvd_mul_of_dvd_left (by
        rw [five_dvd_iff_toZMod_eq_zero_conj, map_sub, map_natCast, map_natCast,
          ← ZMod.natCast_mod (r.choose 2) 5, hc, sub_self]) _
    simpa [sub_mul] using dvd_add h1 h2
  have hni3 : (-padicFiveI) ^ 3 = padicFiveI := by
    rw [show (-padicFiveI) ^ 3 = -(padicFiveI ^ 3) by ring, padicFiveI_pow_three, neg_neg]
  rcases fin4_cases j with rfl | rfl | rfl | rfl <;>
    rcases fin3_cases k with rfl | rfl | rfl <;>
    simp only [Fin.reduceEq, ite_true, ite_false] at hchoose
  · exact hstep 1 hchoose (by simp [activeRootZ5_def, t2QuadCoeff])
  · exact hstep 1 hchoose (by simp [activeRootZ5_def, t2QuadCoeff])
  · exact hstep 3 hchoose (by simp [activeRootZ5_def, t2QuadCoeff])
  · exact hstep 1 hchoose ⟨-1, by simp [activeRootZ5_def, t2QuadCoeff]; norm_num⟩
  · exact hstep 1 hchoose ⟨-1, by simp [activeRootZ5_def, t2QuadCoeff]; norm_num⟩
  · exact hstep 3 hchoose ⟨-1, by simp [activeRootZ5_def, t2QuadCoeff]; norm_num⟩
  · exact hstep 1 hchoose (by simp [activeRootZ5_def, t2QuadCoeff, padicFiveI_pow_three])
  · exact hstep 1 hchoose (by simp [activeRootZ5_def, t2QuadCoeff, padicFiveI_pow_three])
  · exact hstep 3 hchoose ⟨-padicFiveI, by
      simp [activeRootZ5_def, t2QuadCoeff, padicFiveI_pow_three]; ring⟩
  · exact hstep 1 hchoose (by simp [activeRootZ5_def, t2QuadCoeff, hni3])
  · exact hstep 1 hchoose (by simp [activeRootZ5_def, t2QuadCoeff, hni3])
  · exact hstep 3 hchoose ⟨padicFiveI, by simp [activeRootZ5_def, t2QuadCoeff, hni3]; ring⟩

private lemma orbit_eq_t2Centers_and_grows {m : ℕ} (hm : 2 ≤ m) (hm20 : m % 20 = 17)
    (ht : padicValNat 5 (m ^ 2 + 1) = 2) (l : ℕ) (i : Fin 5) (j : Fin 4) :
    let σ := {PadicInt.toZModPow (l + 3) (t2Center l i j 0),
              PadicInt.toZModPow (l + 3) (t2Center l i j 1),
              PadicInt.toZModPow (l + 3) (t2Center l i j 2),
              PadicInt.toZModPow (l + 3) (t2Center l i j 3)}
    GrowsAtLevel (monomialPoly 5 m) (l + 3) 4 σ ∧
      cycleCylinder (l + 3) σ = minCompZ5ExT2 l i j := by
  intro σ
  have hm5 : m % 5 = 2 := by omega
  have hm4 : m % 4 = 1 := by omega
  have hm25 : m % 25 = 7 := mod25_eq_seven_of_mod20_eq_17_t2 hm20 ht
  have hm2_mod4 : m ^ 2 % 4 = 1 := by rw [sq, Nat.mul_mod, hm4]
  have hm3_mod4 : m ^ 3 % 4 = 1 := by rw [pow_succ, Nat.mul_mod, hm2_mod4, hm4]
  have hm2_mod25 : m ^ 2 % 25 = 24 := by rw [sq, Nat.mul_mod, hm25]
  have hm3_mod25 : m ^ 3 % 25 = 18 := by rw [pow_succ, Nat.mul_mod, hm2_mod25, hm25]
  have hc1 : m.choose 2 % 5 = 1 := by
    have := two_mul_choose_two m
    have : (m * (m - 1)) % 5 = 2 := by rw [Nat.mul_mod, hm5, show (m - 1) % 5 = 1 by omega]
    omega
  have hc2 : (m ^ 2).choose 2 % 5 = 1 := by
    have := two_mul_choose_two (m ^ 2)
    have : (m ^ 2 * (m ^ 2 - 1)) % 5 = 2 := by
      rw [Nat.mul_mod, show m ^ 2 % 5 = 4 by omega, show (m ^ 2 - 1) % 5 = 3 by omega]
    omega
  have hc3 : (m ^ 3).choose 2 % 5 = 3 := by
    have := two_mul_choose_two (m ^ 3)
    have : (m ^ 3 * (m ^ 3 - 1)) % 5 = 1 := by
      rw [Nat.mul_mod, show m ^ 3 % 5 = 3 by omega, show (m ^ 3 - 1) % 5 = 2 by omega]
    omega
  rcases activeRootZ5_pow_m2_m4 hm hm4 j with ⟨hζm2, hζm4⟩
  let i' : Fin (5 ^ (2 - 1)) := ⟨i.val, by simp [i.isLt]⟩
  have hg := (growsAtLevel_four_orbit_of_shellCenter (l := l) hm (Or.inl hm5) ht
    (activeRootZ5_pow_four j) hζm2 hζm4 i' (0 : Fin 4)).2
  rw [show 2 + l + 1 = l + 3 by omega,
    show shellCenter5 (activeRootZ5 j) 2 l i' 0 = t2Center l i j 0 by
      simp [shellCenter5_def, t2Center, i']] at hg
  have hstep : ∀ (n a b : ℕ) (k : Fin 3) (c : ℤ_[5]),
      m ^ n % 4 = 1 → m ^ n % 25 = a % 25 → m ^ n % 5 = b % 5 →
      (m ^ n).choose 2 % 5 = (if k = 2 then 3 else 1) →
      c = activeRootZ5 j + 5 ^ (l + 1) * (a : ℤ_[5]) + 5 ^ (2 * l + 2) * t2QuadCoeff j k +
        5 ^ (l + 2) * ((b : ℤ_[5]) * ↑i.val) →
      (evalModPow (monomialPoly 5 m) (l + 3))^[n] (PadicInt.toZModPow (l + 3) (t2Center l i j 0)) =
        PadicInt.toZModPow (l + 3) c := by
    intro n a b k c hn4 hna hnb hnc hc
    rw [evalModPow_iterate_toZModPow, monomialPoly_eval_iter, hc]
    exact ((PadicInt.toZModPow_eq_iff_dvd_sub (l + 3)).mpr
      (dvd_pow_sub_t2Center (activeRootZ5_pow_four j) l (m ^ n) a b i hn4 hna hnb
        (dvd_t2QuadCoeff j k hnc))).symm
  rw [orbit_four_image_eq (evalModPow (monomialPoly 5 m) (l + 3)) _ _ _ _
    (hstep 1 7 2 0 (t2Center l i j 1) (by simpa using hm4) (by simpa using hm25)
      (by simpa using hm5) (by simpa using hc1) (by dsimp only [t2Center]; norm_num))
    (hstep 2 24 4 1 (t2Center l i j 2) hm2_mod4 hm2_mod25 (by omega)
      (by simpa using hc2) (by dsimp only [t2Center]; norm_num))
    (hstep 3 18 3 2 (t2Center l i j 3) hm3_mod4 hm3_mod25 (by omega)
      (by simpa using hc3) (by dsimp only [t2Center]; norm_num))]
    at hg
  exact ⟨hg, by rw [cycleCylinder_quad_toZModPow, minCompZ5ExT2_eq_union_t2Center]⟩

private lemma five_pow_two_l_add_two (l : ℕ) :
    (5 : ℤ_[5]) ^ (2 * l + 2) = (5 : ℤ_[5]) ^ (l + 1) * (5 * (5 : ℤ_[5]) ^ l) := by
  rw [show 2 * l + 2 = (l + 1) + l + 1 by omega, pow_succ, pow_add]; ring

private lemma enatVal_sub_eq_of_mem_t2Center_ball (l : ℕ) (i : Fin 5) (j : Fin 4) (k : Fin 4)
    {x : ℤ_[5]} (hx : x ∈ padicBall 5 (t2Center l i j k) (l + 3)) :
    PadicInt.enatVal (x - activeRootZ5 j) = ((l + 1 : ℕ) : ℕ∞) := by
  have h5val : PadicInt.enatVal (5 : ℤ_[5]) = 1 := by simpa using PadicInt.enatVal_p (p := 5)
  have hcenter : PadicInt.enatVal (t2Center l i j k - activeRootZ5 j) = ((l + 1 : ℕ) : ℕ∞) := by
    have hfactor : ∃ (a : ℕ) (z : ℤ_[5]), ¬ 5 ∣ a ∧
        t2Center l i j k - activeRootZ5 j = 5 ^ (l + 1) * ((a : ℤ_[5]) + 5 * z) := by
      have hp12 : (5 : ℤ_[5]) ^ (l + 2) = (5 : ℤ_[5]) ^ (l + 1) * 5 := pow_succ _ _
      have hp22 := five_pow_two_l_add_two l
      rcases fin4_cases k with rfl | rfl | rfl | rfl
      · exact ⟨1, ↑i.val, by decide, by simp [t2Center, hp12]; ring⟩
      · exact ⟨7, 5 ^ l * t2QuadCoeff j 0 + 2 * ↑i.val, by decide,
          by simp [t2Center, hp12, hp22]; ring⟩
      · exact ⟨24, 5 ^ l * t2QuadCoeff j 1 + 4 * ↑i.val, by decide,
          by simp [t2Center, hp12, hp22]; ring⟩
      · exact ⟨18, 5 ^ l * t2QuadCoeff j 2 + 3 * ↑i.val, by decide,
          by simp [t2Center, hp12, hp22]; ring⟩
    rcases hfactor with ⟨a, z, ha5, heq⟩
    have hu0 : PadicInt.toZMod ((a : ℤ_[5]) + 5 * z) ≠ 0 := by
      have h5z : PadicInt.toZMod (5 : ℤ_[5]) = 0 := by rw [map_ofNat]; decide
      rw [map_add, map_mul, h5z, zero_mul, add_zero, map_natCast]
      exact fun h0 ↦ ha5 ((ZMod.natCast_eq_zero_iff a 5).mp h0)
    rw [heq, PadicInt.enatVal_mul, PadicInt.enatVal_pow, h5val, mul_one,
      enatVal_eq_zero_of_toZMod_ne_zero hu0, add_zero]
  have hlt : PadicInt.enatVal (t2Center l i j k - activeRootZ5 j) <
      PadicInt.enatVal (x - t2Center l i j k) := by
    rw [hcenter]
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega : l + 1 < l + 3))
      (mem_padicBall_iff_enatVal.mp hx)
  rw [show x - activeRootZ5 j = (t2Center l i j k - activeRootZ5 j) + (x - t2Center l i j k)
      by ring,
    PadicInt.enatVal_add_eq_min_of_ne hlt.ne, min_eq_left hlt.le, hcenter]

private lemma enatVal_sub_eq_of_mem_minCompZ5ExT2 {l : ℕ} {i : Fin 5} {j : Fin 4} {x : ℤ_[5]}
    (hx : x ∈ minCompZ5ExT2 l i j) :
    PadicInt.enatVal (x - activeRootZ5 j) = ((l + 1 : ℕ) : ℕ∞) := by
  rw [minCompZ5ExT2_eq_union_t2Center] at hx
  rcases hx with ((hx | hx) | hx) | hx
  exacts [enatVal_sub_eq_of_mem_t2Center_ball l i j 0 hx,
    enatVal_sub_eq_of_mem_t2Center_ball l i j 1 hx,
    enatVal_sub_eq_of_mem_t2Center_ball l i j 2 hx,
    enatVal_sub_eq_of_mem_t2Center_ball l i j 3 hx]

private lemma minCompZ5ExT2_subset_ball_one (l : ℕ) (i : Fin 5) (j : Fin 4) :
    minCompZ5ExT2 l i j ⊆ padicBall 5 (activeRootZ5 j) 1 := fun _ hx ↦ by
  rw [mem_padicBall_iff_enatVal, enatVal_sub_eq_of_mem_minCompZ5ExT2 hx]
  exact_mod_cast (by omega : 1 ≤ l + 1)

private lemma t2Center_disjoint_diff_i (l : ℕ) (j : Fin 4) {i₁ i₂ : Fin 5} (hne : i₁ ≠ i₂)
    (k : Fin 4) :
    PadicInt.toZModPow (l + 3) (t2Center l i₁ j 0) ≠
      PadicInt.toZModPow (l + 3) (t2Center l i₂ j k) := by
  intro heq
  have hdvd : (5 : ℤ_[5]) ^ (l + 3) ∣ t2Center l i₁ j 0 - t2Center l i₂ j k :=
    (PadicInt.toZModPow_eq_iff_dvd_sub (l + 3)).mp heq.symm
  have h5ne : (5 : ℤ_[5]) ≠ 0 := by norm_num
  have hp12 : (5 : ℤ_[5]) ^ (l + 2) = (5 : ℤ_[5]) ^ (l + 1) * 5 := pow_succ _ _
  have hp22 := five_pow_two_l_add_two l
  have hcontra : ∀ (a : ℕ) (z : ℤ_[5]), ¬ 5 ∣ (1 - (a : ℤ)) →
      t2Center l i₁ j 0 - t2Center l i₂ j k = 5 ^ (l + 1) * ((1 - (a : ℤ_[5])) + 5 * z) →
      False := by
    intro a z ha hfact
    have hdvd2 := (pow_dvd_pow (5 : ℤ_[5]) (by omega : l + 2 ≤ l + 3)).trans hdvd
    rw [hfact, show l + 2 = (l + 1) + 1 by omega, pow_succ] at hdvd2
    have h0 := (five_dvd_iff_toZMod_eq_zero_conj _).mp
      ((mul_dvd_mul_iff_left (pow_ne_zero (l + 1) h5ne)).mp hdvd2)
    have h5z : PadicInt.toZMod (5 : ℤ_[5]) = 0 := by rw [map_ofNat]; decide
    rw [map_add, map_mul, h5z, zero_mul, add_zero, map_sub, map_one, map_natCast] at h0
    exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd (1 - (a : ℤ)) 5).mp (by simpa using h0))
  rcases fin4_cases k with rfl | rfl | rfl | rfl
  · rw [show t2Center l i₁ j 0 - t2Center l i₂ j 0 =
        5 ^ (l + 2) * ((i₁.val : ℤ_[5]) - (i₂.val : ℤ_[5])) by simp [t2Center]; ring,
      show l + 3 = (l + 2) + 1 by omega, pow_succ] at hdvd
    have hmod := (five_dvd_iff_toZMod_eq_zero_conj _).mp
      ((mul_dvd_mul_iff_left (pow_ne_zero (l + 2) h5ne)).mp hdvd)
    rw [map_sub, map_natCast, map_natCast, sub_eq_zero] at hmod
    have hv := congrArg ZMod.val hmod
    rw [ZMod.val_natCast_of_lt i₁.isLt, ZMod.val_natCast_of_lt i₂.isLt] at hv
    exact hne (Fin.ext hv)
  · exact hcontra 7 (↑i₁.val - 5 ^ l * t2QuadCoeff j 0 - 2 * ↑i₂.val)
      (by decide) (by simp [t2Center, hp12, hp22]; ring)
  · exact hcontra 24 (↑i₁.val - 5 ^ l * t2QuadCoeff j 1 - 4 * ↑i₂.val)
      (by decide) (by simp [t2Center, hp12, hp22]; ring)
  · exact hcontra 18 (↑i₁.val - 5 ^ l * t2QuadCoeff j 2 - 3 * ↑i₂.val)
      (by decide) (by simp [t2Center, hp12, hp22]; ring)

private lemma disjoint_t2Orbit_of_ne {m : ℕ} (hm : 2 ≤ m) (hm20 : m % 20 = 17)
    (ht : padicValNat 5 (m ^ 2 + 1) = 2) (l : ℕ) (j : Fin 4) {i₁ i₂ : Fin 5} (hne : i₁ ≠ i₂) :
    Disjoint
      ({PadicInt.toZModPow (l + 3) (t2Center l i₁ j 0),
        PadicInt.toZModPow (l + 3) (t2Center l i₁ j 1),
        PadicInt.toZModPow (l + 3) (t2Center l i₁ j 2),
        PadicInt.toZModPow (l + 3) (t2Center l i₁ j 3)} : Finset (ZMod (5 ^ (l + 3))))
      ({PadicInt.toZModPow (l + 3) (t2Center l i₂ j 0),
        PadicInt.toZModPow (l + 3) (t2Center l i₂ j 1),
        PadicInt.toZModPow (l + 3) (t2Center l i₂ j 2),
        PadicInt.toZModPow (l + 3) (t2Center l i₂ j 3)} : Finset (ZMod (5 ^ (l + 3)))) := by
  refine ((orbit_eq_t2Centers_and_grows hm hm20 ht l i₁ j).1.1.eq_or_disjoint
    (orbit_eq_t2Centers_and_grows hm hm20 ht l i₂ j).1.1).resolve_left ?_
  rintro ⟨heq, _⟩
  have hmem : PadicInt.toZModPow (l + 3) (t2Center l i₁ j 0) ∈
      ({PadicInt.toZModPow (l + 3) (t2Center l i₂ j 0),
        PadicInt.toZModPow (l + 3) (t2Center l i₂ j 1),
        PadicInt.toZModPow (l + 3) (t2Center l i₂ j 2),
        PadicInt.toZModPow (l + 3) (t2Center l i₂ j 3)} : Finset (ZMod (5 ^ (l + 3)))) := by
    rw [← heq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h
  exacts [t2Center_disjoint_diff_i l j hne 0 h, t2Center_disjoint_diff_i l j hne 1 h,
    t2Center_disjoint_diff_i l j hne 2 h, t2Center_disjoint_diff_i l j hne 3 h]

private lemma pairwise_disjoint_minCompZ5ExT2 {m : ℕ} (hm : 2 ≤ m) (hm20 : m % 20 = 17)
    (ht : padicValNat 5 (m ^ 2 + 1) = 2) :
    Pairwise (fun p q : ℕ × Fin 5 × Fin 4 ↦
      Disjoint (minCompZ5ExT2 p.1 p.2.1 p.2.2) (minCompZ5ExT2 q.1 q.2.1 q.2.2)) := by
  rintro ⟨l₁, i₁, j₁⟩ ⟨l₂, i₂, j₂⟩ hne
  by_cases hj : j₁ = j₂
  · subst hj
    by_cases hl : l₁ = l₂
    · subst hl
      rw [← (orbit_eq_t2Centers_and_grows hm hm20 ht l₁ i₁ j₁).2,
        ← (orbit_eq_t2Centers_and_grows hm hm20 ht l₁ i₂ j₁).2]
      exact disjoint_cycleCylinder_of_disjoint
        (disjoint_t2Orbit_of_ne hm hm20 ht l₁ j₁ (fun hi ↦ hne (by subst hi; rfl)))
    · rw [Set.disjoint_left]; intro _ hx₁ hx₂
      have heq : l₁ + 1 = l₂ + 1 := by
        exact_mod_cast (enatVal_sub_eq_of_mem_minCompZ5ExT2 hx₁).symm.trans
          (enatVal_sub_eq_of_mem_minCompZ5ExT2 hx₂)
      exact hl (by omega)
  · exact (disjoint_padicBall_activeRootZ5 hj).mono
      (minCompZ5ExT2_subset_ball_one l₁ i₁ j₁) (minCompZ5ExT2_subset_ball_one l₂ i₂ j₂)

private lemma biUnion_minCompZ5ExT2_fixed_l_j {m : ℕ} (hm : 2 ≤ m) (hm20 : m % 20 = 17)
    (ht : padicValNat 5 (m ^ 2 + 1) = 2) (l : ℕ) (j : Fin 4) :
    (⋃ i : Fin 5, minCompZ5ExT2 l i j) =
      ⋃ (a : Fin (5 ^ (2 - 1))) (b : Fin 4), puncturedSubball (activeRootZ5 j) 2 l a b := by
  classical
  let σ : Fin 5 → Finset (ZMod (5 ^ (l + 3))) := fun i ↦
    {PadicInt.toZModPow (l + 3) (t2Center l i j 0),
     PadicInt.toZModPow (l + 3) (t2Center l i j 1),
     PadicInt.toZModPow (l + 3) (t2Center l i j 2),
     PadicInt.toZModPow (l + 3) (t2Center l i j 3)}
  have hσ_cyl : ∀ i, cycleCylinder (l + 3) (σ i) = minCompZ5ExT2 l i j :=
    fun i ↦ (orbit_eq_t2Centers_and_grows hm hm20 ht l i j).2
  have hL : 2 + l + 1 = l + 3 := by omega
  let ψ : Fin (5 ^ (2 - 1)) × Fin 4 → ZMod (5 ^ (l + 3)) :=
    fun p ↦ PadicInt.toZModPow (l + 3) (shellCenter5 (activeRootZ5 j) 2 l p.1 p.2)
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hψ
    rcases eq_of_toZModPow_shellCenter5_eq (activeRootZ5 j) (by decide : 1 ≤ 2) l (by omega) hψ
      with ⟨rfl, rfl⟩; rfl
  let S : Finset (ZMod (5 ^ (l + 3))) := Finset.univ.image ψ
  have hS_card : S.card = 20 := by
    rw [Finset.card_image_of_injective _ hψ_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]; decide
  have hsub : (Finset.univ : Finset (Fin 5)).biUnion σ ⊆ S := by
    intro u hu
    rcases Finset.mem_biUnion.mp hu with ⟨i, -, huσ⟩
    rcases ZMod.ringHom_surjective (PadicInt.toZModPow (p := 5) (l + 3)) u with ⟨x, rfl⟩
    have hx_min : x ∈ minCompZ5ExT2 l i j := hσ_cyl i ▸ huσ
    have hv_x := enatVal_sub_eq_of_mem_minCompZ5ExT2 hx_min
    have hx_ne : x ≠ activeRootZ5 j := fun h ↦ by
      rw [h, sub_self, PadicInt.enatVal_zero] at hv_x; exact ENat.natCast_ne_top _ hv_x.symm
    have hx_mem : x ∈ padicBall 5 (activeRootZ5 j) 1 \ {activeRootZ5 j} :=
      ⟨minCompZ5ExT2_subset_ball_one l i j hx_min, hx_ne⟩
    rw [← biUnion_puncturedSubball (activeRootZ5 j) (by decide : 1 ≤ 2)] at hx_mem
    simp only [Set.mem_iUnion] at hx_mem
    rcases hx_mem with ⟨l', a, b, hx_sub⟩
    have hl_eq : l' = l := by
      have hcast : l' + 1 = l + 1 := by
        exact_mod_cast (enatVal_sub_eq_of_mem_puncturedSubball (by decide) hx_sub).symm.trans hv_x
      omega
    subst l'
    rw [puncturedSubball_eq_shellCenter5, hL, mem_padicBall_iff_toZModPow] at hx_sub
    exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, hx_sub.symm⟩
  have hcard_bi : ((Finset.univ : Finset (Fin 5)).biUnion σ).card = 20 := by
    rw [Finset.card_biUnion (fun _ _ _ _ hne ↦ disjoint_t2Orbit_of_ne hm hm20 ht l j hne),
      Finset.sum_congr rfl fun i _ ↦ (orbit_eq_t2Centers_and_grows hm hm20 ht l i j).1.1.card_eq]
    decide
  have hbi_eq : (Finset.univ : Finset (Fin 5)).biUnion σ = S :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hS_card, hcard_bi])
  ext x
  have hx_iff : (∃ i : Fin 5, x ∈ minCompZ5ExT2 l i j) ↔
      PadicInt.toZModPow (l + 3) x ∈ (Finset.univ : Finset (Fin 5)).biUnion σ := by
    simp only [← hσ_cyl, mem_cycleCylinder_iff, Finset.mem_biUnion, Finset.mem_univ, true_and]
  rw [Set.mem_iUnion, hx_iff, hbi_eq]
  simp only [S, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists, Set.mem_iUnion,
    puncturedSubball_eq_shellCenter5, hL, mem_padicBall_iff_toZModPow, ψ, eq_comm]

private lemma biUnion_minCompZ5ExT2 {m : ℕ} (hm : 2 ≤ m) (hm20 : m % 20 = 17)
    (ht : padicValNat 5 (m ^ 2 + 1) = 2) :
    (⋃ idx : ℕ × Fin 5 × Fin 4, minCompZ5ExT2 idx.1 idx.2.1 idx.2.2) =
      (padicBall 5 1 1 \ {1}) ∪ (padicBall 5 (-1) 1 \ {-1}) ∪
        (padicBall 5 padicFiveI 1 \ {padicFiveI}) ∪
        (padicBall 5 (-padicFiveI) 1 \ {-padicFiveI}) := by
  rw [show (⋃ idx : ℕ × Fin 5 × Fin 4, minCompZ5ExT2 idx.1 idx.2.1 idx.2.2) =
      ⋃ j : Fin 4, ⋃ (l : ℕ) (i : Fin 5), minCompZ5ExT2 l i j by
    ext x; simp only [Set.mem_iUnion, Prod.exists]
    exact ⟨fun ⟨l, i, j, h⟩ ↦ ⟨j, l, i, h⟩, fun ⟨j, l, i, h⟩ ↦ ⟨l, i, j, h⟩⟩]
  refine iUnion_fin4_activeRoots _ fun j ↦ ?_
  rw [← biUnion_puncturedSubball (activeRootZ5 j) (t := 2) (by decide : 1 ≤ 2)]
  exact Set.iUnion_congr fun l ↦ biUnion_minCompZ5ExT2_fixed_l_j hm hm20 ht l j

/-- Minimal decomposition of $x \mapsto x^m$ on $\mathbb{Z}_5$ for $m \ge 2$ with
$m \equiv 17 \pmod{20}$ and $\nu_5(m^2 + 1) = 2$: the fixed-point set is
$\{0, 1, -1, \mathfrak{i}, -\mathfrak{i}\}$, the minimal components are the four-ball unions
`minCompZ5ExT2 l i j`, and $5\mathbb{Z}_5$ is the attracting basin of $\{0\}$. -/
theorem example_Z5_mod20_eq_17_t2 {m : ℕ} (hm : 2 ≤ m) (hm20 : m % 20 = 17)
    (ht : padicValNat 5 (m ^ 2 + 1) = 2) :
    IsMinimalDecomposition (monomialMap 5 m) {0, 1, -1, padicFiveI, -padicFiveI}
      (fun idx : ℕ × Fin 5 × Fin 4 ↦ minCompZ5ExT2 idx.1 idx.2.1 idx.2.2)
      (padicBall 5 0 1 \ {0}) ∧
    {x : ℤ_[5] | Function.IsFixedPt (monomialMap 5 m) x} =
      {0, 1, -1, padicFiveI, -padicFiveI} ∧
    attractingBasin (monomialMap 5 m) {0} = padicBall 5 0 1 := by
  classical
  refine isMinimalDecomposition_mod20_eq_17 hm (by omega)
    (fun idx : ℕ × Fin 5 × Fin 4 ↦ minCompZ5ExT2 idx.1 idx.2.1 idx.2.2)
    (biUnion_minCompZ5ExT2 hm hm20 ht) (pairwise_disjoint_minCompZ5ExT2 hm hm20 ht) ?_
  rintro ⟨l, i, j⟩
  rcases orbit_eq_t2Centers_and_grows hm hm20 ht l i j with ⟨hg, hcyl⟩
  have hmin := isMinimalSubset_of_growsAtLevel (by decide : 3 ≤ 5) (by omega : 2 ≤ l + 3) hg
  rw [eval_monomialPoly, hcyl] at hmin
  refine ⟨?_, ?_, hmin⟩
  · rw [minCompZ5ExT2_eq_union_t2Center]
    exact (((isClopen_padicBall 5 _ _).union (isClopen_padicBall 5 _ _)).union
      (isClopen_padicBall 5 _ _)).union (isClopen_padicBall 5 _ _)
  · rw [minCompZ5ExT2_eq_union_t2Center]
    refine ⟨{(t2Center l i j 0, l + 3), (t2Center l i j 1, l + 3),
      (t2Center l i j 2, l + 3), (t2Center l i j 3, l + 3)}, ?_⟩
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_insert, Finset.mem_singleton,
      exists_prop, exists_eq_or_imp, exists_eq_left]
    tauto

/-- Non-vacuity witness for `example_Z5_mod20_eq_17_t2`: $m = 157$ satisfies $m \ge 2$,
$m \equiv 17 \pmod{20}$, and $\nu_5(157^2 + 1) = \nu_5(24650) = 2$. -/
theorem witness_example_Z5_mod20_eq_17_t2 :
    2 ≤ 157 ∧ 157 % 20 = 17 ∧ padicValNat 5 (157 ^ 2 + 1) = 2 :=
  ⟨by decide, by decide,
    padicValNat_five_eq_of_eq_mul (q := 986) (by decide) (by decide) (by decide)⟩

end ExampleT2

/-! ### 4. Counterexamples under the Unsharpened Hypothesis $m \equiv 7 \pmod{10}$ -/

section CounterexamplesMod10Eq7

private lemma padicFiveI_ne_neg_padicFiveI : padicFiveI ≠ -padicFiveI := fun h ↦ by
  have hm := congrArg PadicInt.toZMod h
  rw [toZMod_padicFiveI, toZMod_neg_padicFiveI] at hm
  exact (by decide : (2 : ZMod 5) ≠ 3) hm

private lemma not_mapsTo_of_subset_ball_padicFiveI {m : ℕ} (hm4 : m % 4 = 3) {S : Set ℤ_[5]}
    (hmem : padicFiveI + 5 ∈ S) (hsub : S ⊆ padicBall 5 padicFiveI 1) :
    ¬ Set.MapsTo (monomialMap 5 m) S S := by
  intro hmaps
  have hto := mem_padicBall_five_one_iff_toZMod.mp (hsub (hmaps hmem))
  have h5z : PadicInt.toZMod (5 : ℤ_[5]) = 0 := by rw [map_ofNat]; decide
  have hx_mod : PadicInt.toZMod (padicFiveI + 5) = 2 := by
    rw [map_add, toZMod_padicFiveI, h5z, add_zero]
  rw [monomialMap_apply, map_pow, hx_mod, toZMod_padicFiveI] at hto
  have h2m : (2 : ZMod 5) ^ m = (2 : ZMod 5) ^ (m % 4) := by
    conv_lhs =>
      rw [← Nat.div_add_mod m 4, pow_add, pow_mul,
        zmod_five_pow_four_eq_one (by decide : (2 : ZMod 5) ≠ 0), one_pow, one_mul]
  rw [h2m, hm4] at hto
  exact (by decide : (2 : ZMod 5) ^ 3 ≠ 2) hto

/-- Counterexample for $t = 1$ under $m \equiv 7 \pmod{10}$: at $m = 27 \equiv 7 \pmod{20}$,
$\nu_5(27^2 + 1) = 1$, yet $\mathfrak{i}^{27} = -\mathfrak{i} \neq \mathfrak{i}$ and
`minCompZ5ExT1 0 2` is neither forward-invariant nor minimal under $x \mapsto x^{27}$. -/
theorem counterexample_example_Z5_mod10_eq_7_t1 :
    2 ≤ 27 ∧ 27 % 10 = 7 ∧ padicValNat 5 (27 ^ 2 + 1) = 1 ∧
      monomialMap 5 27 padicFiveI = -padicFiveI ∧
      ¬ Function.IsFixedPt (monomialMap 5 27) padicFiveI ∧
      ¬ Set.MapsTo (monomialMap 5 27) (minCompZ5ExT1 0 2) (minCompZ5ExT1 0 2) ∧
      ¬ Dynamics.IsMinimalSubset (monomialMap 5 27) (minCompZ5ExT1 0 2) := by
  have hfi : monomialMap 5 27 padicFiveI = -padicFiveI := by
    rw [monomialMap_apply, padicFiveI_pow_mod_four, show 27 % 4 = 3 by decide,
      padicFiveI_pow_three]
  have hnot_fix : ¬ Function.IsFixedPt (monomialMap 5 27) padicFiveI := fun hfix ↦
    padicFiveI_ne_neg_padicFiveI (hfix.eq.symm.trans hfi)
  have hmem : padicFiveI + 5 ∈ minCompZ5ExT1 0 2 := by
    rw [minCompZ5ExT1_two]; exact Set.mem_iUnion.mpr ⟨0, by simp⟩
  have hnot_maps : ¬ Set.MapsTo (monomialMap 5 27) (minCompZ5ExT1 0 2) (minCompZ5ExT1 0 2) :=
    not_mapsTo_of_subset_ball_padicFiveI (by decide) hmem (minCompZ5ExT1_subset_ball_one 0 2)
  exact ⟨by decide, by decide,
    padicValNat_five_eq_of_eq_mul (q := 146) (by decide) (by decide) (by decide),
    hfi, hnot_fix, hnot_maps, fun hmin ↦ hnot_maps hmin.mapsTo⟩

/-- Counterexample for $t = 2$ under $m \equiv 7 \pmod{10}$: at $m = 7 \equiv 7 \pmod{20}$,
$\nu_5(7^2 + 1) = 2$, yet $\mathfrak{i}^7 = -\mathfrak{i} \neq \mathfrak{i}$ and
`minCompZ5ExT2 0 0 2` is neither forward-invariant nor minimal under $x \mapsto x^7$. -/
theorem counterexample_example_Z5_mod10_eq_7_t2 :
    2 ≤ 7 ∧ 7 % 10 = 7 ∧ padicValNat 5 (7 ^ 2 + 1) = 2 ∧
      monomialMap 5 7 padicFiveI = -padicFiveI ∧
      ¬ Function.IsFixedPt (monomialMap 5 7) padicFiveI ∧
      ¬ Set.MapsTo (monomialMap 5 7) (minCompZ5ExT2 0 0 2) (minCompZ5ExT2 0 0 2) ∧
      ¬ Dynamics.IsMinimalSubset (monomialMap 5 7) (minCompZ5ExT2 0 0 2) := by
  have hfi : monomialMap 5 7 padicFiveI = -padicFiveI := by
    rw [monomialMap_apply, padicFiveI_pow_mod_four, show 7 % 4 = 3 by decide,
      padicFiveI_pow_three]
  have hnot_fix : ¬ Function.IsFixedPt (monomialMap 5 7) padicFiveI := fun hfix ↦
    padicFiveI_ne_neg_padicFiveI (hfix.eq.symm.trans hfi)
  have hmem : padicFiveI + 5 ∈ minCompZ5ExT2 0 0 2 := by
    rw [minCompZ5ExT2_two]; exact Or.inl (Or.inl (Or.inl (by simp)))
  have hnot_maps : ¬ Set.MapsTo (monomialMap 5 7) (minCompZ5ExT2 0 0 2) (minCompZ5ExT2 0 0 2) :=
    not_mapsTo_of_subset_ball_padicFiveI (by decide) hmem (minCompZ5ExT2_subset_ball_one 0 0 2)
  exact ⟨by decide, by decide,
    padicValNat_five_eq_of_eq_mul (q := 2) (by decide) (by decide) (by decide),
    hfi, hnot_fix, hnot_maps, fun hmin ↦ hnot_maps hmin.mapsTo⟩

end CounterexamplesMod10Eq7

end Papers.arxiv_1909_05605

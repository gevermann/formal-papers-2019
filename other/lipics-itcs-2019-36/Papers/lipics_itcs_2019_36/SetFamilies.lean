module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumegha Garg and Jon Schneider, "The Space
   Complexity of Mirror Games", lipics-itcs-2019-36, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2019.36. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2019_36.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Prime.Defs

import CslibFrontier.Foundations.Combinatorics.SetFamily.Oddtown
import CslibFrontier.Foundations.Combinatorics.SetFamily.RayChaudhuriWilson
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extremal Set Family Bounds and Covering Lemmas

Formalizes Lemma 3 (Oddtown), Corollary 4 (`(Even, Odd)`-town, both the `N + 1` reduction and
the sharp `N` bound for `N ≥ 1`), Lemma 5 (modular Frankl–Wilson / Deza–Frankl–Singhi bound),
Lemma 9 (`(p, r)`-covering lower bound), the universal exponential covering bound for `p ≥ 1`,
and Corollary 10 (`p = 2`, `r = N / 5`, exponent `log₂ 5 - 2`).
-/

public section

namespace Papers.lipics_itcs_2019_36

open Finset

/-! ### Lemma 3: Oddtown -/

/-- Lemma 3: Any `(Odd, Even)`-town `ℱ` of subsets of `Fin N` has size at most `N`.
Proved directly via `Fintype.card_le_of_odd_card_of_even_card_inter`. -/
theorem lemma3_oddEvenTown_card_le {N : ℕ} {ℱ : Finset (Finset (Fin N))}
    (hℱ : IsOddEvenTown ℱ) : ℱ.card ≤ N := by
  have h := Fintype.card_le_of_odd_card_of_even_card_inter (ι := ℱ) (κ := Fin N)
    (fun F => F.1) (fun F => hℱ.1 F.1 F.2)
    (fun F₁ F₂ hne => hℱ.2 F₁.1 F₁.2 F₂.1 F₂.2 (fun heq => hne (Subtype.ext heq)))
  simpa using h

/-! ### Corollary 4: `(Even, Odd)`-town -/

/-- Corollary 4 (reduction proof in the paper): Any `(Even, Odd)`-town `ℱ` of subsets of `Fin N`
has size at most `N + 1`, obtained by adjoining a new element `N` to every set and applying
Lemma 3. -/
theorem corollary4_evenOddTown_card_le_add_one {N : ℕ} {ℱ : Finset (Finset (Fin N))}
    (hℱ : IsEvenOddTown ℱ) : ℱ.card ≤ N + 1 := by
  let lift : Finset (Fin N) → Finset (Fin (N + 1)) :=
    fun B => insert (Fin.last N) (B.map Fin.castSuccEmb)
  have hcard : ∀ B : Finset (Fin N), (lift B).card = B.card + 1 := by
    intro B
    have hnot : Fin.last N ∉ B.map Fin.castSuccEmb := by
      simp only [mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
      intro x _ hx
      exact (Fin.castSucc_lt_last x).ne hx
    rw [card_insert_of_notMem hnot, card_map]
  have hinter : ∀ B₁ B₂ : Finset (Fin N),
      (lift B₁ ∩ lift B₂).card = (B₁ ∩ B₂).card + 1 := by
    intro B₁ B₂
    have heq : lift B₁ ∩ lift B₂ =
        insert (Fin.last N) ((B₁ ∩ B₂).map Fin.castSuccEmb) := by
      ext x
      simp only [lift, mem_inter, mem_insert, mem_map, Fin.castSuccEmb_apply]
      constructor
      · rintro ⟨rfl | ⟨a, ha, rfl⟩, h2⟩
        · exact Or.inl rfl
        · rcases h2 with hlast | ⟨b, hb, hba⟩
          · exact absurd hlast (Fin.castSucc_lt_last a).ne
          · right
            refine ⟨a, ⟨ha, ?_⟩, rfl⟩
            have hab : b = a := Fin.castSucc_injective N hba
            rwa [← hab]
      · rintro (rfl | ⟨a, ⟨ha₁, ha₂⟩, rfl⟩)
        · exact ⟨Or.inl rfl, Or.inl rfl⟩
        · exact ⟨Or.inr ⟨a, ha₁, rfl⟩, Or.inr ⟨a, ha₂, rfl⟩⟩
    rw [heq]
    have hnot : Fin.last N ∉ (B₁ ∩ B₂).map Fin.castSuccEmb := by
      simp only [mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
      intro x _ hx
      exact (Fin.castSucc_lt_last x).ne hx
    rw [card_insert_of_notMem hnot, card_map]
  have h := Fintype.card_le_of_odd_card_of_even_card_inter (ι := ℱ) (κ := Fin (N + 1))
    (fun F => lift F.1)
    (fun F => by rw [hcard]; exact (hℱ.1 F.1 F.2).add_one)
    (fun F₁ F₂ hne => by
      rw [hinter]
      exact (hℱ.2 F₁.1 F₁.2 F₂.1 F₂.2 (fun heq => hne (Subtype.ext heq))).add_one)
  simpa using h

/-- Linear independence over `ZMod 2` of an even-sized `(Even, Odd)`-town's characteristic vectors
inside the even-weight hyperplane `{v : Fin N → ZMod 2 | ∑ i, v i = 0}`. -/
private theorem evenOddTown_linearIndependent_of_even {N k : ℕ}
    (hk : Even k) (A : Fin k → Finset (Fin N))
    (heven : ∀ i, Even (A i).card)
    (hodd : ∀ i j, i ≠ j → Odd (A i ∩ A j).card) :
    LinearIndependent (ZMod 2) (fun i (x : Fin N) => if x ∈ A i then (1 : ZMod 2) else 0) := by
  let v : Fin k → Fin N → ZMod 2 := fun i x => if x ∈ A i then 1 else 0
  have hdot : ∀ i j : Fin k, v i ⬝ᵥ v j = if i = j then 0 else 1 := by
    intro i j
    have h1 : v i ⬝ᵥ v j = ((A i ∩ A j).card : ZMod 2) := by
      simp only [dotProduct, v, mul_ite, mul_one, mul_zero, ← ite_and, sum_boole]
      congr 2
      ext x
      simp [and_comm]
    rw [h1]
    split_ifs with hij
    · subst hij
      rw [inter_self]
      exact (ZMod.natCast_eq_zero_iff_even).2 (heven i)
    · exact (ZMod.natCast_eq_one_iff_odd).2 (hodd i j hij)
  rw [Fintype.linearIndependent_iff]
  intro g hg
  set S : ZMod 2 := ∑ j : Fin k, g j
  have hgi : ∀ i : Fin k, g i = S := by
    intro i
    have hdot0 : v i ⬝ᵥ (∑ j : Fin k, g j • v j) = 0 := by
      rw [hg, dotProduct_zero]
    rw [dotProduct_sum] at hdot0
    have hsum : ∑ j : Fin k, v i ⬝ᵥ (g j • v j) = ∑ j : Fin k, (if i = j then 0 else g j) := by
      refine sum_congr rfl fun j _ => ?_
      rw [dotProduct_smul, smul_eq_mul, hdot i j]
      split_ifs <;> ring
    rw [hsum] at hdot0
    have hsplit : (∑ j : Fin k, if i = j then (0 : ZMod 2) else g j) + g i = S := by
      have hsub : ∀ j : Fin k, (if i = j then (0 : ZMod 2) else g j) +
          (if i = j then g j else 0) = g j := by
        intro j; split_ifs <;> ring
      calc (∑ j : Fin k, if i = j then (0 : ZMod 2) else g j) + g i
          = (∑ j : Fin k, if i = j then (0 : ZMod 2) else g j) +
            ∑ j : Fin k, if i = j then g j else 0 := by
              simp only [sum_ite_eq, mem_univ, ↓reduceIte]
        _ = ∑ j : Fin k, ((if i = j then (0 : ZMod 2) else g j) +
            (if i = j then g j else 0)) := by rw [← sum_add_distrib]
        _ = S := sum_congr rfl fun j _ => hsub j
    rw [hdot0, zero_add] at hsplit
    exact hsplit
  have hS : S = 0 := by
    have hsumS : S = (k : ZMod 2) * S := by
      calc S = ∑ i : Fin k, g i := rfl
        _ = ∑ _i : Fin k, S := sum_congr rfl fun i _ => hgi i
        _ = (k : ZMod 2) * S := by simp
    have hk0 : (k : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff_even).2 hk
    rw [hk0, zero_mul] at hsumS
    exact hsumS
  intro i
  rw [hgi i, hS]

/-- Corollary 4 (sharp bound): For `N ≥ 1`, any `(Even, Odd)`-town `ℱ` of subsets of `Fin N`
contains at most `N` sets. -/
theorem corollary4_evenOddTown_card_le {N : ℕ} (hN : 0 < N) {ℱ : Finset (Finset (Fin N))}
    (hℱ : IsEvenOddTown ℱ) : ℱ.card ≤ N := by
  let φ : (Fin N → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun v => ∑ x : Fin N, v x
      map_add' := fun u v => by simp [sum_add_distrib]
      map_smul' := fun c v => by simp [mul_sum] }
  let H : Submodule (ZMod 2) (Fin N → ZMod 2) := LinearMap.ker φ
  have hHrank : Module.finrank (ZMod 2) H = N - 1 := by
    have hsurj : LinearMap.range φ = ⊤ := by
      rw [eq_top_iff]
      intro c _
      refine ⟨fun x => if x = ⟨0, hN⟩ then c else 0, ?_⟩
      simp [φ]
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_pi_fintype] at hrn
    simp only [Module.finrank_self, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at hrn
    change Module.finrank (ZMod 2) (LinearMap.ker φ) = N - 1
    omega
  have hbound : ∀ k : ℕ, Even k → k ≤ ℱ.card → k ≤ N - 1 := by
    intro k hk hle
    have e : Fin ℱ.card ≃ ℱ := (Fintype.equivFinOfCardEq (Fintype.card_coe ℱ)).symm
    let A : Fin k → Finset (Fin N) := fun i => (e ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩).1
    have hA_mem : ∀ i, A i ∈ ℱ := fun i => (e ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩).2
    have hA_inj : Function.Injective A := by
      intro i j hij
      have hsub : e ⟨i.1, Nat.lt_of_lt_of_le i.2 hle⟩ = e ⟨j.1, Nat.lt_of_lt_of_le j.2 hle⟩ :=
        Subtype.ext hij
      have hfin := e.injective hsub
      exact Fin.ext (Fin.mk.inj hfin)
    have hli := evenOddTown_linearIndependent_of_even hk A
      (fun i => hℱ.1 _ (hA_mem i))
      (fun i j hij => hℱ.2 _ (hA_mem i) _ (hA_mem j) (fun h => hij (hA_inj h)))
    let vH : Fin k → H := fun i =>
      ⟨fun x => if x ∈ A i then (1 : ZMod 2) else 0, by
        change ∑ x : Fin N, (if x ∈ A i then (1 : ZMod 2) else 0) = 0
        rw [sum_boole, filter_mem_eq_inter, univ_inter]
        exact (ZMod.natCast_eq_zero_iff_even).2 (hℱ.1 _ (hA_mem i))⟩
    have hliH : LinearIndependent (ZMod 2) vH :=
      LinearIndependent.of_comp H.subtype hli
    have hcard := hliH.fintype_card_le_finrank
    rw [Fintype.card_fin, hHrank] at hcard
    exact hcard
  rcases Nat.even_or_odd ℱ.card with hev | hodd
  · exact (hbound ℱ.card hev le_rfl).trans (Nat.sub_le N 1)
  · rcases hodd with ⟨m, hm⟩
    have h2m : 2 * m ≤ N - 1 := hbound (2 * m) ⟨m, by ring⟩ (by omega)
    omega

/-- Witness showing that for `N = 0`, `{∅}` is an `(Even, Odd)`-town of cardinality `1 > 0`,
explaining why `0 < N` is necessary for the sharp bound `ℱ.card ≤ N`. -/
theorem corollary4_zero_counterexample :
    ∃ ℱ : Finset (Finset (Fin 0)), IsEvenOddTown ℱ ∧ 0 < ℱ.card := by
  refine ⟨{∅}, ⟨?_, ?_⟩, by simp⟩
  · intro F hF
    rw [mem_singleton.mp hF]
    exact Even.zero
  · intro F₁ h₁ F₂ h₂ hne
    rw [mem_singleton.mp h₁, mem_singleton.mp h₂] at hne
    exact absurd rfl hne

/-! ### Lemma 5: Modular Frankl–Wilson / `(p, L)`-Modtown Bound -/

/-- Lemma 5 (Deza–Frankl–Singhi / modular Frankl–Wilson): For a prime `p` and a set `L ⊆ ZMod p`
of `s` residues, any `(p, L)`-Modtown `ℱ` on `Fin N` has size at most
`∑ i ∈ range (s + 1), C(N, i)`. -/
theorem lemma5_modtown_card_le {N p : ℕ} [Fact p.Prime] {L : Finset (ZMod p)}
    {ℱ : Finset (Finset (Fin N))} (hℱ : IsModtown p L ℱ) :
    ℱ.card ≤ ∑ i ∈ range (L.card + 1), N.choose i := by
  have h := Fintype.card_le_sum_choose_of_card_inter_mem (K := ZMod p) (ι := ℱ) (κ := Fin N)
    (fun B => B.1) L (fun B => hℱ.1 B.1 B.2)
    (fun B₁ B₂ hne => hℱ.2 B₁.1 B₁.2 B₂.1 B₂.2 (fun heq => hne (Subtype.ext heq)))
  simpa using h

/-- Corollary of Lemma 5: When `2 * L.card ≤ N`, every term `C(N, i)` for `i ≤ L.card` is at most
`C(N, L.card)`, giving `ℱ.card ≤ (L.card + 1) * C(N, L.card)`. -/
theorem lemma5_modtown_card_le_mul_choose {N p : ℕ} [Fact p.Prime] {L : Finset (ZMod p)}
    {ℱ : Finset (Finset (Fin N))} (hℱ : IsModtown p L ℱ) (hs : 2 * L.card ≤ N) :
    ℱ.card ≤ (L.card + 1) * N.choose L.card := by
  calc ℱ.card ≤ ∑ i ∈ range (L.card + 1), N.choose i := lemma5_modtown_card_le hℱ
    _ ≤ ∑ _i ∈ range (L.card + 1), N.choose L.card := by
      refine sum_le_sum fun i hi => ?_
      have hil : i ≤ L.card := Nat.lt_succ_iff.mp (mem_range.mp hi)
      have hstep : ∀ d : ℕ, i + d ≤ L.card → N.choose i ≤ N.choose (i + d) := by
        intro d
        induction d with
        | zero => intro _; exact le_rfl
        | succ d ih =>
          intro hle
          refine (ih (by omega)).trans ?_
          exact Nat.choose_le_succ_of_lt_half_left (by omega)
      simpa [Nat.add_sub_of_le hil] using hstep (L.card - i) (by omega)
    _ = (L.card + 1) * N.choose L.card := by simp

/-- Witness showing that the printed formula `∑_{i=0}^s C(N, s)` in Lemma 5 of the source paper
(a typographical misprint for `∑_{i=0}^s C(N, i)`) fails when `s > N`: for `N = 3`, `p = 5`,
`L = {0, 1, 3, 4}` (`s = 4`), `∑_{i=0}^4 C(3, 4) = 0`, whereas `{{0, 1}}` is a `(5, L)`-Modtown
of cardinality `1`. -/
theorem lemma5_literal_typo_counterexample :
    ∃ (N p : ℕ) (_ : Fact p.Prime) (L : Finset (ZMod p)) (ℱ : Finset (Finset (Fin N))),
      IsModtown p L ℱ ∧ ∑ _i ∈ range (L.card + 1), N.choose L.card < ℱ.card := by
  have h5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨3, 5, h5, ({0, 1, 3, 4} : Finset (ZMod 5)), {({0, 1} : Finset (Fin 3))}, ⟨?_, ?_⟩, ?_⟩
  · intro S hS
    rw [mem_singleton.mp hS]
    decide +revert
  · intro S₁ h₁ S₂ h₂ hne
    rw [mem_singleton.mp h₁, mem_singleton.mp h₂] at hne
    exact absurd rfl hne
  · decide +revert

/-! ### Lemma 9, Exponential Covering Bound, and Corollary 10 -/

/-- Lemma 9 (integer form): Every `(p, r)`-covering collection `𝒞` on `Fin N` satisfies
`C(N, r) ≤ |𝒞| * C(p * r, r)`. -/
theorem lemma9_covering_card_le {N p r : ℕ} {𝒞 : Finset (Finset (Fin N))}
    (h𝒞 : IsCovering p r 𝒞) :
    N.choose r ≤ 𝒞.card * (p * r).choose r := by
  have hsub : (univ : Finset (Fin N)).powersetCard r ⊆
      𝒞.biUnion (fun S => S.powersetCard r) := by
    intro T hT
    rw [mem_powersetCard] at hT
    obtain ⟨S, hS, hTS⟩ := h𝒞.2 T hT.2
    exact mem_biUnion.mpr ⟨S, hS, mem_powersetCard.mpr ⟨hTS, hT.2⟩⟩
  calc N.choose r
      = ((univ : Finset (Fin N)).powersetCard r).card := by simp [card_powersetCard]
    _ ≤ (𝒞.biUnion (fun S => S.powersetCard r)).card := card_le_card hsub
    _ ≤ ∑ S ∈ 𝒞, (S.powersetCard r).card := card_biUnion_le
    _ = ∑ _S ∈ 𝒞, (p * r).choose r := by
      refine sum_congr rfl fun S hS => ?_
      rw [card_powersetCard, h𝒞.1 S hS]
    _ = 𝒞.card * (p * r).choose r := by simp

/-- Lemma 9 (real ratio form): Every `(p, r)`-covering collection `𝒞` on `Fin N` has size at
least `C(N, r) / C(p * r, r)`. -/
theorem lemma9_covering_card_ge_div {N p r : ℕ} {𝒞 : Finset (Finset (Fin N))}
    (h𝒞 : IsCovering p r 𝒞) :
    (N.choose r : ℝ) / ((p * r).choose r : ℝ) ≤ (𝒞.card : ℝ) := by
  by_cases h0 : (p * r).choose r = 0
  · simp [h0]
  · have hpos : (0 : ℝ) < ((p * r).choose r : ℝ) := by positivity
    rw [div_le_iff₀ hpos]
    exact_mod_cast lemma9_covering_card_le h𝒞

/-- For any `a`, the binomial term `C(N, k) * a^(N - k)` is maximized over `k ∈ {0, ..., N}` at
`r = N / (a + 1)`. -/
private theorem choose_mul_pow_le_at_div (N a k : ℕ) (hk : k ≤ N) :
    N.choose k * a ^ (N - k) ≤ N.choose (N / (a + 1)) * a ^ (N - N / (a + 1)) := by
  set r := N / (a + 1)
  have hstep_up : ∀ j : ℕ, j < r →
      N.choose j * a ^ (N - j) ≤ N.choose (j + 1) * a ^ (N - (j + 1)) := by
    intro j hj
    have hr : r * (a + 1) ≤ N := Nat.div_mul_le_self N (a + 1)
    have hjN : j + 1 ≤ N := by nlinarith
    have hpow : a ^ (N - j) = a ^ (N - (j + 1)) * a := by
      rw [← pow_succ]; congr 1; omega
    have hid : (j + 1) * N.choose (j + 1) = (N - j) * N.choose j := by
      have h := Nat.choose_succ_right_eq N j
      linarith
    have hmul : a * (j + 1) ≤ N - j := by
      have h1 : (j + 1) * (a + 1) ≤ N := (Nat.mul_le_mul_right (a + 1) hj).trans hr
      have h2 : (j + 1) * (a + 1) = a * (j + 1) + j + 1 := by ring
      omega
    rw [hpow]
    have h1 : (j + 1) * (N.choose j * (a ^ (N - (j + 1)) * a))
        = (a * (j + 1)) * N.choose j * a ^ (N - (j + 1)) := by ring
    have h2 : (j + 1) * (N.choose (j + 1) * a ^ (N - (j + 1)))
        = (N - j) * N.choose j * a ^ (N - (j + 1)) := by
      calc (j + 1) * (N.choose (j + 1) * a ^ (N - (j + 1)))
          = ((j + 1) * N.choose (j + 1)) * a ^ (N - (j + 1)) := by ring
        _ = (N - j) * N.choose j * a ^ (N - (j + 1)) := by rw [hid]
    have hle : (j + 1) * (N.choose j * (a ^ (N - (j + 1)) * a)) ≤
        (j + 1) * (N.choose (j + 1) * a ^ (N - (j + 1))) := by
      rw [h1, h2]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmul)
    exact Nat.le_of_mul_le_mul_left hle (Nat.succ_pos j)
  have hstep_down : ∀ j : ℕ, r ≤ j → j < N →
      N.choose (j + 1) * a ^ (N - (j + 1)) ≤ N.choose j * a ^ (N - j) := by
    intro j hrj hjN
    have hpow : a ^ (N - j) = a ^ (N - (j + 1)) * a := by
      rw [← pow_succ]; congr 1; omega
    have hid : (j + 1) * N.choose (j + 1) = (N - j) * N.choose j := by
      have h := Nat.choose_succ_right_eq N j
      linarith
    have hmul : N - j ≤ a * (j + 1) := by
      have hlt : N < (r + 1) * (a + 1) := by
        rw [mul_comm]; exact Nat.lt_mul_div_succ N (Nat.succ_pos a)
      have hle' : (r + 1) * (a + 1) ≤ (j + 1) * (a + 1) :=
        Nat.mul_le_mul_right (a + 1) (Nat.succ_le_succ hrj)
      have h2 : (j + 1) * (a + 1) = a * (j + 1) + j + 1 := by ring
      omega
    rw [hpow]
    have h1 : (j + 1) * (N.choose (j + 1) * a ^ (N - (j + 1)))
        = (N - j) * N.choose j * a ^ (N - (j + 1)) := by
      calc (j + 1) * (N.choose (j + 1) * a ^ (N - (j + 1)))
          = ((j + 1) * N.choose (j + 1)) * a ^ (N - (j + 1)) := by ring
        _ = (N - j) * N.choose j * a ^ (N - (j + 1)) := by rw [hid]
    have h2 : (j + 1) * (N.choose j * (a ^ (N - (j + 1)) * a))
        = (a * (j + 1)) * N.choose j * a ^ (N - (j + 1)) := by ring
    have hle : (j + 1) * (N.choose (j + 1) * a ^ (N - (j + 1))) ≤
        (j + 1) * (N.choose j * (a ^ (N - (j + 1)) * a)) := by
      rw [h1, h2]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hmul)
    exact Nat.le_of_mul_le_mul_left hle (Nat.succ_pos j)
  rcases le_or_gt k r with hkr | hrk
  · have hgo : ∀ d : ℕ, k + d ≤ r →
        N.choose k * a ^ (N - k) ≤ N.choose (k + d) * a ^ (N - (k + d)) := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hle
        exact (ih (by omega)).trans (hstep_up (k + d) (by omega))
    simpa [Nat.add_sub_of_le hkr] using hgo (r - k) (by omega)
  · have hgo : ∀ d : ℕ, r + d ≤ N →
        N.choose (r + d) * a ^ (N - (r + d)) ≤ N.choose r * a ^ (N - r) := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hle
        exact (hstep_down (r + d) (by omega) (by omega)).trans (ih (by omega))
    simpa [Nat.add_sub_of_le hrk.le] using hgo (k - r) (by omega)

/-- Elementary lower bound on the covering ratio: for every `p`, every `N`, and
`r = N / (2 ^ p + 1)`, `(2^p + 1)^N ≤ (N + 1) * (2^p)^N * |𝒞|` for any `(p, r)`-covering `𝒞`. -/
theorem covering_card_mul_ge_pow {N p : ℕ} {𝒞 : Finset (Finset (Fin N))}
    (h𝒞 : IsCovering p (N / (2 ^ p + 1)) 𝒞) :
    (2 ^ p + 1) ^ N ≤ (N + 1) * (2 ^ p) ^ N * 𝒞.card := by
  set a := 2 ^ p
  set r := N / (a + 1)
  have hbinom : (a + 1) ^ N = ∑ k ∈ range (N + 1), N.choose k * a ^ (N - k) := by
    have h := add_pow (1 : ℕ) a N
    rw [add_comm 1 a] at h
    rw [h]
    refine sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  have hsum_le : (a + 1) ^ N ≤ (N + 1) * (N.choose r * a ^ (N - r)) := by
    rw [hbinom]
    calc ∑ k ∈ range (N + 1), N.choose k * a ^ (N - k)
        ≤ ∑ _k ∈ range (N + 1), N.choose r * a ^ (N - r) := by
          refine sum_le_sum fun k hk => ?_
          exact choose_mul_pow_le_at_div N a k (Nat.lt_succ_iff.mp (mem_range.mp hk))
      _ = (N + 1) * (N.choose r * a ^ (N - r)) := by simp
  have hpr : (p * r).choose r ≤ a ^ r := by
    calc (p * r).choose r ≤ 2 ^ (p * r) := Nat.choose_le_two_pow (p * r) r
      _ = a ^ r := by rw [pow_mul]
  have hcov : N.choose r ≤ 𝒞.card * a ^ r :=
    (lemma9_covering_card_le h𝒞).trans (Nat.mul_le_mul_left _ hpr)
  have hrN : r ≤ N := Nat.div_le_self N (a + 1)
  calc (a + 1) ^ N
      ≤ (N + 1) * (N.choose r * a ^ (N - r)) := hsum_le
    _ ≤ (N + 1) * ((𝒞.card * a ^ r) * a ^ (N - r)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcov)
    _ = (N + 1) * (a ^ r * a ^ (N - r)) * 𝒞.card := by ring
    _ = (N + 1) * a ^ N * 𝒞.card := by rw [← pow_add, Nat.add_sub_of_le hrN]

/-- Universal exponential covering bound (real form): for every `p`, every `N`, and
`r = N / (2 ^ p + 1)`, every `(p, r)`-covering collection `𝒞` on `Fin N` satisfies
`2 ^ ((log₂(2^p + 1) - p) * N) / (N + 1) ≤ |𝒞|`. -/
theorem covering_card_ge_two_rpow {N p : ℕ} {𝒞 : Finset (Finset (Fin N))}
    (h𝒞 : IsCovering p (N / (2 ^ p + 1)) 𝒞) :
    (2 : ℝ) ^ ((Real.logb 2 ((2 ^ p + 1 : ℕ) : ℝ) - (p : ℝ)) * (N : ℝ)) / ((N : ℝ) + 1) ≤
      (𝒞.card : ℝ) := by
  have hnat : ((2 ^ p + 1 : ℕ) : ℝ) ^ N ≤
      ((N : ℝ) + 1) * ((2 ^ p : ℕ) : ℝ) ^ N * (𝒞.card : ℝ) := by
    exact_mod_cast covering_card_mul_ge_pow h𝒞
  have hpos1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hpos2 : (0 : ℝ) < ((2 ^ p : ℕ) : ℝ) ^ N := by positivity
  have hbase : (2 : ℝ) ^ (Real.logb 2 ((2 ^ p + 1 : ℕ) : ℝ) - (p : ℝ)) =
      ((2 ^ p + 1 : ℕ) : ℝ) / ((2 ^ p : ℕ) : ℝ) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
      Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (by positivity),
      Real.rpow_natCast]
    push_cast
    rfl
  have hrpow : (2 : ℝ) ^ ((Real.logb 2 ((2 ^ p + 1 : ℕ) : ℝ) - (p : ℝ)) * (N : ℝ)) =
      (((2 ^ p + 1 : ℕ) : ℝ) / ((2 ^ p : ℕ) : ℝ)) ^ N := by
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hbase, Real.rpow_natCast]
  rw [hrpow, div_pow, div_le_iff₀ hpos1, div_le_iff₀ hpos2]
  linarith

/-- The exponential rate `log₂(2^p + 1) - p` is strictly positive for all `p`. -/
theorem covering_exponent_pos (p : ℕ) :
    0 < Real.logb 2 ((2 ^ p + 1 : ℕ) : ℝ) - (p : ℝ) := by
  have h1 : (2 : ℝ) ^ p < ((2 ^ p + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have h2 : (p : ℝ) = Real.logb 2 ((2 : ℝ) ^ p) := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  rw [sub_pos, h2]
  exact Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) h1

/-- Corollary 10 (explicit form): For `r = N / 5`, every `(2, r)`-covering collection `𝒞` on
`Fin N` has cardinality at least `2 ^ ((log₂ 5 - 2) * N) / (N + 1)`. -/
theorem corollary10_covering_two_card_ge {N : ℕ} {𝒞 : Finset (Finset (Fin N))}
    (h𝒞 : IsCovering 2 (N / 5) 𝒞) :
    (2 : ℝ) ^ ((Real.logb 2 5 - 2) * (N : ℝ)) / ((N : ℝ) + 1) ≤ (𝒞.card : ℝ) := by
  have h := covering_card_ge_two_rpow (p := 2) h𝒞
  simpa using h

/-- `log₂(N + 1)` is `o(N)` as `N → ∞`. -/
theorem logb_add_one_isLittleO :
    (fun N : ℕ => Real.logb 2 ((N : ℝ) + 1)) =o[Filter.atTop] (fun N : ℕ => (N : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (4 / (c * Real.log 2)) ^ 2 + 1)] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le : Real.log ((N : ℝ) + 1) ≤ 2 * Real.sqrt ((N : ℝ) + 1) := by
    have hsqrt_pos : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have h1 := Real.log_le_sub_one_of_pos hsqrt_pos
    have h2 : Real.log ((N : ℝ) + 1) = 2 * Real.log (Real.sqrt ((N : ℝ) + 1)) := by
      rw [Real.log_sqrt (by positivity)]
      ring
    linarith
  have hlogb_nonneg : 0 ≤ Real.logb 2 ((N : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  rw [Real.norm_of_nonneg hlogb_nonneg, Real.norm_of_nonneg (le_of_lt hNpos)]
  rw [Real.logb, div_le_iff₀ hlog2]
  have hM : (4 / (c * Real.log 2)) ≤ Real.sqrt (N : ℝ) := by
    have hceil : 4 / (c * Real.log 2) ≤ (Nat.ceil (4 / (c * Real.log 2)) : ℝ) :=
      Nat.le_ceil _
    have hsq : ((Nat.ceil (4 / (c * Real.log 2)) : ℝ)) ^ 2 ≤ (N : ℝ) := by
      have : (Nat.ceil (4 / (c * Real.log 2))) ^ 2 ≤ N := by omega
      exact_mod_cast this
    calc 4 / (c * Real.log 2) ≤ (Nat.ceil (4 / (c * Real.log 2)) : ℝ) := hceil
      _ = Real.sqrt (((Nat.ceil (4 / (c * Real.log 2)) : ℝ)) ^ 2) :=
          (Real.sqrt_sq (Nat.cast_nonneg _)).symm
      _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hsq
  have hsqrt_le : Real.sqrt ((N : ℝ) + 1) ≤ 2 * Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    nlinarith
  have h4 : 4 ≤ c * Real.log 2 * Real.sqrt (N : ℝ) := by
    have hpos : 0 < c * Real.log 2 := mul_pos hc hlog2
    have := (div_le_iff₀ hpos).mp hM
    linarith
  have hmul : 4 * Real.sqrt (N : ℝ) ≤ c * Real.log 2 * (N : ℝ) := by
    have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
      Real.mul_self_sqrt (le_of_lt hNpos)
    calc 4 * Real.sqrt (N : ℝ)
        ≤ (c * Real.log 2 * Real.sqrt (N : ℝ)) * Real.sqrt (N : ℝ) :=
          mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _)
      _ = c * Real.log 2 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
      _ = c * Real.log 2 * (N : ℝ) := by rw [hsq]
  linarith

/-- Corollary 10 (asymptotic `- o(N)` form): When `r = N / 5`, every `(2, r)`-covering collection
has size at least `2 ^ ((log₂ 5 - 2) * N - o(N))`. -/
theorem corollary10_covering_two_card_ge_littleO :
    ∃ f : ℕ → ℝ, f =o[Filter.atTop] (fun N : ℕ => (N : ℝ)) ∧
      ∀ (N : ℕ) (𝒞 : Finset (Finset (Fin N))), IsCovering 2 (N / 5) 𝒞 →
        (2 : ℝ) ^ ((Real.logb 2 5 - 2) * (N : ℝ) - f N) ≤ (𝒞.card : ℝ) := by
  refine ⟨fun N => Real.logb 2 ((N : ℝ) + 1), logb_add_one_isLittleO, fun N 𝒞 h𝒞 => ?_⟩
  have h := corollary10_covering_two_card_ge h𝒞
  rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2),
    Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (by positivity)]
  exact h

end Papers.lipics_itcs_2019_36

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stasys Jukna and Andrzej Lingas, "Lower Bounds
   for DeMorgan Circuits of Bounded Negation Width", lipics-stacs-2019-41, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.41. Original paper copyright (c) Stasys Jukna and
   Andrzej Lingas, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2019_41.CliqueApprox
import CslibFrontier.Computability.Circuit.Monotone.Clique.LowerBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small and Moderate Clique Lower Bounds (Corollaries 6.1 and 6.2)

This module proves the exact disjoint-petal sunflower negative error bound at full width
`w = k - 1` for `CslibFrontier`'s clique approximators, yielding simultaneously:

- Monotone circuit lower bound `Ω(n ^ 3 / (log₂ n) ^ 4)` for `CLIQUE(n, 3)`
  (`triangle_monotone_size_lower_bound`) and the lower bound half of Corollary 6.1
  (`corollary_6_1_lower`): `C_w(CLIQUE(n, 3)) = Ω(n ^ (3 - 4 ε))` for `w ≤ n ^ ε`.
- Monotone circuit lower bound `n ^ (k / 2)` for moderate cliques `3 ≤ k`, `k ^ 3 ≤ log₂ n`
  (`moderate_clique_monotone_lower_bound`) and Corollary 6.2 (`corollary_6_2`):
  `C_w(CLIQUE(n, k)) = n ^ Ω(k)` for `k = ⌊(log₂ n) ^ (1 / 3)⌋` and `w = 2 ^ k`.
-/

public section

namespace Papers.lipics_stacs_2019_41

open Cslib Cslib.Circuits Cslib.BitString.Graph Cslib.Circuits.Clique Finset
open Cslib.Circuits.Monotone Cslib.Circuits.Monotone.Approximator Relation

/-! ### Disjoint-Petal Sunflower Bound at Full Width `w = r = k - 1` -/

/-- Elementary factorial-to-descending-factorial inequality: for `a + b ≤ r`,
`r! ≤ (r - a).descFactorial b * r ^ (r - b)`. -/
private theorem factorial_le_descFactorial_mul_pow {r a b : ℕ} (hab : a + b ≤ r) :
    r.factorial ≤ (r - a).descFactorial b * r ^ (r - b) := by
  have hdesc_fact : ∀ (m c : ℕ), c ≤ m → m.descFactorial c * (m - c).factorial = m.factorial := by
    intro m c hc
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm c.factorial,
      Nat.choose_mul_factorial_mul_factorial hc]
  have hfact : r.factorial =
      r.descFactorial a * (r - a).descFactorial b * (r - a - b).factorial := by
    have h1 : (r - a).factorial = (r - a).descFactorial b * (r - a - b).factorial :=
      (hdesc_fact (r - a) b (by omega)).symm
    have h2 : r.factorial = r.descFactorial a * (r - a).factorial :=
      (hdesc_fact r a (by omega)).symm
    rw [h2, h1, mul_assoc]
  have hda : r.descFactorial a ≤ r ^ a := Nat.descFactorial_le_pow r a
  have hfb : (r - a - b).factorial ≤ r ^ (r - a - b) := by
    calc (r - a - b).factorial ≤ (r - a - b) ^ (r - a - b) := Nat.factorial_le_pow _
      _ ≤ r ^ (r - a - b) := Nat.pow_le_pow_left (by omega) _
  have hprod : r.descFactorial a * (r - a - b).factorial ≤ r ^ (r - b) := by
    calc r.descFactorial a * (r - a - b).factorial
        ≤ r ^ a * r ^ (r - a - b) := Nat.mul_le_mul hda hfb
      _ = r ^ (a + (r - a - b)) := (pow_add _ _ _).symm
      _ = r ^ (r - b) := by congr 1; omega
  calc r.factorial
      = (r - a).descFactorial b * (r.descFactorial a * (r - a - b).factorial) := by
        rw [hfact]; ring
    _ ≤ (r - a).descFactorial b * r ^ (r - b) := Nat.mul_le_mul_left _ hprod

/-- Exact count of injective extensions of an injective map on `K` to a disjoint set `P`. -/
private theorem card_injOn_extensions {n r : ℕ} {K P : Finset (Fin n)}
    (cK : K → Fin r) (hcK : Function.Injective cK) :
    (Finset.univ.filter fun cP : P → Fin r =>
      Function.Injective cP ∧ ∀ x : P, ∀ u : K, cP x ≠ cK u).card =
      (r - K.card).descFactorial P.card := by
  classical
  let used : Finset (Fin r) := Finset.univ.image cK
  let avail : Finset (Fin r) := Finset.univ \ used
  have hused : used.card = K.card := by
    rw [Finset.card_image_of_injective _ hcK, Finset.card_univ, Fintype.card_coe]
  have havail : avail.card = r - K.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hused]
  have heq : (Finset.univ.filter fun cP : P → Fin r =>
      Function.Injective cP ∧ ∀ x : P, ∀ u : K, cP x ≠ cK u).card =
      Fintype.card (P ↪ avail) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun cP hcP => ⟨fun x => ⟨cP x, by
        rw [Finset.mem_filter] at hcP
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [Finset.mem_image]
        rintro ⟨u, _, hu⟩
        exact hcP.2.2 x u hu.symm⟩,
        fun x y hxy => (Finset.mem_filter.mp hcP).2.1 (congrArg Subtype.val hxy)⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun c₁ _ c₂ _ h =>
        funext fun x => congrArg Subtype.val (congrFun (congrArg DFunLike.coe h) x))
      (fun e _ => ⟨fun x => (e x).1, by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun x y hxy => e.injective (Subtype.ext hxy), fun x u hu => ?_⟩
        have hmem := (Finset.mem_sdiff.mp (e x).2).2
        exact hmem (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hu.symm⟩),
        by ext x; rfl⟩)
  rw [heq, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe, havail]

/-- Exact independence upper bound on `Negative.sunflowerBad r S K` for a sunflower `(S, K)` of
`p` petals each of size at most `r`. -/
private theorem card_sunflowerBad_le_indep {n r p : ℕ} (hr : 1 ≤ r)
    {S : Finset (Finset (Fin n))} {K : Finset (Fin n)}
    (hSp : S.card = p) (hSK : IsSunflower S K) (hSr : ∀ s ∈ S, s.card ≤ r) :
    ((Negative.sunflowerBad r S K).card : ℝ) ≤
      (1 - (r.factorial : ℝ) / (r : ℝ) ^ r) ^ p * (r : ℝ) ^ n := by
  classical
  let P (s : S) : Finset (Fin n) := s.1 \ K
  let U : Finset (Fin n) := K ∪ Finset.univ.biUnion P
  let R : Finset (Fin n) := Finset.univ \ U
  have hP_disj : ∀ s t : S, s ≠ t → Disjoint (P s) (P t) := by
    intro s t hst
    rw [Finset.disjoint_left]
    intro v hvs hvt
    have h1 := Finset.mem_sdiff.mp hvs
    have h2 := Finset.mem_sdiff.mp hvt
    have hinter : s.1 ∩ t.1 = K := hSK.2 s.2 t.2 (fun h => hst (Subtype.ext h))
    exact h1.2 (hinter ▸ Finset.mem_inter.mpr ⟨h1.1, h2.1⟩)
  have hKP_disj : ∀ s : S, Disjoint K (P s) := fun s =>
    Finset.disjoint_left.mpr fun _ hv hvs => (Finset.mem_sdiff.mp hvs).2 hv
  have hsum_card : K.card + R.card + ∑ s : S, (P s).card = n := by
    have hUcard : U.card = K.card + ∑ s : S, (P s).card := by
      rw [Finset.card_union_of_disjoint, Finset.card_biUnion]
      · intro s _ t _ hst; exact hP_disj s t hst
      · rw [Finset.disjoint_biUnion_right]; intro s _; exact hKP_disj s
    have hRcard : R.card = n - U.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have hUle : U.card ≤ n := (Finset.card_le_univ U).trans (by simp)
    omega
  -- Map each coloring `c : Fin n → Fin r` to `(c|_K, c|_R, (c|_{P s})_{s ∈ S})`
  let split (c : Coloring n r) : (K → Fin r) × (R → Fin r) × (∀ s : S, P s → Fin r) :=
    (fun u => c u.1, fun u => c u.1, fun s u => c u.1)
  have hsplit_inj : Function.Injective split := by
    intro c₁ c₂ h
    funext v
    by_cases hvK : v ∈ K
    · exact congrFun (congrArg Prod.fst h) ⟨v, hvK⟩
    · by_cases hvU : v ∈ U
      · have hvP : v ∈ Finset.univ.biUnion P := by
          rcases Finset.mem_union.mp hvU with hK | hP
          · exact (hvK hK).elim
          · exact hP
        obtain ⟨s, _, hvs⟩ := Finset.mem_biUnion.mp hvP
        have h3 := congrArg (fun x => x.2.2) h
        exact congrFun (congrFun h3 s) ⟨v, hvs⟩
      · have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvU⟩
        exact congrFun (congrArg (fun x => x.2.1) h) ⟨v, hvR⟩
  -- For a fixed injective `cK : K → Fin r`, define the bad petal maps
  let badP (cK : K → Fin r) (s : S) : Finset (P s → Fin r) :=
    Finset.univ.filter fun cP => ¬ (Function.Injective cP ∧ ∀ x : P s, ∀ u : K, cP x ≠ cK u)
  let injK : Finset (K → Fin r) := Finset.univ.filter Function.Injective
  have hcard_le : (Negative.sunflowerBad r S K).card ≤
      ∑ cK ∈ injK, Fintype.card (R → Fin r) * ∏ s : S, (badP cK s).card := by
    let target : Finset ((K → Fin r) × (R → Fin r) × (∀ s : S, P s → Fin r)) :=
      injK.biUnion fun cK =>
        ({cK} : Finset _) ×ˢ ((Finset.univ : Finset (R → Fin r)) ×ˢ Fintype.piFinset (badP cK))
    have hsub : (Negative.sunflowerBad r S K).image split ⊆ target := by
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨c, hc, rfl⟩ := hy
      rw [Negative.sunflowerBad, Finset.mem_filter] at hc
      obtain ⟨hKin, hSbad⟩ := hc.2
      have hcK_inj : Function.Injective (fun u : K => c u.1) := fun u₁ u₂ hu =>
        Subtype.ext (hKin u₁.2 u₂.2 hu)
      refine Finset.mem_biUnion.mpr ⟨fun u : K => c u.1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcK_inj⟩, ?_⟩
      refine Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr fun s => ?_⟩⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun ⟨hinj, hdisj⟩ => hSbad s.1 s.2 ?_⟩
      intro u hu v hv huv
      by_cases huK : u ∈ K <;> by_cases hvK : v ∈ K
      · exact hKin huK hvK huv
      · exact (hdisj ⟨v, Finset.mem_sdiff.mpr ⟨hv, hvK⟩⟩ ⟨u, huK⟩ huv.symm).elim
      · exact (hdisj ⟨u, Finset.mem_sdiff.mpr ⟨hu, huK⟩⟩ ⟨v, hvK⟩ huv).elim
      · exact congrArg Subtype.val
          (hinj (a₁ := ⟨u, Finset.mem_sdiff.mpr ⟨hu, huK⟩⟩)
                (a₂ := ⟨v, Finset.mem_sdiff.mpr ⟨hv, hvK⟩⟩) huv)
    calc (Negative.sunflowerBad r S K).card
        = ((Negative.sunflowerBad r S K).image split).card :=
          (Finset.card_image_of_injective _ hsplit_inj).symm
      _ ≤ target.card := Finset.card_le_card hsub
      _ ≤ ∑ cK ∈ injK,
            (({cK} : Finset _) ×ˢ
              ((Finset.univ : Finset (R → Fin r)) ×ˢ Fintype.piFinset (badP cK))).card :=
          Finset.card_biUnion_le
      _ = ∑ cK ∈ injK, Fintype.card (R → Fin r) * ∏ s : S, (badP cK s).card := by
          refine Finset.sum_congr rfl fun cK _ => ?_
          rw [Finset.card_product, Finset.card_singleton, one_mul, Finset.card_product,
            Finset.card_univ, Fintype.card_piFinset]
  -- Bound `(badP cK s).card ≤ (1 - r!/r^r) * r^(P s).card`
  let α : ℝ := (r.factorial : ℝ) / (r : ℝ) ^ r
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hα_le_one : α ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.factorial_le_pow r
  have hbadP_le : ∀ cK ∈ injK, ∀ s : S,
      ((badP cK s).card : ℝ) ≤ (1 - α) * (r : ℝ) ^ (P s).card := by
    intro cK hcK s
    have hcK_inj : Function.Injective cK := (Finset.mem_filter.mp hcK).2
    have hsplit_s := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (P s → Fin r)))
      (fun cP => Function.Injective cP ∧ ∀ x : P s, ∀ u : K, cP x ≠ cK u)
    rw [card_injOn_extensions cK hcK_inj, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe] at hsplit_s
    have hKs : K ⊆ s.1 := hSK.subset_of_mem s.2
    have hKP_eq : K.card + (P s).card = s.1.card := by
      have := Finset.card_sdiff_add_card_eq_card hKs
      dsimp only [P] at *
      omega
    have hsum_le : K.card + (P s).card ≤ r := hKP_eq.le.trans (hSr s.1 s.2)
    have hfact := factorial_le_descFactorial_mul_pow hsum_le
    have hdescR : α * (r : ℝ) ^ (P s).card ≤ ((r - K.card).descFactorial (P s).card : ℝ) := by
      dsimp only [α]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have hsub_eq : r = (P s).card + (r - (P s).card) := by omega
      have hfactR : (r.factorial : ℝ) ≤
          ((r - K.card).descFactorial (P s).card : ℝ) * (r : ℝ) ^ (r - (P s).card) := by
        exact_mod_cast hfact
      calc (r.factorial : ℝ) * (r : ℝ) ^ (P s).card
          ≤ (((r - K.card).descFactorial (P s).card : ℝ) * (r : ℝ) ^ (r - (P s).card)) *
              (r : ℝ) ^ (P s).card := by gcongr
        _ = ((r - K.card).descFactorial (P s).card : ℝ) *
              ((r : ℝ) ^ (P s).card * (r : ℝ) ^ (r - (P s).card)) := by ring
        _ = ((r - K.card).descFactorial (P s).card : ℝ) * (r : ℝ) ^ r := by
            rw [← pow_add, ← hsub_eq]
    have hsplitR : ((r - K.card).descFactorial (P s).card : ℝ) + ((badP cK s).card : ℝ) =
        (r : ℝ) ^ (P s).card := by exact_mod_cast hsplit_s
    linarith
  have hinjK_le : (injK.card : ℝ) ≤ (r : ℝ) ^ K.card := by
    have : injK.card ≤ (Finset.univ : Finset (K → Fin r)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] at this
    exact_mod_cast this
  have hRcard : (Fintype.card (R → Fin r) : ℝ) = (r : ℝ) ^ R.card := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]; norm_cast
  have hS_card : (Finset.univ : Finset S).card = p := by
    rw [Finset.card_univ, Fintype.card_coe, hSp]
  calc ((Negative.sunflowerBad r S K).card : ℝ)
      ≤ ∑ cK ∈ injK, (Fintype.card (R → Fin r) : ℝ) * ∏ s : S, ((badP cK s).card : ℝ) := by
        exact_mod_cast hcard_le
    _ ≤ ∑ _cK ∈ injK, (r : ℝ) ^ R.card * ∏ s : S, ((1 - α) * (r : ℝ) ^ (P s).card) := by
        refine Finset.sum_le_sum fun cK hcK => ?_
        rw [hRcard]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        gcongr with s _
        exact hbadP_le cK hcK s
    _ = (injK.card : ℝ) * ((r : ℝ) ^ R.card *
          ((1 - α) ^ p * (r : ℝ) ^ (∑ s : S, (P s).card))) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, hS_card,
          Finset.prod_pow_eq_pow_sum]
    _ ≤ (r : ℝ) ^ K.card * ((r : ℝ) ^ R.card *
          ((1 - α) ^ p * (r : ℝ) ^ (∑ s : S, (P s).card))) := by
        refine mul_le_mul_of_nonneg_right hinjK_le ?_
        have : 0 ≤ 1 - α := by linarith
        positivity
    _ = (1 - α) ^ p * ((r : ℝ) ^ K.card * (r : ℝ) ^ R.card *
          (r : ℝ) ^ (∑ s : S, (P s).card)) := by ring
    _ = (1 - α) ^ p * (r : ℝ) ^ n := by
        rw [← pow_add, ← pow_add, hsum_card]

/-- Nonempty family of sets of size at most `r` accepts at least `(r! / r^r) * r^n` colorings. -/
private theorem card_acceptedColorings_ge_indep {n r : ℕ} (hr : 1 ≤ r)
    {F : Finset (Finset (Fin n))} (hF : ∀ s ∈ F, s.card ≤ r) (hne : F.Nonempty) :
    (r.factorial : ℝ) / (r : ℝ) ^ r * (r : ℝ) ^ n ≤
      ((Negative.acceptedColorings r F).card : ℝ) := by
  classical
  obtain ⟨s, hs⟩ := hne
  have hsle : s.card ≤ r := hF s hs
  have hsub : Finset.univ.filter (fun c : Coloring n r => Set.InjOn c s) ⊆
      Negative.acceptedColorings r F := fun c hc =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs,
      contains_ofColoring_iff.mpr (Finset.mem_filter.mp hc).2⟩
  let split (c : Coloring n r) : (s → Fin r) × (↥(sᶜ) → Fin r) :=
    (fun u => c u.1, fun u => c u.1)
  have hcard_inj : (Finset.univ.filter fun c : Coloring n r => Set.InjOn c s).card =
      r.descFactorial s.card * r ^ (n - s.card) := by
    have hbij : (Finset.univ.filter fun c : Coloring n r => Set.InjOn c s).card =
        (Finset.univ.filter (fun f : s → Fin r => Function.Injective f) ×ˢ
          (Finset.univ : Finset (↥(sᶜ) → Fin r))).card := by
      refine Finset.card_bij (fun c _ => split c)
        (fun c hc => by
          rw [Finset.mem_filter] at hc
          refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun u v h => Subtype.ext (hc.2 u.2 v.2 h)⟩, Finset.mem_univ _⟩)
        (fun c₁ _ c₂ _ h => funext fun v => by
          by_cases hv : v ∈ s
          · exact congrFun (congrArg Prod.fst h) ⟨v, hv⟩
          · exact congrFun (congrArg Prod.snd h) ⟨v, Finset.mem_compl.mpr hv⟩)
        (fun fg hfg => ?_)
      rw [Finset.mem_product, Finset.mem_filter] at hfg
      refine ⟨fun v => if hv : v ∈ s then fg.1 ⟨v, hv⟩ else fg.2 ⟨v, Finset.mem_compl.mpr hv⟩,
        ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun u hu v hv huv => ?_⟩
        simp only [Finset.mem_coe] at hu hv
        simp only [hu, hv, ↓reduceDIte] at huv
        exact congrArg Subtype.val (hfg.1.2 huv)
      · ext u
        · simp [split, u.2]
        · have : u.1 ∉ s := Finset.mem_compl.mp u.2
          simp [split, this]
    rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, Finset.card_compl, Fintype.card_fin]
    have h1 := card_injOn_extensions (n := n) (r := r) (K := ∅) (P := s)
      (fun u => (Finset.notMem_empty _ u.2).elim) (fun u => (Finset.notMem_empty _ u.2).elim)
    simp only [Finset.card_empty, Nat.sub_zero, IsEmpty.forall_iff, implies_true, and_true] at h1
    rw [h1]
  have hfact := factorial_le_descFactorial_mul_pow (r := r) (a := 0) (b := s.card) (by omega)
  simp only [Nat.sub_zero] at hfact
  have hsn : s.card ≤ n := (Finset.card_le_univ s).trans (by simp)
  have hmul : r.factorial * r ^ n ≤ (r.descFactorial s.card * r ^ (n - s.card)) * r ^ r := by
    calc r.factorial * r ^ n
        ≤ (r.descFactorial s.card * r ^ (r - s.card)) * r ^ n := Nat.mul_le_mul_right _ hfact
      _ = r.descFactorial s.card * (r ^ (r - s.card) * r ^ n) := by ring
      _ = r.descFactorial s.card * (r ^ (n - s.card) * r ^ r) := by
          rw [← pow_add, ← pow_add]; congr 2; omega
      _ = (r.descFactorial s.card * r ^ (n - s.card)) * r ^ r := by ring
  have hmulR : (r.factorial : ℝ) * (r : ℝ) ^ n ≤
      ((r.descFactorial s.card * r ^ (n - s.card) : ℕ) : ℝ) * (r : ℝ) ^ r := by
    exact_mod_cast hmul
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  calc (r.factorial : ℝ) / (r : ℝ) ^ r * (r : ℝ) ^ n
      = ((r.factorial : ℝ) * (r : ℝ) ^ n) / (r : ℝ) ^ r := by ring
    _ ≤ ((r.descFactorial s.card * r ^ (n - s.card) : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by positivity)]; exact hmulR
    _ = ((Finset.univ.filter fun c : Coloring n r => Set.InjOn c s).card : ℝ) := by
        rw [hcard_inj]
    _ ≤ ((Negative.acceptedColorings r F).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub

/-- Real-valued cap on negative errors of one pluck using the disjoint-petal independence bound. -/
private noncomputable def indepPluckCap (n r p : ℕ) : ℕ :=
  ⌊(1 - (r.factorial : ℝ) / (r : ℝ) ^ r) ^ p * (r : ℝ) ^ n⌋₊

private theorem card_stepExceptions_pluckNormalForm_le_indep {n r p : ℕ} (hr : 1 ≤ r)
    {F : Finset (Finset (Fin n))} (hF : ∀ s ∈ F, s.card ≤ r) :
    (Negative.stepExceptions r F (pluckNormalForm p F)).card ≤ F.card * indepPluckCap n r p := by
  have hone : ∀ {A B : Finset (Finset (Fin n))}, Pluck p A B → (∀ s ∈ A, s.card ≤ r) →
      (Negative.stepExceptions r A B).card ≤ indepPluckCap n r p := by
    intro A B hpl hA
    obtain ⟨-, S, hSA, hSp, K, hSK, rfl⟩ := hpl
    have hsub : Negative.stepExceptions r A (insert K (A \ S)) ⊆ Negative.sunflowerBad r S K := by
      intro c hc
      obtain ⟨⟨t, ht, hct⟩, hA'⟩ := Negative.mem_stepExceptions.1 hc
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, fun s hs hcs =>
        hA' ⟨s, hSA hs, contains_ofColoring_iff.2 hcs⟩⟩
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact contains_ofColoring_iff.1 hct
      · exact absurd ⟨t, (Finset.mem_sdiff.1 ht).1, hct⟩ hA'
    have hreal : ((Negative.stepExceptions r A (insert K (A \ S))).card : ℝ) ≤
        (1 - (r.factorial : ℝ) / (r : ℝ) ^ r) ^ p * (r : ℝ) ^ n :=
      (by exact_mod_cast Finset.card_le_card hsub :
        ((Negative.stepExceptions r A (insert K (A \ S))).card : ℝ) ≤
          ((Negative.sunflowerBad r S K).card : ℝ)).trans
        (card_sunflowerBad_le_indep hr hSp hSK fun s hs => hA s (hSA hs))
    exact Nat.le_floor hreal
  have hsteps : ∀ {A B : Finset (Finset (Fin n))} {m : ℕ},
      RelatesInSteps (Pluck p) A B m → (∀ s ∈ A, s.card ≤ r) →
      (Negative.stepExceptions r A B).card ≤ m * indepPluckCap n r p := by
    intro A B m hrel hA
    induction hrel with
    | refl => simp [Negative.stepExceptions]
    | tail G H m hAG hGH ih =>
      have hG : ∀ s ∈ G, s.card ≤ r := by
        clear ih hGH
        induction hAG with
        | refl => exact hA
        | tail _ _ _ _ hstep ih' => exact hstep.forall_card_le ih'
      calc (Negative.stepExceptions r A H).card
          ≤ (Negative.stepExceptions r A G ∪ Negative.stepExceptions r G H).card :=
            Finset.card_le_card (Negative.stepExceptions_subset r A G H)
        _ ≤ m * indepPluckCap n r p + indepPluckCap n r p :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add ih (hone hGH hG))
        _ = (m + 1) * indepPluckCap n r p := (Nat.succ_mul _ _).symm
  obtain ⟨m, hm, hrel⟩ := relatesInSteps_pluckNormalForm (p := p) F
  exact (hsteps hrel hF).trans (Nat.mul_le_mul_right _ hm)

private noncomputable def indepNegErrorCost (n r p : ℕ) : Monotone.signature.Op → ℕ
  | .const _ => indepPluckCap n r p
  | .or => 2 * sunflowerBound p r * indepPluckCap n r p
  | .and => sunflowerBound p r ^ 2 * indepPluckCap n r p

private noncomputable def indepNegScheme {n r p : ℕ} [Fact (2 ≤ p)] (hr : 2 ≤ r) :
    Approximation.Scheme Monotone.interpretation (Approximator.interpretation (n := n) (p := p))
      (fun (A : Approximator n p r) (c : Coloring n r) => A.decode (ofColoring c))
      ofColoring Approximator.input where
  relation u v := v ≤ u
  relation_trans h h' := h'.trans h
  map_relation op _ _ h := Monotone.interpretation_mono op h
  errorCost := indepNegErrorCost n r p
  exceptions := Negative.exceptions r
  input_correct c i := by rw [Approximator.decode_input hr]
  gate_correct := Negative.gate_correct
  exceptions_card_le op A := by
    refine (card_stepExceptions_pluckNormalForm_le_indep (by omega)
      (fun _ => card_le_of_mem_gateTerms)).trans ?_
    cases op with
    | const b =>
      exact (Nat.mul_le_mul_right _ (by cases b <;> simp [gateTerms])).trans_eq (one_mul _)
    | or =>
      exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans ((card_union_le _ _).trans
        ((Nat.add_le_add (A 0).card_le (A 1).card_le).trans_eq (two_mul _).symm)))
    | and =>
      exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (card_image_le.trans <|
        (card_product _ _).trans_le <| (Nat.mul_le_mul (A 0).card_le (A 1).card_le).trans_eq
          (pow_two _).symm))

/-- Full-width (`w = r = k - 1`) monotone circuit dichotomy for `CLIQUE(n, k)` (`3 ≤ k`, `2 ≤ p`):
either `C` exhausts the positive budget `sunflowerBound p (k - 1) ^ 2 * C.size ≥ n.choose k`, or
it exhausts the exact disjoint-petal negative budget. -/
private theorem clique_monotone_dichotomy_fullWidth {n k p : ℕ} (hk : 3 ≤ k) (hp : 2 ≤ p)
    {C : MonotoneCircuit (edgeCount n) 1}
    (hC : ∀ x, C.eval Monotone.interpretation x 0 = clique n k x) :
    let B := sunflowerBound p (k - 1)
    let α : ℝ := ((k - 1).factorial : ℝ) / ((k - 1 : ℕ) : ℝ) ^ (k - 1)
    n.choose k ≤ B ^ 2 * C.size ∨
      α ≤ ((2 * B + B ^ 2 : ℕ) : ℝ) * (1 - α) ^ p * (C.size : ℝ) := by
  classical
  intro B α
  have : Fact (2 ≤ p) := ⟨hp⟩
  by_cases hpos : n.choose k ≤ B ^ 2 * C.size
  · exact Or.inl hpos
  · right
    push Not at hpos
    have hcap : Positive.errorCap n k p (k - 1) = B ^ 2 := by
      simp only [Positive.errorCap, B, show k - 1 + 1 = k by omega, Nat.sub_self,
        Nat.choose_zero_right, mul_one]
    have hne : (Monotone.outputApproximator (p := p) (w := k - 1) C).terms.Nonempty :=
      Monotone.nonempty_outputApproximator (p := p) (w := k - 1) (by omega) (by omega)
        (fun s hs => by rw [hC, clique_ofFinset hs]) (hcap.symm ▸ hpos)
    have hacc_ge : α * ((k - 1 : ℕ) : ℝ) ^ n ≤
        ((Negative.acceptedColorings (k - 1)
          (Monotone.outputApproximator (p := p) (w := k - 1) C).terms).card : ℝ) :=
      card_acceptedColorings_ge_indep (by omega)
        (Monotone.outputApproximator (p := p) (w := k - 1) C).card_le_of_mem hne
    let S := indepNegScheme (n := n) (r := k - 1) (p := p) (by omega)
    have hneg_le : (Negative.acceptedColorings (k - 1)
          (Monotone.outputApproximator (p := p) (w := k - 1) C).terms).card ≤
        C.program.cost S.errorCost := by
      refine (card_le_card fun c hc => ?_).trans
        (S.card_failures_le_cost univ C (target := fun _ => false)
          fun c _ => by rw [hC, clique_ofColoring (by omega)])
      rw [S.mem_failures]
      refine ⟨mem_univ _, ?_⟩
      dsimp only [S, indepNegScheme]
      have : (Monotone.outputApproximator (p := p) (w := k - 1) C).decode (ofColoring c) = true :=
        Approximator.decode_eq_true.2 (mem_filter.1 hc).2
      change ¬(Monotone.outputApproximator (p := p) (w := k - 1) C).decode (ofColoring c) ≤ false
      rw [this]
      decide
    have hcost_le : C.program.cost S.errorCost ≤ (2 * B + B ^ 2) * indepPluckCap n (k - 1) p *
        C.size := by
      have hBpos : 0 < B := sunflowerBound_pos hp (k - 1)
      have hop : ∀ op : Monotone.Op,
          indepNegErrorCost n (k - 1) p op ≤ (2 * B + B ^ 2) * indepPluckCap n (k - 1) p := by
        intro op
        cases op with
        | const _ => exact Nat.le_mul_of_pos_left _ (by omega)
        | or => exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
        | and => exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
      exact (C.program.cost_mono hop).trans_eq (C.program.cost_const _)
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hα_le : α ≤ 1 := by
      dsimp only [α]
      rw [div_le_one (by positivity)]
      exact_mod_cast Nat.factorial_le_pow (k - 1)
    have hfloor_le : (indepPluckCap n (k - 1) p : ℝ) ≤
        (1 - α) ^ p * ((k - 1 : ℕ) : ℝ) ^ n := by
      refine Nat.floor_le ?_
      have : 0 ≤ 1 - α := by linarith
      positivity
    have hcomb : α * ((k - 1 : ℕ) : ℝ) ^ n ≤
        (((2 * B + B ^ 2 : ℕ) : ℝ) * (1 - α) ^ p * (C.size : ℝ)) * ((k - 1 : ℕ) : ℝ) ^ n := by
      calc α * ((k - 1 : ℕ) : ℝ) ^ n
          ≤ ((Negative.acceptedColorings (k - 1)
              (Monotone.outputApproximator (p := p) (w := k - 1) C).terms).card : ℝ) := hacc_ge
        _ ≤ (((2 * B + B ^ 2) * indepPluckCap n (k - 1) p * C.size : ℕ) : ℝ) := by
            exact_mod_cast hneg_le.trans hcost_le
        _ = ((2 * B + B ^ 2 : ℕ) : ℝ) * (indepPluckCap n (k - 1) p : ℝ) * (C.size : ℝ) := by
            push_cast; ring
        _ ≤ ((2 * B + B ^ 2 : ℕ) : ℝ) * ((1 - α) ^ p * ((k - 1 : ℕ) : ℝ) ^ n) * (C.size : ℝ) := by
            gcongr
        _ = (((2 * B + B ^ 2 : ℕ) : ℝ) * (1 - α) ^ p * (C.size : ℝ)) *
              ((k - 1 : ℕ) : ℝ) ^ n := by ring
    have hrpow_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) ^ n := by positivity
    exact le_of_mul_le_mul_right hcomb hrpow_pos

/-! ### Triangle Lower Bound and Corollary 6.1 (Lower Bound Half) -/

/-- Monotone circuit lower bound for `CLIQUE(n, 3)`: `C_+(CLIQUE(n, 3)) = Ω(n ^ 3 / (log₂ n) ^ 4)`
for all `n ≥ 64`. -/
theorem triangle_monotone_size_lower_bound {n : ℕ} (hn : 64 ≤ n)
    {C : MonotoneCircuit (edgeCount n) 1}
    (hC : ∀ x, C.eval Monotone.interpretation x 0 = clique n 3 x) :
    (n : ℝ) ^ 3 / (2 ^ 20 * ((Nat.log 2 n : ℝ) + 2) ^ 4) ≤ (C.size : ℝ) := by
  set L := Nat.log 2 n + 2
  set p := 8 * L
  have hL8 : 8 ≤ L := by
    have : 6 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn
    omega
  have hp2 : 2 ≤ p := by omega
  have hB : sunflowerBound p 2 ≤ 2 * p ^ 2 := by
    rw [sunflowerBound]
    have : (p - 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (Nat.sub_le p 1) 2
    norm_num; nlinarith
  have hBsq : (sunflowerBound p 2) ^ 2 ≤ 4 * p ^ 4 := by
    calc (sunflowerBound p 2) ^ 2 ≤ (2 * p ^ 2) ^ 2 := Nat.pow_le_pow_left hB 2
      _ = 4 * p ^ 4 := by ring
  have hch3 : n ^ 3 ≤ 12 * n.choose 3 := by
    have hdesc : n.descFactorial 3 = 6 * n.choose 3 := by
      simpa [Nat.factorial] using Nat.descFactorial_eq_factorial_mul_choose n 3
    have h1 : n * (n - 1) * (n - 2) = 6 * n.choose 3 := by
      rw [← hdesc]
      simp [Nat.descFactorial_succ]
      ring
    have h2 : n ^ 3 ≤ 2 * (n * (n - 1) * (n - 2)) := by
      have hsq : n ^ 2 ≤ 2 * ((n - 1) * (n - 2)) := by
        have hm1 : n = (n - 2) + 2 := by omega
        have hm2 : n - 1 = (n - 2) + 1 := by omega
        nlinarith
      calc n ^ 3 = n * n ^ 2 := by ring
        _ ≤ n * (2 * ((n - 1) * (n - 2))) := Nat.mul_le_mul_left n hsq
        _ = 2 * (n * (n - 1) * (n - 2)) := by ring
    omega
  by_contra hlt
  push Not at hlt
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hLR : (L : ℝ) = (Nat.log 2 n : ℝ) + 2 := by dsimp only [L]; push_cast; ring
  rw [← hLR] at hlt
  have hC_lt_ch : (sunflowerBound p 2) ^ 2 * C.size < n.choose 3 := by
    have hB4 : ((sunflowerBound p 2) ^ 2 : ℝ) ≤ 4 * (8 * (L : ℝ)) ^ 4 := by
      have : ((sunflowerBound p 2) ^ 2 : ℝ) ≤ (4 * p ^ 4 : ℕ) := by exact_mod_cast hBsq
      simpa [p] using this
    have h1 : ((sunflowerBound p 2) ^ 2 : ℝ) * (C.size : ℝ) < (n : ℝ) ^ 3 / 12 := by
      calc ((sunflowerBound p 2) ^ 2 : ℝ) * (C.size : ℝ)
          ≤ (4 * (8 * (L : ℝ)) ^ 4) * (C.size : ℝ) := by gcongr
        _ < (4 * (8 * (L : ℝ)) ^ 4) * ((n : ℝ) ^ 3 / (2 ^ 20 * (L : ℝ) ^ 4)) := by gcongr
        _ = (n : ℝ) ^ 3 / 64 := by field_simp; ring
        _ ≤ (n : ℝ) ^ 3 / 12 := by gcongr; norm_num
    have h2 : (n : ℝ) ^ 3 / 12 ≤ (n.choose 3 : ℝ) := by
      rw [div_le_iff₀ (by norm_num), mul_comm]
      exact_mod_cast hch3
    exact_mod_cast (h1.trans_le h2)
  rcases clique_monotone_dichotomy_fullWidth (n := n) (k := 3) (p := p) (by omega) hp2 hC with
    hpos | hneg
  · exact absurd hpos (not_le.mpr hC_lt_ch)
  · have hα : (((3 - 1).factorial : ℝ) / ((3 - 1 : ℕ) : ℝ) ^ (3 - 1)) = (1 : ℝ) / 2 := by
      norm_num
    rw [hα] at hneg
    have hC_le_n3 : (C.size : ℝ) ≤ (n : ℝ) ^ 3 := by
      have hden : (1 : ℝ) ≤ 2 ^ 20 * (L : ℝ) ^ 4 := by
        have : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
        nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ L) 4,
          one_le_pow₀ (a := (L : ℝ)) (n := 4) this]
      have hdiv : (n : ℝ) ^ 3 / (2 ^ 20 * (L : ℝ) ^ 4) ≤ (n : ℝ) ^ 3 :=
        div_le_self (by positivity) hden
      linarith
    have h2B : ((2 * sunflowerBound p 2 + sunflowerBound p 2 ^ 2 : ℕ) : ℝ) ≤
        8 * (8 * (L : ℝ)) ^ 4 := by
      have h1 : 2 * sunflowerBound p 2 + sunflowerBound p 2 ^ 2 ≤ 8 * p ^ 4 := by
        have hp2_le : p ^ 2 ≤ p ^ 4 := by
          have : 1 ≤ p ^ 2 := one_le_pow₀ (by omega)
          calc p ^ 2 = p ^ 2 * 1 := (mul_one _).symm
            _ ≤ p ^ 2 * p ^ 2 := Nat.mul_le_mul_left _ this
            _ = p ^ 4 := by ring
        calc 2 * sunflowerBound p 2 + sunflowerBound p 2 ^ 2
            ≤ 2 * (2 * p ^ 2) + 4 * p ^ 4 := Nat.add_le_add (Nat.mul_le_mul_left 2 hB) hBsq
          _ = 4 * p ^ 2 + 4 * p ^ 4 := by ring
          _ ≤ 4 * p ^ 4 + 4 * p ^ 4 := Nat.add_le_add_right (Nat.mul_le_mul_left 4 hp2_le) _
          _ = 8 * p ^ 4 := by ring
      have h2 : ((2 * sunflowerBound p 2 + sunflowerBound p 2 ^ 2 : ℕ) : ℝ) ≤ (8 * p ^ 4 : ℕ) := by
        exact_mod_cast h1
      simpa [p] using h2
    have hpowL : (8 * (L : ℝ)) ^ 4 ≤ (2 : ℝ) ^ (4 * L) := by
      have hnat : ∀ m : ℕ, 8 ≤ m → (8 * m) ^ 4 ≤ 2 ^ (4 * m) := by
        intro m hm
        have hstep : 8 * m ≤ 2 ^ m := by
          induction m, hm using Nat.le_induction with
          | base => norm_num
          | succ m _ ih => rw [pow_succ]; omega
        calc (8 * m) ^ 4 ≤ (2 ^ m) ^ 4 := Nat.pow_le_pow_left hstep 4
          _ = 2 ^ (4 * m) := by rw [← pow_mul]; ring_nf
      exact_mod_cast hnat L hL8
    have h2p_ge : (2 : ℝ) ^ p ≥ (2 : ℝ) ^ (4 * L) * (n : ℝ) ^ 4 := by
      have h1 : n ≤ 2 ^ L := by
        have := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).le
        exact this.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h2 : 2 ^ (4 * L) * n ^ 4 ≤ 2 ^ p := by
        calc 2 ^ (4 * L) * n ^ 4 ≤ 2 ^ (4 * L) * (2 ^ L) ^ 4 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 4)
          _ = 2 ^ (8 * L) := by rw [← pow_mul, ← pow_add]; ring_nf
      exact_mod_cast h2
    have hprod_lt : ((2 * sunflowerBound p 2 + sunflowerBound p 2 ^ 2 : ℕ) : ℝ) *
        (1 - (1 : ℝ) / 2) ^ p * (C.size : ℝ) < 1 / 2 := by
      have hhalfp : (1 - (1 : ℝ) / 2) ^ p = ((2 : ℝ) ^ p)⁻¹ := by
        rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, inv_pow]
      rw [hhalfp]
      have hnum : ((2 * sunflowerBound p 2 + sunflowerBound p 2 ^ 2 : ℕ) : ℝ) * (C.size : ℝ) ≤
          8 * (2 : ℝ) ^ (4 * L) * (n : ℝ) ^ 3 := by
        calc ((2 * sunflowerBound p 2 + sunflowerBound p 2 ^ 2 : ℕ) : ℝ) * (C.size : ℝ)
            ≤ (8 * (8 * (L : ℝ)) ^ 4) * (n : ℝ) ^ 3 := by gcongr
          _ ≤ (8 * (2 : ℝ) ^ (4 * L)) * (n : ℝ) ^ 3 := by gcongr
          _ = 8 * (2 : ℝ) ^ (4 * L) * (n : ℝ) ^ 3 := by ring
      have hn64 : (64 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hden_gt : 16 * (2 : ℝ) ^ (4 * L) * (n : ℝ) ^ 3 < (2 : ℝ) ^ p := by
        have : 16 * (2 : ℝ) ^ (4 * L) * (n : ℝ) ^ 3 < (2 : ℝ) ^ (4 * L) * (n : ℝ) ^ 4 := by
          have : (0 : ℝ) < (2 : ℝ) ^ (4 * L) * (n : ℝ) ^ 3 := by positivity
          nlinarith
        linarith
      calc ((2 * sunflowerBound p 2 + sunflowerBound p 2 ^ 2 : ℕ) : ℝ) * ((2 : ℝ) ^ p)⁻¹ *
              (C.size : ℝ)
          = (((2 * sunflowerBound p 2 + sunflowerBound p 2 ^ 2 : ℕ) : ℝ) * (C.size : ℝ)) /
              (2 : ℝ) ^ p := by ring
        _ ≤ (8 * (2 : ℝ) ^ (4 * L) * (n : ℝ) ^ 3) / (2 : ℝ) ^ p := by gcongr
        _ < (8 * (2 : ℝ) ^ (4 * L) * (n : ℝ) ^ 3) / (16 * (2 : ℝ) ^ (4 * L) * (n : ℝ) ^ 3) := by
            gcongr
        _ = 1 / 2 := by field_simp; ring
    linarith

/-- Corollary 6.1 (Lower Bound Half, Section 6): For every `ε > 0`, there exists `N₀ : ℕ` such
that for all `n ≥ N₀` and every `w : ℕ` with `(w : ℝ) ≤ (n : ℝ) ^ ε`, every DeMorgan circuit `C`
of negation width `w` computing `CLIQUE(n, 3)` has size at least `(1 / 2 ^ 28) * n ^ (3 - 4 * ε)`.
(The matching upper bound `O(n ^ (3 - ε / 4))` is proved in `UpperBounds.lean`, Claim A.4.) -/
theorem corollary_6_1_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (n w : ℕ), N₀ ≤ n → (w : ℝ) ≤ (n : ℝ) ^ ε →
      ∀ C : DeMorganCircuit (edgeCount n) 1,
        C.ComputesBool (clique n 3) → C.HasNegWidth (clique n 3) w →
        ((n : ℝ) ^ (3 - 4 * ε)) / (2 ^ 28 : ℝ) ≤ (C.size : ℝ) := by
  -- Elementary bound: `((Nat.log 2 n : ℝ) + 2) ^ 5 ≤ (n : ℝ) ^ ε` for large `n`.
  have hlim : ∃ N₀ : ℕ, 64 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      (((Nat.log 2 n : ℝ) + 2) ^ 5 : ℝ) ≤ (n : ℝ) ^ ε := by
    set δ : ℝ := ε / 10
    have hδ : 0 < δ := by positivity
    set A : ℝ := (2 / δ + 2) ^ 5
    have hA_pos : 0 < A := by positivity
    set B : ℝ := A ^ (2 / ε)
    refine ⟨max 64 (Nat.ceil B + 1), le_max_left _ _, fun n hn => ?_⟩
    have hn64 : 64 ≤ n := (le_max_left _ _).trans hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hnR : B ≤ (n : ℝ) := by
      have h1 : Nat.ceil B ≤ n := by have := (le_max_right 64 _).trans hn; omega
      exact (Nat.le_ceil B).trans (by exact_mod_cast h1)
    -- `Real.log n ≤ n ^ δ / δ` via `Real.log (n ^ δ) ≤ n ^ δ - 1`
    have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) ^ δ / δ := by
      have h1 : Real.log ((n : ℝ) ^ δ) ≤ (n : ℝ) ^ δ - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos δ)
      rw [Real.log_rpow hn_pos] at h1
      rw [le_div_iff₀ hδ]
      linarith
    have hlog2 : (Nat.log 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have h1 : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
        calc (Nat.log 2 n : ℝ) * Real.log 2
            = Real.log ((2 : ℝ) ^ (Nat.log 2 n)) := (Real.log_pow 2 _).symm
          _ ≤ Real.log (n : ℝ) := Real.log_le_log (by positivity) hpow
      have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
        have := Real.log_two_gt_d9; linarith
      nlinarith
    have h1_le_nδ : (1 : ℝ) ≤ (n : ℝ) ^ δ := Real.one_le_rpow hn1 hδ.le
    have hL_le : (Nat.log 2 n : ℝ) + 2 ≤ (2 / δ + 2) * (n : ℝ) ^ δ := by
      calc (Nat.log 2 n : ℝ) + 2
          ≤ 2 * ((n : ℝ) ^ δ / δ) + 2 * (n : ℝ) ^ δ := by linarith
        _ = (2 / δ + 2) * (n : ℝ) ^ δ := by ring
    have hA_le : A ≤ (n : ℝ) ^ (ε / 2) := by
      calc A = (A ^ (2 / ε)) ^ (ε / 2) := by
            rw [← Real.rpow_mul hA_pos.le]
            have hne : ε ≠ 0 := hε.ne'
            have h1 : (2 / ε) * (ε / 2) = 1 := by field_simp
            rw [h1, Real.rpow_one]
        _ ≤ (n : ℝ) ^ (ε / 2) := Real.rpow_le_rpow (by positivity) hnR (by positivity)
    have hpow5 : ((n : ℝ) ^ δ) ^ 5 = (n : ℝ) ^ (ε / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      congr 1; dsimp only [δ]; push_cast; ring
    calc ((Nat.log 2 n : ℝ) + 2) ^ 5
        ≤ ((2 / δ + 2) * (n : ℝ) ^ δ) ^ 5 := pow_le_pow_left₀ (by positivity) hL_le 5
      _ = A * ((n : ℝ) ^ δ) ^ 5 := by rw [mul_pow]
      _ = A * (n : ℝ) ^ (ε / 2) := by rw [hpow5]
      _ ≤ (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (ε / 2) := by gcongr
      _ = (n : ℝ) ^ ε := by rw [← Real.rpow_add hn_pos]; congr 1; ring
  obtain ⟨N₀, hN64, hNbound⟩ := hlim
  refine ⟨N₀, fun n w hn hw C hC hCw => ?_⟩
  have hn64 : 64 ≤ n := hN64.trans hn
  have hf : Monotone (clique n 3) := clique_monotone n 3
  have hplen : ∀ p ∈ primeImplicants (clique n 3), p.card ≤ 3 := fun p hp => by
    rw [card_mem_primeImplicants_clique (by omega) hp]; norm_num
  have hpi_card : (primeImplicants (clique n 3)).card = n.choose 3 :=
    card_primeImplicants_clique (by omega)
  have hM : 2 ≤ (primeImplicants (clique n 3)).card := by
    rw [hpi_card]
    have h64 : 2 ≤ (64 : ℕ).choose 3 := by decide
    have hle : (64 : ℕ).choose 3 ≤ n.choose 3 := Nat.choose_le_choose 3 hn64
    omega
  have hC1 : 1 ≤ C.size := (one_le_size_and_depth_of_two_le_card_pi hf hC hM).1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_bound : (((Nat.log 2 n : ℝ) + 2) ^ 5 : ℝ) ≤ (n : ℝ) ^ ε := hNbound n hn
  have hlogM_le : Real.logb 2 ((primeImplicants (clique n 3)).card : ℝ) ≤
      3 * ((Nat.log 2 n : ℝ) + 2) := by
    rw [hpi_card]
    have hch_le : n.choose 3 ≤ n ^ 3 := Nat.choose_le_pow n 3
    have hn_le : n ≤ 2 ^ (Nat.log 2 n + 1) := (Nat.lt_pow_succ_log_self (by norm_num) n).le
    have h2 : (n.choose 3 : ℝ) ≤ (2 : ℝ) ^ (3 * (Nat.log 2 n + 1)) := by
      have : n.choose 3 ≤ 2 ^ (3 * (Nat.log 2 n + 1)) :=
        hch_le.trans ((Nat.pow_le_pow_left hn_le 3).trans_eq (by rw [← pow_mul]; ring_nf))
      exact_mod_cast this
    have hch_pos : (0 : ℝ) < (n.choose 3 : ℝ) := by
      have : 2 ≤ n.choose 3 := hpi_card ▸ hM
      exact_mod_cast (by omega : 0 < n.choose 3)
    have h3 : Real.logb 2 (n.choose 3 : ℝ) ≤ (3 * (Nat.log 2 n + 1) : ℕ) := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) hch_pos, Real.rpow_natCast]
      exact h2
    push_cast at h3; linarith
  have hL_ge1 : (1 : ℝ) ≤ (Nat.log 2 n : ℝ) + 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]
  have hneps_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ ε :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) hε.le
  have hpow_eq : (n : ℝ) ^ (3 - 4 * ε) = (n : ℝ) ^ 3 / ((n : ℝ) ^ ε) ^ 4 := by
    rw [Real.rpow_sub hn_pos, Real.rpow_ofNat, ← Real.rpow_natCast ((n : ℝ) ^ ε) 4,
      ← Real.rpow_mul hn_pos.le]
    congr 2; push_cast; ring
  rcases Nat.lt_or_ge w 2 with hw_lt | hw2
  · have hmono_sz : ∃ C' : MonotoneCircuit (edgeCount n) 1,
        (∀ x, C'.eval Monotone.interpretation x 0 = clique n 3 x) ∧
        (C'.size : ℝ) ≤ 72 * ((Nat.log 2 n : ℝ) + 2) * ((C.size : ℝ) + 1) := by
      rcases Nat.eq_zero_or_pos w with rfl | hw1
      · refine ⟨monotoneSubcircuit C ∅, lemma_3_1_w0 hf hC hCw, ?_⟩
        have hle : (monotoneSubcircuit C ∅).size ≤ C.size := monotoneSubcircuit_size_le C ∅ hC1
        have : ((monotoneSubcircuit C ∅).size : ℝ) ≤ (C.size : ℝ) := by exact_mod_cast hle
        nlinarith
      · have hw_eq : w = 1 := by omega
        subst hw_eq
        obtain ⟨r, hr1, _, Ys, hYs⟩ := lemma_3_1_w1 hf hC hCw (by omega) hplen hM
        refine ⟨balancedOrCircuits r (fun b => monotoneSubcircuit C (Ys b)), hYs, ?_⟩
        have hsz := balancedOrCircuits_size_add_one_le r (fun b => monotoneSubcircuit C (Ys b))
          C.size (fun b => monotoneSubcircuit_size_le C (Ys b) hC1)
        have hszR : ((balancedOrCircuits r (fun b => monotoneSubcircuit C (Ys b))).size : ℝ) ≤
            (2 : ℝ) ^ r * ((C.size : ℝ) + 1) := by
          have h1 : (((balancedOrCircuits r
              (fun b => monotoneSubcircuit C (Ys b))).size + 1 : ℕ) : ℝ) ≤
              ((2 ^ r * (C.size + 1) : ℕ) : ℝ) := by exact_mod_cast hsz
          push_cast at h1; linarith
        have hr_le : (2 : ℝ) ^ r ≤ 72 * ((Nat.log 2 n : ℝ) + 2) := by
          calc (2 : ℝ) ^ r
              ≤ 8 * (3 : ℝ) * Real.logb 2 ((primeImplicants (clique n 3)).card : ℝ) := hr1
            _ ≤ 24 * (3 * ((Nat.log 2 n : ℝ) + 2)) := by linarith
            _ = 72 * ((Nat.log 2 n : ℝ) + 2) := by ring
        calc ((balancedOrCircuits r (fun b => monotoneSubcircuit C (Ys b))).size : ℝ)
            ≤ (2 : ℝ) ^ r * ((C.size : ℝ) + 1) := hszR
          _ ≤ (72 * ((Nat.log 2 n : ℝ) + 2)) * ((C.size : ℝ) + 1) := by gcongr
    obtain ⟨C', hC', hC'sz⟩ := hmono_sz
    have hlb := triangle_monotone_size_lower_bound hn64 hC'
    have hC2 : (C.size : ℝ) + 1 ≤ 2 * (C.size : ℝ) := by
      have : (1 : ℝ) ≤ C.size := by exact_mod_cast hC1
      linarith
    have h1 : (n : ℝ) ^ 3 / (2 ^ 20 * ((Nat.log 2 n : ℝ) + 2) ^ 4) ≤
        144 * ((Nat.log 2 n : ℝ) + 2) * (C.size : ℝ) := by
      calc (n : ℝ) ^ 3 / (2 ^ 20 * ((Nat.log 2 n : ℝ) + 2) ^ 4)
          ≤ (C'.size : ℝ) := hlb
        _ ≤ 72 * ((Nat.log 2 n : ℝ) + 2) * ((C.size : ℝ) + 1) := hC'sz
        _ ≤ 72 * ((Nat.log 2 n : ℝ) + 2) * (2 * (C.size : ℝ)) := by gcongr
        _ = 144 * ((Nat.log 2 n : ℝ) + 2) * (C.size : ℝ) := by ring
    rw [hpow_eq]
    calc (n : ℝ) ^ 3 / ((n : ℝ) ^ ε) ^ 4 / (2 ^ 28 : ℝ)
        ≤ (n : ℝ) ^ 3 / (n : ℝ) ^ ε / (2 ^ 28 : ℝ) := by
          gcongr
          calc (n : ℝ) ^ ε = (n : ℝ) ^ ε * 1 := by ring
            _ ≤ (n : ℝ) ^ ε * ((n : ℝ) ^ ε) ^ 3 := by gcongr; exact one_le_pow₀ hneps_ge1
            _ = ((n : ℝ) ^ ε) ^ 4 := by ring
      _ ≤ (n : ℝ) ^ 3 / (((Nat.log 2 n : ℝ) + 2) ^ 5) / (2 ^ 28 : ℝ) := by gcongr
      _ = (n : ℝ) ^ 3 / (2 ^ 20 * ((Nat.log 2 n : ℝ) + 2) ^ 4) /
            (256 * ((Nat.log 2 n : ℝ) + 2)) := by field_simp; ring
      _ ≤ (144 * ((Nat.log 2 n : ℝ) + 2) * (C.size : ℝ)) / (256 * ((Nat.log 2 n : ℝ) + 2)) := by
          gcongr
      _ ≤ (C.size : ℝ) := by
          have hposL : 0 < (Nat.log 2 n : ℝ) + 2 := by positivity
          rw [div_le_iff₀ (by positivity)]
          nlinarith
  · obtain ⟨C', hC', hC'sz, _⟩ := theorem_1_6_circuit hf hC hCw (by omega) hw2 hplen hM
    have hlb := triangle_monotone_size_lower_bound hn64 hC'
    have hlogM_nn : 0 ≤ Real.logb 2 ((primeImplicants (clique n 3)).card : ℝ) :=
      Real.logb_nonneg (by norm_num)
        (by exact_mod_cast (by omega : 1 ≤ (primeImplicants (clique n 3)).card))
    have hK_le : 8 * (min (3 ^ w) (w ^ 3) : ℕ) *
        Real.logb 2 ((primeImplicants (clique n 3)).card : ℝ) ≤
        24 * ((n : ℝ) ^ ε) ^ 3 * ((Nat.log 2 n : ℝ) + 2) := by
      have hmin : ((min (3 ^ w) (w ^ 3) : ℕ) : ℝ) ≤ ((n : ℝ) ^ ε) ^ 3 := by
        calc ((min (3 ^ w) (w ^ 3) : ℕ) : ℝ) ≤ (w ^ 3 : ℕ) := by exact_mod_cast min_le_right _ _
          _ = (w : ℝ) ^ 3 := by norm_cast
          _ ≤ ((n : ℝ) ^ ε) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg w) hw 3
      calc 8 * (min (3 ^ w) (w ^ 3) : ℕ) *
              Real.logb 2 ((primeImplicants (clique n 3)).card : ℝ)
          ≤ 8 * ((n : ℝ) ^ ε) ^ 3 * (3 * ((Nat.log 2 n : ℝ) + 2)) := by gcongr
        _ = 24 * ((n : ℝ) ^ ε) ^ 3 * ((Nat.log 2 n : ℝ) + 2) := by ring
    have hC2 : (C.size : ℝ) + 1 ≤ 2 * (C.size : ℝ) := by
      have : (1 : ℝ) ≤ C.size := by exact_mod_cast hC1
      linarith
    have h1 : (n : ℝ) ^ 3 / (2 ^ 20 * ((Nat.log 2 n : ℝ) + 2) ^ 4) ≤
        48 * ((n : ℝ) ^ ε) ^ 3 * ((Nat.log 2 n : ℝ) + 2) * (C.size : ℝ) := by
      calc (n : ℝ) ^ 3 / (2 ^ 20 * ((Nat.log 2 n : ℝ) + 2) ^ 4)
          ≤ (C'.size : ℝ) := hlb
        _ ≤ ((C.size : ℝ) + 1) * (8 * (min (3 ^ w) (w ^ 3) : ℕ) *
              Real.logb 2 ((primeImplicants (clique n 3)).card : ℝ)) := hC'sz
        _ ≤ (2 * (C.size : ℝ)) * (24 * ((n : ℝ) ^ ε) ^ 3 * ((Nat.log 2 n : ℝ) + 2)) := by gcongr
        _ = 48 * ((n : ℝ) ^ ε) ^ 3 * ((Nat.log 2 n : ℝ) + 2) * (C.size : ℝ) := by ring
    rw [hpow_eq]
    have hden_le : (((Nat.log 2 n : ℝ) + 2) ^ 5) * ((n : ℝ) ^ ε) ^ 3 ≤ ((n : ℝ) ^ ε) ^ 4 := by
      calc (((Nat.log 2 n : ℝ) + 2) ^ 5) * ((n : ℝ) ^ ε) ^ 3
          ≤ (n : ℝ) ^ ε * ((n : ℝ) ^ ε) ^ 3 := by gcongr
        _ = ((n : ℝ) ^ ε) ^ 4 := by ring
    calc (n : ℝ) ^ 3 / ((n : ℝ) ^ ε) ^ 4 / (2 ^ 28 : ℝ)
        ≤ (n : ℝ) ^ 3 / ((((Nat.log 2 n : ℝ) + 2) ^ 5) * ((n : ℝ) ^ ε) ^ 3) / (2 ^ 28 : ℝ) := by
          gcongr
      _ = (n : ℝ) ^ 3 / (2 ^ 20 * ((Nat.log 2 n : ℝ) + 2) ^ 4) /
            (256 * ((n : ℝ) ^ ε) ^ 3 * ((Nat.log 2 n : ℝ) + 2)) := by field_simp; ring
      _ ≤ (48 * ((n : ℝ) ^ ε) ^ 3 * ((Nat.log 2 n : ℝ) + 2) * (C.size : ℝ)) /
            (256 * ((n : ℝ) ^ ε) ^ 3 * ((Nat.log 2 n : ℝ) + 2)) := by gcongr
      _ ≤ (C.size : ℝ) := by
          have hposD : 0 < ((n : ℝ) ^ ε) ^ 3 * ((Nat.log 2 n : ℝ) + 2) := by positivity
          rw [div_le_iff₀ (by positivity)]
          nlinarith

/-! ### Moderate Cliques and Corollary 6.2 -/

/-- Helper: `r.factorial / r^r ≥ exp (-r)` for `r ≥ 1`. -/
private theorem exp_neg_le_factorial_div_pow {r : ℕ} (hr : 1 ≤ r) :
    Real.exp (-(r : ℝ)) ≤ (r.factorial : ℝ) / (r : ℝ) ^ r := by
  have h := Real.pow_div_factorial_le_exp (r : ℝ) (by positivity) r
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have h1 : (r : ℝ) ^ r ≤ Real.exp (r : ℝ) * (r.factorial : ℝ) :=
    (div_le_iff₀ (by positivity)).mp h
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
  linarith

/-- Helper: `8 * (t + 7) ≤ 2 ^ t` for all `t ≥ 17`. -/
private theorem eight_mul_add_seven_le_two_pow {t : ℕ} (ht : 17 ≤ t) :
    8 * (t + 7) ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t _ ih => rw [pow_succ]; omega

/-- Helper: `16 * (2 * t + 2) ^ 2 ≤ 2 ^ t` for all `t ≥ 17`. -/
private theorem sixteen_mul_sq_le_two_pow {t : ℕ} (ht : 17 ≤ t) :
    16 * (2 * t + 2) ^ 2 ≤ 2 ^ t := by
  induction t, ht using Nat.le_induction with
  | base => norm_num
  | succ t ht' ih =>
    have hsq : (2 * (t + 1) + 2) ^ 2 ≤ 2 * (2 * t + 2) ^ 2 := by nlinarith
    calc 16 * (2 * (t + 1) + 2) ^ 2
        ≤ 16 * (2 * (2 * t + 2) ^ 2) := Nat.mul_le_mul_left 16 hsq
      _ = (16 * (2 * t + 2) ^ 2) * 2 := by ring
      _ ≤ 2 ^ t * 2 := Nat.mul_le_mul_right 2 ih
      _ = 2 ^ (t + 1) := (pow_succ 2 t).symm

/-- Monotone circuit lower bound for moderate cliques `k` with `3 ≤ k` and `k ^ 3 ≤ Nat.log 2 n`:
for sufficiently large `n`, any monotone circuit computing `CLIQUE(n, k)` has size at least
`n ^ (k / 2)`. -/
theorem moderate_clique_monotone_lower_bound :
    ∃ N₀ : ℕ, ∀ (n k : ℕ), N₀ ≤ n → 3 ≤ k → k ^ 3 ≤ Nat.log 2 n →
      ∀ C : MonotoneCircuit (edgeCount n) 1,
        (∀ x, C.eval Monotone.interpretation x 0 = clique n k x) →
        (n : ℝ) ^ ((k : ℝ) / 2) ≤ (C.size : ℝ) := by
  refine ⟨2 ^ (2 ^ 16), fun n k hn hk hk3 C hC => ?_⟩
  have hL : 2 ^ 16 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn
  have hn4 : 4 ≤ n :=
    le_trans (by norm_num)
      (le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num : 2 ≤ 2 ^ 16)) hn)
  have hkn : k ≤ n := by
    have h1 : k ≤ Nat.log 2 n := by
      have : k ≤ k ^ 3 := le_self_pow₀ (by omega) (by omega)
      omega
    exact h1.trans (Nat.log_le_self 2 n)
  set L := Nat.log 2 n + 1
  set p := 4 * k * 4 ^ k * L
  have hp2 : 2 ≤ p := by
    have h1 : 1 ≤ k := by omega
    have h2 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
    have h3 : 1 ≤ L := by omega
    calc 2 ≤ 4 * 1 * 1 * 1 := by norm_num
      _ ≤ 4 * k * 4 ^ k * L := by gcongr
  have h9k : 9 * k ≤ Nat.log 2 n / 4 := by
    by_cases hk40 : k ≤ 40
    · omega
    · have : 36 * k ≤ k ^ 3 := by
        have : 36 ≤ k ^ 2 := by nlinarith
        calc 36 * k ≤ k ^ 2 * k := Nat.mul_le_mul_right k this
          _ = k ^ 3 := by ring
      omega
  have h2logL : 2 * Nat.log 2 L + 10 ≤ Nat.log 2 n / 4 := by
    have hsub : ∀ m : ℕ, 2 ^ 16 ≤ m → 8 * Nat.log 2 (m + 1) + 40 ≤ m := by
      intro m hm
      have hlt' : Nat.log 2 (m + 1) < m / 8 - 5 := by
        refine Nat.log_lt_of_lt_pow (by omega) ?_
        have h1 := eight_mul_add_seven_le_two_pow (t := m / 8 - 5) (by omega)
        omega
      omega
    have := hsub (Nat.log 2 n) hL
    dsimp only [L]; omega
  have h4k_bound : 4 * (k * (p * k) ^ 2) ≤ 2 ^ (Nat.log 2 n / 2 - 2) := by
    have hLlog : L ≤ 2 ^ (Nat.log 2 L + 1) := (Nat.lt_pow_succ_log_self (by norm_num) L).le
    have hk_pow : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
    have h4k' : 4 ^ k = 2 ^ (2 * k) := by rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
    have hstep : 4 * (k * (p * k) ^ 2) ≤ 2 ^ (9 * k + 2 * Nat.log 2 L + 8) := by
      calc 4 * (k * (p * k) ^ 2)
          = 2 ^ 6 * k ^ 5 * (2 ^ (2 * k)) ^ 2 * L ^ 2 := by dsimp only [p]; rw [h4k']; ring
        _ ≤ 2 ^ 6 * (2 ^ k) ^ 5 * (2 ^ (2 * k)) ^ 2 * (2 ^ (Nat.log 2 L + 1)) ^ 2 := by gcongr
        _ = 2 ^ (9 * k + 2 * Nat.log 2 L + 8) := by
            rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
            congr 1; ring
    exact hstep.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hexp_bound : k * (p * k) ^ 2 ≤ 2 ^ (Nat.log 2 n / 2) := by
    calc k * (p * k) ^ 2 ≤ 4 * (k * (p * k) ^ 2) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ ≤ 2 ^ (Nat.log 2 n / 2 - 2) := h4k_bound
      _ ≤ 2 ^ (Nat.log 2 n / 2) := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ 2)
  have hB_le : sunflowerBound p (k - 1) ≤ (p * k) ^ (k - 1) := by
    rw [sunflowerBound]
    calc (p - 1) ^ (k - 1) * (k - 1).factorial
        ≤ p ^ (k - 1) * (k - 1) ^ (k - 1) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.sub_le p 1) _) (Nat.factorial_le_pow _)
      _ ≤ p ^ (k - 1) * k ^ (k - 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le k 1) _)
      _ = (p * k) ^ (k - 1) := (mul_pow p k (k - 1)).symm
  have hBsq_le : (sunflowerBound p (k - 1)) ^ 2 ≤ ((p * k) ^ 2) ^ k := by
    calc (sunflowerBound p (k - 1)) ^ 2
        ≤ ((p * k) ^ (k - 1)) ^ 2 := Nat.pow_le_pow_left hB_le 2
      _ = ((p * k) ^ 2) ^ (k - 1) := by rw [← pow_mul, ← pow_mul, mul_comm (k - 1) 2]
      _ ≤ ((p * k) ^ 2) ^ k :=
          Nat.pow_le_pow_right (Nat.one_le_pow 2 _ (by nlinarith)) (Nat.sub_le k 1)
  by_contra hlt
  push Not at hlt
  have hC_lt_ch : (sunflowerBound p (k - 1)) ^ 2 * C.size < n.choose k := by
    have hch_lb : (n / 2) ^ k ≤ k ^ k * n.choose k := by
      have hdesc : (n - k) ^ k ≤ n.descFactorial k := by
        clear hlt hC hexp_bound hB_le hBsq_le h4k_bound
        have haux : ∀ j : ℕ, j ≤ k → (n - k) ^ j ≤ n.descFactorial j := by
          intro j hj
          induction j with
          | zero => simp
          | succ j ih =>
            rw [Nat.descFactorial_succ, pow_succ']
            exact Nat.mul_le_mul (by omega) (ih (by omega))
        exact haux k le_rfl
      have hnhalf : n / 2 ≤ n - k := by
        have hk_small : 2 * k ≤ n := by
          have : k ≤ Nat.log 2 n := (le_self_pow₀ (by omega) (by omega)).trans hk3
          have : 2 * Nat.log 2 n ≤ n := by
            have := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
            have hlin : ∀ m : ℕ, 16 ≤ m → 2 * m ≤ 2 ^ m := by
              intro m hm
              induction m, hm using Nat.le_induction with
              | base => norm_num
              | succ m _ ih => rw [pow_succ]; omega
            exact (hlin _ (by omega)).trans this
          omega
        omega
      calc (n / 2) ^ k ≤ (n - k) ^ k := Nat.pow_le_pow_left hnhalf k
        _ ≤ n.descFactorial k := hdesc
        _ = k.factorial * n.choose k := Nat.descFactorial_eq_factorial_mul_choose n k
        _ ≤ k ^ k * n.choose k := Nat.mul_le_mul_right _ (Nat.factorial_le_pow k)
    have hroom :
        (4 : ℝ) * ((k : ℝ) * ((p * k : ℕ) : ℝ) ^ 2) * (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (n : ℝ) := by
      have hsq_n : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (2 : ℝ) ^ (Nat.log 2 n / 2 + 1) := by
        have hn_lt : (n : ℝ) ≤ ((2 : ℝ) ^ (Nat.log 2 n / 2 + 1)) ^ 2 := by
          have h1 : n ≤ 2 ^ (Nat.log 2 n + 1) := (Nat.lt_pow_succ_log_self (by norm_num) n).le
          have h2 : n ≤ (2 ^ (Nat.log 2 n / 2 + 1)) ^ 2 := by
            refine h1.trans ?_
            rw [← pow_mul]
            exact Nat.pow_le_pow_right (by norm_num) (by omega)
          exact_mod_cast h2
        calc (n : ℝ) ^ ((1 : ℝ) / 2)
            ≤ (((2 : ℝ) ^ (Nat.log 2 n / 2 + 1)) ^ 2) ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow (by positivity) hn_lt (by norm_num)
          _ = (2 : ℝ) ^ (Nat.log 2 n / 2 + 1) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have h4kR : (4 : ℝ) * ((k : ℝ) * ((p * k : ℕ) : ℝ) ^ 2) ≤
          (2 : ℝ) ^ (Nat.log 2 n / 2 - 2) := by exact_mod_cast h4k_bound
      have h2pow_le : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      calc (4 : ℝ) * ((k : ℝ) * ((p * k : ℕ) : ℝ) ^ 2) * (n : ℝ) ^ ((1 : ℝ) / 2)
          ≤ (2 : ℝ) ^ (Nat.log 2 n / 2 - 2) * (2 : ℝ) ^ (Nat.log 2 n / 2 + 1) := by gcongr
        _ = (2 : ℝ) ^ ((Nat.log 2 n / 2 - 2) + (Nat.log 2 n / 2 + 1)) := (pow_add _ _ _).symm
        _ ≤ (2 : ℝ) ^ (Nat.log 2 n) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ (n : ℝ) := h2pow_le
    have hnhalf_ge : (n : ℝ) / 4 ≤ ((n / 2 : ℕ) : ℝ) := by
      have : n ≤ 2 * (n / 2) + 1 := by omega
      have h1 : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      have h2 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
      linarith
    have hreal : ((sunflowerBound p (k - 1)) ^ 2 : ℝ) * (C.size : ℝ) < (n.choose k : ℝ) := by
      have hpow_half : (n : ℝ) ^ ((k : ℝ) / 2) = ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ k := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      have hBsqR : ((sunflowerBound p (k - 1)) ^ 2 : ℝ) ≤ (((p * k : ℕ) : ℝ) ^ 2) ^ k := by
        exact_mod_cast hBsq_le
      have hchR : (((n / 2 : ℕ) : ℝ) ^ k) / (k : ℝ) ^ k ≤ (n.choose k : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have : (((n / 2) ^ k : ℕ) : ℝ) ≤ ((k ^ k * n.choose k : ℕ) : ℝ) := by
          exact_mod_cast hch_lb
        push_cast at this; linarith
      calc ((sunflowerBound p (k - 1)) ^ 2 : ℝ) * (C.size : ℝ)
          < (((p * k : ℕ) : ℝ) ^ 2) ^ k * (n : ℝ) ^ ((k : ℝ) / 2) := by
            refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hBsqR (Nat.cast_nonneg _)) ?_
            exact mul_lt_mul_of_pos_left hlt (by positivity)
        _ = ((((p * k : ℕ) : ℝ) ^ 2) * (n : ℝ) ^ ((1 : ℝ) / 2)) ^ k := by
            rw [hpow_half, mul_pow]
        _ ≤ (((n : ℝ) / 4) / (k : ℝ)) ^ k := by
            refine pow_le_pow_left₀ (by positivity) ?_ k
            rw [le_div_iff₀ (by positivity), le_div_iff₀ (by norm_num)]
            linarith
        _ ≤ (((n / 2 : ℕ) : ℝ) / (k : ℝ)) ^ k := by
            refine pow_le_pow_left₀ (by positivity)
              (div_le_div_of_nonneg_right hnhalf_ge (by positivity)) k
        _ = (((n / 2 : ℕ) : ℝ) ^ k) / (k : ℝ) ^ k := div_pow _ _ _
        _ ≤ (n.choose k : ℝ) := hchR
    exact_mod_cast hreal
  rcases clique_monotone_dichotomy_fullWidth (n := n) (k := k) (p := p) hk hp2 hC with
    hpos | hneg
  · exact absurd hpos (not_le.mpr hC_lt_ch)
  · set α : ℝ := ((k - 1).factorial : ℝ) / ((k - 1 : ℕ) : ℝ) ^ (k - 1)
    have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hα_ge : Real.exp (-((k - 1 : ℕ) : ℝ)) ≤ α :=
      exp_neg_le_factorial_div_pow (by omega)
    have hα_pos : 0 < α := lt_of_lt_of_le (Real.exp_pos _) hα_ge
    have hα_le1 : α ≤ 1 := by
      dsimp only [α]; rw [div_le_one (by positivity)]; exact_mod_cast Nat.factorial_le_pow (k - 1)
    have h1sub_le : (1 - α) ^ p ≤ Real.exp (-(p : ℝ) * α) := by
      have h1 : 1 - α ≤ Real.exp (-α) := by linarith [Real.add_one_le_exp (-α)]
      calc (1 - α) ^ p ≤ (Real.exp (-α)) ^ p := pow_le_pow_left₀ (by linarith) h1 p
        _ = Real.exp ((p : ℝ) * (-α)) := (Real.exp_nat_mul (-α) p).symm
        _ = Real.exp (-(p : ℝ) * α) := by ring_nf
    have hpα : 4 * (k : ℝ) * (L : ℝ) ≤ (p : ℝ) * α := by
      have he4 : Real.exp ((k - 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ k := by
        have h1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
        calc Real.exp ((k - 1 : ℕ) : ℝ)
            = (Real.exp 1) ^ (k - 1) := by rw [← Real.exp_nat_mul, mul_one]
          _ ≤ (4 : ℝ) ^ (k - 1) := pow_le_pow_left₀ (Real.exp_pos 1).le h1 _
          _ ≤ (4 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)
      have h4α : (1 : ℝ) ≤ (4 : ℝ) ^ k * α := by
        calc (1 : ℝ) = Real.exp ((k - 1 : ℕ) : ℝ) * Real.exp (-((k - 1 : ℕ) : ℝ)) := by
              rw [← Real.exp_add]; simp
          _ ≤ (4 : ℝ) ^ k * α := mul_le_mul he4 hα_ge (Real.exp_pos _).le (by positivity)
      have hpR : (p : ℝ) = 4 * (k : ℝ) * (4 : ℝ) ^ k * (L : ℝ) := by
        dsimp only [p]; push_cast; ring
      rw [hpR]
      calc 4 * (k : ℝ) * (L : ℝ) = 4 * (k : ℝ) * (L : ℝ) * 1 := by ring
        _ ≤ 4 * (k : ℝ) * (L : ℝ) * ((4 : ℝ) ^ k * α) := by gcongr
        _ = 4 * (k : ℝ) * (4 : ℝ) ^ k * (L : ℝ) * α := by ring
    have h2B : ((2 * sunflowerBound p (k - 1) + sunflowerBound p (k - 1) ^ 2 : ℕ) : ℝ) ≤
        3 * (((p * k : ℕ) : ℝ) ^ 2) ^ k := by
      have hBpos : 1 ≤ sunflowerBound p (k - 1) := sunflowerBound_pos hp2 (k - 1)
      have h1 : 2 * sunflowerBound p (k - 1) + sunflowerBound p (k - 1) ^ 2 ≤
          3 * sunflowerBound p (k - 1) ^ 2 := by nlinarith
      calc ((2 * sunflowerBound p (k - 1) + sunflowerBound p (k - 1) ^ 2 : ℕ) : ℝ)
          ≤ 3 * ((sunflowerBound p (k - 1)) ^ 2 : ℝ) := by exact_mod_cast h1
        _ ≤ 3 * (((p * k : ℕ) : ℝ) ^ 2) ^ k := by gcongr; exact_mod_cast hBsq_le
    have hpk_le_n : (((p * k : ℕ) : ℝ) ^ 2) ^ k ≤ (n : ℝ) ^ k := by
      have h1 : (p * k) ^ 2 ≤ n := by
        have : (p * k) ^ 2 ≤ k * (p * k) ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
        have h2 : 2 ^ (Nat.log 2 n / 2) ≤ n :=
          (Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self _ 2)).trans
            (Nat.pow_log_le_self 2 (by omega))
        exact this.trans (hexp_bound.trans h2)
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h1) k
    have hC_le_nk : (C.size : ℝ) ≤ (n : ℝ) ^ k := by
      have h1 : (n : ℝ) ^ ((k : ℝ) / 2) ≤ (n : ℝ) ^ (k : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega))
          (by linarith [Nat.cast_nonneg (α := ℝ) k])
      rw [Real.rpow_natCast] at h1
      linarith
    have hLHS_le : ((2 * sunflowerBound p (k - 1) + sunflowerBound p (k - 1) ^ 2 : ℕ) : ℝ) *
        (C.size : ℝ) ≤ 3 * (n : ℝ) ^ (2 * k) := by
      calc ((2 * sunflowerBound p (k - 1) + sunflowerBound p (k - 1) ^ 2 : ℕ) : ℝ) * (C.size : ℝ)
          ≤ (3 * (((p * k : ℕ) : ℝ) ^ 2) ^ k) * (n : ℝ) ^ k := by gcongr
        _ ≤ (3 * (n : ℝ) ^ k) * (n : ℝ) ^ k := by gcongr
        _ = 3 * (n : ℝ) ^ (2 * k) := by rw [mul_assoc, ← pow_add]; congr 2; ring
    have hRHS_gt : 3 * (n : ℝ) ^ (2 * k) < α * Real.exp (4 * (k : ℝ) * (L : ℝ)) := by
      have hn_le_2L : (n : ℝ) ≤ (2 : ℝ) ^ L := by
        exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) n).le
      have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hn_le_eL : (n : ℝ) ≤ Real.exp (L : ℝ) := by
        calc (n : ℝ) ≤ (2 : ℝ) ^ L := hn_le_2L
          _ ≤ (Real.exp 1) ^ L := pow_le_pow_left₀ (by norm_num) h2_le_e L
          _ = Real.exp (L : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
      have hn2k : (n : ℝ) ^ (2 * k) ≤ Real.exp (2 * (k : ℝ) * (L : ℝ)) := by
        calc (n : ℝ) ^ (2 * k) ≤ (Real.exp (L : ℝ)) ^ (2 * k) :=
              pow_le_pow_left₀ (by positivity) hn_le_eL (2 * k)
          _ = Real.exp ((2 * k : ℕ) * (L : ℝ)) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp (2 * (k : ℝ) * (L : ℝ)) := by push_cast; ring_nf
      have h3_lt : (3 : ℝ) < Real.exp (2 * (k : ℝ) * (L : ℝ) - ((k - 1 : ℕ) : ℝ)) := by
        have hexp_ge : (2 : ℝ) ≤ 2 * (k : ℝ) * (L : ℝ) - ((k - 1 : ℕ) : ℝ) := by
          have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk
          have hLR : (2 : ℝ) ≤ L := by exact_mod_cast (show 2 ≤ L by omega)
          have hkm : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
          nlinarith
        calc (3 : ℝ) < 2 ^ 2 := by norm_num
          _ ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h2_le_e 2
          _ = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ Real.exp (2 * (k : ℝ) * (L : ℝ) - ((k - 1 : ℕ) : ℝ)) :=
              Real.exp_le_exp.mpr hexp_ge
      calc 3 * (n : ℝ) ^ (2 * k)
          ≤ 3 * Real.exp (2 * (k : ℝ) * (L : ℝ)) := by gcongr
        _ < Real.exp (2 * (k : ℝ) * (L : ℝ) - ((k - 1 : ℕ) : ℝ)) *
              Real.exp (2 * (k : ℝ) * (L : ℝ)) := by gcongr
        _ = Real.exp (-((k - 1 : ℕ) : ℝ)) * Real.exp (4 * (k : ℝ) * (L : ℝ)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ α * Real.exp (4 * (k : ℝ) * (L : ℝ)) := by gcongr
    have hcontra : ((2 * sunflowerBound p (k - 1) + sunflowerBound p (k - 1) ^ 2 : ℕ) : ℝ) *
        (1 - α) ^ p * (C.size : ℝ) < α := by
      have hexp_inv : (1 - α) ^ p ≤ (Real.exp (4 * (k : ℝ) * (L : ℝ)))⁻¹ := by
        rw [← Real.exp_neg]
        exact h1sub_le.trans (Real.exp_le_exp.mpr (by linarith))
      calc ((2 * sunflowerBound p (k - 1) + sunflowerBound p (k - 1) ^ 2 : ℕ) : ℝ) *
              (1 - α) ^ p * (C.size : ℝ)
          = (((2 * sunflowerBound p (k - 1) + sunflowerBound p (k - 1) ^ 2 : ℕ) : ℝ) *
              (C.size : ℝ)) * (1 - α) ^ p := by ring
        _ ≤ (3 * (n : ℝ) ^ (2 * k)) * (Real.exp (4 * (k : ℝ) * (L : ℝ)))⁻¹ := by
            exact mul_le_mul hLHS_le hexp_inv (pow_nonneg (by linarith) p) (by positivity)
        _ < (α * Real.exp (4 * (k : ℝ) * (L : ℝ))) *
              (Real.exp (4 * (k : ℝ) * (L : ℝ)))⁻¹ := by gcongr
        _ = α := mul_inv_cancel_right₀ (Real.exp_pos _).ne' α
    linarith

/-- Corollary 6.2 (Moderate cliques, Section 6): For `f = CLIQUE(n, k)` with
`k = ⌊(log₂ n) ^ (1 / 3)⌋` and `w = 2 ^ k`, every DeMorgan circuit `C` computing `f` with
negation width at most `w` has size at least `n ^ (k / 4) = n ^ Ω(k)` for all sufficiently large
`n`. -/
theorem corollary_6_2 :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      let k := ⌊(Real.logb 2 (n : ℝ)) ^ ((1 : ℝ) / 3)⌋₊
      let w := 2 ^ k
      ∀ C : DeMorganCircuit (edgeCount n) 1,
        C.ComputesBool (clique n k) → C.HasNegWidth (clique n k) w →
        (n : ℝ) ^ ((k : ℝ) / 4) ≤ (C.size : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := moderate_clique_monotone_lower_bound
  refine ⟨max N₁ (2 ^ (2 ^ 16)), fun n hn => ?_⟩
  intro k w C hC hCw
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn16 : 2 ^ (2 ^ 16) ≤ n := (le_max_right _ _).trans hn
  have hn4 : 4 ≤ n :=
    le_trans (by norm_num)
      (le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num : 2 ≤ 2 ^ 16)) hn16)
  have hlog_ge : 2 ^ 16 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn16
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlogR_ge : (2 ^ 16 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos]
    have h1 : (2 : ℝ) ^ (2 ^ 16 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn16
    have h2 : ((2 ^ 16 : ℕ) : ℝ) = (2 ^ 16 : ℝ) := by norm_num
    rw [← h2, Real.rpow_natCast]
    exact h1
  have hlogR_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
  have hk_ge : 32 ≤ k := by
    refine Nat.le_floor ?_
    have h32 : ((32 : ℝ) ^ (3 : ℕ)) ≤ Real.logb 2 (n : ℝ) := by norm_num; linarith
    calc (32 : ℝ) = ((32 : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ (Real.logb 2 (n : ℝ)) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) h32 (by norm_num)
  have hk3 : k ^ 3 ≤ Nat.log 2 n := by
    have hk_le : (k : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ ((1 : ℝ) / 3) := Nat.floor_le (by positivity)
    have hk3R : ((k ^ 3 : ℕ) : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      calc ((k ^ 3 : ℕ) : ℝ) = (k : ℝ) ^ (3 : ℕ) := by norm_cast
        _ ≤ ((Real.logb 2 (n : ℝ)) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) :=
            pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le 3
        _ = Real.logb 2 (n : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hlogR_pos.le]; norm_num
    have hpow : (2 : ℝ) ^ (k ^ 3) ≤ (n : ℝ) := by
      rw [← Real.rpow_natCast]
      exact (Real.le_logb_iff_rpow_le (by norm_num) hn_pos).mp hk3R
    exact Nat.le_log_of_pow_le (by norm_num) (by exact_mod_cast hpow)
  have hf : Monotone (clique n k) := clique_monotone n k
  have hm : 2 ≤ k.choose 2 := by
    have h32 : 2 ≤ (32 : ℕ).choose 2 := by decide
    have hle : (32 : ℕ).choose 2 ≤ k.choose 2 := Nat.choose_le_choose 2 hk_ge
    omega
  have hw2 : 2 ≤ w := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hplen : ∀ p ∈ primeImplicants (clique n k), p.card ≤ k.choose 2 := fun p hp =>
    (card_mem_primeImplicants_clique (by omega) hp).le
  have hpi_card : (primeImplicants (clique n k)).card = n.choose k :=
    card_primeImplicants_clique (by omega)
  have hM : 2 ≤ (primeImplicants (clique n k)).card := by
    rw [hpi_card]
    have hkn1 : k + 1 ≤ n := by
      have : k ≤ Nat.log 2 n := (le_self_pow₀ (by omega) (by omega)).trans hk3
      have h2 : Nat.log 2 n + 2 ≤ n := by
        have h1 := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
        have hlin : ∀ m : ℕ, 16 ≤ m → m + 2 ≤ 2 ^ m := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => norm_num
          | succ m _ ih => rw [pow_succ]; omega
        exact (hlin _ (by omega)).trans h1
      omega
    calc 2 ≤ k + 1 := by omega
      _ = (k + 1).choose k := (Nat.choose_succ_self_right k).symm
      _ ≤ n.choose k := Nat.choose_le_choose k hkn1
  have hC1 : 1 ≤ C.size := (one_le_size_and_depth_of_two_le_card_pi hf hC hM).1
  obtain ⟨C', hC', hC'sz, _⟩ := theorem_1_6_circuit hf hC hCw hm hw2 hplen hM
  have hlb := hN₁ n k hn1 (by omega) hk3 C' hC'
  have hlogM_nn : 0 ≤ Real.logb 2 ((primeImplicants (clique n k)).card : ℝ) :=
    Real.logb_nonneg (by norm_num)
      (by exact_mod_cast (by omega : 1 ≤ (primeImplicants (clique n k)).card))
  have hK_le : 8 * (min ((k.choose 2) ^ w) (w ^ (k.choose 2)) : ℕ) *
      Real.logb 2 ((primeImplicants (clique n k)).card : ℝ) ≤ (n : ℝ) / 2 := by
    have hw_pow : w ^ (k.choose 2) ≤ 2 ^ (Nat.log 2 n / 2) := by
      dsimp only [w]
      rw [← pow_mul]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      have h1 : k * k.choose 2 ≤ k ^ 3 / 2 := by
        have hmul : 2 * (k * k.choose 2) ≤ k ^ 3 := by
          have : 2 * k.choose 2 ≤ k ^ 2 := by
            rw [Nat.choose_two_right]; have := Nat.mul_div_le (k * (k - 1)) 2
            have : k * (k - 1) ≤ k ^ 2 := by
              rw [pow_two]; exact Nat.mul_le_mul_left k (Nat.sub_le k 1)
            omega
          calc 2 * (k * k.choose 2) = k * (2 * k.choose 2) := by ring
            _ ≤ k * k ^ 2 := Nat.mul_le_mul_left k this
            _ = k ^ 3 := by ring
        omega
      exact h1.trans (Nat.div_le_div_right hk3)
    have hlogM : Real.logb 2 ((primeImplicants (clique n k)).card : ℝ) ≤
        (k : ℝ) * ((Nat.log 2 n : ℝ) + 1) := by
      rw [hpi_card]
      have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := by
        have : 2 ≤ n.choose k := hpi_card ▸ hM
        exact_mod_cast (by omega : 0 < n.choose k)
      have h1 : n.choose k ≤ 2 ^ (k * (Nat.log 2 n + 1)) := by
        calc n.choose k ≤ n ^ k := Nat.choose_le_pow n k
          _ ≤ (2 ^ (Nat.log 2 n + 1)) ^ k :=
              Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).le k
          _ = 2 ^ (k * (Nat.log 2 n + 1)) := by rw [← pow_mul, mul_comm]
      have h2 : Real.logb 2 (n.choose k : ℝ) ≤ ((k * (Nat.log 2 n + 1) : ℕ) : ℝ) := by
        rw [Real.logb_le_iff_le_rpow (by norm_num) hch_pos, Real.rpow_natCast]
        exact_mod_cast h1
      simpa using h2
    have hlogM_nat : 16 * (k * (Nat.log 2 n + 1)) ≤ 2 ^ (Nat.log 2 n / 2) := by
      have h1 : k * (Nat.log 2 n + 1) ≤ (Nat.log 2 n + 1) ^ 2 := by
        have hk_le_k3 : k ≤ k ^ 3 := le_self_pow₀ (by omega) (by omega)
        have : k ≤ Nat.log 2 n + 1 := by omega
        rw [pow_two]; exact Nat.mul_le_mul_right _ this
      have h2 : ∀ m : ℕ, 2 ^ 16 ≤ m → 16 * (m + 1) ^ 2 ≤ 2 ^ (m / 2) := by
        intro m hm
        have := sixteen_mul_sq_le_two_pow (t := m / 2) (by omega)
        have hm2 : m + 1 ≤ 2 * (m / 2) + 2 := by omega
        exact (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left hm2 2)).trans this
      exact (Nat.mul_le_mul_left 16 h1).trans (h2 _ hlog_ge)
    have hminR : ((min ((k.choose 2) ^ w) (w ^ (k.choose 2)) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (Nat.log 2 n / 2) := by
      calc ((min ((k.choose 2) ^ w) (w ^ (k.choose 2)) : ℕ) : ℝ)
          ≤ ((2 ^ (Nat.log 2 n / 2) : ℕ) : ℝ) :=
            Nat.cast_le.mpr ((min_le_right _ _).trans hw_pow)
        _ = (2 : ℝ) ^ (Nat.log 2 n / 2) := by push_cast; rfl
    have hprod_le : (16 : ℝ) * (2 : ℝ) ^ (Nat.log 2 n / 2) *
        ((k : ℝ) * ((Nat.log 2 n : ℝ) + 1)) ≤ (n : ℝ) := by
      have hnat : 16 * (k * (Nat.log 2 n + 1)) * 2 ^ (Nat.log 2 n / 2) ≤ n := by
        calc 16 * (k * (Nat.log 2 n + 1)) * 2 ^ (Nat.log 2 n / 2)
            ≤ 2 ^ (Nat.log 2 n / 2) * 2 ^ (Nat.log 2 n / 2) := Nat.mul_le_mul_right _ hlogM_nat
          _ = 2 ^ (Nat.log 2 n / 2 + Nat.log 2 n / 2) := (pow_add _ _ _).symm
          _ ≤ 2 ^ (Nat.log 2 n) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ ≤ n := Nat.pow_log_le_self 2 (by omega)
      have hnatR : ((16 * (k * (Nat.log 2 n + 1)) * 2 ^ (Nat.log 2 n / 2) : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hnat
      push_cast at hnatR; linarith
    have h8 : 8 * (min ((k.choose 2) ^ w) (w ^ (k.choose 2)) : ℕ) *
        Real.logb 2 ((primeImplicants (clique n k)).card : ℝ) ≤
        8 * (2 : ℝ) ^ (Nat.log 2 n / 2) * ((k : ℝ) * ((Nat.log 2 n : ℝ) + 1)) := by
      gcongr
    linarith
  have hC2 : (C.size : ℝ) + 1 ≤ 2 * (C.size : ℝ) := by
    have : (1 : ℝ) ≤ C.size := by exact_mod_cast hC1
    linarith
  have hnC : (n : ℝ) ^ ((k : ℝ) / 2) ≤ (n : ℝ) * (C.size : ℝ) := by
    calc (n : ℝ) ^ ((k : ℝ) / 2) ≤ (C'.size : ℝ) := hlb
      _ ≤ ((C.size : ℝ) + 1) * (8 * (min ((k.choose 2) ^ w) (w ^ (k.choose 2)) : ℕ) *
            Real.logb 2 ((primeImplicants (clique n k)).card : ℝ)) := hC'sz
      _ ≤ (2 * (C.size : ℝ)) * ((n : ℝ) / 2) := by gcongr
      _ = (n : ℝ) * (C.size : ℝ) := by ring
  have hk_div : (k : ℝ) / 4 + 1 ≤ (k : ℝ) / 2 := by
    have : (32 : ℝ) ≤ k := by exact_mod_cast hk_ge
    linarith
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hpow : (n : ℝ) * (n : ℝ) ^ ((k : ℝ) / 4) ≤ (n : ℝ) ^ ((k : ℝ) / 2) := by
    calc (n : ℝ) * (n : ℝ) ^ ((k : ℝ) / 4)
        = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((k : ℝ) / 4) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ (1 + (k : ℝ) / 4) := (Real.rpow_add hn_pos _ _).symm
      _ ≤ (n : ℝ) ^ ((k : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hn1R (by linarith)
  exact le_of_mul_le_mul_left (hpow.trans hnC) hn_pos

end Papers.lipics_stacs_2019_41

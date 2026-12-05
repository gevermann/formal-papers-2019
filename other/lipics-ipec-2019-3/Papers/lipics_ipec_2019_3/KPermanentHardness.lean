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

public import Papers.lipics_ipec_2019_3.Defs
public import Papers.lipics_ipec_2019_3.KPermanentHelpers
import Papers.lipics_ipec_2019_3.Closure
import Papers.lipics_ipec_2019_3.CliqueAndRper
import Papers.lipics_ipec_2019_3.CliqueCompleteness
import Papers.lipics_ipec_2019_3.OracleLinearComb
import CslibFrontier.Computability.Circuit.Arithmetic.ComputedWithin
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Section 8.1: `VW[1]`-Hardness of the `k`-Permanent (Corollary 8.1)

Proves Corollary 8.1: over every field `K` of characteristic `0`, both the parameterized
`k`-permanent family `kPermFamily K` (`per_{n, k}`) and its single-cycle variant
`singleCyclePermFamily K` are `VW[1]`-hard under fpt-c-reductions (`≤_c^{fpt}`).

We reduce `cliqueFamily K` (which is `VW[1]`-hard by `cliqueFamily_isVWHardC`) to both permanent
families simultaneously via a unified vertex-cloning + Ryser inclusion-exclusion + Lagrange
interpolation construction, compiled via `isFptCReduction_of_linearComb`.
-/

public section

namespace Papers.lipics_ipec_2019_3

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

universe u

section CloneReduction

variable {K : Type u} [Field K] [CharZero K]

omit [CharZero K] in
private theorem exists_circuit_of_cw {m s : ℕ} {P : MvPolynomial (Fin m) K}
    (h : ComputedWithin P s) :
    ∃ c : Circuit (arithSignature K) m 1, c.polynomial 0 = P ∧ c.size ≤ s := by
  obtain ⟨_, x, c, hsz, hc⟩ := h
  refine ⟨c.mapInputs x, ?_, (Nat.le_add_left _ _).trans hsz⟩
  rw [Circuit.polynomial, Circuit.eval_mapInputs, ← Circuit.rename_polynomial, hc]

/-- Symmetric edge variable on `Fin n`: `edgeVar n (min u v) (max u v)` for `u ≠ v`, and `0` on
the diagonal. -/
private noncomputable def edgeSym (n : ℕ) (u v : Fin n) : MvPolynomial (Fin (n + n * n)) K :=
  if u < v then edgeVar n u v
  else if v < u then edgeVar n v u
  else 0

omit [CharZero K] in
private theorem edgeSym_self (n : ℕ) (u : Fin n) : edgeSym (K := K) n u u = 0 := by
  simp [edgeSym]

/-- Clone vertex type `Σ a : Fin k, Fin n × Fin (t a + 1)` (where `t : Fin k → Fin (k - 1)`). -/
private abbrev CloneVert (n k : ℕ) (t : Fin k → Fin (k - 1)) :=
  Σ a : Fin k, Fin n × Fin ((t a).val + 1)

/-- Cardinality of `CloneVert n k t`, bounded by `n * (k * k)`. -/
private theorem card_cloneVert_le (n k : ℕ) (t : Fin k → Fin (k - 1)) :
    Fintype.card (CloneVert n k t) ≤ n * (k * k) := by
  rw [Fintype.card_sigma]
  calc ∑ a : Fin k, Fintype.card (Fin n × Fin ((t a).val + 1))
      = ∑ a : Fin k, n * ((t a).val + 1) := by simp
    _ ≤ ∑ _a : Fin k, n * k := Finset.sum_le_sum fun a _ =>
        Nat.mul_le_mul_left n (by have := (t a).isLt; omega)
    _ = k * (n * k) := by simp
    _ = n * (k * k) := by ring

/-- Edge weight in the full clone graph between two clone vertices of distinct colors `a₁ ≠ a₂`. -/
private noncomputable def cloneEdgeWeight (n k : ℕ) (a₁ a₂ : Fin k) (u₁ u₂ : Fin n) :
    MvPolynomial (Fin (n + n * n)) K :=
  if a₁ < a₂ then
    edgeSym (K := K) n u₁ u₂ *
      (if a₂.val + 1 = k then vertVar (K := K) n u₁ else 1) *
      (if a₁.val = 0 ∧ a₂.val + 1 = k then vertVar (K := K) n u₂ else 1)
  else if a₂ < a₁ then 1
  else 0

/-- Masked matrix entry of the clone graph for edge subsets `S⁺, S⁻ ⊆ upperPairs k`. -/
private noncomputable def cloneMatEntry {n k : ℕ} {t : Fin k → Fin (k - 1)}
    (Spos Sneg : Finset (Fin k × Fin k)) (v₁ v₂ : CloneVert n k t) :
    MvPolynomial (Fin (n + n * n)) K :=
  if v₁ = v₂ then 1
  else if v₁.1 < v₂.1 ∧ (v₁.1, v₂.1) ∈ Spos then
    cloneEdgeWeight n k v₁.1 v₂.1 v₁.2.1 v₂.2.1
  else if v₂.1 < v₁.1 ∧ (v₂.1, v₁.1) ∈ Sneg then 1
  else 0

omit [CharZero K] in
/-- Every entry `cloneMatEntry` is computed by an arithmetic circuit of size `≤ 8`. -/
private theorem computedWithin_cloneMatEntry {n k : ℕ} {t : Fin k → Fin (k - 1)}
    (Spos Sneg : Finset (Fin k × Fin k)) (v₁ v₂ : CloneVert n k t) :
    ComputedWithin (cloneMatEntry (K := K) Spos Sneg v₁ v₂) 8 := by
  have hC1 : ComputedWithin (1 : MvPolynomial (Fin (n + n * n)) K) 1 := by
    simpa only [map_one] using computedWithin_C (K := K) (σ := Fin (n + n * n)) 1
  have hC0 : ComputedWithin (0 : MvPolynomial (Fin (n + n * n)) K) 1 := by
    simpa only [map_zero] using computedWithin_C (K := K) (σ := Fin (n + n * n)) 0
  unfold cloneMatEntry
  split_ifs with h1 h2 h3
  · exact hC1.mono (by omega)
  · simp only [cloneEdgeWeight, h2.1, ↓reduceIte]
    have he : ComputedWithin (edgeSym (K := K) n v₁.2.1 v₂.2.1) 1 := by
      unfold edgeSym; split_ifs
      · exact computedWithin_X _
      · exact computedWithin_X _
      · exact hC0
    have hv1 : ComputedWithin
        (if v₂.1.val + 1 = k then vertVar (K := K) n v₁.2.1 else 1) 1 := by
      split_ifs
      · exact computedWithin_X _
      · exact hC1
    have hv2 : ComputedWithin
        (if v₁.1.val = 0 ∧ v₂.1.val + 1 = k then vertVar (K := K) n v₂.2.1 else 1) 1 := by
      split_ifs
      · exact computedWithin_X _
      · exact hC1
    exact ((he.mul hv1).mul hv2).mono (by omega)
  · exact hC1.mono (by omega)
  · exact hC0.mono (by omega)

omit [CharZero K] in
/-- Product of `cloneEdgeWeight` over all `e : DirEdge k` for constant color-assignments
`u : Fin k → Fin n` equals the clique monomial of `u`. -/
private theorem prod_cloneEdgeWeight_const {n k : ℕ} (hk : 2 ≤ k) (u : Fin k → Fin n) :
    (∏ e : DirEdge k, cloneEdgeWeight (K := K) n k e.1.1 e.1.2 (u e.1.1) (u e.1.2)) =
      (∏ p ∈ upperPairs k, edgeSym (K := K) n (u p.1) (u p.2)) *
        (∏ a : Fin k, vertVar (K := K) n (u a)) := by
  let fwd : Finset (DirEdge k) := Finset.univ.filter fun e => e.1.1 < e.1.2
  have hback : ∀ e ∈ (Finset.univ : Finset (DirEdge k)), e ∉ fwd →
      cloneEdgeWeight (K := K) n k e.1.1 e.1.2 (u e.1.1) (u e.1.2) = 1 := by
    intro e _ hnot
    have hnotlt : ¬(e.1.1 < e.1.2) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hgt : e.1.2 < e.1.1 := lt_of_le_of_ne (not_lt.mp hnotlt) e.2.symm
    simp [cloneEdgeWeight, hnotlt, hgt]
  rw [← Finset.prod_subset (Finset.subset_univ fwd) hback]
  have hbij : ∏ e ∈ fwd, cloneEdgeWeight (K := K) n k e.1.1 e.1.2 (u e.1.1) (u e.1.2) =
      ∏ p ∈ upperPairs k, cloneEdgeWeight (K := K) n k p.1 p.2 (u p.1) (u p.2) := by
    refine Finset.prod_bij (fun e _ => e.1)
      (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun p hp => ⟨⟨p, ne_of_lt (Finset.mem_filter.mp hp).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [hbij]
  have hfactor : ∀ p ∈ upperPairs k,
      cloneEdgeWeight (K := K) n k p.1 p.2 (u p.1) (u p.2) =
        edgeSym (K := K) n (u p.1) (u p.2) *
          (if p.2.val + 1 = k then vertVar (K := K) n (u p.1) else 1) *
          (if p.1.val = 0 ∧ p.2.val + 1 = k then vertVar (K := K) n (u p.2) else 1) := by
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    simp [cloneEdgeWeight, hlt]
  rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib, Finset.prod_mul_distrib, mul_assoc]
  congr 1
  let lastK : Fin k := ⟨k - 1, by omega⟩
  let zeroK : Fin k := ⟨0, by omega⟩
  have hlast_val : lastK.val + 1 = k := by simp [lastK]; omega
  have h2nd : (∏ p ∈ upperPairs k,
      if p.1.val = 0 ∧ p.2.val + 1 = k then vertVar (K := K) n (u p.2) else 1) =
      vertVar (K := K) n (u lastK) := by
    rw [Finset.prod_eq_single (zeroK, lastK)]
    · simp [zeroK, hlast_val]
    · intro p _ hne
      split_ifs with h
      · exfalso; apply hne
        exact Prod.ext (Fin.ext h.1) (Fin.ext (by simp [lastK]; omega))
      · rfl
    · intro hnot
      exfalso; apply hnot
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change (0 : ℕ) < k - 1; omega
  have h1st : (∏ p ∈ upperPairs k,
      if p.2.val + 1 = k then vertVar (K := K) n (u p.1) else 1) =
      ∏ a ∈ Finset.univ.erase lastK, vertVar (K := K) n (u a) := by
    rw [← Finset.prod_filter]
    refine Finset.prod_bij (fun p _ => p.1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      obtain ⟨hup, hlast⟩ := Finset.mem_filter.mp hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hup).2
      refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩
      have : p.1.val = k - 1 := by rw [h]
      have : p.2.val = k - 1 := by omega
      exact lt_irrefl _ (by omega : p.1.val < p.1.val)
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      exact Prod.ext heq (Fin.ext (by omega))
    · intro a ha
      have hne : a ≠ lastK := (Finset.mem_erase.mp ha).1
      have halt : a < lastK := by
        change a.val < k - 1
        have := a.isLt
        have : a.val ≠ k - 1 := fun h => hne (Fin.ext h)
        omega
      exact ⟨(a, lastK), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, halt⟩, hlast_val⟩, rfl⟩
  rw [h1st, h2nd, mul_comm (∏ a ∈ Finset.univ.erase lastK, vertVar (K := K) n (u a))]
  exact Finset.mul_prod_erase Finset.univ (fun a => vertVar (K := K) n (u a))
    (Finset.mem_univ lastK)

omit [CharZero K] in
/-- Sum over all `u : Fin k → Fin n` of the clique weight equals `k! * cliquePoly K n k`. -/
private theorem sum_all_funcs_eq_factorial_mul_cliquePoly (n k : ℕ) :
    (∑ u : Fin k → Fin n,
      (∏ p ∈ upperPairs k, edgeSym (K := K) n (u p.1) (u p.2)) *
        (∏ a : Fin k, vertVar (K := K) n (u a))) =
      C (k.factorial : K) * cliquePoly K n k := by
  classical
  have hvanish : ∀ u ∈ (Finset.univ : Finset (Fin k → Fin n)),
      u ∉ Finset.univ.filter Function.Injective →
      (∏ p ∈ upperPairs k, edgeSym (K := K) n (u p.1) (u p.2)) *
        (∏ a : Fin k, vertVar (K := K) n (u a)) = 0 := by
    intro u _ hnot
    have hninj : ¬Function.Injective u := fun h =>
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    unfold Function.Injective at hninj
    push Not at hninj
    obtain ⟨a, b, heq, hne⟩ := hninj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : (a, b) ∈ upperPairs k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      rw [Finset.prod_eq_zero hmem (by rw [heq, edgeSym_self]), zero_mul]
    · have hmem : (b, a) ∈ upperPairs k := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      rw [Finset.prod_eq_zero hmem (by rw [heq, edgeSym_self]), zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ _) hvanish]
  have himg_mem : ∀ u ∈ Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop),
      Finset.univ.image u ∈ (Finset.univ : Finset (Fin n)).powersetCard k := fun u hu => by
    have hinj := (Finset.mem_filter.mp hu).2
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.sum_fiberwise_of_maps_to himg_mem]
  rw [cliquePoly_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun C hC => ?_
  have hCcard : C.card = k := (Finset.mem_powersetCard.mp hC).2
  have hterm : ∀ u ∈ (Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop)).filter
        (fun u => Finset.univ.image u = C),
      (∏ p ∈ upperPairs k, edgeSym (K := K) n (u p.1) (u p.2)) *
        (∏ a : Fin k, vertVar (K := K) n (u a)) =
      (∏ p ∈ (upperPairs n).filter (fun p => p.1 ∈ C ∧ p.2 ∈ C), edgeVar (K := K) n p.1 p.2) *
        (∏ i ∈ C, vertVar (K := K) n i) := by
    intro u hu
    obtain ⟨hinjM, hCu⟩ := Finset.mem_filter.mp hu
    have hinj : Function.Injective u := (Finset.mem_filter.mp hinjM).2
    congr 1
    · refine Finset.prod_bij (fun p _ => if u p.1 < u p.2 then (u p.1, u p.2) else (u p.2, u p.1))
        ?_ ?_ ?_ ?_
      · intro p hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        have hne : u p.1 ≠ u p.2 := fun h => ne_of_lt hlt (hinj h)
        have hm1 : u p.1 ∈ C := hCu ▸ Finset.mem_image_of_mem u (Finset.mem_univ p.1)
        have hm2 : u p.2 ∈ C := hCu ▸ Finset.mem_image_of_mem u (Finset.mem_univ p.2)
        split_ifs with h
        · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, hm1, hm2⟩
        · have hgt : u p.2 < u p.1 := lt_of_le_of_ne (not_lt.mp h) hne.symm
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, hm2, hm1⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
        have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
        split_ifs at heq with ha hb hb
        · exact Prod.ext (hinj (Prod.mk.inj heq).1) (hinj (Prod.mk.inj heq).2)
        · have h12 := hinj (Prod.mk.inj heq).1
          have h21 := hinj (Prod.mk.inj heq).2
          exact absurd (by rw [← h12, ← h21]; exact h1 : p₂.2 < p₂.1) (lt_asymm h2)
        · have h12 := hinj (Prod.mk.inj heq).1
          have h21 := hinj (Prod.mk.inj heq).2
          exact absurd (by rw [h12, h21]; exact h2 : p₁.2 < p₁.1) (lt_asymm h1)
        · exact Prod.ext (hinj (Prod.mk.inj heq).2) (hinj (Prod.mk.inj heq).1)
      · intro q hq
        obtain ⟨hqup, hq1, hq2⟩ := Finset.mem_filter.mp hq
        have hqlt : q.1 < q.2 := (Finset.mem_filter.mp hqup).2
        rw [← hCu] at hq1 hq2
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hq1
        obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hq2
        have hab : a ≠ b := fun h => ne_of_lt hqlt (ha ▸ hb ▸ congrArg u h)
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, ?_⟩
          simp [ha, hb, hqlt]
        · refine ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, ?_⟩
          simp [ha, hb, not_lt.mpr hqlt.le]
      · intro p hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        have hne : u p.1 ≠ u p.2 := fun h => ne_of_lt hlt (hinj h)
        unfold edgeSym
        split_ifs with h1 h2
        · rfl
        · rfl
        · exact absurd (lt_of_le_of_ne (not_lt.mp h1) hne.symm) h2
    · rw [← hCu, Finset.prod_image (fun a _ b _ h => hinj h)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : ((Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop)).filter
      (fun u => Finset.univ.image u = C)).card = k.factorial := by
    have hbij : ((Finset.univ.filter (Function.Injective : (Fin k → Fin n) → Prop)).filter
        (fun u => Finset.univ.image u = C)).card = Fintype.card (Fin k ≃ {x // x ∈ C}) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun u hu =>
          have hinj : Function.Injective u := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).2
          have hCu : Finset.univ.image u = C := (Finset.mem_filter.mp hu).2
          Equiv.ofBijective (fun a => ⟨u a, hCu ▸ Finset.mem_image_of_mem u (Finset.mem_univ a)⟩)
            ((Fintype.bijective_iff_injective_and_card _).mpr
              ⟨fun a b h => hinj (congrArg Subtype.val h), by simp [hCcard]⟩))
        (fun _ _ => Finset.mem_univ _)
        (fun u₁ _ u₂ _ h => funext fun a => congrArg Subtype.val (Equiv.congr_fun h a))
        (fun e _ => ⟨fun a => (e a).val, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b h => e.injective (Subtype.ext h)⟩,
           by ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
              exact ⟨fun ⟨a, ha⟩ => ha ▸ (e a).property,
                     fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩⟩⟩,
          by ext a; rfl⟩)
    rw [hbij, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hCcard])), Fintype.card_fin]
  rw [hcard, map_natCast]

/-- Local transition families `τ` (restricted to Eulerian circuits when `onlyCycle = true`). -/
private noncomputable def validTransitionSet (onlyCycle : Bool) (k : ℕ) :
    Finset ((b : Fin k) → Equiv.Perm {a : Fin k // a ≠ b}) := by
  classical
  exact Finset.univ.filter fun τ => if onlyCycle then (colorEdgePerm τ).IsCycle else True

omit [CharZero K] in
/-- Inner Ryser inclusion-exclusion + `(τ, x, r)` decomposition for a fixed clone tuple `t`. -/
private theorem ryser_clone_decomposition (onlyCycle : Bool) {n k : ℕ} (hk : 2 ≤ k)
    (t : Fin k → Fin (k - 1)) :
    let E := upperPairs k
    let N := Fintype.card (CloneVert n k t)
    let eV : CloneVert n k t ≃ Fin N := Fintype.equivFin _
    let mat (Spos Sneg : Finset (Fin k × Fin k)) :
        Fin (N * N) → MvPolynomial (Fin (n + n * n)) K :=
      fun idx =>
        let i : Fin N := ⟨idx.val / N, Nat.div_lt_of_lt_mul idx.isLt⟩
        let j : Fin N := ⟨idx.val % N, Nat.mod_lt _ (by
          have hpos : 0 < N * N := Nat.lt_of_le_of_lt (Nat.zero_le _) idx.isLt
          exact Nat.pos_of_mul_pos_left hpos)⟩
        cloneMatEntry (K := K) Spos Sneg (eV.symm i) (eV.symm j)
    (∑ Spos ∈ E.powerset, ∑ Sneg ∈ E.powerset,
      C ((-1 : K) ^ ((E.card - Spos.card) + (E.card - Sneg.card))) *
        aeval (mat Spos Sneg)
          (if onlyCycle then singleCyclePermPoly K N (k * (k - 1))
           else kPermPoly K N (k * (k - 1)))) =
    ∑ τ ∈ validTransitionSet onlyCycle k,
      ∑ x : (a : Fin k) → {b : Fin k // b ≠ a} → Fin n,
        C (∏ a : Fin k,
          (∏ v ∈ Finset.univ.image (x a),
            (fallingPoly K (Finset.univ.filter fun b => x a b = v).card).eval
              (((t a).val + 1 : ℕ) : K))) *
        (∏ e : DirEdge k,
          cloneEdgeWeight (K := K) n k e.1.1 e.1.2 (x e.1.1 ⟨e.1.2, e.2.symm⟩)
            (x e.1.2 (τ e.1.2 ⟨e.1.1, e.2⟩))) := by
  classical
  intro E N eV mat
  have hvt : validTransitionSet onlyCycle k =
      Finset.univ.filter fun τ : (b : Fin k) → Equiv.Perm {a : Fin k // a ≠ b} =>
        if onlyCycle then (colorEdgePerm τ).IsCycle else True := by
    ext τ; simp [validTransitionSet]
  rw [hvt]
  have hK'ge2 : 2 ≤ k * (k - 1) := by
    calc 2 = 2 * 1 := by norm_num
      _ ≤ k * (k - 1) := Nat.mul_le_mul hk (by omega)
  let Pset : Finset (Equiv.Perm (CloneVert n k t)) :=
    Finset.univ.filter fun σ =>
      σ.support.card = k * (k - 1) ∧ (if onlyCycle then σ.IsCycle else True)
  have haeval_eq : ∀ Spos Sneg,
      aeval (mat Spos Sneg)
        (if onlyCycle then singleCyclePermPoly K N (k * (k - 1))
         else kPermPoly K N (k * (k - 1))) =
      ∑ σ ∈ Pset, ∏ v : CloneVert n k t, cloneMatEntry (K := K) Spos Sneg v (σ v) := by
    intro Spos Sneg
    have hmat_idx : ∀ i j : Fin N,
        mat Spos Sneg (matIdx i j) =
          cloneMatEntry (K := K) Spos Sneg (eV.symm i) (eV.symm j) := by
      intro i j
      have hNpos : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
      have hdiv : (i.val * N + j.val) / N = i.val := by
        rw [mul_comm i.val N, Nat.mul_add_div hNpos, Nat.div_eq_of_lt j.isLt, add_zero]
      have hmod : (i.val * N + j.val) % N = j.val := by
        rw [mul_comm i.val N, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      dsimp only [mat]
      simp only [matIdx_val]
      congr 2 <;> exact Fin.ext (by assumption)
    have hpoly : aeval (mat Spos Sneg)
        (if onlyCycle then singleCyclePermPoly K N (k * (k - 1))
         else kPermPoly K N (k * (k - 1))) =
      ∑ σ ∈ (if onlyCycle then singleCyclePermSet N (k * (k - 1))
             else kFixedPermSet N (k * (k - 1))),
        ∏ i : Fin N, cloneMatEntry (K := K) Spos Sneg (eV.symm i) (eV.symm (σ i)) := by
      cases onlyCycle <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, singleCyclePermPoly_eq_sum, kPermPoly_eq_sum,
          map_sum, map_prod, aeval_X]
        refine Finset.sum_congr rfl fun σ _ => Finset.prod_congr rfl fun i _ => hmat_idx i (σ i)
    rw [hpoly]
    refine Finset.sum_bij (fun σ _ => Equiv.permCongr eV.symm σ) ?_ ?_ ?_ ?_
    · intro σ hσ
      have hsupp : (Equiv.permCongr eV.symm σ).support.card = σ.support.card :=
        support_permCongr_card eV.symm σ
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      cases onlyCycle
      · simp only [Bool.false_eq_true, ↓reduceIte, mem_kFixedPermSet_iff] at hσ ⊢
        exact ⟨hsupp.trans hσ, trivial⟩
      · simp only [↓reduceIte, mem_singleCyclePermSet_iff] at hσ ⊢
        have hne0 : k * (k - 1) ≠ 0 := by omega
        have hne1 : k * (k - 1) ≠ 1 := by omega
        simp only [hne0, hne1, ↓reduceIte] at hσ
        exact ⟨hsupp.trans hσ.2, isCycle_permCongr eV.symm hσ.1⟩
    · intro σ₁ _ σ₂ _ h
      exact (Equiv.permCongr eV.symm).injective h
    · intro σ hσ
      refine ⟨Equiv.permCongr eV σ, ?_, by ext v : 1; simp [Equiv.permCongr_apply]⟩
      have hsupp : (Equiv.permCongr eV σ).support.card = σ.support.card :=
        support_permCongr_card eV σ
      obtain ⟨hcard, hcyc⟩ := (Finset.mem_filter.mp hσ).2
      cases onlyCycle
      · simp only [Bool.false_eq_true, ↓reduceIte, mem_kFixedPermSet_iff]
        exact hsupp.trans hcard
      · simp only [↓reduceIte, mem_singleCyclePermSet_iff]
        have hne0 : k * (k - 1) ≠ 0 := by omega
        have hne1 : k * (k - 1) ≠ 1 := by omega
        simp only [hne0, hne1, ↓reduceIte] at hcyc ⊢
        exact ⟨isCycle_permCongr eV hcyc, hsupp.trans hcard⟩
    · intro σ _
      refine Fintype.prod_equiv eV.symm _ _ fun i => ?_
      simp [Equiv.permCongr_apply]
  simp_rw [haeval_eq, Finset.mul_sum]
  have hswap : (∑ Spos ∈ E.powerset, ∑ Sneg ∈ E.powerset, ∑ σ ∈ Pset,
      C ((-1 : K) ^ ((E.card - Spos.card) + (E.card - Sneg.card))) *
        ∏ v : CloneVert n k t, cloneMatEntry (K := K) Spos Sneg v (σ v)) =
    ∑ σ ∈ Pset, ∑ Spos ∈ E.powerset, ∑ Sneg ∈ E.powerset,
      C ((-1 : K) ^ ((E.card - Spos.card) + (E.card - Sneg.card))) *
        ∏ v : CloneVert n k t, cloneMatEntry (K := K) Spos Sneg v (σ v) := by
    trans (∑ Spos ∈ E.powerset, ∑ σ ∈ Pset, ∑ Sneg ∈ E.powerset,
      C ((-1 : K) ^ ((E.card - Spos.card) + (E.card - Sneg.card))) *
        ∏ v : CloneVert n k t, cloneMatEntry (K := K) Spos Sneg v (σ v))
    · refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    · exact Finset.sum_comm
  rw [hswap]
  let GoodPerm : Finset (Equiv.Perm (CloneVert n k t)) :=
    Pset.filter fun σ =>
      (∀ v ∈ σ.support, v.1 ≠ (σ v).1) ∧
      (σ.support.image fun v => (v.1, (σ v).1)) =
        Finset.univ.filter fun p : Fin k × Fin k => p.1 ≠ p.2
  have hIE_single : ∀ σ ∈ Pset,
      (∑ Spos ∈ E.powerset, ∑ Sneg ∈ E.powerset,
        C ((-1 : K) ^ ((E.card - Spos.card) + (E.card - Sneg.card))) *
          ∏ v : CloneVert n k t, cloneMatEntry (K := K) Spos Sneg v (σ v)) =
      if σ ∈ GoodPerm then
        ∏ v ∈ σ.support, cloneEdgeWeight (K := K) n k v.1 (σ v).1 v.2.1 (σ v).2.1
      else 0 := by
    intro σ hσ
    by_cases hsame : ∀ v ∈ σ.support, v.1 ≠ (σ v).1
    · let Upos : Finset (Fin k × Fin k) :=
        (σ.support.filter fun v => v.1 < (σ v).1).image fun v => (v.1, (σ v).1)
      let Uneg : Finset (Fin k × Fin k) :=
        (σ.support.filter fun v => (σ v).1 < v.1).image fun v => ((σ v).1, v.1)
      have hUpos_sub : Upos ⊆ E := by
        intro p hp
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
      have hUneg_sub : Uneg ⊆ E := by
        intro p hp
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
      have hprod_eval : ∀ Spos ∈ E.powerset, ∀ Sneg ∈ E.powerset,
          (∏ v : CloneVert n k t, cloneMatEntry (K := K) Spos Sneg v (σ v)) =
          if Upos ⊆ Spos ∧ Uneg ⊆ Sneg then
            ∏ v ∈ σ.support, cloneEdgeWeight (K := K) n k v.1 (σ v).1 v.2.1 (σ v).2.1
          else 0 := by
        intro Spos _ Sneg _
        have hsupp_prod : (∏ v : CloneVert n k t, cloneMatEntry (K := K) Spos Sneg v (σ v)) =
            ∏ v ∈ σ.support, cloneMatEntry (K := K) Spos Sneg v (σ v) := by
          symm
          refine Finset.prod_subset (Finset.subset_univ _) fun v _ hv => ?_
          have hfix : σ v = v := Equiv.Perm.notMem_support.mp hv
          simp [cloneMatEntry, hfix]
        rw [hsupp_prod]
        split_ifs with hsub
        · refine Finset.prod_congr rfl fun v hv => ?_
          have hvne : v ≠ σ v := (Equiv.Perm.mem_support.mp hv).symm
          have hcne : v.1 ≠ (σ v).1 := hsame v hv
          rcases lt_or_gt_of_ne hcne with hlt | hgt
          · have hm : (v.1, (σ v).1) ∈ Spos := hsub.1 (Finset.mem_image.mpr
              ⟨v, Finset.mem_filter.mpr ⟨hv, hlt⟩, rfl⟩)
            simp [cloneMatEntry, hvne, hlt, hm]
          · have hm : ((σ v).1, v.1) ∈ Sneg := hsub.2 (Finset.mem_image.mpr
              ⟨v, Finset.mem_filter.mpr ⟨hv, hgt⟩, rfl⟩)
            simp [cloneMatEntry, cloneEdgeWeight, hvne, hgt, not_lt.mpr hgt.le, hm]
        · rw [not_and_or] at hsub
          rcases hsub with h1 | h2
          · obtain ⟨p, hpU, hpNot⟩ := Finset.not_subset.mp h1
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hpU
            obtain ⟨hvsupp, hlt⟩ := Finset.mem_filter.mp hv
            have hvne : v ≠ σ v := (Equiv.Perm.mem_support.mp hvsupp).symm
            refine Finset.prod_eq_zero hvsupp ?_
            simp [cloneMatEntry, hvne, hlt, hpNot, not_lt.mpr hlt.le]
          · obtain ⟨p, hpU, hpNot⟩ := Finset.not_subset.mp h2
            obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hpU
            obtain ⟨hvsupp, hgt⟩ := Finset.mem_filter.mp hv
            have hvne : v ≠ σ v := (Equiv.Perm.mem_support.mp hvsupp).symm
            refine Finset.prod_eq_zero hvsupp ?_
            simp [cloneMatEntry, hvne, hgt, hpNot, not_lt.mpr hgt.le]
      have hsum_eq : (∑ Spos ∈ E.powerset, ∑ Sneg ∈ E.powerset,
          C ((-1 : K) ^ ((E.card - Spos.card) + (E.card - Sneg.card))) *
            ∏ v : CloneVert n k t, cloneMatEntry (K := K) Spos Sneg v (σ v)) =
        C ((∑ Spos ∈ E.powerset, if Upos ⊆ Spos then (-1 : K) ^ (E.card - Spos.card) else 0) *
           (∑ Sneg ∈ E.powerset, if Uneg ⊆ Sneg then (-1 : K) ^ (E.card - Sneg.card) else 0)) *
          ∏ v ∈ σ.support, cloneEdgeWeight (K := K) n k v.1 (σ v).1 v.2.1 (σ v).2.1 := by
        symm
        rw [map_mul, map_sum, map_sum, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun Spos hSpos => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun Sneg hSneg => ?_
        rw [hprod_eval Spos hSpos Sneg hSneg]
        by_cases h1 : Upos ⊆ Spos <;> by_cases h2 : Uneg ⊆ Sneg
        · simp only [h1, h2, and_self, ↓reduceIte, pow_add, map_mul, mul_assoc]
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      rw [hsum_eq, ryser_subset_indicator E Upos hUpos_sub, ryser_subset_indicator E Uneg hUneg_sub]
      have hgood_iff : σ ∈ GoodPerm ↔ Upos = E ∧ Uneg = E := by
        simp only [GoodPerm, Finset.mem_filter, hσ, true_and]
        constructor
        · rintro ⟨_, hEq⟩
          refine ⟨Finset.Subset.antisymm hUpos_sub fun p hp => ?_,
            Finset.Subset.antisymm hUneg_sub fun p hp => ?_⟩
          · have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
            have hmem : p ∈ σ.support.image fun v => (v.1, (σ v).1) := by
              rw [hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_lt hlt⟩
            obtain ⟨v, hv, hvp⟩ := Finset.mem_image.mp hmem
            exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, by
              rw [(Prod.mk.inj hvp).1, (Prod.mk.inj hvp).2]; exact hlt⟩, hvp⟩
          · have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
            have hmem : (p.2, p.1) ∈ σ.support.image fun v => (v.1, (σ v).1) := by
              rw [hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_gt hlt⟩
            obtain ⟨v, hv, hvp⟩ := Finset.mem_image.mp hmem
            have h1 := (Prod.mk.inj hvp).1
            have h2 := (Prod.mk.inj hvp).2
            exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, by
              rw [h1, h2]; exact hlt⟩, Prod.ext h2 h1⟩
        · rintro ⟨h1, h2⟩
          refine ⟨hsame, ?_⟩
          ext p
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨v, hv, rfl⟩; exact hsame v hv
          · intro hp
            rcases lt_or_gt_of_ne hp with hlt | hgt
            · have hpU : p ∈ Upos := h1.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
              obtain ⟨v, hv, hvp⟩ := Finset.mem_image.mp hpU
              exact ⟨v, (Finset.mem_filter.mp hv).1, hvp⟩
            · have hpU : (p.2, p.1) ∈ Uneg :=
                h2.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
              obtain ⟨v, hv, hvp⟩ := Finset.mem_image.mp hpU
              exact ⟨v, (Finset.mem_filter.mp hv).1,
                Prod.ext (Prod.mk.inj hvp).2 (Prod.mk.inj hvp).1⟩
      by_cases hg : σ ∈ GoodPerm
      · obtain ⟨h1, h2⟩ := hgood_iff.mp hg
        simp [hg, h1, h2]
      · have hnot : ¬(Upos = E ∧ Uneg = E) := fun h => hg (hgood_iff.mpr h)
        rw [not_and_or] at hnot
        rcases hnot with h1 | h2
        · simp [hg, h1]
        · simp [hg, h2]
    · have hnotg : σ ∉ GoodPerm := fun hg => hsame (Finset.mem_filter.mp hg).2.1
      simp only [hnotg, ↓reduceIte]
      push Not at hsame
      obtain ⟨v₀, hv₀, hcol⟩ := hsame
      have hvne : v₀ ≠ σ v₀ := (Equiv.Perm.mem_support.mp hv₀).symm
      refine Finset.sum_eq_zero fun Spos _ => Finset.sum_eq_zero fun Sneg _ => ?_
      have hzero : cloneMatEntry (K := K) Spos Sneg v₀ (σ v₀) = 0 := by
        simp [cloneMatEntry, hvne, hcol]
      rw [Finset.prod_eq_zero (Finset.mem_univ v₀) hzero, mul_zero]
  rw [Finset.sum_congr rfl hIE_single, ← Finset.sum_filter]
  have hfilt_eq : Pset.filter (fun σ => σ ∈ GoodPerm) = GoodPerm :=
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))
  rw [hfilt_eq]
  let ValidR (x : (a : Fin k) → {b : Fin k // b ≠ a} → Fin n) :
      Finset ((a : Fin k) → {b : Fin k // b ≠ a} → Fin ((t a).val + 1)) :=
    Finset.univ.filter fun r => ∀ a : Fin k, Function.Injective (fun b => (x a b, r a b))
  let mkPerm (τ : (b : Fin k) → Equiv.Perm {a : Fin k // a ≠ b})
      (x : (a : Fin k) → {b : Fin k // b ≠ a} → Fin n)
      (r : (a : Fin k) → {b : Fin k // b ≠ a} → Fin ((t a).val + 1))
      (hr : ∀ a : Fin k, Function.Injective (fun b => (x a b, r a b))) :
      Equiv.Perm (CloneVert n k t) := by
    let emb : DirEdge k → CloneVert n k t := fun e =>
      ⟨e.1.1, (x e.1.1 ⟨e.1.2, e.2.symm⟩, r e.1.1 ⟨e.1.2, e.2.symm⟩)⟩
    have hemb_inj : Function.Injective emb := by
      intro e₁ e₂ h
      have h1 : e₁.1.1 = e₂.1.1 := congrArg Sigma.fst h
      cases e₁ with | mk p₁ hp₁ => cases e₂ with | mk p₂ hp₂ =>
      cases p₁ with | mk a₁ b₁ => cases p₂ with | mk a₂ b₂ =>
      dsimp only at h1; subst h1
      have h2 : (x a₁ ⟨b₁, hp₁.symm⟩, r a₁ ⟨b₁, hp₁.symm⟩) =
          (x a₁ ⟨b₂, hp₂.symm⟩, r a₁ ⟨b₂, hp₂.symm⟩) := eq_of_heq (Sigma.mk.inj h).2
      exact Subtype.ext (Prod.ext rfl (congrArg Subtype.val (hr a₁ h2)))
    exact (colorEdgePerm τ).extendDomain (Equiv.ofInjective emb hemb_inj)
  let TauSet := Finset.univ.filter fun τ : (b : Fin k) → Equiv.Perm {a : Fin k // a ≠ b} =>
    if onlyCycle then (colorEdgePerm τ).IsCycle else True
  have hRHS_expand :
      (∑ τ ∈ TauSet,
        ∑ x : (a : Fin k) → {b : Fin k // b ≠ a} → Fin n,
          C (∏ a : Fin k,
            (∏ v ∈ Finset.univ.image (x a),
              (fallingPoly K (Finset.univ.filter fun b => x a b = v).card).eval
                (((t a).val + 1 : ℕ) : K))) *
          (∏ e : DirEdge k,
            cloneEdgeWeight (K := K) n k e.1.1 e.1.2 (x e.1.1 ⟨e.1.2, e.2.symm⟩)
              (x e.1.2 (τ e.1.2 ⟨e.1.1, e.2⟩)))) =
      ∑ τ ∈ TauSet,
        ∑ x : (a : Fin k) → {b : Fin k // b ≠ a} → Fin n,
          ∑ _r ∈ ValidR x,
            ∏ e : DirEdge k,
              cloneEdgeWeight (K := K) n k e.1.1 e.1.2 (x e.1.1 ⟨e.1.2, e.2.symm⟩)
                (x e.1.2 (τ e.1.2 ⟨e.1.1, e.2⟩)) := by
    refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard_VR : ((ValidR x).card : K) =
        ∏ a : Fin k, ((Finset.univ.filter fun r : {b : Fin k // b ≠ a} → Fin ((t a).val + 1) =>
          Function.Injective (fun b => (x a b, r b))).card : K) := by
      rw [← Nat.cast_prod]
      congr 1
      have hpi : ValidR x = Fintype.piFinset fun a : Fin k =>
          Finset.univ.filter fun r : {b : Fin k // b ≠ a} → Fin ((t a).val + 1) =>
            Function.Injective (fun b => (x a b, r b)) := by
        ext r
        simp only [ValidR, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
      rw [hpi, Fintype.card_piFinset]
    rw [← map_natCast C, hcard_VR]
    congr 1
    exact Finset.prod_congr rfl fun a _ =>
      (card_injective_clones (K := K) (x a) ((t a).val + 1)).symm
  rw [hRHS_expand]
  let Triples : Finset
      (Σ (_τ : (b : Fin k) → Equiv.Perm {a : Fin k // a ≠ b}),
       Σ (x : (a : Fin k) → {b : Fin k // b ≠ a} → Fin n),
         (a : Fin k) → {b : Fin k // b ≠ a} → Fin ((t a).val + 1)) :=
    TauSet.sigma fun _ => Finset.univ.sigma ValidR
  have hflat : (∑ τ ∈ TauSet, ∑ x : (a : Fin k) → {b : Fin k // b ≠ a} → Fin n,
      ∑ _r ∈ ValidR x,
        ∏ e : DirEdge k,
          cloneEdgeWeight (K := K) n k e.1.1 e.1.2 (x e.1.1 ⟨e.1.2, e.2.symm⟩)
            (x e.1.2 (τ e.1.2 ⟨e.1.1, e.2⟩))) =
    ∑ tr ∈ Triples,
      ∏ e : DirEdge k,
        cloneEdgeWeight (K := K) n k e.1.1 e.1.2 (tr.2.1 e.1.1 ⟨e.1.2, e.2.symm⟩)
          (tr.2.1 e.1.2 (tr.1 e.1.2 ⟨e.1.1, e.2⟩)) := by
    simp only [Triples, Finset.sum_sigma]
  rw [hflat]
  symm
  have hcard_dir : Fintype.card (DirEdge k) = k * (k - 1) := by
    have : (Finset.univ.filter fun p : Fin k × Fin k => p.1 ≠ p.2) =
        (Finset.univ : Finset (Fin k)).offDiag := by ext ⟨a, b⟩; simp
    rw [Fintype.card_subtype, this, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [Nat.succ_sub_one]
    simp only [Nat.succ_eq_add_one]
    have hsq : (m' + 1) * (m' + 1) = (m' + 1) * m' + (m' + 1) := by ring
    omega
  refine Finset.sum_bij
    (fun tr htr =>
      have hr : ∀ a, Function.Injective (fun b => (tr.2.1 a b, tr.2.2 a b)) :=
        (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp htr).2).2).2
      mkPerm tr.1 tr.2.1 tr.2.2 hr)
    ?_ ?_ ?_ ?_
  · intro tr htr
    obtain ⟨hτM, hxM⟩ := Finset.mem_sigma.mp htr
    obtain ⟨_, hrM⟩ := Finset.mem_sigma.mp hxM
    have hτcyc := (Finset.mem_filter.mp hτM).2
    have hr : ∀ a, Function.Injective (fun b => (tr.2.1 a b, tr.2.2 a b)) :=
      (Finset.mem_filter.mp hrM).2
    let emb : DirEdge k → CloneVert n k t := fun e =>
      ⟨e.1.1, (tr.2.1 e.1.1 ⟨e.1.2, e.2.symm⟩, tr.2.2 e.1.1 ⟨e.1.2, e.2.symm⟩)⟩
    have hemb_inj : Function.Injective emb := by
      intro e₁ e₂ h
      have h1 : e₁.1.1 = e₂.1.1 := congrArg Sigma.fst h
      cases e₁ with | mk p₁ hp₁ => cases e₂ with | mk p₂ hp₂ =>
      cases p₁ with | mk a₁ b₁ => cases p₂ with | mk a₂ b₂ =>
      dsimp only at h1; subst h1
      have h2 : (tr.2.1 a₁ ⟨b₁, hp₁.symm⟩, tr.2.2 a₁ ⟨b₁, hp₁.symm⟩) =
          (tr.2.1 a₁ ⟨b₂, hp₂.symm⟩, tr.2.2 a₁ ⟨b₂, hp₂.symm⟩) := eq_of_heq (Sigma.mk.inj h).2
      exact Subtype.ext (Prod.ext rfl (congrArg Subtype.val (hr a₁ h2)))
    let σ := mkPerm tr.1 tr.2.1 tr.2.2 hr
    have hσ_emb : ∀ e : DirEdge k, σ (emb e) = emb (colorEdgePerm tr.1 e) := fun e => by
      change ((colorEdgePerm tr.1).extendDomain (Equiv.ofInjective emb hemb_inj))
        ((Equiv.ofInjective emb hemb_inj e).val) = _
      rw [Equiv.Perm.extendDomain_apply_image]; rfl
    have hσ_supp : σ.support = Finset.univ.image emb := by
      ext v
      simp only [Equiv.Perm.mem_support, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hne; by_contra hnot
        exact hne (Equiv.Perm.extendDomain_apply_not_subtype _ _ hnot)
      · rintro ⟨e, rfl⟩; rw [hσ_emb]; intro heq; exact e.2 (congrArg Sigma.fst heq).symm
    have hsupp_card : σ.support.card = k * (k - 1) := by
      rw [hσ_supp, Finset.card_image_of_injective _ hemb_inj, Finset.card_univ, hcard_dir]
    have hcyc_σ : if onlyCycle then σ.IsCycle else True := by
      cases onlyCycle
      · trivial
      · simp only [↓reduceIte] at hτcyc ⊢
        exact isCycle_extendDomain (Equiv.ofInjective emb hemb_inj) hτcyc
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupp_card, hcyc_σ⟩,
      ?_, ?_⟩
    · intro v hv
      rw [hσ_supp] at hv
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hv
      rw [hσ_emb]; exact e.2
    · rw [hσ_supp, Finset.image_image]
      ext p
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_def, Finset.mem_filter]
      constructor
      · rintro ⟨e, he⟩; rw [hσ_emb] at he; exact he ▸ e.2
      · intro hp; refine ⟨⟨p, hp⟩, ?_⟩; rw [hσ_emb]; rfl
  · intro tr₁ htr₁ tr₂ htr₂ hEq
    have hr₁ : ∀ a, Function.Injective (fun b => (tr₁.2.1 a b, tr₁.2.2 a b)) :=
      (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp htr₁).2).2).2
    have hr₂ : ∀ a, Function.Injective (fun b => (tr₂.2.1 a b, tr₂.2.2 a b)) :=
      (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp htr₂).2).2).2
    let emb₁ : DirEdge k → CloneVert n k t := fun e =>
      ⟨e.1.1, (tr₁.2.1 e.1.1 ⟨e.1.2, e.2.symm⟩, tr₁.2.2 e.1.1 ⟨e.1.2, e.2.symm⟩)⟩
    let emb₂ : DirEdge k → CloneVert n k t := fun e =>
      ⟨e.1.1, (tr₂.2.1 e.1.1 ⟨e.1.2, e.2.symm⟩, tr₂.2.2 e.1.1 ⟨e.1.2, e.2.symm⟩)⟩
    have hemb₁_inj : Function.Injective emb₁ := by
      intro e₁ e₂ h
      have hc : e₁.1.1 = e₂.1.1 := congrArg Sigma.fst h
      cases e₁ with | mk p₁ hp₁ => cases e₂ with | mk p₂ hp₂ =>
      cases p₁ with | mk a₁ b₁ => cases p₂ with | mk a₂ b₂ =>
      dsimp only at hc; subst hc
      exact Subtype.ext (Prod.ext rfl (congrArg Subtype.val
        (hr₁ a₁ (eq_of_heq (Sigma.mk.inj h).2))))
    have hemb₂_inj : Function.Injective emb₂ := by
      intro e₁ e₂ h
      have hc : e₁.1.1 = e₂.1.1 := congrArg Sigma.fst h
      cases e₁ with | mk p₁ hp₁ => cases e₂ with | mk p₂ hp₂ =>
      cases p₁ with | mk a₁ b₁ => cases p₂ with | mk a₂ b₂ =>
      dsimp only at hc; subst hc
      exact Subtype.ext (Prod.ext rfl (congrArg Subtype.val
        (hr₂ a₁ (eq_of_heq (Sigma.mk.inj h).2))))
    have hσ₁_emb : ∀ e, (mkPerm tr₁.1 tr₁.2.1 tr₁.2.2 hr₁) (emb₁ e) =
        emb₁ (colorEdgePerm tr₁.1 e) := fun e => by
      change ((colorEdgePerm tr₁.1).extendDomain (Equiv.ofInjective emb₁ hemb₁_inj))
        ((Equiv.ofInjective emb₁ hemb₁_inj e).val) = _
      rw [Equiv.Perm.extendDomain_apply_image]; rfl
    have hσ₂_emb : ∀ e, (mkPerm tr₂.1 tr₂.2.1 tr₂.2.2 hr₂) (emb₂ e) =
        emb₂ (colorEdgePerm tr₂.1 e) := fun e => by
      change ((colorEdgePerm tr₂.1).extendDomain (Equiv.ofInjective emb₂ hemb₂_inj))
        ((Equiv.ofInjective emb₂ hemb₂_inj e).val) = _
      rw [Equiv.Perm.extendDomain_apply_image]; rfl
    have hemb_eq : ∀ e : DirEdge k, emb₁ e = emb₂ e := by
      intro e
      have hmem₁ : emb₁ e ∈ (mkPerm tr₁.1 tr₁.2.1 tr₁.2.2 hr₁).support := by
        rw [Equiv.Perm.mem_support, hσ₁_emb]
        intro h; exact e.2 (congrArg Sigma.fst h).symm
      rw [hEq] at hmem₁
      have hin : emb₁ e ∈ Set.range emb₂ := by
        by_contra hnot
        have hfix : (mkPerm tr₂.1 tr₂.2.1 tr₂.2.2 hr₂) (emb₁ e) = emb₁ e :=
          Equiv.Perm.extendDomain_apply_not_subtype _ _ hnot
        exact (Equiv.Perm.mem_support.mp hmem₁) hfix
      obtain ⟨e', he'⟩ := hin
      have h1 : e'.1.1 = e.1.1 := congrArg Sigma.fst he'
      have h2 : e'.1.2 = e.1.2 := by
        have hs := congrArg (mkPerm tr₂.1 tr₂.2.1 tr₂.2.2 hr₂) he'
        rw [hσ₂_emb, ← hEq, hσ₁_emb] at hs
        exact congrArg Sigma.fst hs
      have hee' : e' = e := Subtype.ext (Prod.ext h1 h2)
      exact he'.symm.trans (congrArg emb₂ hee')
    have hxr : ∀ (a : Fin k) (b : {b : Fin k // b ≠ a}),
        tr₁.2.1 a b = tr₂.2.1 a b ∧ tr₁.2.2 a b = tr₂.2.2 a b := fun a b => by
      have h := hemb_eq ⟨(a, b.1), b.2.symm⟩
      exact Prod.mk.inj (eq_of_heq (Sigma.mk.inj h).2)
    have hx_eq : tr₁.2.1 = tr₂.2.1 := funext fun a => funext fun b => (hxr a b).1
    have hr_eq : tr₁.2.2 = tr₂.2.2 := funext fun a => funext fun b => (hxr a b).2
    have hτ_eq : tr₁.1 = tr₂.1 := by
      funext b; ext a : 1
      let e : DirEdge k := ⟨(a.1, b), a.2⟩
      have h1 : emb₁ (colorEdgePerm tr₁.1 e) = emb₁ (colorEdgePerm tr₂.1 e) := by
        rw [← hσ₁_emb e, hEq, hemb_eq e, hσ₂_emb e, ← hemb_eq]
      exact Subtype.ext (congrArg (fun d : DirEdge k => d.1.2) (hemb₁_inj h1))
    cases tr₁ with | mk τ₁ p₁ => cases tr₂ with | mk τ₂ p₂ =>
    cases p₁ with | mk x₁ r₁ => cases p₂ with | mk x₂ r₂ =>
    dsimp only at hx_eq hr_eq hτ_eq
    subst hτ_eq; subst hx_eq; subst hr_eq; rfl
  · intro σ hσ
    obtain ⟨hP, hne_col, himg⟩ := Finset.mem_filter.mp hσ
    obtain ⟨hcard_σ, hcyc_σ⟩ := (Finset.mem_filter.mp hP).2
    let toEdge : {v // v ∈ σ.support} → DirEdge k := fun v =>
      ⟨(v.1.1, (σ v.1).1), hne_col v.1 v.2⟩
    have htoEdge_bij : Function.Bijective toEdge := by
      refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_, ?_⟩
      · intro ⟨p, hp⟩
        have hp_mem : p ∈ σ.support.image fun v => (v.1, (σ v).1) := by
          rw [himg]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
        obtain ⟨v, hv, hvp⟩ := Finset.mem_image.mp hp_mem
        exact ⟨⟨v, hv⟩, Subtype.ext hvp⟩
      · rw [Fintype.card_coe, hcard_σ, hcard_dir]
    let eInv : DirEdge k ≃ {v // v ∈ σ.support} := (Equiv.ofBijective toEdge htoEdge_bij).symm
    have heInv_fst : ∀ e : DirEdge k, (eInv e).1.1 = e.1.1 := fun e =>
      congrArg (fun d : DirEdge k => d.1.1)
        ((Equiv.ofBijective toEdge htoEdge_bij).apply_symm_apply e)
    have heInv_snd : ∀ e : DirEdge k, (σ (eInv e).1).1 = e.1.2 := fun e =>
      congrArg (fun d : DirEdge k => d.1.2)
        ((Equiv.ofBijective toEdge htoEdge_bij).apply_symm_apply e)
    let x : (a : Fin k) → {b : Fin k // b ≠ a} → Fin n := fun a b =>
      ((eInv ⟨(a, b.1), b.2.symm⟩).1).2.1
    let r : (a : Fin k) → {b : Fin k // b ≠ a} → Fin ((t a).val + 1) := fun a b =>
      cast (congrArg (fun c : Fin k => Fin ((t c).val + 1)) (heInv_fst ⟨(a, b.1), b.2.symm⟩))
        ((eInv ⟨(a, b.1), b.2.symm⟩).1).2.2
    have hcast_eq : ∀ e : DirEdge k,
        (⟨e.1.1, (x e.1.1 ⟨e.1.2, e.2.symm⟩, r e.1.1 ⟨e.1.2, e.2.symm⟩)⟩ : CloneVert n k t) =
          (eInv e).1 := by
      have hmk : ∀ (v : CloneVert n k t) (a : Fin k) (h : v.1 = a),
          (⟨a, (v.2.1, cast (congrArg (fun c : Fin k => Fin ((t c).val + 1)) h) v.2.2)⟩ :
            CloneVert n k t) = v := by
        rintro ⟨c, u, w⟩ _ rfl; rfl
      rintro ⟨⟨a, b⟩, hab⟩
      exact hmk (eInv ⟨(a, b), hab⟩).1 a (heInv_fst ⟨(a, b), hab⟩)
    have hr_inj : ∀ a : Fin k, Function.Injective (fun b => (x a b, r a b)) := by
      intro a b₁ b₂ heq
      have h1 : (eInv ⟨(a, b₁.1), b₁.2.symm⟩).1 = (eInv ⟨(a, b₂.1), b₂.2.symm⟩).1 := by
        rw [← hcast_eq ⟨(a, b₁.1), b₁.2.symm⟩, ← hcast_eq ⟨(a, b₂.1), b₂.2.symm⟩]
        exact congrArg (Sigma.mk a) heq
      have h2 := eInv.injective (Subtype.ext h1)
      exact Subtype.ext (congrArg (fun d : DirEdge k => d.1.2) h2)
    let σ_supp : Equiv.Perm {v // v ∈ σ.support} :=
      σ.subtypePerm (fun v => by simp [Equiv.Perm.mem_support])
    let π : Equiv.Perm (DirEdge k) := Equiv.permCongr eInv.symm σ_supp
    have hπ_fst : ∀ e : DirEdge k, (π e).1.1 = e.1.2 := fun e => by
      have h1 : π e = eInv.symm (σ_supp (eInv e)) := by simp [π, Equiv.permCongr_apply]
      rw [h1]
      exact heInv_snd e
    have hπ_symm_snd : ∀ e : DirEdge k, (π.symm e).1.2 = e.1.1 := fun e => by
      have h := hπ_fst (π.symm e)
      rw [Equiv.apply_symm_apply] at h
      exact h.symm
    let τ : (b : Fin k) → Equiv.Perm {a : Fin k // a ≠ b} := fun b => {
      toFun := fun a => ⟨(π ⟨(a.1, b), a.2⟩).1.2, by
        have h1 := (π ⟨(a.1, b), a.2⟩).2; rw [hπ_fst] at h1; exact h1.symm⟩
      invFun := fun c => ⟨(π.symm ⟨(b, c.1), c.2.symm⟩).1.1, by
        have h1 := (π.symm ⟨(b, c.1), c.2.symm⟩).2
        rw [hπ_symm_snd] at h1; exact h1⟩
      left_inv := fun a => by
        apply Subtype.ext
        dsimp only
        have hpair : (⟨(b, (π ⟨(a.1, b), a.2⟩).1.2),
            by have h1 := (π ⟨(a.1, b), a.2⟩).2; rw [hπ_fst] at h1; exact h1⟩ : DirEdge k) =
            π ⟨(a.1, b), a.2⟩ :=
          Subtype.ext (Prod.ext (hπ_fst ⟨(a.1, b), a.2⟩).symm rfl)
        rw [hpair, Equiv.symm_apply_apply]
      right_inv := fun c => by
        apply Subtype.ext
        dsimp only
        have hpair : (⟨((π.symm ⟨(b, c.1), c.2.symm⟩).1.1, b),
            by have h1 := (π.symm ⟨(b, c.1), c.2.symm⟩).2; rw [hπ_symm_snd] at h1; exact h1⟩ :
            DirEdge k) = π.symm ⟨(b, c.1), c.2.symm⟩ :=
          Subtype.ext (Prod.ext rfl (hπ_symm_snd ⟨(b, c.1), c.2.symm⟩).symm)
        rw [hpair, Equiv.apply_symm_apply]
    }
    have hτ_eq : colorEdgePerm τ = π := by
      ext e : 1
      apply Subtype.ext; apply Prod.ext
      · exact (hπ_fst e).symm
      · rfl
    have hmk_eq : mkPerm τ x r hr_inj = σ := by
      let emb : DirEdge k → CloneVert n k t := fun e =>
        ⟨e.1.1, (x e.1.1 ⟨e.1.2, e.2.symm⟩, r e.1.1 ⟨e.1.2, e.2.symm⟩)⟩
      have hemb_eq' : ∀ e : DirEdge k, emb e = (eInv e).1 := hcast_eq
      have hemb_inj : Function.Injective emb := fun e₁ e₂ h =>
        eInv.injective (Subtype.ext (by rw [← hemb_eq', ← hemb_eq', h]))
      ext v : 1
      by_cases hv : v ∈ σ.support
      · set e := eInv.symm ⟨v, hv⟩
        have hv_eq : v = emb e := by rw [hemb_eq']; simp [e]
        rw [hv_eq]
        have hstep : mkPerm τ x r hr_inj (emb e) = emb (colorEdgePerm τ e) := by
          change ((colorEdgePerm τ).extendDomain (Equiv.ofInjective emb hemb_inj))
            ((Equiv.ofInjective emb hemb_inj e).val) = _
          rw [Equiv.Perm.extendDomain_apply_image]; rfl
        rw [hstep, hemb_eq', hτ_eq]
        simp only [π, Equiv.permCongr_apply, Equiv.apply_symm_apply, hemb_eq']
        rfl
      · have hnot : v ∉ Set.range emb := by
          rintro ⟨e, rfl⟩
          rw [hemb_eq' e] at hv
          exact hv (eInv e).2
        have hfix1 : mkPerm τ x r hr_inj v = v :=
          Equiv.Perm.extendDomain_apply_not_subtype _ _ hnot
        have hfix2 : σ v = v := Equiv.Perm.notMem_support.mp hv
        rw [hfix1, hfix2]
    have hτ_mem : τ ∈ TauSet := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      cases onlyCycle
      · trivial
      · simp only [↓reduceIte] at hcyc_σ ⊢
        rw [hτ_eq]
        have hσ_supp_cyc : σ_supp.IsCycle := by
          obtain ⟨a, ha_ne, ha_cyc⟩ := hcyc_σ
          have ha_mem : a ∈ σ.support := Equiv.Perm.mem_support.mpr ha_ne
          refine ⟨⟨a, ha_mem⟩, fun h => ha_ne (congrArg Subtype.val h), fun ⟨b, hb⟩ _ => ?_⟩
          obtain ⟨z, hz⟩ := ha_cyc (Equiv.Perm.mem_support.mp hb)
          refine ⟨z, Subtype.ext ?_⟩
          have hz_eq : ∀ q : ℤ, ((σ_supp ^ q) ⟨a, ha_mem⟩).1 = (σ ^ q) a := by
            intro q
            induction q using Int.induction_on with
            | zero => rfl
            | succ j ih =>
              rw [show (j : ℤ) + 1 = 1 + (j : ℤ) by ring, zpow_add, zpow_one, zpow_add, zpow_one,
                Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
              change σ (((σ_supp ^ (j : ℤ)) ⟨a, ha_mem⟩).1) = _
              rw [ih]
            | pred j ih =>
              rw [show (-(j : ℤ)) - 1 = (-1 : ℤ) + (-(j : ℤ)) by ring, zpow_add, zpow_neg_one,
                zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
              have hinv : σ_supp⁻¹ = σ⁻¹.subtypePerm (fun v => by
                  simp only [Equiv.Perm.mem_support, ne_eq, not_iff_not]
                  exact ⟨fun h => by
                      have h1 := congrArg σ h
                      simpa using h1,
                    fun h => by
                      have h1 := congrArg σ.symm h
                      simpa using h1⟩) := by
                ext ⟨u, hu⟩ : 1
                apply Subtype.ext
                change (σ_supp.symm ⟨u, hu⟩).1 = σ.symm u
                have h1 := congrArg Subtype.val (σ_supp.apply_symm_apply ⟨u, hu⟩)
                change σ (σ_supp.symm ⟨u, hu⟩).1 = u at h1
                exact (Equiv.symm_apply_eq σ).mpr h1.symm
              rw [hinv]
              change σ⁻¹ (((σ_supp ^ (-(j : ℤ))) ⟨a, ha_mem⟩).1) = _
              rw [ih]
          rw [hz_eq, hz]
        exact isCycle_permCongr eInv.symm hσ_supp_cyc
    refine ⟨⟨τ, ⟨x, r⟩⟩, Finset.mem_sigma.mpr ⟨hτ_mem, Finset.mem_sigma.mpr
      ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_inj⟩⟩⟩, hmk_eq⟩
  · intro tr htr
    have hr : ∀ a, Function.Injective (fun b => (tr.2.1 a b, tr.2.2 a b)) :=
      (Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp htr).2).2).2
    let emb : DirEdge k → CloneVert n k t := fun e =>
      ⟨e.1.1, (tr.2.1 e.1.1 ⟨e.1.2, e.2.symm⟩, tr.2.2 e.1.1 ⟨e.1.2, e.2.symm⟩)⟩
    have hemb_inj : Function.Injective emb := by
      intro e₁ e₂ h
      have h1 : e₁.1.1 = e₂.1.1 := congrArg Sigma.fst h
      cases e₁ with | mk p₁ hp₁ => cases e₂ with | mk p₂ hp₂ =>
      cases p₁ with | mk a₁ b₁ => cases p₂ with | mk a₂ b₂ =>
      dsimp only at h1; subst h1
      exact Subtype.ext (Prod.ext rfl (congrArg Subtype.val
        (hr a₁ (eq_of_heq (Sigma.mk.inj h).2))))
    let σ := mkPerm tr.1 tr.2.1 tr.2.2 hr
    have hσ_emb : ∀ e : DirEdge k, σ (emb e) = emb (colorEdgePerm tr.1 e) := fun e => by
      change ((colorEdgePerm tr.1).extendDomain (Equiv.ofInjective emb hemb_inj))
        ((Equiv.ofInjective emb hemb_inj e).val) = _
      rw [Equiv.Perm.extendDomain_apply_image]; rfl
    have hσ_supp : σ.support = Finset.univ.image emb := by
      ext v
      simp only [Equiv.Perm.mem_support, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hne; by_contra hnot
        exact hne (Equiv.Perm.extendDomain_apply_not_subtype _ _ hnot)
      · rintro ⟨e, rfl⟩; rw [hσ_emb]; intro h; exact e.2 (congrArg Sigma.fst h).symm
    rw [hσ_supp, Finset.prod_image (fun e₁ _ e₂ _ h => hemb_inj h)]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [hσ_emb]; rfl

/-- Unified Ryser + clone-polynomial + Lagrange identity for BOTH `kPermPoly` (`onlyCycle = false`)
and `singleCyclePermPoly` (`onlyCycle = true`). -/
private theorem unified_clone_identity (onlyCycle : Bool) {n k : ℕ} (hk : 2 ≤ k) :
    let E := upperPairs k
    let m := k - 1
    let N (t : Fin k → Fin m) := Fintype.card (CloneVert n k t)
    let eV (t : Fin k → Fin m) : CloneVert n k t ≃ Fin (N t) := Fintype.equivFin _
    let mat (t : Fin k → Fin m) (Spos Sneg : Finset (Fin k × Fin k)) :
        Fin (N t * N t) → MvPolynomial (Fin (n + n * n)) K :=
      fun idx =>
        let i : Fin (N t) := ⟨idx.val / N t, Nat.div_lt_of_lt_mul idx.isLt⟩
        let j : Fin (N t) := ⟨idx.val % N t, Nat.mod_lt _ (by
          have hpos : 0 < N t * N t := Nat.lt_of_le_of_lt (Nat.zero_le _) idx.isLt
          exact Nat.pos_of_mul_pos_left hpos)⟩
        cloneMatEntry (K := K) Spos Sneg ((eV t).symm i) ((eV t).symm j)
    let permCount : ℕ := (validTransitionSet onlyCycle k).card
    0 < permCount ∧
    (∑ t : Fin k → Fin m, ∑ Spos ∈ E.powerset, ∑ Sneg ∈ E.powerset,
      C ((∏ a : Fin k, lagrangeCoeff K m (t a)) *
        (-1 : K) ^ ((E.card - Spos.card) + (E.card - Sneg.card))) *
      aeval (mat t Spos Sneg)
        (if onlyCycle then singleCyclePermPoly K (N t) (k * (k - 1))
         else kPermPoly K (N t) (k * (k - 1)))) =
      C ((permCount : K) * ((-1 : K) ^ (k - 2) * ((k - 2).factorial : K)) ^ k *
        (k.factorial : K)) * cliquePoly K n k := by
  classical
  intro E m N eV mat permCount
  have hm : 1 ≤ m := by omega
  have hpermCount_pos : 0 < permCount := by
    refine Finset.card_pos.mpr ?_
    cases onlyCycle
    · exact ⟨fun _ => 1, by simp [validTransitionSet]⟩
    · obtain ⟨τ, hτ⟩ := exists_eulerian_colorEdgePerm k hk
      exact ⟨τ, by simp [validTransitionSet, hτ]⟩
  refine ⟨hpermCount_pos, ?_⟩
  have hLHS :
      (∑ t : Fin k → Fin m, ∑ Spos ∈ E.powerset, ∑ Sneg ∈ E.powerset,
        C ((∏ a : Fin k, lagrangeCoeff K m (t a)) *
          (-1 : K) ^ ((E.card - Spos.card) + (E.card - Sneg.card))) *
        aeval (mat t Spos Sneg)
          (if onlyCycle then singleCyclePermPoly K (N t) (k * (k - 1))
           else kPermPoly K (N t) (k * (k - 1)))) =
      ∑ τ ∈ validTransitionSet onlyCycle k,
        ∑ x : (a : Fin k) → {b : Fin k // b ≠ a} → Fin n,
          C (∏ a : Fin k,
            (∏ v ∈ Finset.univ.image (x a),
              fallingPoly K (Finset.univ.filter fun b => x a b = v).card).coeff 1) *
          (∏ e : DirEdge k,
            cloneEdgeWeight (K := K) n k e.1.1 e.1.2 (x e.1.1 ⟨e.1.2, e.2.symm⟩)
              (x e.1.2 (τ e.1.2 ⟨e.1.1, e.2⟩))) := by
    have hstep1 : ∀ t : Fin k → Fin m,
        (∑ Spos ∈ E.powerset, ∑ Sneg ∈ E.powerset,
          C ((∏ a : Fin k, lagrangeCoeff K m (t a)) *
            (-1 : K) ^ ((E.card - Spos.card) + (E.card - Sneg.card))) *
          aeval (mat t Spos Sneg)
            (if onlyCycle then singleCyclePermPoly K (N t) (k * (k - 1))
             else kPermPoly K (N t) (k * (k - 1)))) =
        C (∏ a : Fin k, lagrangeCoeff K m (t a)) *
          (∑ Spos ∈ E.powerset, ∑ Sneg ∈ E.powerset,
            C ((-1 : K) ^ ((E.card - Spos.card) + (E.card - Sneg.card))) *
            aeval (mat t Spos Sneg)
              (if onlyCycle then singleCyclePermPoly K (N t) (k * (k - 1))
               else kPermPoly K (N t) (k * (k - 1)))) := fun t => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Spos _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Sneg _ => ?_
      rw [map_mul, mul_assoc]
    have hstep2 : (∑ t : Fin k → Fin m, ∑ Spos ∈ E.powerset, ∑ Sneg ∈ E.powerset,
          C ((∏ a : Fin k, lagrangeCoeff K m (t a)) *
            (-1 : K) ^ ((E.card - Spos.card) + (E.card - Sneg.card))) *
          aeval (mat t Spos Sneg)
            (if onlyCycle then singleCyclePermPoly K (N t) (k * (k - 1))
             else kPermPoly K (N t) (k * (k - 1)))) =
        ∑ t : Fin k → Fin m,
          C (∏ a : Fin k, lagrangeCoeff K m (t a)) *
          (∑ τ ∈ validTransitionSet onlyCycle k,
            ∑ x : (a : Fin k) → {b : Fin k // b ≠ a} → Fin n,
              C (∏ a : Fin k,
                (∏ v ∈ Finset.univ.image (x a),
                  (fallingPoly K (Finset.univ.filter fun b => x a b = v).card).eval
                    (((t a).val + 1 : ℕ) : K))) *
              (∏ e : DirEdge k,
                cloneEdgeWeight (K := K) n k e.1.1 e.1.2 (x e.1.1 ⟨e.1.2, e.2.symm⟩)
                  (x e.1.2 (τ e.1.2 ⟨e.1.1, e.2⟩)))) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hstep1 t]
      congr 1
      exact ryser_clone_decomposition (K := K) onlyCycle hk t
    rw [hstep2]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hfactor : ∀ t : Fin k → Fin m,
        C (∏ a : Fin k, lagrangeCoeff K m (t a)) *
          (C (∏ a : Fin k,
            (∏ v ∈ Finset.univ.image (x a),
              (fallingPoly K (Finset.univ.filter fun b => x a b = v).card).eval
                (((t a).val + 1 : ℕ) : K))) *
          (∏ e : DirEdge k,
            cloneEdgeWeight (K := K) n k e.1.1 e.1.2 (x e.1.1 ⟨e.1.2, e.2.symm⟩)
              (x e.1.2 (τ e.1.2 ⟨e.1.1, e.2⟩)))) =
        C (∏ a : Fin k, lagrangeCoeff K m (t a) *
          (∏ v ∈ Finset.univ.image (x a),
            fallingPoly K (Finset.univ.filter fun b => x a b = v).card).eval
              (((t a).val + 1 : ℕ) : K)) *
        (∏ e : DirEdge k,
          cloneEdgeWeight (K := K) n k e.1.1 e.1.2 (x e.1.1 ⟨e.1.2, e.2.symm⟩)
            (x e.1.2 (τ e.1.2 ⟨e.1.1, e.2⟩))) := fun t => by
      rw [← mul_assoc, ← map_mul, ← Finset.prod_mul_distrib]
      congr 2
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [Polynomial.eval_prod]
    simp_rw [hfactor]
    rw [← Finset.sum_mul, ← map_sum]
    congr 2
    rw [← Fintype.prod_sum (fun (a : Fin k) (b : Fin m) =>
      lagrangeCoeff K m b * (∏ v ∈ Finset.univ.image (x a),
        fallingPoly K (Finset.univ.filter fun c => x a c = v).card).eval ((b.val + 1 : ℕ) : K))]
    refine Finset.prod_congr rfl fun a _ => ?_
    have hcard_a : Fintype.card {b : Fin k // b ≠ a} = m := by
      have : (Finset.univ.filter fun b : Fin k => b ≠ a) = Finset.univ.erase a := by
        ext b; simp
      rw [Fintype.card_subtype, this, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin]
    have hP := coeff_one_prod_fallingPoly (K := K) (hα := by rw [hcard_a]; exact hm) (x a)
    exact sum_lagrangeCoeff_eval hm _ (by rw [← hcard_a]; exact hP.1) hP.2.1
  rw [hLHS]
  let constX (u : Fin k → Fin n) : (a : Fin k) → {b : Fin k // b ≠ a} → Fin n := fun a _ => u a
  have hconst_inj : Function.Injective constX := fun u₁ u₂ h => by
    funext a
    have hne : ∃ b : Fin k, b ≠ a := by
      by_cases h0 : a = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, fun h1 => by
          have := congrArg Fin.val (h1.trans h0); dsimp at this; omega⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
    obtain ⟨b, hb⟩ := hne
    exact congrFun (congrFun h a) ⟨b, hb⟩
  have hcard_a : ∀ a : Fin k, Fintype.card {b : Fin k // b ≠ a} = m := fun a => by
    have : (Finset.univ.filter fun b : Fin k => b ≠ a) = Finset.univ.erase a := by
      ext b; simp
    rw [Fintype.card_subtype, this, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]
  have hsum_x : ∀ τ : (b : Fin k) → Equiv.Perm {a : Fin k // a ≠ b},
      (∑ x : (a : Fin k) → {b : Fin k // b ≠ a} → Fin n,
        C (∏ a : Fin k,
          (∏ v ∈ Finset.univ.image (x a),
            fallingPoly K (Finset.univ.filter fun b => x a b = v).card).coeff 1) *
        (∏ e : DirEdge k,
          cloneEdgeWeight (K := K) n k e.1.1 e.1.2 (x e.1.1 ⟨e.1.2, e.2.symm⟩)
            (x e.1.2 (τ e.1.2 ⟨e.1.1, e.2⟩)))) =
      C (((-1 : K) ^ (k - 2) * ((k - 2).factorial : K)) ^ k * (k.factorial : K)) *
        cliquePoly K n k := by
    intro τ
    have hsub : ∀ x ∈ (Finset.univ : Finset ((a : Fin k) → {b : Fin k // b ≠ a} → Fin n)),
        x ∉ Finset.univ.image constX →
        C (∏ a : Fin k,
          (∏ v ∈ Finset.univ.image (x a),
            fallingPoly K (Finset.univ.filter fun b => x a b = v).card).coeff 1) *
        (∏ e : DirEdge k,
          cloneEdgeWeight (K := K) n k e.1.1 e.1.2 (x e.1.1 ⟨e.1.2, e.2.symm⟩)
            (x e.1.2 (τ e.1.2 ⟨e.1.1, e.2⟩))) = 0 := by
      intro x _ hnot
      have hex : ∃ a : Fin k, (Finset.univ.image (x a)).card ≠ 1 := by
        by_contra hall
        push Not at hall
        have hval : ∀ a : Fin k, ∃ u : Fin n, ∀ b, x a b = u := fun a => by
          obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (hall a)
          exact ⟨u, fun b => Finset.mem_singleton.mp
            (hu ▸ Finset.mem_image_of_mem (x a) (Finset.mem_univ b))⟩
        choose u hu using hval
        exact hnot (Finset.mem_image.mpr ⟨u, Finset.mem_univ _,
          funext fun a => funext fun b => (hu a b).symm⟩)
      obtain ⟨a₀, ha₀⟩ := hex
      have hP := coeff_one_prod_fallingPoly (K := K) (hα := by rw [hcard_a a₀]; exact hm) (x a₀)
      have hc0 : (∏ v ∈ Finset.univ.image (x a₀),
          fallingPoly K (Finset.univ.filter fun b => x a₀ b = v).card).coeff 1 = 0 := by
        rw [hP.2.2, ite_eq_right_iff.mpr (fun h => absurd h ha₀)]
      rw [Finset.prod_eq_zero (Finset.mem_univ a₀) hc0, map_zero, zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ _) hsub,
      Finset.sum_image (fun _ _ _ _ h => hconst_inj h)]
    have hterm_u : ∀ u : Fin k → Fin n,
        C (∏ a : Fin k,
          (∏ v ∈ Finset.univ.image (constX u a),
            fallingPoly K (Finset.univ.filter fun b => constX u a b = v).card).coeff 1) *
        (∏ e : DirEdge k,
          cloneEdgeWeight (K := K) n k e.1.1 e.1.2 (constX u e.1.1 ⟨e.1.2, e.2.symm⟩)
            (constX u e.1.2 (τ e.1.2 ⟨e.1.1, e.2⟩))) =
        C (((-1 : K) ^ (k - 2) * ((k - 2).factorial : K)) ^ k) *
          ((∏ p ∈ upperPairs k, edgeSym (K := K) n (u p.1) (u p.2)) *
            (∏ a : Fin k, vertVar (K := K) n (u a))) := by
      intro u
      have hcoeff : (∏ a : Fin k,
          (∏ v ∈ Finset.univ.image (constX u a),
            fallingPoly K (Finset.univ.filter fun b => constX u a b = v).card).coeff 1) =
          ((-1 : K) ^ (k - 2) * ((k - 2).factorial : K)) ^ k := by
        have h1 : ∀ a : Fin k,
            (∏ v ∈ Finset.univ.image (constX u a),
              fallingPoly K (Finset.univ.filter fun b => constX u a b = v).card).coeff 1 =
            (-1 : K) ^ (k - 2) * ((k - 2).factorial : K) := fun a => by
          have hP := coeff_one_prod_fallingPoly (K := K) (hα := by rw [hcard_a a]; exact hm)
            (constX u a)
          have him : (Finset.univ.image (constX u a)) = {u a} := by
            ext v
            simp only [constX, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · rintro ⟨_, rfl⟩; rfl
            · rintro rfl
              obtain ⟨b⟩ := Fintype.card_pos_iff.mp (by rw [hcard_a a]; omega)
              exact ⟨b, rfl⟩
          have hcard1 : (Finset.univ.image (constX u a)).card = 1 := by
            rw [him, Finset.card_singleton]
          rw [hP.2.2, ite_eq_left_iff.mpr (fun h => absurd hcard1 h), hcard_a a]
          have : m - 1 = k - 2 := by omega
          rw [this]
        simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hcoeff]
      congr 1
      exact prod_cloneEdgeWeight_const hk u
    simp_rw [hterm_u]
    rw [← Finset.mul_sum, sum_all_funcs_eq_factorial_mul_cliquePoly, ← mul_assoc, ← map_mul]
  simp_rw [hsum_x]
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  congr 1
  rw [← map_natCast C, ← map_mul]
  congr 1
  ring

/-- `cliqueFamily K` fpt-c-reduces to `kPermFamily K` (`onlyCycle = false`) and to
`singleCyclePermFamily K` (`onlyCycle = true`) over every field of characteristic `0`. -/
private theorem cliqueFamily_isFptCReduction_perm (onlyCycle : Bool) :
    IsFptCReduction (cliqueFamily K)
      (if onlyCycle then singleCyclePermFamily K else kPermFamily K) := by
  classical
  let g : ParamPolynomialFamily K :=
    if onlyCycle then singleCyclePermFamily K else kPermFamily K
  have hgvars : PolynomiallyBounded g.vars := by
    have hge : g.vars = fun n => n * n := by cases onlyCycle <;> rfl
    rw [hge]
    exact PolynomiallyBounded.id.mul PolynomiallyBounded.id
  refine isFptCReduction_of_linearComb (g := g) hgvars
    (fun n => n + 2) (fun k => k * k + 1) (fun k => k * k + 2)
    (PolynomiallyBounded.id.add (PolynomiallyBounded.const 2))
    (fun _ k => (k - 1) ^ k * 2 ^ (k * k) * 2 ^ (k * k) + 1)
    (fun n _ => 2 * n + 10)
    (FptBounded.of_param fun k => (k - 1) ^ k * 2 ^ (k * k) * 2 ^ (k * k) + 1)
    (((FptBounded.const 2).mul (FptBounded.of_poly PolynomiallyBounded.id)).add
      (FptBounded.const 10))
    ?_
  intro n k
  by_cases hk : 2 ≤ k
  · let E := upperPairs k
    let m := k - 1
    let N (t : Fin k → Fin m) := Fintype.card (CloneVert n k t)
    let eV (t : Fin k → Fin m) : CloneVert n k t ≃ Fin (N t) := Fintype.equivFin _
    let mat (t : Fin k → Fin m) (Spos Sneg : Finset (Fin k × Fin k)) :
        Fin (N t * N t) → MvPolynomial (Fin (n + n * n)) K :=
      fun idx =>
        let i : Fin (N t) := ⟨idx.val / N t, Nat.div_lt_of_lt_mul idx.isLt⟩
        let j : Fin (N t) := ⟨idx.val % N t, Nat.mod_lt _ (by
          have hpos : 0 < N t * N t := Nat.lt_of_le_of_lt (Nat.zero_le _) idx.isLt
          exact Nat.pos_of_mul_pos_left hpos)⟩
        cloneMatEntry (K := K) Spos Sneg ((eV t).symm i) ((eV t).symm j)
    let permCount : ℕ := (validTransitionSet onlyCycle k).card
    obtain ⟨hpermPos, hid⟩ := unified_clone_identity (K := K) onlyCycle (n := n) hk
    let denom : K := (permCount : K) * ((-1 : K) ^ (k - 2) * ((k - 2).factorial : K)) ^ k *
      (k.factorial : K)
    have hdenom_ne : denom ≠ 0 := by
      dsimp only [denom]
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
      · exact Nat.cast_ne_zero.mpr (by omega)
      · exact pow_ne_zero k (mul_ne_zero (pow_ne_zero _ (by norm_num))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
      · exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    let IdxType := (Fin k → Fin m) × {S // S ∈ E.powerset} × {S // S ∈ E.powerset}
    let T := Fintype.card IdxType
    let eIdx : Fin T ≃ IdxType := (Fintype.equivFin IdxType).symm
    have hEcard : E.card ≤ k * k := by
      calc E.card ≤ (Finset.univ : Finset (Fin k × Fin k)).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = k * k := by simp
    have hTle : T ≤ (k - 1) ^ k * 2 ^ (k * k) * 2 ^ (k * k) + 1 := by
      have hcardT : T = m ^ k * 2 ^ E.card * 2 ^ E.card := by
        simp only [T, IdxType, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_coe, Finset.card_powerset]
        ring
      rw [hcardT]
      have h2 := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hEcard
      calc m ^ k * 2 ^ E.card * 2 ^ E.card
          ≤ m ^ k * 2 ^ (k * k) * 2 ^ (k * k) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h2) h2
        _ ≤ _ := Nat.le_add_right _ 1
    let coeff : Fin T → K := fun idx =>
      let p := eIdx idx
      denom⁻¹ * ((∏ a : Fin k, lagrangeCoeff K m (p.1 a)) *
        (-1 : K) ^ ((E.card - p.2.1.val.card) + (E.card - p.2.2.val.card)))
    let n' : Fin T → ℕ := fun idx => N (eIdx idx).1
    let k' : Fin T → ℕ := fun _ => k * (k - 1)
    let h : ∀ idx : Fin T, Fin (g.vars (n' idx)) → MvPolynomial (Fin (n + n * n)) K :=
      fun idx j =>
        mat (eIdx idx).1 (eIdx idx).2.1.val (eIdx idx).2.2.val
          (Fin.cast (by cases onlyCycle <;> rfl) j)
    refine ⟨T, hTle, coeff, n', k', h, ?_, ?_, ?_, ?_⟩
    · intro idx
      have hN := card_cloneVert_le n k (eIdx idx).1
      dsimp only [n', N]
      nlinarith
    · intro _; dsimp only [k']
      have hk1 : k - 1 ≤ k := Nat.sub_le k 1
      have := Nat.mul_le_mul_left k hk1
      omega
    · intro idx j
      have hcw : ComputedWithin (h idx j) (2 * n + 10) :=
        (computedWithin_cloneMatEntry _ _ _ _).mono (by omega)
      exact exists_circuit_of_cw hcw
    · have hg_poly : ∀ idx : Fin T,
          aeval (h idx) (g.poly (n' idx) (k' idx)) =
            aeval (mat (eIdx idx).1 (eIdx idx).2.1.val (eIdx idx).2.2.val)
              (if onlyCycle then singleCyclePermPoly K (N (eIdx idx).1) (k * (k - 1))
               else kPermPoly K (N (eIdx idx).1) (k * (k - 1))) := fun idx => by
        cases onlyCycle <;> rfl
      have hgoal : cliquePoly K n k =
          ∑ idx : Fin T, C (coeff idx) * aeval (h idx) (g.poly (n' idx) (k' idx)) := by
        simp_rw [hg_poly]
        have hreindex : (∑ idx : Fin T, C (coeff idx) *
            aeval (mat (eIdx idx).1 (eIdx idx).2.1.val (eIdx idx).2.2.val)
              (if onlyCycle then singleCyclePermPoly K (N (eIdx idx).1) (k * (k - 1))
               else kPermPoly K (N (eIdx idx).1) (k * (k - 1)))) =
          C denom⁻¹ * (∑ t : Fin k → Fin m, ∑ Spos ∈ E.powerset, ∑ Sneg ∈ E.powerset,
            C ((∏ a : Fin k, lagrangeCoeff K m (t a)) *
              (-1 : K) ^ ((E.card - Spos.card) + (E.card - Sneg.card))) *
            aeval (mat t Spos Sneg)
              (if onlyCycle then singleCyclePermPoly K (N t) (k * (k - 1))
               else kPermPoly K (N t) (k * (k - 1)))) := by
          rw [Finset.mul_sum]
          have h1 := Fintype.sum_equiv eIdx _ (fun p : IdxType =>
            C (denom⁻¹ * ((∏ a : Fin k, lagrangeCoeff K m (p.1 a)) *
              (-1 : K) ^ ((E.card - p.2.1.val.card) + (E.card - p.2.2.val.card)))) *
            aeval (mat p.1 p.2.1.val p.2.2.val)
              (if onlyCycle then singleCyclePermPoly K (N p.1) (k * (k - 1))
               else kPermPoly K (N p.1) (k * (k - 1)))) (fun _ => rfl)
          rw [h1]
          simp only [IdxType, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_coe_sort E.powerset]
          refine Finset.sum_congr rfl fun Spos _ => ?_
          rw [Finset.mul_sum, ← Finset.sum_coe_sort E.powerset]
          refine Finset.sum_congr rfl fun Sneg _ => ?_
          rw [map_mul, mul_assoc]
        rw [hreindex, hid, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hdenom_ne, map_one, one_mul]
      exact hgoal
  · have hC1 : ComputedWithin (1 : MvPolynomial (Fin (n + n * n)) K) 1 := by
      simpa only [map_one] using computedWithin_C (K := K) (σ := Fin (n + n * n)) 1
    have hC0 : ComputedWithin (0 : MvPolynomial (Fin (n + n * n)) K) 1 := by
      simpa only [map_zero] using computedWithin_C (K := K) (σ := Fin (n + n * n)) 0
    have hP_cw : ComputedWithin (cliquePoly K n k) (2 * n + 10) := by
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · have h0 : cliquePoly K n 0 = 1 := by simp [cliquePoly_eq_sum]
        rw [h0]; exact hC1.mono (by omega)
      · have h1 : cliquePoly K n 1 = ∑ i : Fin n, vertVar (K := K) n i := by
          rw [cliquePoly_eq_sum, Finset.powersetCard_one, Finset.sum_map]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp only [Function.Embedding.coeFn_mk]
          have hemp : (upperPairs n).filter (fun p => p.1 ∈ ({i} : Finset (Fin n)) ∧
              p.2 ∈ ({i} : Finset (Fin n))) = ∅ := by
            ext ⟨a, b⟩
            simp only [Finset.mem_filter, mem_upperPairs_iff, Finset.mem_singleton,
              Finset.notMem_empty, iff_false, not_and]
            rintro hlt rfl rfl; exact lt_irrefl _ hlt
          rw [hemp, Finset.prod_empty, one_mul]
          simp
        rw [h1]
        have hsum_cw : ∀ s : Finset (Fin n),
            ComputedWithin (∑ i ∈ s, vertVar (K := K) n i) (2 * s.card + 1) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simpa using hC0
          | @insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
            have hadd := (computedWithin_X (K := K) (σ := Fin (n + n * n))
              ⟨a.val, by omega⟩).add ih
            exact hadd.mono (by omega)
        exact (hsum_cw Finset.univ).mono (by simp)
    let h0' : Fin (2 * 2) → MvPolynomial (Fin (n + n * n)) K := fun j =>
      if j.val = 1 then cliquePoly K n k
      else if j.val = 2 then 1
      else 0
    let h0 : Fin (g.vars 2) → MvPolynomial (Fin (n + n * n)) K := fun j =>
      h0' (Fin.cast (by cases onlyCycle <;> rfl) j)
    have hswap2 : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by
      intro σ
      by_cases h00 : σ 0 = 0
      · left; ext i; fin_cases i
        · exact congrArg Fin.val h00
        · change (σ 1).val = 1
          have hlt := (σ 1).isLt
          have hne0 : (σ 1).val ≠ 0 := fun h => by
            have : σ 1 = σ 0 := (Fin.ext h).trans h00.symm
            exact absurd (σ.injective this) (by decide)
          omega
      · right; ext i; fin_cases i
        · change (σ 0).val = 1
          have hlt := (σ 0).isLt
          have hne0 : (σ 0).val ≠ 0 := fun h => h00 (Fin.ext h)
          omega
        · change (σ 1).val = 0
          have h10 : σ 0 = 1 := Fin.ext (by
            have := (σ 0).isLt; have : (σ 0).val ≠ 0 := fun h => h00 (Fin.ext h); omega)
          have hlt := (σ 1).isLt
          have hne1 : (σ 1).val ≠ 1 := fun h => by
            have : σ 1 = σ 0 := (Fin.ext h).trans h10.symm
            exact absurd (σ.injective this) (by decide)
          omega
    have h1ne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
    have hset : (if onlyCycle then singleCyclePermSet 2 2 else kFixedPermSet 2 2) =
        {Equiv.swap (0 : Fin 2) 1} := by
      have hcyc : (Equiv.swap (0 : Fin 2) 1).IsCycle := Equiv.Perm.isCycle_swap (by decide)
      cases onlyCycle
      · ext σ
        simp only [Bool.false_eq_true, ↓reduceIte, mem_kFixedPermSet_iff, Finset.mem_singleton]
        rcases hswap2 σ with rfl | rfl
        · simp [h1ne]
        · simp
      · ext σ
        simp only [↓reduceIte, mem_singleCyclePermSet_iff, Finset.mem_singleton]
        rcases hswap2 σ with rfl | rfl
        · simp [h1ne]
        · simp [hcyc]
    have heval2 : aeval h0 (g.poly 2 2) = cliquePoly K n k := by
      have hpoly2 : aeval h0 (g.poly 2 2) =
          ∑ σ ∈ (if onlyCycle then singleCyclePermSet 2 2 else kFixedPermSet 2 2),
            ∏ i : Fin 2, h0' (matIdx i (σ i)) := by
        have hstep : aeval h0 (g.poly 2 2) =
            aeval h0' (if onlyCycle then singleCyclePermPoly K 2 2 else kPermPoly K 2 2) := by
          cases onlyCycle <;> rfl
        rw [hstep]
        cases onlyCycle <;>
          simp only [Bool.false_eq_true, ↓reduceIte, kPermPoly_eq_sum, singleCyclePermPoly_eq_sum,
            map_sum, map_prod, aeval_X]
      rw [hpoly2, hset, Finset.sum_singleton, Fin.prod_univ_two]
      have h01 : (matIdx (0 : Fin 2) (Equiv.swap (0 : Fin 2) 1 0)).val = 1 := rfl
      have h10 : (matIdx (1 : Fin 2) (Equiv.swap (0 : Fin 2) 1 1)).val = 2 := rfl
      dsimp only [h0']
      rw [h01, h10]
      norm_num
    refine ⟨1, by omega, fun _ => 1, fun _ => 2, fun _ => 2, fun _ => h0,
      fun _ => by nlinarith, fun _ => by nlinarith, ?_, ?_⟩
    · intro _ j
      have hcw : ComputedWithin (h0 j) (2 * n + 10) := by
        dsimp only [h0, h0']
        by_cases h1 : (Fin.cast (by cases onlyCycle <;> rfl) j : Fin (2 * 2)).val = 1
        · simp only [h1, ↓reduceIte]; exact hP_cw
        · by_cases h2 : (Fin.cast (by cases onlyCycle <;> rfl) j : Fin (2 * 2)).val = 2
          · simp only [h2, ↓reduceIte]; exact hC1.mono (by omega)
          · simp only [h1, h2, ↓reduceIte]; exact hC0.mono (by omega)
      exact exists_circuit_of_cw hcw
    · have hgoal : cliquePoly K n k = ∑ _idx : Fin 1, C (1 : K) * aeval h0 (g.poly 2 2) := by
        rw [Fin.sum_univ_one, map_one, one_mul, heval2]
      exact hgoal

/-- **Corollary 8.1**: Over every field `K` of characteristic `0`, the parameterized `k`-permanent
family `(per_{n, k})` is `VW[1]`-hard under fpt-c-reductions (`≤_c^{fpt}`). -/
theorem kPermFamily_isVWHardC : IsVWHardC 1 (kPermFamily K) := by
  intro f hf
  exact (cliqueFamily_isVWHardC f hf).trans (cliqueFamily_isFptCReduction_perm false)

/-- **Corollary 8.1 (single-cycle variant)**: Over every field `K` of characteristic `0`, the
single-cycle `k`-permanent family (one cycle of length `k`, all other cycles self-loops) is
`VW[1]`-hard under fpt-c-reductions (`≤_c^{fpt}`). -/
theorem singleCyclePermFamily_isVWHardC : IsVWHardC 1 (singleCyclePermFamily K) := by
  intro f hf
  exact (cliqueFamily_isVWHardC f hf).trans (cliqueFamily_isFptCReduction_perm true)

end CloneReduction

end Papers.lipics_ipec_2019_3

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

public import Papers.lipics_ipec_2019_3.Closure
public import Mathlib.Combinatorics.SimpleGraph.Basic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Powerset

/-!
# Vertex Cover Examples and VFPT Membership

Formalizes Section 4 examples and Section 5 theorems for vertex cover:
- **Example 4.2 & Theorem 5.1**: For every family of graphs `𝒢 = (G_n)`, `VC^𝒢 ∈ VFPT_deg`.
- **Example 4.3 & Theorem 5.3**: The general vertex cover family `VC` and sun-graph vertex cover
  family `VC^s`, with `VC^s ∈ VFPT`.
-/

public section

namespace Papers.lipics_ipec_2019_3

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

universe u

/-! ### Shared helpers: homogeneous components and weighted elementary symmetric DP -/

section SharedHelpers

variable {K : Type u} [CommSemiring K]

/-- Every homogeneous polynomial of degree `d` equals its `d`-th homogeneous component, and its
`k`-th homogeneous component vanishes for `k ≠ d`. -/
theorem homogeneousComponent_of_isHomogeneous {σ : Type*} {p : MvPolynomial σ K} {d : ℕ}
    (hp : p.IsHomogeneous d) (k : ℕ) :
    p.homogeneousComponent k = if d = k then p else 0 := by
  by_cases hdk : d = k
  · subst hdk
    simp only [↓reduceIte]
    ext m
    rw [coeff_homogeneousComponent]
    split_ifs with hm
    · rfl
    · symm; by_contra hne
      rw [Finsupp.degree_eq_weight_one] at hm
      exact hm (hp hne)
  · simp only [hdk, ↓reduceIte]
    ext m
    rw [coeff_homogeneousComponent]
    simp only [AddMonoidAlgebra.coeff_zero]
    split_ifs with hm
    · by_contra hne
      rw [Finsupp.degree_eq_weight_one] at hm
      exact hdk ((hp hne).symm.trans hm)
    · rfl

/-- A product of degree-1 homogeneous polynomials over a finset `S` is homogeneous of degree
`S.card`. -/
theorem isHomogeneous_prod_deg_one {σ ι : Type*} (S : Finset ι) (f : ι → MvPolynomial σ K)
    (hf : ∀ i ∈ S, (f i).IsHomogeneous 1) :
    (∏ i ∈ S, f i).IsHomogeneous S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using isHomogeneous_one σ K
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.add_comm]
    exact (hf a (Finset.mem_insert_self a S)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Any arithmetic circuit `c : Circuit (arithSignature K) m 1` induces a `Synthesis` derivation
of `fun x => aeval x (c.polynomial 0)` from `inputs m` of cost `c.size`. -/
theorem synthesis_of_circuit {m : ℕ} (c : Circuit (arithSignature K) m 1) :
    Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin m) K))
      (inputs m) {fun x => aeval x (c.polynomial 0)} c.size := by
  let interp := arithInterpretationWith K (C : K → MvPolynomial (Fin m) K)
  have hprog : ∀ {g : ℕ} (p : Program (arithSignature K) m g),
      Synthesis interp (inputs m)
        (Set.range fun w : Wire m g => fun x => p.trace interp x w) g := by
    intro g p
    induction p with
    | empty =>
      refine Synthesis.of_subset ?_
      rintro _ ⟨w, rfl⟩
      cases w with
      | input i => exact ⟨i, rfl⟩
      | gate j => exact j.elim0
    | @gate k p line ih =>
      let prev := Set.range fun w : Wire m k => fun x => p.trace interp x w
      have hnew : Synthesis interp (inputs m ∪ prev)
          {fun x => (p.gate line).trace interp x (.gate (Fin.last k))} 1 := by
        have hgate := Synthesis.gate (I := interp) (s := inputs m ∪ prev) line.op
          (fun a x => p.trace interp x (line.wires a))
          (fun a => Set.mem_union_right _ ⟨line.wires a, rfl⟩)
        refine hgate.mono Set.Subset.rfl ?_ le_rfl
        rintro _ rfl
        funext x
        rw [Program.trace_gate_last]
      refine (ih.comp hnew).mono Set.Subset.rfl ?_ le_rfl
      rintro _ ⟨w, rfl⟩
      cases w with
      | input i =>
        left
        refine ⟨.input i, ?_⟩
        funext x
        simp
      | gate j =>
        induction j using Fin.lastCases with
        | last => exact Or.inr rfl
        | cast j' =>
          left
          refine ⟨.gate j', ?_⟩
          funext x
          exact (Program.trace_gate_castSucc p line interp x (.gate j')).symm
  refine (hprog c.program).mono Set.Subset.rfl ?_ le_rfl
  rintro _ rfl
  refine ⟨c.outputs 0, ?_⟩
  funext x
  rw [Circuit.aeval_polynomial_mvPolynomial]
  rfl

/-- Weighted elementary symmetric polynomial: sum over `B ⊆ U` of cardinality `r` of
`(∏ j ∈ U \ B, a j) * (∏ j ∈ B, b j)`. -/
@[expose] noncomputable def weightedElemSymm {σ ι : Type*} [DecidableEq ι]
    (U : Finset ι) (a b : ι → MvPolynomial σ K) (r : ℕ) : MvPolynomial σ K :=
  ∑ B ∈ U.powersetCard r, (∏ j ∈ U \ B, a j) * (∏ j ∈ B, b j)

private theorem weightedElemSymm_empty {σ ι : Type*} [DecidableEq ι]
    (a b : ι → MvPolynomial σ K) (r : ℕ) :
    weightedElemSymm (∅ : Finset ι) a b r = if r = 0 then 1 else 0 := by
  unfold weightedElemSymm
  cases r with
  | zero => simp
  | succ r =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    refine Finset.sum_eq_zero fun B hB => ?_
    obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hB
    rw [Finset.subset_empty.mp hsub] at hcard
    simp at hcard

private theorem weightedElemSymm_insert {σ ι : Type*} [DecidableEq ι]
    {U : Finset ι} {x : ι} (hx : x ∉ U) (a b : ι → MvPolynomial σ K) (r : ℕ) :
    weightedElemSymm (insert x U) a b r =
      a x * weightedElemSymm U a b r +
        match r with
        | 0 => 0
        | r' + 1 => b x * weightedElemSymm U a b r' := by
  classical
  unfold weightedElemSymm
  cases r with
  | zero =>
    simp [Finset.sdiff_empty, Finset.prod_insert hx]
  | succ r' =>
    dsimp only
    rw [Finset.powersetCard_succ_insert hx, Finset.sum_union]
    · rw [Finset.sum_image (fun B₁ hB₁ B₂ hB₂ h => by
        have h1 : x ∉ B₁ := fun hm => hx ((Finset.mem_powersetCard.mp hB₁).1 hm)
        have h2 : x ∉ B₂ := fun hm => hx ((Finset.mem_powersetCard.mp hB₂).1 hm)
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (·.erase x) h)]
      rw [Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun B hB => ?_
        have hxB : x ∉ B := fun hm => hx ((Finset.mem_powersetCard.mp hB).1 hm)
        have hsdiff : insert x U \ B = insert x (U \ B) := Finset.insert_sdiff_of_notMem U hxB
        rw [hsdiff, Finset.prod_insert (by simp [hx]), mul_assoc]
      · refine Finset.sum_congr rfl fun B hB => ?_
        have hxB : x ∉ B := fun hm => hx ((Finset.mem_powersetCard.mp hB).1 hm)
        have hsdiff : insert x U \ insert x B = U \ B := by
          ext y
          simp only [Finset.mem_sdiff, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hyU, hny⟩
            · exact absurd (Or.inl rfl) hny
            · exact ⟨hyU, fun hyB => hny (Or.inr hyB)⟩
          · rintro ⟨hyU, hyB⟩
            refine ⟨Or.inr hyU, ?_⟩
            rintro (rfl | h)
            · exact hx hyU
            · exact hyB h
        rw [hsdiff, Finset.prod_insert hxB]
        ring
    · rw [Finset.disjoint_left]
      intro B hB1 hB2
      rcases Finset.mem_image.mp hB2 with ⟨B', _, rfl⟩
      exact hx ((Finset.mem_powersetCard.mp hB1).1 (Finset.mem_insert_self x B'))

/-- Simultaneous arithmetic synthesis of `weightedElemSymm U a b r` for all `r ≤ k` using dynamic
programming over `U`: given circuits of size `≤ s` for each `a j` and `b j`, the entire DP table
is computed in `O(|U| * (s + k))` gates. -/
theorem computedWithin_weightedElemSymm {m : ℕ} {ι : Type*} [DecidableEq ι]
    (U : Finset ι) (a b : ι → MvPolynomial (Fin m) K) (k s : ℕ)
    (ha : ∀ j ∈ U, ∃ c : Circuit (arithSignature K) m 1, c.polynomial 0 = a j ∧ c.size ≤ s)
    (hb : ∀ j ∈ U, ∃ c : Circuit (arithSignature K) m 1, c.polynomial 0 = b j ∧ c.size ≤ s)
    (r : ℕ) (hr : r ≤ k) :
    ComputedWithin (weightedElemSymm U a b r)
      (m + U.card * (2 * s + 3 * (k + 1)) + 2) := by
  classical
  let interp := arithInterpretationWith K (C : K → MvPolynomial (Fin m) K)
  suffices hsyn : Synthesis interp (inputs m)
      (Set.range fun j : Fin (k + 1) =>
        (fun x : Fin m → MvPolynomial (Fin m) K => aeval x (weightedElemSymm U a b j.val)))
      (U.card * (2 * s + 3 * (k + 1)) + 2) by
    have hsingle : Synthesis interp (inputs m)
        {fun x : Fin m → MvPolynomial (Fin m) K => aeval x (weightedElemSymm U a b r)}
        (U.card * (2 * s + 3 * (k + 1)) + 2) :=
      hsyn.mono Set.Subset.rfl
        (Set.singleton_subset_iff.mpr ⟨⟨r, Nat.lt_succ_of_le hr⟩, rfl⟩) le_rfl
    obtain ⟨c, hc, hsize⟩ := hsingle.exists_circuit_polynomial
    refine ⟨m, id, c, by omega, ?_⟩
    rw [rename_id, AlgHom.id_apply, hc, aeval_X_left_apply]
  have hconst : Synthesis interp (inputs m) ({fun _ => (0 : MvPolynomial (Fin m) K)} ∪
      {fun _ => (1 : MvPolynomial (Fin m) K)}) 2 := by
    have h0 : Synthesis interp (inputs m) {fun _ => (0 : MvPolynomial (Fin m) K)} 1 := by
      simpa only [map_zero] using Synthesis.arith_const (R := MvPolynomial (Fin m) K)
        (constant := C) (0 : K)
    have h1 : Synthesis interp (inputs m) {fun _ => (1 : MvPolynomial (Fin m) K)} 1 := by
      simpa only [map_one] using Synthesis.arith_const (R := MvPolynomial (Fin m) K)
        (constant := C) (1 : K)
    exact h0.union h1
  suffices hind : ∀ (V : Finset ι),
      (∀ j ∈ V, ∃ c : Circuit (arithSignature K) m 1, c.polynomial 0 = a j ∧ c.size ≤ s) →
      (∀ j ∈ V, ∃ c : Circuit (arithSignature K) m 1, c.polynomial 0 = b j ∧ c.size ≤ s) →
      Synthesis interp
        (inputs m ∪ ({fun _ => (0 : MvPolynomial (Fin m) K)} ∪
          {fun _ => (1 : MvPolynomial (Fin m) K)}))
        (Set.range fun j : Fin (k + 1) =>
          (fun x : Fin m → MvPolynomial (Fin m) K => aeval x (weightedElemSymm V a b j.val)))
        (V.card * (2 * s + 3 * (k + 1))) by
    refine (hconst.trans (hind U ha hb)).mono Set.Subset.rfl Set.Subset.rfl ?_
    omega
  intro V
  induction V using Finset.induction_on with
  | empty =>
    intro _ _
    simp only [Finset.card_empty, zero_mul]
    refine Synthesis.of_subset ?_
    rintro _ ⟨j, rfl⟩
    dsimp only
    have hfun : (fun x : Fin m → MvPolynomial (Fin m) K =>
        aeval x (weightedElemSymm (∅ : Finset ι) a b j.val)) =
        if j.val = 0 then (fun _ => 1) else (fun _ => 0) := by
      funext x
      rw [weightedElemSymm_empty]
      split_ifs <;> simp
    rw [hfun]
    split_ifs <;> simp
  | @insert v V hv ih =>
    intro haV hbV
    have hprev := ih (fun j hj => haV j (Finset.mem_insert_of_mem hj))
      (fun j hj => hbV j (Finset.mem_insert_of_mem hj))
    obtain ⟨ca, hcaPoly, hcaSize⟩ := haV v (Finset.mem_insert_self v V)
    obtain ⟨cb, hcbPoly, hcbSize⟩ := hbV v (Finset.mem_insert_self v V)
    have hSynA : Synthesis interp
        (inputs m ∪ ({fun _ => 0} ∪ {fun _ => 1}) ∪
          Set.range fun j : Fin (k + 1) =>
            (fun x : Fin m → MvPolynomial (Fin m) K => aeval x (weightedElemSymm V a b j.val)))
        {fun x : Fin m → MvPolynomial (Fin m) K => aeval x (a v)} s := by
      have hcirc := synthesis_of_circuit ca
      rw [hcaPoly] at hcirc
      exact hcirc.mono (fun _ h => Or.inl (Or.inl h)) Set.Subset.rfl hcaSize
    have hSynB : Synthesis interp
        (inputs m ∪ ({fun _ => 0} ∪ {fun _ => 1}) ∪
          Set.range fun j : Fin (k + 1) =>
            (fun x : Fin m → MvPolynomial (Fin m) K => aeval x (weightedElemSymm V a b j.val)))
        {fun x : Fin m → MvPolynomial (Fin m) K => aeval x (b v)} s := by
      have hcirc := synthesis_of_circuit cb
      rw [hcbPoly] at hcirc
      exact hcirc.mono (fun _ h => Or.inl (Or.inl h)) Set.Subset.rfl hcbSize
    have hStep : Synthesis interp
        (inputs m ∪ ({fun _ => 0} ∪ {fun _ => 1}) ∪
          Set.range fun j : Fin (k + 1) =>
            (fun x : Fin m → MvPolynomial (Fin m) K => aeval x (weightedElemSymm V a b j.val)))
        (Set.range fun j : Fin (k + 1) =>
          (fun x : Fin m → MvPolynomial (Fin m) K =>
            aeval x (weightedElemSymm (insert v V) a b j.val)))
        (2 * s + 3 * (k + 1)) := by
      have hAB := hSynA.union hSynB
      let bigSrc : Set ((Fin m → MvPolynomial (Fin m) K) → MvPolynomial (Fin m) K) :=
        inputs m ∪ ({fun _ => 0} ∪ {fun _ => 1}) ∪
          (Set.range fun j : Fin (k + 1) =>
            fun x : Fin m → MvPolynomial (Fin m) K => aeval x (weightedElemSymm V a b j.val)) ∪
          ({fun x : Fin m → MvPolynomial (Fin m) K => aeval x (a v)} ∪
            {fun x : Fin m → MvPolynomial (Fin m) K => aeval x (b v)})
      have hfam : Synthesis interp bigSrc
          (Set.range fun j : Fin (k + 1) =>
            (fun x : Fin m → MvPolynomial (Fin m) K =>
              aeval x (weightedElemSymm (insert v V) a b j.val)))
          (∑ _j : Fin (k + 1), 3) := by
        refine Synthesis.family _ (fun _ => 3) fun j => ?_
        have hA_mem : (fun x : Fin m → MvPolynomial (Fin m) K => aeval x (a v)) ∈ bigSrc :=
          Set.mem_union_right _ (Set.mem_union_left _ rfl)
        have hB_mem : (fun x : Fin m → MvPolynomial (Fin m) K => aeval x (b v)) ∈ bigSrc :=
          Set.mem_union_right _ (Set.mem_union_right _ rfl)
        have hV_mem : ∀ j' : Fin (k + 1),
            (fun x : Fin m → MvPolynomial (Fin m) K =>
              aeval x (weightedElemSymm V a b j'.val)) ∈ bigSrc :=
          fun j' => Set.mem_union_left _ (Set.mem_union_right _ ⟨j', rfl⟩)
        cases hj : j.val with
        | zero =>
          have hEq : (fun x : Fin m → MvPolynomial (Fin m) K =>
              aeval x (weightedElemSymm (insert v V) a b j.val)) =
              fun x => aeval x (a v) * aeval x (weightedElemSymm V a b j.val) := by
            funext x
            rw [weightedElemSymm_insert hv, hj]
            simp
          rw [← hj, hEq]
          exact (Synthesis.arith_mul hA_mem (hV_mem j)).mono
            Set.Subset.rfl Set.Subset.rfl (by omega)
        | succ r' =>
          let j' : Fin (k + 1) := ⟨r', by omega⟩
          have hEq : (fun x : Fin m → MvPolynomial (Fin m) K =>
              aeval x (weightedElemSymm (insert v V) a b j.val)) =
              fun x => aeval x (a v) * aeval x (weightedElemSymm V a b j.val) +
                aeval x (b v) * aeval x (weightedElemSymm V a b j'.val) := by
            funext x
            rw [weightedElemSymm_insert hv, hj]
            simp [j']
          rw [← hj, hEq]
          exact (Synthesis.arith_mul hA_mem (hV_mem j)).combine
            (Synthesis.arith_mul hB_mem (hV_mem j'))
            (Synthesis.arith_add (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))
      have hfam' := hfam.mono Set.Subset.rfl Set.Subset.rfl (b := 3 * (k + 1)) (by
        simp [Finset.sum_const, mul_comm])
      exact (hAB.trans hfam').mono Set.Subset.rfl Set.Subset.rfl (by omega)
    refine (hprev.trans hStep).mono Set.Subset.rfl Set.Subset.rfl ?_
    rw [Finset.card_insert_of_notMem hv]
    exact le_of_eq (by ring)

end SharedHelpers

/-! ### Example 4.2 & Theorem 5.1: Vertex Cover on a Graph Family `VC^𝒢 ∈ VFPT_deg` -/

section VertexCoverGraph

variable {K : Type u} [CommSemiring K]

/-- A subset `C` of vertices is a vertex cover of `G` on vertex subset `U` if every edge of `G`
with both endpoints in `U` has at least one endpoint in `C`. -/
@[expose] def IsVertexCoverOn {n : ℕ} (G : SimpleGraph (Fin n)) (U C : Finset (Fin n)) : Prop :=
  ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → u ∈ C ∨ v ∈ C

/-- Vertex cover polynomial restricted to subsets `C ⊆ U` of size `k`. -/
@[expose] noncomputable def vcPolyOn {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (Fin n))
    (k : ℕ) : MvPolynomial (Fin n) K :=
  by
    classical
    exact ∑ C ∈ U.powersetCard k with IsVertexCoverOn G U C, ∏ i ∈ C, X i

/-- Full (unparameterized) vertex cover polynomial `VC_n^𝒢` (Example 4.2 (1)). -/
@[expose] noncomputable def vcGraphFullPoly {n : ℕ} (G : SimpleGraph (Fin n)) :
    MvPolynomial (Fin n) K :=
  by
    classical
    exact ∑ C ∈ Finset.univ.filter (IsVertexCoverOn G Finset.univ), ∏ i ∈ C, X i

end VertexCoverGraph

/-- Parameterized vertex cover family `(VC_{n, k}^𝒢)` for a graph family `𝒢 = (G_n)`
(Example 4.2 (2)). -/
@[expose] noncomputable def vcGraphFamily (K : Type u) [CommSemiring K]
    (G : ∀ n, SimpleGraph (Fin n)) : ParamPolynomialFamily K where
  vars n := n
  poly n k := vcPolyOn (G n) Finset.univ k

section VertexCoverGraph

variable {K : Type u} [CommSemiring K]

/-- `VC^𝒢` is parameterized by the degree: `VC_{n, k}^𝒢 = H_k(VC_n^𝒢)`. -/
theorem vcGraphFamily_isDegreeParameterized (G : ∀ n, SimpleGraph (Fin n)) :
    (vcGraphFamily K G).IsDegreeParameterized := by
  classical
  refine ⟨fun n => vcGraphFullPoly (G n), id, ⟨PolynomiallyBounded.id, ?_⟩, fun n k => ?_⟩
  · refine PolynomiallyBounded.id.mono_of_le fun n => ?_
    change (vcGraphFullPoly (K := K) (G n)).totalDegree ≤ n
    refine totalDegree_finsetSum_le fun C _ => (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i ∈ C, (X i : MvPolynomial (Fin n) K).totalDegree
        ≤ ∑ _i ∈ C, 1 := Finset.sum_le_sum fun i _ => totalDegree_X_le i
      _ = C.card := by simp
      _ ≤ n := by simpa using C.card_le_univ
  · change vcPolyOn (G n) Finset.univ k = (vcGraphFullPoly (G n)).homogeneousComponent k
    unfold vcGraphFullPoly vcPolyOn
    rw [map_sum]
    have hcomp : ∀ C : Finset (Fin n),
        (∏ i ∈ C, (X i : MvPolynomial (Fin n) K)).homogeneousComponent k =
          if C.card = k then ∏ i ∈ C, X i else 0 := fun C =>
      homogeneousComponent_of_isHomogeneous
        (isHomogeneous_prod_deg_one C (fun i => X i) (fun i _ => isHomogeneous_X K i)) k
    simp_rw [hcomp, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext C
    simp [Finset.mem_powersetCard, and_comm]

/-- Bounded-search-tree circuit upper bound for `vcPolyOn G U k`. -/
private theorem computedWithin_vcPolyOn {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∀ k (U : Finset (Fin n)),
      ComputedWithin (vcPolyOn (K := K) G U k)
        (2 ^ k * (n + n * (2 + 3 * (k + 1)) + 2 * n + 8 * (k + 1))) := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro U
    by_cases hedge : ∃ u ∈ U, ∃ v ∈ U, G.Adj u v
    · obtain ⟨u, huU, v, hvU, huv⟩ := hedge
      cases k with
      | zero =>
        have hzero : vcPolyOn (K := K) G U 0 = 0 := by
          unfold vcPolyOn
          refine Finset.sum_eq_zero fun C hC => ?_
          rw [Finset.mem_filter, Finset.mem_powersetCard] at hC
          have hCempty : C = ∅ := Finset.card_eq_zero.mp hC.1.2
          subst hCempty
          rcases hC.2 u huU v hvU huv with h | h <;> simp at h
        rw [hzero, ← map_zero (C : K →+* MvPolynomial (Fin n) K)]
        exact (computedWithin_C 0).mono (by omega)
      | succ k' =>
        let N : Finset (Fin n) := U.filter (G.Adj u)
        have hvN : v ∈ N := Finset.mem_filter.mpr ⟨hvU, huv⟩
        have hNpos : 1 ≤ N.card := Finset.one_le_card.mpr ⟨v, hvN⟩
        have huN : u ∉ N := fun h => G.loopless.irrefl u (Finset.mem_filter.mp h).2
        let U₁ := U.erase u
        let U₂ := U₁ \ N
        have hsplit : vcPolyOn (K := K) G U (k' + 1) =
            X u * vcPolyOn G U₁ k' +
              if hN : N.card ≤ k' + 1 then
                (∏ w ∈ N, X w) * vcPolyOn G U₂ (k' + 1 - N.card)
              else 0 := by
          unfold vcPolyOn
          let S := (U.powersetCard (k' + 1)).filter (IsVertexCoverOn G U)
          rw [← Finset.sum_filter_add_sum_filter_not S (fun C => u ∈ C)]
          congr 1
          · rw [Finset.mul_sum]
            refine (Finset.sum_bij (fun C' _ => insert u C') ?_ ?_ ?_ ?_).symm
            · intro C' hC'
              rw [Finset.mem_filter, Finset.mem_powersetCard] at hC'
              have huC' : u ∉ C' := fun hm => (Finset.mem_erase.mp (hC'.1.1 hm)).1 rfl
              rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard]
              refine ⟨⟨⟨Finset.insert_subset huU (hC'.1.1.trans (Finset.erase_subset u U)),
                by rw [Finset.card_insert_of_notMem huC', hC'.1.2]⟩, ?_⟩,
                Finset.mem_insert_self u C'⟩
              intro a ha b hb hab
              by_cases hau : a = u
              · left; subst hau; exact Finset.mem_insert_self _ _
              · by_cases hbu : b = u
                · right; subst hbu; exact Finset.mem_insert_self _ _
                · rcases hC'.2 a (Finset.mem_erase.mpr ⟨hau, ha⟩)
                    b (Finset.mem_erase.mpr ⟨hbu, hb⟩) hab with h | h
                  · exact Or.inl (Finset.mem_insert_of_mem h)
                  · exact Or.inr (Finset.mem_insert_of_mem h)
            · intro C₁ hC₁ C₂ hC₂ hEq
              have hu₁ : u ∉ C₁ := fun hm =>
                (Finset.mem_erase.mp
                  ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hC₁).1).1 hm)).1 rfl
              have hu₂ : u ∉ C₂ := fun hm =>
                (Finset.mem_erase.mp
                  ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hC₂).1).1 hm)).1 rfl
              simpa [Finset.erase_insert hu₁, Finset.erase_insert hu₂] using
                congrArg (·.erase u) hEq
            · intro C hC
              rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard] at hC
              refine ⟨C.erase u, ?_, Finset.insert_erase hC.2⟩
              rw [Finset.mem_filter, Finset.mem_powersetCard]
              refine ⟨⟨Finset.erase_subset_erase u hC.1.1.1,
                by rw [Finset.card_erase_of_mem hC.2, hC.1.1.2]; omega⟩, ?_⟩
              intro a ha b hb hab
              rcases hC.1.2 a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab
                with h | h
              · exact Or.inl (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1, h⟩)
              · exact Or.inr (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb).1, h⟩)
            · intro C' hC'
              have huC' : u ∉ C' := fun hm =>
                (Finset.mem_erase.mp
                  ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hC').1).1 hm)).1 rfl
              rw [Finset.prod_insert huC']
          · split_ifs with hN
            · rw [Finset.mul_sum]
              refine (Finset.sum_bij (fun C' _ => N ∪ C') ?_ ?_ ?_ ?_).symm
              · intro C' hC'
                rw [Finset.mem_filter, Finset.mem_powersetCard] at hC'
                have hdisj : Disjoint N C' := Finset.disjoint_left.mpr fun w hwN hwC' =>
                  (Finset.mem_sdiff.mp (hC'.1.1 hwC')).2 hwN
                have hNU : N ⊆ U := Finset.filter_subset _ U
                have hC'U : C' ⊆ U :=
                  hC'.1.1.trans (Finset.sdiff_subset.trans (Finset.erase_subset u U))
                rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard]
                refine ⟨⟨⟨Finset.union_subset hNU hC'U, ?_⟩, ?_⟩, ?_⟩
                · rw [Finset.card_union_of_disjoint hdisj, hC'.1.2]; omega
                · intro a ha b hb hab
                  by_cases hau : a = u
                  · subst hau; exact Or.inr (Finset.mem_union_left C'
                      (Finset.mem_filter.mpr ⟨hb, hab⟩))
                  · by_cases hbu : b = u
                    · subst hbu; exact Or.inl (Finset.mem_union_left C'
                        (Finset.mem_filter.mpr ⟨ha, G.symm.symm _ _ hab⟩))
                    · by_cases haN : a ∈ N
                      · exact Or.inl (Finset.mem_union_left C' haN)
                      · by_cases hbN : b ∈ N
                        · exact Or.inr (Finset.mem_union_left C' hbN)
                        · rcases hC'.2 a
                              (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hau, ha⟩, haN⟩)
                              b (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hbu, hb⟩, hbN⟩) hab
                            with h | h
                          · exact Or.inl (Finset.mem_union_right N h)
                          · exact Or.inr (Finset.mem_union_right N h)
                · intro huMem
                  rcases Finset.mem_union.mp huMem with huM | huM
                  · exact huN huM
                  · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hC'.1.1 huM)).1).1 rfl
              · intro C₁ hC₁ C₂ hC₂ hEq
                have hd₁ : Disjoint N C₁ := Finset.disjoint_left.mpr fun w hwN hw =>
                  (Finset.mem_sdiff.mp
                    ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hC₁).1).1 hw)).2 hwN
                have hd₂ : Disjoint N C₂ := Finset.disjoint_left.mpr fun w hwN hw =>
                  (Finset.mem_sdiff.mp
                    ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hC₂).1).1 hw)).2 hwN
                simpa [Finset.union_sdiff_cancel_left hd₁, Finset.union_sdiff_cancel_left hd₂]
                  using congrArg (· \ N) hEq
              · intro C hC
                rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard] at hC
                have hNC : N ⊆ C := fun w hw => by
                  obtain ⟨hwU, huw⟩ := Finset.mem_filter.mp hw
                  rcases hC.1.2 u huU w hwU huw with huM | hwM
                  · exact absurd huM hC.2
                  · exact hwM
                refine ⟨C \ N, ?_, Finset.union_sdiff_of_subset hNC⟩
                rw [Finset.mem_filter, Finset.mem_powersetCard]
                refine ⟨⟨fun w hw => ?_, by rw [Finset.card_sdiff_of_subset hNC, hC.1.1.2]⟩, ?_⟩
                · obtain ⟨hwC, hwN⟩ := Finset.mem_sdiff.mp hw
                  refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨?_, hC.1.1.1 hwC⟩, hwN⟩
                  rintro rfl; exact hC.2 hwC
                · intro a ha b hb hab
                  have haU : a ∈ U := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp ha).1
                  have hbU : b ∈ U := Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hb).1
                  rcases hC.1.2 a haU b hbU hab with h | h
                  · exact Or.inl (Finset.mem_sdiff.mpr ⟨h, (Finset.mem_sdiff.mp ha).2⟩)
                  · exact Or.inr (Finset.mem_sdiff.mpr ⟨h, (Finset.mem_sdiff.mp hb).2⟩)
              · intro C' hC'
                have hdisj : Disjoint N C' := Finset.disjoint_left.mpr fun w hwN hwC' =>
                  (Finset.mem_sdiff.mp
                    ((Finset.mem_powersetCard.mp (Finset.mem_filter.mp hC').1).1 hwC')).2 hwN
                rw [Finset.prod_union hdisj]
            · refine Finset.sum_eq_zero fun C hC => ?_
              rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard] at hC
              have hNC : N ⊆ C := fun w hw => by
                obtain ⟨hwU, huw⟩ := Finset.mem_filter.mp hw
                rcases hC.1.2 u huU w hwU huw with huM | hwM
                · exact absurd huM hC.2
                · exact hwM
              have hle := Finset.card_le_card hNC
              omega
        rw [hsplit]
        have h1 : ComputedWithin (X u * vcPolyOn (K := K) G U₁ k')
            (1 + 2 ^ k' * (n + n * (2 + 3 * (k' + 1)) + 2 * n + 8 * (k' + 1)) + 1) :=
          (computedWithin_X u).mul (ih k' (Nat.lt_succ_self k') U₁)
        have h2 : ComputedWithin
            (if hN : N.card ≤ k' + 1 then
              (∏ w ∈ N, X w) * vcPolyOn (K := K) G U₂ (k' + 1 - N.card)
            else 0)
            ((2 * n + 1) + 2 ^ k' * (n + n * (2 + 3 * (k' + 1)) + 2 * n + 8 * (k' + 1)) + 1) := by
          split_ifs with hN
          · have hprodN : ComputedWithin (∏ w ∈ N, (X w : MvPolynomial (Fin n) K))
                (2 * n + 1) := by
              refine (ComputedWithin.prod N (fun w _ => computedWithin_X w)).mono ?_
              have hNle : N.card ≤ n := by simpa using N.card_le_univ
              omega
            have hrec : ComputedWithin (vcPolyOn (K := K) G U₂ (k' + 1 - N.card))
                (2 ^ k' * (n + n * (2 + 3 * (k' + 1)) + 2 * n + 8 * (k' + 1))) := by
              refine (ih (k' + 1 - N.card) (by omega) U₂).mono ?_
              have hpow : 2 ^ (k' + 1 - N.card) ≤ 2 ^ k' :=
                Nat.pow_le_pow_right (by omega) (by omega)
              have hlin : n + n * (2 + 3 * (k' + 1 - N.card + 1)) + 2 * n +
                    8 * (k' + 1 - N.card + 1) ≤
                  n + n * (2 + 3 * (k' + 1)) + 2 * n + 8 * (k' + 1) := by gcongr <;> omega
              exact Nat.mul_le_mul hpow hlin
            exact hprodN.mul hrec
          · rw [← map_zero (C : K →+* MvPolynomial (Fin n) K)]
            exact (computedWithin_C 0).mono (by omega)
        refine (h1.add h2).mono ?_
        have hpowpos : 1 ≤ 2 ^ k' := Nat.one_le_pow k' 2 (by omega)
        set B := n + n * (2 + 3 * (k' + 1)) + 2 * n + 8 * (k' + 1)
        have hdiff : n + n * (2 + 3 * (k' + 1 + 1)) + 2 * n + 8 * (k' + 1 + 1) =
            B + (3 * n + 8) := by dsimp only [B]; ring
        have hstep : 2 ^ (k' + 1) * (B + (3 * n + 8)) =
            2 ^ k' * B + 2 ^ k' * B + 2 * 2 ^ k' * (3 * n + 8) := by
          rw [pow_succ]; ring
        rw [hdiff, hstep]
        have hextra : 2 * n + 5 ≤ 2 * 2 ^ k' * (3 * n + 8) := by nlinarith
        omega
    · have heq : vcPolyOn (K := K) G U k =
          weightedElemSymm U (fun _ => 1) (fun i => X i) k := by
        unfold vcPolyOn weightedElemSymm
        have hfilt : (U.powersetCard k).filter (IsVertexCoverOn G U) = U.powersetCard k := by
          rw [Finset.filter_eq_self]
          intro C _ u hu v hv huv
          exact absurd ⟨u, hu, v, hv, huv⟩ hedge
        rw [hfilt]
        refine Finset.sum_congr rfl fun C _ => by simp
      rw [heq]
      have hW := computedWithin_weightedElemSymm (K := K) U (fun _ => 1) (fun i => X i) k 1
        (fun _ _ => ⟨Circuit.oneGate (.const 1) Fin.elim0, by simp [Circuit.polynomial], le_rfl⟩)
        (fun i _ => ⟨Circuit.wiring _ (fun _ => i), rfl, by simp⟩) k le_rfl
      refine hW.mono ?_
      have hUle : U.card ≤ n := by simpa using U.card_le_univ
      have hpowpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      have h1 : n + U.card * (2 * 1 + 3 * (k + 1)) + 2 ≤
          n + n * (2 + 3 * (k + 1)) + 2 * n + 8 * (k + 1) := by
        have hmul : U.card * (2 * 1 + 3 * (k + 1)) ≤ n * (2 + 3 * (k + 1)) :=
          Nat.mul_le_mul_right _ hUle
        omega
      exact h1.trans (Nat.le_mul_of_pos_left _ hpowpos)

/-- **Theorem 5.1**: For every family of graphs `𝒢 = (G_n)`, `VC^𝒢 ∈ VFPT_deg`. -/
theorem vcGraphFamily_mem_VFPTDeg (G : ∀ n, SimpleGraph (Fin n)) :
    vcGraphFamily K G ∈ VFPTDeg K := by
  have hdeg := vcGraphFamily_isDegreeParameterized (K := K) G
  refine ⟨?_, hdeg⟩
  rw [mem_VFPT_iff_computedWithin]
  refine ⟨hdeg.isParamPFamily,
    fun n k => 2 ^ k * (n + n * (2 + 3 * (k + 1)) + 2 * n + 8 * (k + 1)), ?_,
    fun n k => computedWithin_vcPolyOn (G n) k Finset.univ⟩
  refine ⟨fun k => 2 ^ k * (11 * (k + 1) + 5), fun n => n + 1,
    PolynomiallyBounded.id.add (PolynomiallyBounded.const 1), fun n k => ?_⟩
  dsimp only
  rw [mul_assoc]
  refine Nat.mul_le_mul_left (2 ^ k) ?_
  nlinarith

end VertexCoverGraph

/-! ### Example 4.3 & Theorem 5.3: General and Sun-Graph Vertex Cover (`VC^s ∈ VFPT`) -/

section VertexCoverGeneral

section VertexCoverGeneralVars

variable {K : Type u} [CommRing K]

/-- Vertex variable `X_i` in `Fin (n + n * n)`. -/
@[expose] noncomputable def vertVar (n : ℕ) (i : Fin n) : MvPolynomial (Fin (n + n * n)) K :=
  X (Fin.castAdd (n * n) i)

/-- Edge variable `E_{i, j}` in `Fin (n + n * n)`. -/
@[expose] noncomputable def edgeVar (n : ℕ) (i j : Fin n) : MvPolynomial (Fin (n + n * n)) K :=
  X (Fin.natAdd n (finProdFinEquiv (i, j)))

/-- Upper-triangular pairs `(i, j)` with `i < j` on `Fin n`. -/
@[expose] def upperPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2

theorem vertVar_eq (n : ℕ) (i : Fin n) :
    vertVar (K := K) n i = X (Fin.castAdd (n * n) i) := rfl

theorem edgeVar_eq (n : ℕ) (i j : Fin n) :
    edgeVar (K := K) n i j = X (Fin.natAdd n (finProdFinEquiv (i, j))) := rfl

@[simp] theorem mem_upperPairs_iff {n : ℕ} {p : Fin n × Fin n} :
    p ∈ upperPairs n ↔ p.1 < p.2 := by
  simp [upperPairs]

end VertexCoverGeneralVars

/-- Example 4.3: general parameterized vertex cover polynomial `VC_{n, k}`. -/
@[expose] noncomputable def vcPoly (K : Type u) [CommRing K] (n k : ℕ) :
    MvPolynomial (Fin (n + n * n)) K :=
  ∑ C ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
    (∏ p ∈ (upperPairs n).filter (fun p => p.1 ∉ C ∧ p.2 ∉ C),
      (1 - edgeVar (K := K) n p.1 p.2)) *
    (∏ i ∈ C, vertVar (K := K) n i)

/-- Example 4.3: the parameterized vertex cover family `(VC_{n, k})`. -/
@[expose] noncomputable def vcFamily (K : Type u) [CommRing K] : ParamPolynomialFamily K where
  vars n := n + n * n
  poly n k := vcPoly K n k

/-- Sun-graph vertex cover polynomial `VC_{n, k}^s` (Section 5, on the sun graph `S_{n, k}` where
edges are `{i, j}` with `i < j` and `i < k`). -/
@[expose] noncomputable def vcSunPoly (K : Type u) [CommRing K] (n k : ℕ) :
    MvPolynomial (Fin (n + n * n)) K :=
  ∑ C ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
    (∏ p ∈ (upperPairs n).filter (fun p => p.1.val < k ∧ p.1 ∉ C ∧ p.2 ∉ C),
      (1 - edgeVar (K := K) n p.1 p.2)) *
    (∏ i ∈ C, vertVar (K := K) n i)

/-- The sun-graph vertex cover family `(VC_{n, k}^s)`. -/
@[expose] noncomputable def vcSunFamily (K : Type u) [CommRing K] : ParamPolynomialFamily K where
  vars n := n + n * n
  poly n k := vcSunPoly K n k

variable {K : Type u} [CommRing K]

/-- Helper: small circuit for `1 - E_{i, j}` using 4 gates (`1`, `-1`, `(-1) * E`, `1 + (-1)*E`). -/
private theorem exists_circuit_one_sub_edgeVar (n : ℕ) (i j : Fin n) :
    ∃ c : Circuit (arithSignature K) (n + n * n) 1,
      c.polynomial 0 = 1 - edgeVar (K := K) n i j ∧ c.size ≤ 4 := by
  let idx := Fin.natAdd n (finProdFinEquiv (i, j))
  have h1 : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin (n + n * n)) K))
      (inputs (n + n * n)) {fun _ => (1 : MvPolynomial (Fin (n + n * n)) K)} 1 := by
    simpa only [map_one] using Synthesis.arith_const (R := MvPolynomial (Fin (n + n * n)) K)
      (constant := C) (1 : K)
  have hm1 : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin (n + n * n)) K))
      (inputs (n + n * n)) {fun _ => (-1 : MvPolynomial (Fin (n + n * n)) K)} 1 := by
    simpa only [map_neg, map_one] using Synthesis.arith_const
      (R := MvPolynomial (Fin (n + n * n)) K) (constant := C) (-1 : K)
  have hneg : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin (n + n * n)) K))
      (inputs (n + n * n)) {fun x => (-1 : MvPolynomial (Fin (n + n * n)) K) * x idx} 2 :=
    hm1.combine (Synthesis.of_mem ⟨idx, rfl⟩)
      (Synthesis.arith_mul (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))
  have hsub : Synthesis (arithInterpretationWith K (C : K → MvPolynomial (Fin (n + n * n)) K))
      (inputs (n + n * n))
      {fun x => (1 : MvPolynomial (Fin (n + n * n)) K) + (-1) * x idx} 4 :=
    h1.combine hneg (Synthesis.arith_add (Set.mem_insert _ _) (Set.mem_insert_of_mem _ rfl))
  obtain ⟨c, hc, hs⟩ := hsub.exists_circuit_polynomial
  refine ⟨c, ?_, hs⟩
  rw [hc, edgeVar]
  ring

/-- Helper: circuit for a product of `1 - E_{i, j}` over a finset of indices `S`. -/
private theorem exists_circuit_prod_one_sub_edgeVar {n : ℕ} (S : Finset (Fin n × Fin n)) :
    ∃ c : Circuit (arithSignature K) (n + n * n) 1,
      c.polynomial 0 = ∏ p ∈ S, (1 - edgeVar (K := K) n p.1 p.2) ∧
      c.size ≤ 5 * S.card + 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨Circuit.oneGate (.const 1) Fin.elim0, by simp [Circuit.polynomial], by simp⟩
  | @insert p S hp ih =>
    obtain ⟨c₁, hc₁, hs₁⟩ := exists_circuit_one_sub_edgeVar (K := K) n p.1 p.2
    obtain ⟨c₂, hc₂, hs₂⟩ := ih
    let pairC : Circuit (arithSignature K) (n + n * n) 2 := Circuit.pi ![c₁, c₂]
    let mulC : Circuit (arithSignature K) (n + n * n) 1 :=
      (Circuit.oneGate (σ := arithSignature K) .mul id).comp pairC
    refine ⟨mulC, ?_, ?_⟩
    · rw [show mulC.polynomial 0 = aeval (fun i : Fin 2 => (![c₁, c₂] i).polynomial 0)
          ((Circuit.oneGate (σ := arithSignature K) .mul id).polynomial 0) from
          polynomial_comp_pi _ _ 0]
      simp only [Circuit.polynomial, Circuit.eval_oneGate, arithInterpretationWith,
        id_eq, map_mul, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [Finset.prod_insert hp]
      simpa [Circuit.polynomial] using congrArg₂ (· * ·) hc₁ hc₂
    · simp only [mulC, pairC, Circuit.size_comp, Circuit.size_oneGate, Circuit.size_pi,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Finset.card_insert_of_notMem hp]
      omega

/-- **Theorem 5.3**: The sun-graph vertex cover family `VC^s` belongs to `VFPT`. -/
theorem vcSunFamily_mem_VFPT : vcSunFamily K ∈ VFPT K := by
  classical
  rw [mem_VFPT_iff_computedWithin]
  have hParam : (vcSunFamily K).IsParamPFamily := by
    refine ⟨PolynomiallyBounded.id.add (PolynomiallyBounded.id.mul PolynomiallyBounded.id),
      fun m => m * m + m,
      (PolynomiallyBounded.id.mul PolynomiallyBounded.id).add PolynomiallyBounded.id,
      fun n k => ?_⟩
    change (vcSunPoly K n k).totalDegree ≤ (n + k) * (n + k) + (n + k)
    refine totalDegree_finsetSum_le fun S _ => (totalDegree_mul _ _).trans ?_
    have h1 : (∏ p ∈ (upperPairs n).filter (fun p => p.1.val < k ∧ p.1 ∉ S ∧ p.2 ∉ S),
        (1 - edgeVar (K := K) n p.1 p.2)).totalDegree ≤ n * n := by
      refine (totalDegree_finsetProd _ _).trans ?_
      have hfac : ∀ p : Fin n × Fin n,
          (1 - edgeVar (K := K) n p.1 p.2).totalDegree ≤ 1 := fun p => by
        rw [sub_eq_add_neg]
        refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
        rw [show (-edgeVar (K := K) n p.1 p.2) =
            MvPolynomial.C (-1 : K) * edgeVar (K := K) n p.1 p.2 by simp]
        refine (totalDegree_mul _ _).trans ?_
        have hx := totalDegree_X_le (R := K) (Fin.natAdd n (finProdFinEquiv (p.1, p.2)))
        rw [totalDegree_C]
        exact (Nat.zero_add _).le.trans hx
      let Efilt := (upperPairs n).filter (fun p => p.1.val < k ∧ p.1 ∉ S ∧ p.2 ∉ S)
      calc ∑ p ∈ Efilt, (1 - edgeVar (K := K) n p.1 p.2).totalDegree
          ≤ ∑ _p ∈ Efilt, 1 := Finset.sum_le_sum fun p _ => hfac p
        _ = Efilt.card := by simp
        _ ≤ (Finset.univ : Finset (Fin n × Fin n)).card := Finset.card_le_univ Efilt
        _ = n * n := by simp
    have h2 : (∏ i ∈ S, vertVar (K := K) n i).totalDegree ≤ n := by
      refine (totalDegree_finsetProd _ _).trans ?_
      calc ∑ i ∈ S, (vertVar (K := K) n i).totalDegree
          ≤ ∑ _i ∈ S, 1 := Finset.sum_le_sum fun i _ => totalDegree_X_le _
        _ = S.card := by simp
        _ ≤ n := by simpa using S.card_le_univ
    have hle : n * n + n ≤ (n + k) * (n + k) + (n + k) := by nlinarith
    omega
  let bound : ℕ → ℕ → ℕ := fun n k =>
    2 ^ k * (((n + n * n) + (5 * (k * k) + 1) + (2 * k + 1)) +
      ((n + n * n) + n * (2 * (5 * k + 1) + 3 * (k + 1)) + 2) + 4) + 1
  have hBound : FptBounded bound := by
    refine ⟨fun k => 2 ^ k * (5 * k * k + 18 * k + 24) + 1,
      fun n => n * n + n + 1,
      ((PolynomiallyBounded.id.mul PolynomiallyBounded.id).add PolynomiallyBounded.id).add
        (PolynomiallyBounded.const 1),
      fun n k => ?_⟩
    simp only [bound]
    have hinner : ((n + n * n) + (5 * (k * k) + 1) + (2 * k + 1)) +
        ((n + n * n) + n * (2 * (5 * k + 1) + 3 * (k + 1)) + 2) + 4 ≤
        (5 * k * k + 18 * k + 24) * (n * n + n + 1) := by nlinarith
    have hmul := Nat.mul_le_mul_left (2 ^ k) hinner
    calc 2 ^ k * (((n + n * n) + (5 * (k * k) + 1) + (2 * k + 1)) +
            ((n + n * n) + n * (2 * (5 * k + 1) + 3 * (k + 1)) + 2) + 4) + 1
        ≤ 2 ^ k * ((5 * k * k + 18 * k + 24) * (n * n + n + 1)) + 1 := Nat.add_le_add_right hmul 1
      _ = 2 ^ k * (5 * k * k + 18 * k + 24) * (n * n + n + 1) + 1 := by ring
      _ ≤ (2 ^ k * (5 * k * k + 18 * k + 24) + 1) * (n * n + n + 1) := by nlinarith
  refine ⟨hParam, bound, hBound, fun n k => ?_⟩
  let core : Finset (Fin n) := Finset.univ.filter fun i => i.val < k
  let tail : Finset (Fin n) := Finset.univ.filter fun i => k ≤ i.val
  have hdisjCT : Disjoint core tail := Finset.disjoint_left.mpr fun i hi1 hi2 => by
    have := (Finset.mem_filter.mp hi1).2
    have := (Finset.mem_filter.mp hi2).2
    omega
  have hunionCT : core ∪ tail = Finset.univ := by
    ext i
    simp [core, tail, lt_or_ge]
  have hcoreCard : core.card ≤ k := by
    have hinj : Set.InjOn (fun i : Fin n => i.val) (core : Set (Fin n)) :=
      fun _ _ _ _ h => Fin.ext h
    rw [← Finset.card_image_of_injOn hinj]
    have hsub : core.image (fun i : Fin n => i.val) ⊆ Finset.range k := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    exact (Finset.card_le_card hsub).trans (by simp)
  have hdecomp : vcSunPoly K n k =
      ∑ A ∈ core.powerset,
        ((∏ p ∈ (upperPairs n).filter (fun p => p.1.val < k ∧ p.2.val < k ∧ p.1 ∉ A ∧ p.2 ∉ A),
            (1 - edgeVar (K := K) n p.1 p.2)) *
          (∏ i ∈ A, vertVar (K := K) n i)) *
        weightedElemSymm tail
          (fun j => ∏ i ∈ core \ A, (1 - edgeVar (K := K) n i j))
          (fun j => vertVar (K := K) n j)
          (k - A.card) := by
    unfold vcSunPoly weightedElemSymm
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun C => C ∩ core) (t := core.powerset)
      (fun C _ => Finset.mem_powerset.mpr Finset.inter_subset_right)]
    refine Finset.sum_congr rfl fun A hA => ?_
    have hAsub : A ⊆ core := Finset.mem_powerset.mp hA
    have hAcard : A.card ≤ k := (Finset.card_le_card hAsub).trans hcoreCard
    rw [Finset.mul_sum]
    refine (Finset.sum_bij (fun B _ => A ∪ B) ?_ ?_ ?_ ?_).symm
    · intro B hB
      rw [Finset.mem_powersetCard] at hB
      have hAB : Disjoint A B := Disjoint.mono hAsub hB.1 hdisjCT
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_union_of_disjoint hAB, hB.2]; omega⟩, ?_⟩
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hxA | hxB, hxC⟩
        · exact hxA
        · exact absurd hxC (Finset.disjoint_right.mp hdisjCT (hB.1 hxB))
      · intro hxA; exact ⟨Or.inl hxA, hAsub hxA⟩
    · intro B₁ hB₁ B₂ hB₂ hEq
      have hd₁ : Disjoint A B₁ := Disjoint.mono hAsub (Finset.mem_powersetCard.mp hB₁).1 hdisjCT
      have hd₂ : Disjoint A B₂ := Disjoint.mono hAsub (Finset.mem_powersetCard.mp hB₂).1 hdisjCT
      simpa [Finset.union_sdiff_cancel_left hd₁, Finset.union_sdiff_cancel_left hd₂]
        using congrArg (· \ A) hEq
    · intro C hC
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hC
      have hAC : A ⊆ C := by rw [← hC.2]; exact Finset.inter_subset_left
      refine ⟨C \ A, ?_, Finset.union_sdiff_of_subset hAC⟩
      rw [Finset.mem_powersetCard]
      refine ⟨fun x hx => ?_, by rw [Finset.card_sdiff_of_subset hAC, hC.1.2]⟩
      obtain ⟨hxC, hxA⟩ := Finset.mem_sdiff.mp hx
      have hxCT : x ∈ core ∪ tail := by rw [hunionCT]; exact Finset.mem_univ x
      rcases Finset.mem_union.mp hxCT with hxCore | hxTail
      · exact absurd (by rw [← hC.2]; exact Finset.mem_inter.mpr ⟨hxC, hxCore⟩) hxA
      · exact hxTail
    · intro B hB
      rw [Finset.mem_powersetCard] at hB
      have hAB : Disjoint A B := Disjoint.mono hAsub hB.1 hdisjCT
      let Eall := (upperPairs n).filter
        (fun p => p.1.val < k ∧ p.1 ∉ A ∪ B ∧ p.2 ∉ A ∪ B)
      let E₁ := (upperPairs n).filter
        (fun p => p.1.val < k ∧ p.2.val < k ∧ p.1 ∉ A ∧ p.2 ∉ A)
      let E₂ := (upperPairs n).filter
        (fun p => p.1.val < k ∧ k ≤ p.2.val ∧ p.1 ∉ A ∧ p.2 ∉ B)
      have hEpart : Eall = E₁ ∪ E₂ := by
        ext p
        simp only [Eall, E₁, E₂, Finset.mem_union, Finset.mem_filter, Finset.mem_union, not_or]
        constructor
        · rintro ⟨hp, hp1, ⟨hp1A, _⟩, ⟨hp2A, hp2B⟩⟩
          by_cases hp2 : p.2.val < k
          · exact Or.inl ⟨hp, hp1, hp2, hp1A, hp2A⟩
          · exact Or.inr ⟨hp, hp1, by omega, hp1A, hp2B⟩
        · rintro (⟨hp, hp1, hp2, hp1A, hp2A⟩ | ⟨hp, hp1, hp2, hp1A, hp2B⟩)
          · refine ⟨hp, hp1, ⟨hp1A, fun h => ?_⟩, ⟨hp2A, fun h => ?_⟩⟩
            · have := (Finset.mem_filter.mp (hB.1 h)).2; omega
            · have := (Finset.mem_filter.mp (hB.1 h)).2; omega
          · refine ⟨hp, hp1, ⟨hp1A, fun h => ?_⟩, ⟨fun h => ?_, hp2B⟩⟩
            · have := (Finset.mem_filter.mp (hB.1 h)).2; omega
            · have := (Finset.mem_filter.mp (hAsub h)).2; omega
      have hEdisj : Disjoint E₁ E₂ := Finset.disjoint_left.mpr fun p h1 h2 => by
        have := (Finset.mem_filter.mp h1).2.2.1
        have := (Finset.mem_filter.mp h2).2.2.1
        omega
      have hE₂prod : ∏ p ∈ E₂, (1 - edgeVar (K := K) n p.1 p.2) =
          ∏ j ∈ tail \ B, ∏ i ∈ core \ A, (1 - edgeVar (K := K) n i j) := by
        rw [← Finset.prod_product']
        refine Finset.prod_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [E₂, Finset.mem_filter, upperPairs] at hp
          simp only [Finset.mem_product, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
            true_and, tail, core]
          exact ⟨⟨hp.2.2.1, hp.2.2.2.2⟩, ⟨hp.2.1, hp.2.2.2.1⟩⟩
        · intro p₁ _ p₂ _ h
          exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro q hq
          simp only [Finset.mem_product, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ,
            true_and, tail, core] at hq
          refine ⟨(q.2, q.1), ?_, rfl⟩
          simp only [E₂, upperPairs, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨Fin.lt_def.mpr (by omega), hq.2.1, hq.1.1, hq.2.2, hq.1.2⟩
        · intro _ _; rfl
      rw [show (∏ p ∈ Eall, (1 - edgeVar (K := K) n p.1 p.2)) =
          (∏ p ∈ E₁, (1 - edgeVar (K := K) n p.1 p.2)) *
            (∏ p ∈ E₂, (1 - edgeVar (K := K) n p.1 p.2)) from by
            rw [hEpart, Finset.prod_union hEdisj],
        hE₂prod, Finset.prod_union hAB]
      ring
  change ComputedWithin (vcSunPoly K n k) (bound n k)
  rw [hdecomp]
  let termBound : ℕ :=
    ((n + n * n) + (5 * (k * k) + 1) + (2 * k + 1)) +
      ((n + n * n) + n * (2 * (5 * k + 1) + 3 * (k + 1)) + 2) + 3
  refine (ComputedWithin.sum core.powerset (s := termBound) fun A hA => ?_).mono ?_
  · have hAsub : A ⊆ core := Finset.mem_powerset.mp hA
    let E₁ := (upperPairs n).filter
      (fun p => p.1.val < k ∧ p.2.val < k ∧ p.1 ∉ A ∧ p.2 ∉ A)
    have hE₁card : E₁.card ≤ k * k := by
      have hsub : E₁ ⊆ core ×ˢ core := fun p hp => by
        simp only [E₁, Finset.mem_filter] at hp
        simp only [Finset.mem_product, core, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hp.2.1, hp.2.2.1⟩
      exact (Finset.card_le_card hsub).trans (by
        rw [Finset.card_product]
        exact Nat.mul_le_mul hcoreCard hcoreCard)
    obtain ⟨cE₁, hcE₁, hsE₁⟩ := exists_circuit_prod_one_sub_edgeVar (K := K) E₁
    have hCW_E₁ : ComputedWithin (∏ p ∈ E₁, (1 - edgeVar (K := K) n p.1 p.2))
        ((n + n * n) + (5 * (k * k) + 1)) :=
      ⟨n + n * n, id, cE₁, by omega, by rw [rename_id, AlgHom.id_apply, hcE₁]⟩
    have hCW_A : ComputedWithin (∏ i ∈ A, vertVar (K := K) n i) (2 * k + 1) := by
      refine (ComputedWithin.prod A (fun i _ => computedWithin_X _)).mono ?_
      have := (Finset.card_le_card hAsub).trans hcoreCard
      omega
    have hCW_W : ComputedWithin
        (weightedElemSymm tail
          (fun j => ∏ i ∈ core \ A, (1 - edgeVar (K := K) n i j))
          (fun j => vertVar (K := K) n j)
          (k - A.card))
        ((n + n * n) + n * (2 * (5 * k + 1) + 3 * (k + 1)) + 2) := by
      refine (computedWithin_weightedElemSymm (K := K) tail
        (fun j => ∏ i ∈ core \ A, (1 - edgeVar (K := K) n i j))
        (fun j => vertVar (K := K) n j)
        k (5 * k + 1)
        (fun j _ => by
          obtain ⟨cj, hcj, hsj⟩ := exists_circuit_prod_one_sub_edgeVar (K := K)
            ((core \ A).image fun i => (i, j))
          refine ⟨cj, ?_, ?_⟩
          · rw [hcj, Finset.prod_image (fun i₁ _ i₂ _ h => congrArg Prod.fst h)]
          · have hcard : ((core \ A).image fun i => (i, j)).card ≤ k :=
              Finset.card_image_le.trans
                ((Finset.card_le_card Finset.sdiff_subset).trans hcoreCard)
            omega)
        (fun j _ => ⟨Circuit.wiring _ (fun _ => Fin.castAdd (n * n) j), rfl, by simp⟩)
        (k - A.card) (Nat.sub_le k A.card)).mono ?_
      have htail : tail.card ≤ n := by simpa using tail.card_le_univ
      gcongr
    exact ((hCW_E₁.mul hCW_A).mul hCW_W).mono (by dsimp only [termBound]; omega)
  · simp only [Finset.card_powerset, bound, termBound]
    have hpow : 2 ^ core.card ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hcoreCard
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hpow) 1

end VertexCoverGeneral

end Papers.lipics_ipec_2019_3

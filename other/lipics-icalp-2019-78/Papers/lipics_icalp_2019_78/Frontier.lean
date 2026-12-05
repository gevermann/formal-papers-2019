module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kumar, Rafael Oliveira, and
   Ramprasad Saptharishi, "Towards Optimal Depth Reductions for Syntactically Multilinear
   Circuits", lipics-icalp-2019-78, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2019.78. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.lipics_icalp_2019_78.ParseTree
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Frontier Edges and Gate-Quotient Decompositions (Sections 3–4, Appendix A)

This module formalizes Section 3 (Definition 18: frontier edges $\mathcal{F}_m^\times$,
$\mathcal{F}_m^+$, $\mathcal{F}_{m, v}^\times$, $\mathcal{F}_{m, v}^+$) and Section 4 /
Appendix A (Lemma 19: equations (1) and (2)) of Kumar, Oliveira, and Saptharishi,
*Towards Optimal Depth Reductions for Syntactically Multilinear Circuits*
(`lipics-icalp-2019-78`, DOI: `10.4230/LIPIcs.ICALP.2019.78`).

## Main definitions

* `Papers.lipics_icalp_2019_78.gateChild`: uniform child-wire accessor for binary gates.
* `Papers.lipics_icalp_2019_78.mulFrontier`, `Papers.lipics_icalp_2019_78.addFrontier`:
  the $m$-frontier edge sets $\mathcal{F}_m^\times$ and $\mathcal{F}_m^+$ (Definition 18).
* `Papers.lipics_icalp_2019_78.mulQuotientFrontier`,
  `Papers.lipics_icalp_2019_78.addQuotientFrontier`: the $m$-frontier edge sets
  $\mathcal{F}_{m, v}^\times$ and $\mathcal{F}_{m, v}^+$ relative to `v` (Definition 18).

## Main results

* `Papers.lipics_icalp_2019_78.frontier_decomp_wire`: Lemma 19, equation (1) (for `2 ≤ m` and
  `m ≤ varNorm (wireVar p u)`).
* `Papers.lipics_icalp_2019_78.frontier_decomp_quotient`: Lemma 19, equation (2) (for `1 ≤ m`
  and `m ≤ varNorm (quotientVar p u v)`).
* `Papers.lipics_icalp_2019_78.frontier_decomp_wire_reachable`,
  `Papers.lipics_icalp_2019_78.frontier_decomp_quotient_reachable`: reachable-filtered versions
  used in the circuit-balancing construction (Theorem 20).
-/

public section

namespace Papers.lipics_icalp_2019_78

open Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

universe u

variable {K : Type u} {n g : ℕ}

/-! ### Child accessors for binary gates -/

/-- Child `b : Fin 2` of a binary gate `k` (`0` = left child, `1` = right child); defaults to
`.gate k` on constant gates. -/
def gateChild (p : Program (arithSignature K) n g) (k : Fin g) (b : Fin 2) : Wire n g :=
  match p.lines k with
  | ⟨.add, ws⟩ => ws b
  | ⟨.mul, ws⟩ => ws b
  | ⟨.const _, _⟩ => .gate k

/-- Left child of an addition gate `p.lines k = ⟨.add, ![w₁, w₂]⟩` is `w₁`. -/
theorem gateChild_add_zero {p : Program (arithSignature K) n g} {k : Fin g}
    {w₁ w₂ : Wire n g} (h : p.lines k = ⟨.add, ![w₁, w₂]⟩) :
    gateChild p k 0 = w₁ := by
  simp [gateChild, h]

/-- Right child of an addition gate `p.lines k = ⟨.add, ![w₁, w₂]⟩` is `w₂`. -/
theorem gateChild_add_one {p : Program (arithSignature K) n g} {k : Fin g}
    {w₁ w₂ : Wire n g} (h : p.lines k = ⟨.add, ![w₁, w₂]⟩) :
    gateChild p k 1 = w₂ := by
  simp [gateChild, h]

/-- Left child of a multiplication gate `p.lines k = ⟨.mul, ![w₁, w₂]⟩` is `w₁`. -/
theorem gateChild_mul_zero {p : Program (arithSignature K) n g} {k : Fin g}
    {w₁ w₂ : Wire n g} (h : p.lines k = ⟨.mul, ![w₁, w₂]⟩) :
    gateChild p k 0 = w₁ := by
  simp [gateChild, h]

/-- Right child of a multiplication gate `p.lines k = ⟨.mul, ![w₁, w₂]⟩` is `w₂`. -/
theorem gateChild_mul_one {p : Program (arithSignature K) n g} {k : Fin g}
    {w₁ w₂ : Wire n g} (h : p.lines k = ⟨.mul, ![w₁, w₂]⟩) :
    gateChild p k 1 = w₂ := by
  simp [gateChild, h]

/-! ### Definition 18: Frontier edges -/

/-- **Definition 18 ($\mathcal{F}_m^\times$)**: multiplication gates `k` with `|Var(k)| ≥ m` and
right child `|Var(k_R)| < m`. -/
noncomputable def mulFrontier (p : Program (arithSignature K) n g) (m : ℕ) : Finset (Fin g) := by
  classical
  exact Finset.univ.filter fun k =>
    (p.lines k).op = .mul ∧ m ≤ varNorm (wireVar p (.gate k)) ∧
      varNorm (wireVar p (gateChild p k 1)) < m

/-- **Definition 18 ($\mathcal{F}_m^+$)**: addition-gate edges `(k, b)` with `|Var(k)| ≥ m` and
child `|Var(k_b)| < m`. -/
noncomputable def addFrontier (p : Program (arithSignature K) n g) (m : ℕ) :
    Finset (Fin g × Fin 2) := by
  classical
  exact Finset.univ.filter fun kb =>
    (p.lines kb.1).op = .add ∧ m ≤ varNorm (wireVar p (.gate kb.1)) ∧
      varNorm (wireVar p (gateChild p kb.1 kb.2)) < m

/-- **Definition 18 ($\mathcal{F}_{m, v}^\times$)**: multiplication gates `k` with
`|Var(k : v)| ≥ m` and right child `|Var(k_R : v)| < m`. -/
noncomputable def mulQuotientFrontier (p : Program (arithSignature K) n g) (m : ℕ)
    (v : Wire n g) : Finset (Fin g) := by
  classical
  exact Finset.univ.filter fun k =>
    (p.lines k).op = .mul ∧ m ≤ varNorm (quotientVar p (.gate k) v) ∧
      varNorm (quotientVar p (gateChild p k 1) v) < m

/-- **Definition 18 ($\mathcal{F}_{m, v}^+$)**: addition-gate edges `(k, b)` with
`|Var(k : v)| ≥ m` and child `|Var(k_b : v)| < m`. -/
noncomputable def addQuotientFrontier (p : Program (arithSignature K) n g) (m : ℕ)
    (v : Wire n g) : Finset (Fin g × Fin 2) := by
  classical
  exact Finset.univ.filter fun kb =>
    (p.lines kb.1).op = .add ∧ m ≤ varNorm (quotientVar p (.gate kb.1) v) ∧
      varNorm (quotientVar p (gateChild p kb.1 kb.2) v) < m

/-- Membership characterization for `mulFrontier`. -/
theorem mem_mulFrontier {p : Program (arithSignature K) n g} {m : ℕ} {k : Fin g} :
    k ∈ mulFrontier p m ↔
      (p.lines k).op = .mul ∧ m ≤ varNorm (wireVar p (.gate k)) ∧
        varNorm (wireVar p (gateChild p k 1)) < m := by
  classical
  simp [mulFrontier]

/-- Membership characterization for `addFrontier`. -/
theorem mem_addFrontier {p : Program (arithSignature K) n g} {m : ℕ} {kb : Fin g × Fin 2} :
    kb ∈ addFrontier p m ↔
      (p.lines kb.1).op = .add ∧ m ≤ varNorm (wireVar p (.gate kb.1)) ∧
        varNorm (wireVar p (gateChild p kb.1 kb.2)) < m := by
  classical
  simp [addFrontier]

/-- Membership characterization for `mulQuotientFrontier`. -/
theorem mem_mulQuotientFrontier {p : Program (arithSignature K) n g} {m : ℕ} {v : Wire n g}
    {k : Fin g} :
    k ∈ mulQuotientFrontier p m v ↔
      (p.lines k).op = .mul ∧ m ≤ varNorm (quotientVar p (.gate k) v) ∧
        varNorm (quotientVar p (gateChild p k 1) v) < m := by
  classical
  simp [mulQuotientFrontier]

/-- Membership characterization for `addQuotientFrontier`. -/
theorem mem_addQuotientFrontier {p : Program (arithSignature K) n g} {m : ℕ} {v : Wire n g}
    {kb : Fin g × Fin 2} :
    kb ∈ addQuotientFrontier p m v ↔
      (p.lines kb.1).op = .add ∧ m ≤ varNorm (quotientVar p (.gate kb.1) v) ∧
        varNorm (quotientVar p (gateChild p kb.1 kb.2) v) < m := by
  classical
  simp [addQuotientFrontier]

/-- Size bound on `mulFrontier`. -/
theorem card_mulFrontier_le (p : Program (arithSignature K) n g) (m : ℕ) :
    (mulFrontier p m).card ≤ g := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Size bound on `addFrontier`. -/
theorem card_addFrontier_le (p : Program (arithSignature K) n g) (m : ℕ) :
    (addFrontier p m).card ≤ 2 * g := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (by simp [Nat.mul_comm])

/-- Size bound on `mulQuotientFrontier`. -/
theorem card_mulQuotientFrontier_le (p : Program (arithSignature K) n g) (m : ℕ) (v : Wire n g) :
    (mulQuotientFrontier p m v).card ≤ g := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Size bound on `addQuotientFrontier`. -/
theorem card_addQuotientFrontier_le (p : Program (arithSignature K) n g) (m : ℕ) (v : Wire n g) :
    (addQuotientFrontier p m v).card ≤ 2 * g := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (by simp [Nat.mul_comm])

/-! ### Helper vanishing lemmas for gate quotients -/

/-- If `|Var(u)| < |Var(w)|`, then `w` is not right-reachable from `u` and `[u : w] = 0`. -/
theorem gateQuotient_eq_zero_of_varNorm_lt [CommSemiring K] (p : Program (arithSignature K) n g)
    {u w : Wire n g} (h : varNorm (wireVar p u) < varNorm (wireVar p w)) :
    gateQuotient p u w = 0 := by
  refine gateQuotient_eq_zero_of_not_rightReachable p fun hreach => ?_
  have hle := varNorm_mono (wireVar_le_of_rightReachable p hreach)
  omega

/-- If `|Var(u : v)| < |Var(w : v)|`, then `w` is not right-reachable from `u` and `[u : w] = 0`. -/
theorem gateQuotient_eq_zero_of_quotientVarNorm_lt [CommSemiring K]
    (p : Program (arithSignature K) n g) {u w v : Wire n g}
    (h : varNorm (quotientVar p u v) < varNorm (quotientVar p w v)) :
    gateQuotient p u w = 0 := by
  refine gateQuotient_eq_zero_of_not_rightReachable p fun hreach => ?_
  have hle := varNorm_mono (quotientVar_le_of_rightReachable p (v := v) hreach)
  omega

/-- For any child `w` of gate `k`, `[w : gate k] = 0` (acyclicity). -/
theorem gateQuotient_child_self_eq_zero [CommSemiring K] (p : Program (arithSignature K) n g)
    (k : Fin g) {w : Wire n g} (hlt : wireRank w < wireRank (Wire.gate (inputCount := n) k)) :
    gateQuotient p w (.gate k) = 0 :=
  gateQuotient_eq_zero_of_not_rightReachable p (not_rightReachable_of_wireRank_lt p hlt)

/-- Summing a function over the `jb.1 = k` slice of a subset `S ⊆ Fin g × Fin 2` equals the
filtered sum over `b : Fin 2`. -/
private theorem sum_filter_fst_eq {M : Type*} [AddCommMonoid M] (S : Finset (Fin g × Fin 2))
    (k : Fin g) (f : Fin g × Fin 2 → M) :
    ∑ jb ∈ S.filter (fun jb => jb.1 = k), f jb =
      (if (k, (0 : Fin 2)) ∈ S then f (k, 0) else 0) +
        (if (k, (1 : Fin 2)) ∈ S then f (k, 1) else 0) := by
  classical
  have hEq : S.filter (fun jb => jb.1 = k) =
      (Finset.univ.filter fun b : Fin 2 => (k, b) ∈ S).map
        ⟨fun b => (k, b), fun b₁ b₂ h => (Prod.mk.inj h).2⟩ := by
    ext ⟨j, b⟩
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hmem, rfl⟩
      exact ⟨b, hmem, rfl⟩
    · rintro ⟨b', hmem, hpair⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      exact ⟨hmem, rfl⟩
  rw [hEq, Finset.sum_map, Finset.sum_filter, Fin.sum_univ_two]
  rfl

/-! ### Lemma 19: Frontier decompositions (equations (1) and (2)) -/

/-- **Lemma 19, equation (1)**: for every wire `u` with `2 ≤ m ≤ |Var(u)|`,
`[u] = ∑_{k ∈ F_m^×} [u : k] [k_L] [k_R] + ∑_{(k,b) ∈ F_m^+} [u : k] [k_b]`. -/
theorem frontier_decomp_wire [CommSemiring K] (p : Program (arithSignature K) n g)
    {m : ℕ} (hm : 2 ≤ m) {u : Wire n g} (hu : m ≤ varNorm (wireVar p u)) :
    wirePoly p u =
      (∑ k ∈ mulFrontier p m,
        gateQuotient p u (.gate k) * wirePoly p (gateChild p k 0) *
          wirePoly p (gateChild p k 1)) +
      (∑ kb ∈ addFrontier p m,
        gateQuotient p u (.gate kb.1) * wirePoly p (gateChild p kb.1 kb.2)) := by
  classical
  have haux : ∀ r : ℕ, ∀ u : Wire n g, wireRank u = r → m ≤ varNorm (wireVar p u) →
      wirePoly p u =
        (∑ k ∈ mulFrontier p m,
          gateQuotient p u (.gate k) * wirePoly p (gateChild p k 0) *
            wirePoly p (gateChild p k 1)) +
        (∑ kb ∈ addFrontier p m,
          gateQuotient p u (.gate kb.1) * wirePoly p (gateChild p kb.1 kb.2)) := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro u hr hu
      cases u with
      | input i =>
        rw [wireVar_input, varNorm_single_one] at hu
        omega
      | gate k =>
        cases hop : (p.lines k).op with
        | const c =>
          rw [wireVar_const p k c hop, varNorm_zero] at hu
          omega
        | mul =>
          obtain ⟨w₁, w₂, hline⟩ := line_eq_mul_vec hop
          have hlt := wireRank_lt_of_line_mul p k hline
          by_cases hw₂ : m ≤ varNorm (wireVar p w₂)
          · have hk_not_mul : ∀ j ∈ mulFrontier p m, k ≠ j := by
              intro j hj heq
              subst heq
              have hlt₂ := (mem_mulFrontier.mp hj).2.2
              rw [gateChild_mul_one hline] at hlt₂
              omega
            have hk_not_add : ∀ jb ∈ addFrontier p m, k ≠ jb.1 := by
              intro jb hjb heq
              have hadd := (mem_addFrontier.mp hjb).1
              rw [← heq, hop] at hadd; cases hadd
            rw [wirePoly_mul p k w₁ w₂ hline, ih _ (hr ▸ hlt.2) w₂ rfl hw₂, mul_add,
              Finset.mul_sum, Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun j hj => ?_
              rw [gateQuotient_mul_of_ne p k (.gate j) w₁ w₂
                (fun h => hk_not_mul j hj (Wire.gate.inj h)) hline]
              ring
            · refine Finset.sum_congr rfl fun jb hjb => ?_
              rw [gateQuotient_mul_of_ne p k (.gate jb.1) w₁ w₂
                (fun h => hk_not_add jb hjb (Wire.gate.inj h)) hline]
              ring
          · push Not at hw₂
            have hk_mem : k ∈ mulFrontier p m :=
              mem_mulFrontier.mpr ⟨hop, hu, by rwa [gateChild_mul_one hline]⟩
            have hmul_sum :
                ∑ j ∈ mulFrontier p m,
                  gateQuotient p (.gate k) (.gate j) * wirePoly p (gateChild p j 0) *
                    wirePoly p (gateChild p j 1) =
                wirePoly p w₁ * wirePoly p w₂ := by
              rw [Finset.sum_eq_single k]
              · simp [gateChild_mul_zero hline, gateChild_mul_one hline]
              · intro j hj hne
                have hjge := (mem_mulFrontier.mp hj).2.1
                rw [gateQuotient_mul_of_ne p k (.gate j) w₁ w₂
                  (fun h => hne (Wire.gate.inj h).symm) hline,
                  gateQuotient_eq_zero_of_varNorm_lt p (lt_of_lt_of_le hw₂ hjge)]
                simp
              · intro hk'; exact absurd hk_mem hk'
            have hadd_sum :
                ∑ jb ∈ addFrontier p m,
                  gateQuotient p (.gate k) (.gate jb.1) * wirePoly p (gateChild p jb.1 jb.2) =
                0 := by
              refine Finset.sum_eq_zero fun jb hjb => ?_
              have hne : Wire.gate (inputCount := n) k ≠ Wire.gate jb.1 := fun h => by
                cases Wire.gate.inj h
                have hadd := (mem_addFrontier.mp hjb).1
                rw [hop] at hadd; cases hadd
              have hjge := (mem_addFrontier.mp hjb).2.1
              rw [gateQuotient_mul_of_ne p k (.gate jb.1) w₁ w₂ hne hline,
                gateQuotient_eq_zero_of_varNorm_lt p (lt_of_lt_of_le hw₂ hjge)]
              simp
            rw [hmul_sum, hadd_sum, add_zero, wirePoly_mul p k w₁ w₂ hline]
        | add =>
          obtain ⟨w₁, w₂, hline⟩ := line_eq_add_vec hop
          have hlt := wireRank_lt_of_line_add p k hline
          have hk_not_mul : ∀ j ∈ mulFrontier p m, k ≠ j := by
            intro j hj heq
            subst heq
            have hmul := (mem_mulFrontier.mp hj).1
            rw [hop] at hmul; cases hmul
          have hT1 :
              ∑ j ∈ mulFrontier p m,
                gateQuotient p (.gate k) (.gate j) * wirePoly p (gateChild p j 0) *
                  wirePoly p (gateChild p j 1) =
              (∑ j ∈ mulFrontier p m,
                gateQuotient p w₁ (.gate j) * wirePoly p (gateChild p j 0) *
                  wirePoly p (gateChild p j 1)) +
              (∑ j ∈ mulFrontier p m,
                gateQuotient p w₂ (.gate j) * wirePoly p (gateChild p j 0) *
                  wirePoly p (gateChild p j 1)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [gateQuotient_add_of_ne p k (.gate j) w₁ w₂
              (fun h => hk_not_mul j hj (Wire.gate.inj h)) hline]
            ring
          let F_ne := (addFrontier p m).filter fun jb => jb.1 ≠ k
          let F_eq := (addFrontier p m).filter fun jb => jb.1 = k
          have hsplit : addFrontier p m = F_ne ∪ F_eq := by
            ext jb
            by_cases h : jb.1 = k <;> simp [F_ne, F_eq, h]
          have hdisj : Disjoint F_ne F_eq := by
            rw [Finset.disjoint_filter]
            intro jb _ h1 h2; exact h1 h2
          have hT2_ne :
              ∑ jb ∈ F_ne,
                gateQuotient p (.gate k) (.gate jb.1) * wirePoly p (gateChild p jb.1 jb.2) =
              (∑ jb ∈ addFrontier p m,
                gateQuotient p w₁ (.gate jb.1) * wirePoly p (gateChild p jb.1 jb.2)) +
              (∑ jb ∈ addFrontier p m,
                gateQuotient p w₂ (.gate jb.1) * wirePoly p (gateChild p jb.1 jb.2)) := by
            have hzero_eq : ∀ (w : Wire n g),
                wireRank w < wireRank (Wire.gate (inputCount := n) k) →
                ∑ jb ∈ addFrontier p m,
                  gateQuotient p w (.gate jb.1) * wirePoly p (gateChild p jb.1 jb.2) =
                ∑ jb ∈ F_ne,
                  gateQuotient p w (.gate jb.1) * wirePoly p (gateChild p jb.1 jb.2) := by
              intro w hwlt
              rw [hsplit, Finset.sum_union hdisj]
              have h0 : ∑ jb ∈ F_eq,
                  gateQuotient p w (.gate jb.1) * wirePoly p (gateChild p jb.1 jb.2) = 0 := by
                refine Finset.sum_eq_zero fun jb hjb => ?_
                have hjeq : jb.1 = k := (Finset.mem_filter.mp hjb).2
                rw [hjeq, gateQuotient_child_self_eq_zero p k hwlt, zero_mul]
              rw [h0, add_zero]
            rw [hzero_eq w₁ hlt.1, hzero_eq w₂ hlt.2, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun jb hjb => ?_
            have hne : Wire.gate (inputCount := n) k ≠ Wire.gate jb.1 := fun h =>
              (Finset.mem_filter.mp hjb).2 (Wire.gate.inj h).symm
            rw [gateQuotient_add_of_ne p k (.gate jb.1) w₁ w₂ hne hline]
            ring
          have hT2_eq :
              ∑ jb ∈ F_eq,
                gateQuotient p (.gate k) (.gate jb.1) * wirePoly p (gateChild p jb.1 jb.2) =
              (if varNorm (wireVar p w₁) < m then wirePoly p w₁ else 0) +
                (if varNorm (wireVar p w₂) < m then wirePoly p w₂ else 0) := by
            rw [sum_filter_fst_eq]
            simp only [mem_addFrontier, hop, hu, gateChild_add_zero hline, gateChild_add_one hline,
              gateQuotient_self, one_mul, true_and]
          have hchild : ∀ (w : Wire n g), wireRank w < wireRank (Wire.gate (inputCount := n) k) →
              (∑ j ∈ mulFrontier p m,
                gateQuotient p w (.gate j) * wirePoly p (gateChild p j 0) *
                  wirePoly p (gateChild p j 1)) +
              (∑ jb ∈ addFrontier p m,
                gateQuotient p w (.gate jb.1) * wirePoly p (gateChild p jb.1 jb.2)) +
              (if varNorm (wireVar p w) < m then wirePoly p w else 0) = wirePoly p w := by
            intro w hwlt
            by_cases hw : varNorm (wireVar p w) < m
            · have hm0 : ∑ j ∈ mulFrontier p m,
                  gateQuotient p w (.gate j) * wirePoly p (gateChild p j 0) *
                    wirePoly p (gateChild p j 1) = 0 := by
                refine Finset.sum_eq_zero fun j hj => ?_
                rw [gateQuotient_eq_zero_of_varNorm_lt p
                  (lt_of_lt_of_le hw (mem_mulFrontier.mp hj).2.1)]
                simp
              have ha0 : ∑ jb ∈ addFrontier p m,
                  gateQuotient p w (.gate jb.1) * wirePoly p (gateChild p jb.1 jb.2) = 0 := by
                refine Finset.sum_eq_zero fun jb hjb => ?_
                rw [gateQuotient_eq_zero_of_varNorm_lt p
                  (lt_of_lt_of_le hw (mem_addFrontier.mp hjb).2.1)]
                simp
              simp [hw, hm0, ha0]
            · have hge : m ≤ varNorm (wireVar p w) := Nat.le_of_not_lt hw
              simp only [hw, ↓reduceIte, add_zero]
              exact (ih _ (hr ▸ hwlt) w rfl hge).symm
          rw [hT1, hsplit, Finset.sum_union hdisj, hT2_ne, hT2_eq, wirePoly_add p k w₁ w₂ hline]
          have hc1 := hchild w₁ hlt.1
          have hc2 := hchild w₂ hlt.2
          symm
          calc _ = (∑ j ∈ mulFrontier p m,
                    gateQuotient p w₁ (.gate j) * wirePoly p (gateChild p j 0) *
                      wirePoly p (gateChild p j 1)) +
                  (∑ jb ∈ addFrontier p m,
                    gateQuotient p w₁ (.gate jb.1) * wirePoly p (gateChild p jb.1 jb.2)) +
                  (if varNorm (wireVar p w₁) < m then wirePoly p w₁ else 0) +
                  ((∑ j ∈ mulFrontier p m,
                    gateQuotient p w₂ (.gate j) * wirePoly p (gateChild p j 0) *
                      wirePoly p (gateChild p j 1)) +
                  (∑ jb ∈ addFrontier p m,
                    gateQuotient p w₂ (.gate jb.1) * wirePoly p (gateChild p jb.1 jb.2)) +
                  (if varNorm (wireVar p w₂) < m then wirePoly p w₂ else 0)) := by ring
            _ = wirePoly p w₁ + wirePoly p w₂ := by rw [hc1, hc2]
  exact haux (wireRank u) u rfl hu

/-- **Lemma 19, equation (2)**: for every pair of wires `u, v` with `1 ≤ m ≤ |Var(u : v)|`,
`[u : v] = ∑_{k ∈ F_{m,v}^×} [u : k] [k_L] [k_R : v] + ∑_{(k,b) ∈ F_{m,v}^+} [u : k] [k_b : v]`. -/
theorem frontier_decomp_quotient [CommSemiring K] (p : Program (arithSignature K) n g)
    {m : ℕ} (hm : 1 ≤ m) {u v : Wire n g} (hu : m ≤ varNorm (quotientVar p u v)) :
    gateQuotient p u v =
      (∑ k ∈ mulQuotientFrontier p m v,
        gateQuotient p u (.gate k) * wirePoly p (gateChild p k 0) *
          gateQuotient p (gateChild p k 1) v) +
      (∑ kb ∈ addQuotientFrontier p m v,
        gateQuotient p u (.gate kb.1) * gateQuotient p (gateChild p kb.1 kb.2) v) := by
  classical
  have haux : ∀ r : ℕ, ∀ u : Wire n g, wireRank u = r → m ≤ varNorm (quotientVar p u v) →
      gateQuotient p u v =
        (∑ k ∈ mulQuotientFrontier p m v,
          gateQuotient p u (.gate k) * wirePoly p (gateChild p k 0) *
            gateQuotient p (gateChild p k 1) v) +
        (∑ kb ∈ addQuotientFrontier p m v,
          gateQuotient p u (.gate kb.1) * gateQuotient p (gateChild p kb.1 kb.2) v) := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro u hr hu
      have hne_uv : u ≠ v := fun hEq => by
        subst hEq
        rw [quotientVar_self, varNorm_zero] at hu
        omega
      cases u with
      | input i =>
        rw [quotientVar_eq_zero_of_not_rightReachable p (not_rightReachable_input_of_ne p i hne_uv),
          varNorm_zero] at hu
        omega
      | gate k =>
        cases hop : (p.lines k).op with
        | const c =>
          rw [quotientVar_eq_zero_of_not_rightReachable p
            (not_rightReachable_const_of_ne p k hne_uv hop), varNorm_zero] at hu
          omega
        | mul =>
          obtain ⟨w₁, w₂, hline⟩ := line_eq_mul_vec hop
          have hlt := wireRank_lt_of_line_mul p k hline
          by_cases hw₂ : m ≤ varNorm (quotientVar p w₂ v)
          · have hk_not_mul : ∀ j ∈ mulQuotientFrontier p m v, k ≠ j := by
              intro j hj heq
              subst heq
              have hlt₂ := (mem_mulQuotientFrontier.mp hj).2.2
              rw [gateChild_mul_one hline] at hlt₂
              omega
            have hk_not_add : ∀ jb ∈ addQuotientFrontier p m v, k ≠ jb.1 := by
              intro jb hjb heq
              have hadd := (mem_addQuotientFrontier.mp hjb).1
              rw [← heq, hop] at hadd; cases hadd
            rw [gateQuotient_mul_of_ne p k v w₁ w₂ hne_uv hline, ih _ (hr ▸ hlt.2) w₂ rfl hw₂,
              mul_add, Finset.mul_sum, Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun j hj => ?_
              rw [gateQuotient_mul_of_ne p k (.gate j) w₁ w₂
                (fun h => hk_not_mul j hj (Wire.gate.inj h)) hline]
              ring
            · refine Finset.sum_congr rfl fun jb hjb => ?_
              rw [gateQuotient_mul_of_ne p k (.gate jb.1) w₁ w₂
                (fun h => hk_not_add jb hjb (Wire.gate.inj h)) hline]
              ring
          · push Not at hw₂
            have hk_mem : k ∈ mulQuotientFrontier p m v :=
              mem_mulQuotientFrontier.mpr ⟨hop, hu, by rwa [gateChild_mul_one hline]⟩
            have hmul_sum :
                ∑ j ∈ mulQuotientFrontier p m v,
                  gateQuotient p (.gate k) (.gate j) * wirePoly p (gateChild p j 0) *
                    gateQuotient p (gateChild p j 1) v =
                wirePoly p w₁ * gateQuotient p w₂ v := by
              rw [Finset.sum_eq_single k]
              · simp [gateChild_mul_zero hline, gateChild_mul_one hline]
              · intro j hj hne
                have hjge := (mem_mulQuotientFrontier.mp hj).2.1
                rw [gateQuotient_mul_of_ne p k (.gate j) w₁ w₂
                  (fun h => hne (Wire.gate.inj h).symm) hline,
                  gateQuotient_eq_zero_of_quotientVarNorm_lt p (lt_of_lt_of_le hw₂ hjge)]
                simp
              · intro hk'; exact absurd hk_mem hk'
            have hadd_sum :
                ∑ jb ∈ addQuotientFrontier p m v,
                  gateQuotient p (.gate k) (.gate jb.1) *
                    gateQuotient p (gateChild p jb.1 jb.2) v = 0 := by
              refine Finset.sum_eq_zero fun jb hjb => ?_
              have hne : Wire.gate (inputCount := n) k ≠ Wire.gate jb.1 := fun h => by
                cases Wire.gate.inj h
                have hadd := (mem_addQuotientFrontier.mp hjb).1
                rw [hop] at hadd; cases hadd
              have hjge := (mem_addQuotientFrontier.mp hjb).2.1
              rw [gateQuotient_mul_of_ne p k (.gate jb.1) w₁ w₂ hne hline,
                gateQuotient_eq_zero_of_quotientVarNorm_lt p (lt_of_lt_of_le hw₂ hjge)]
              simp
            rw [hmul_sum, hadd_sum, add_zero, gateQuotient_mul_of_ne p k v w₁ w₂ hne_uv hline]
        | add =>
          obtain ⟨w₁, w₂, hline⟩ := line_eq_add_vec hop
          have hlt := wireRank_lt_of_line_add p k hline
          have hk_not_mul : ∀ j ∈ mulQuotientFrontier p m v, k ≠ j := by
            intro j hj heq
            subst heq
            have hmul := (mem_mulQuotientFrontier.mp hj).1
            rw [hop] at hmul; cases hmul
          have hT1 :
              ∑ j ∈ mulQuotientFrontier p m v,
                gateQuotient p (.gate k) (.gate j) * wirePoly p (gateChild p j 0) *
                  gateQuotient p (gateChild p j 1) v =
              (∑ j ∈ mulQuotientFrontier p m v,
                gateQuotient p w₁ (.gate j) * wirePoly p (gateChild p j 0) *
                  gateQuotient p (gateChild p j 1) v) +
              (∑ j ∈ mulQuotientFrontier p m v,
                gateQuotient p w₂ (.gate j) * wirePoly p (gateChild p j 0) *
                  gateQuotient p (gateChild p j 1) v) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [gateQuotient_add_of_ne p k (.gate j) w₁ w₂
              (fun h => hk_not_mul j hj (Wire.gate.inj h)) hline]
            ring
          let F_ne := (addQuotientFrontier p m v).filter fun jb => jb.1 ≠ k
          let F_eq := (addQuotientFrontier p m v).filter fun jb => jb.1 = k
          have hsplit : addQuotientFrontier p m v = F_ne ∪ F_eq := by
            ext jb
            by_cases h : jb.1 = k <;> simp [F_ne, F_eq, h]
          have hdisj : Disjoint F_ne F_eq := by
            rw [Finset.disjoint_filter]
            intro jb _ h1 h2; exact h1 h2
          have hT2_ne :
              ∑ jb ∈ F_ne,
                gateQuotient p (.gate k) (.gate jb.1) *
                  gateQuotient p (gateChild p jb.1 jb.2) v =
              (∑ jb ∈ addQuotientFrontier p m v,
                gateQuotient p w₁ (.gate jb.1) * gateQuotient p (gateChild p jb.1 jb.2) v) +
              (∑ jb ∈ addQuotientFrontier p m v,
                gateQuotient p w₂ (.gate jb.1) * gateQuotient p (gateChild p jb.1 jb.2) v) := by
            have hzero_eq : ∀ (w : Wire n g),
                wireRank w < wireRank (Wire.gate (inputCount := n) k) →
                ∑ jb ∈ addQuotientFrontier p m v,
                  gateQuotient p w (.gate jb.1) * gateQuotient p (gateChild p jb.1 jb.2) v =
                ∑ jb ∈ F_ne,
                  gateQuotient p w (.gate jb.1) * gateQuotient p (gateChild p jb.1 jb.2) v := by
              intro w hwlt
              rw [hsplit, Finset.sum_union hdisj]
              have h0 : ∑ jb ∈ F_eq,
                  gateQuotient p w (.gate jb.1) * gateQuotient p (gateChild p jb.1 jb.2) v =
                  0 := by
                refine Finset.sum_eq_zero fun jb hjb => ?_
                have hjeq : jb.1 = k := (Finset.mem_filter.mp hjb).2
                rw [hjeq, gateQuotient_child_self_eq_zero p k hwlt, zero_mul]
              rw [h0, add_zero]
            rw [hzero_eq w₁ hlt.1, hzero_eq w₂ hlt.2, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun jb hjb => ?_
            have hne : Wire.gate (inputCount := n) k ≠ Wire.gate jb.1 := fun h =>
              (Finset.mem_filter.mp hjb).2 (Wire.gate.inj h).symm
            rw [gateQuotient_add_of_ne p k (.gate jb.1) w₁ w₂ hne hline]
            ring
          have hT2_eq :
              ∑ jb ∈ F_eq,
                gateQuotient p (.gate k) (.gate jb.1) *
                  gateQuotient p (gateChild p jb.1 jb.2) v =
              (if varNorm (quotientVar p w₁ v) < m then gateQuotient p w₁ v else 0) +
                (if varNorm (quotientVar p w₂ v) < m then gateQuotient p w₂ v else 0) := by
            rw [sum_filter_fst_eq]
            simp only [mem_addQuotientFrontier, hop, hu, gateChild_add_zero hline,
              gateChild_add_one hline, gateQuotient_self, one_mul, true_and]
          have hchild : ∀ (w : Wire n g), wireRank w < wireRank (Wire.gate (inputCount := n) k) →
              (∑ j ∈ mulQuotientFrontier p m v,
                gateQuotient p w (.gate j) * wirePoly p (gateChild p j 0) *
                  gateQuotient p (gateChild p j 1) v) +
              (∑ jb ∈ addQuotientFrontier p m v,
                gateQuotient p w (.gate jb.1) * gateQuotient p (gateChild p jb.1 jb.2) v) +
              (if varNorm (quotientVar p w v) < m then gateQuotient p w v else 0) =
                gateQuotient p w v := by
            intro w hwlt
            by_cases hw : varNorm (quotientVar p w v) < m
            · have hm0 : ∑ j ∈ mulQuotientFrontier p m v,
                  gateQuotient p w (.gate j) * wirePoly p (gateChild p j 0) *
                    gateQuotient p (gateChild p j 1) v = 0 := by
                refine Finset.sum_eq_zero fun j hj => ?_
                rw [gateQuotient_eq_zero_of_quotientVarNorm_lt p
                  (lt_of_lt_of_le hw (mem_mulQuotientFrontier.mp hj).2.1)]
                simp
              have ha0 : ∑ jb ∈ addQuotientFrontier p m v,
                  gateQuotient p w (.gate jb.1) *
                    gateQuotient p (gateChild p jb.1 jb.2) v = 0 := by
                refine Finset.sum_eq_zero fun jb hjb => ?_
                rw [gateQuotient_eq_zero_of_quotientVarNorm_lt p
                  (lt_of_lt_of_le hw (mem_addQuotientFrontier.mp hjb).2.1)]
                simp
              simp [hw, hm0, ha0]
            · have hge : m ≤ varNorm (quotientVar p w v) := Nat.le_of_not_lt hw
              simp only [hw, ↓reduceIte, add_zero]
              exact (ih _ (hr ▸ hwlt) w rfl hge).symm
          rw [hT1, hsplit, Finset.sum_union hdisj, hT2_ne, hT2_eq,
            gateQuotient_add_of_ne p k v w₁ w₂ hne_uv hline]
          have hc1 := hchild w₁ hlt.1
          have hc2 := hchild w₂ hlt.2
          symm
          calc _ = (∑ j ∈ mulQuotientFrontier p m v,
                    gateQuotient p w₁ (.gate j) * wirePoly p (gateChild p j 0) *
                      gateQuotient p (gateChild p j 1) v) +
                  (∑ jb ∈ addQuotientFrontier p m v,
                    gateQuotient p w₁ (.gate jb.1) *
                      gateQuotient p (gateChild p jb.1 jb.2) v) +
                  (if varNorm (quotientVar p w₁ v) < m then gateQuotient p w₁ v else 0) +
                  ((∑ j ∈ mulQuotientFrontier p m v,
                    gateQuotient p w₂ (.gate j) * wirePoly p (gateChild p j 0) *
                      gateQuotient p (gateChild p j 1) v) +
                  (∑ jb ∈ addQuotientFrontier p m v,
                    gateQuotient p w₂ (.gate jb.1) *
                      gateQuotient p (gateChild p jb.1 jb.2) v) +
                  (if varNorm (quotientVar p w₂ v) < m then gateQuotient p w₂ v else 0)) := by
                ring
            _ = gateQuotient p w₁ v + gateQuotient p w₂ v := by rw [hc1, hc2]
  exact haux (wireRank u) u rfl hu

/-! ### Reachable-filtered frontier decompositions for circuit balancing (Section 5) -/

/-- Multiplication frontier gates right-reachable from `u`. -/
noncomputable def mulFrontierReachable (p : Program (arithSignature K) n g) (m : ℕ)
    (u : Wire n g) : Finset (Fin g) := by
  classical
  exact (mulFrontier p m).filter fun k => RightReachable p u (.gate k)

/-- Addition frontier edges right-reachable from `u`. -/
noncomputable def addFrontierReachable (p : Program (arithSignature K) n g) (m : ℕ)
    (u : Wire n g) : Finset (Fin g × Fin 2) := by
  classical
  exact (addFrontier p m).filter fun kb => RightReachable p u (.gate kb.1)

/-- Quotient multiplication frontier gates occurring on a `v`-snipped parse-tree rooted at `u`. -/
noncomputable def mulQuotientFrontierReachable (p : Program (arithSignature K) n g) (m : ℕ)
    (u v : Wire n g) : Finset (Fin g) := by
  classical
  exact (mulQuotientFrontier p m v).filter fun k =>
    RightReachable p u (.gate k) ∧ RightReachable p (gateChild p k 1) v

/-- Quotient addition frontier edges occurring on a `v`-snipped parse-tree rooted at `u`. -/
noncomputable def addQuotientFrontierReachable (p : Program (arithSignature K) n g) (m : ℕ)
    (u v : Wire n g) : Finset (Fin g × Fin 2) := by
  classical
  exact (addQuotientFrontier p m v).filter fun kb =>
    RightReachable p u (.gate kb.1) ∧ RightReachable p (gateChild p kb.1 kb.2) v

/-- Membership in `mulFrontierReachable`. -/
theorem mem_mulFrontierReachable {p : Program (arithSignature K) n g} {m : ℕ} {u : Wire n g}
    {k : Fin g} :
    k ∈ mulFrontierReachable p m u ↔ k ∈ mulFrontier p m ∧ RightReachable p u (.gate k) := by
  classical
  simp [mulFrontierReachable]

/-- Membership in `addFrontierReachable`. -/
theorem mem_addFrontierReachable {p : Program (arithSignature K) n g} {m : ℕ} {u : Wire n g}
    {kb : Fin g × Fin 2} :
    kb ∈ addFrontierReachable p m u ↔ kb ∈ addFrontier p m ∧ RightReachable p u (.gate kb.1) := by
  classical
  simp [addFrontierReachable]

/-- Membership in `mulQuotientFrontierReachable`. -/
theorem mem_mulQuotientFrontierReachable {p : Program (arithSignature K) n g} {m : ℕ}
    {u v : Wire n g} {k : Fin g} :
    k ∈ mulQuotientFrontierReachable p m u v ↔
      k ∈ mulQuotientFrontier p m v ∧ RightReachable p u (.gate k) ∧
        RightReachable p (gateChild p k 1) v := by
  classical
  simp [mulQuotientFrontierReachable]

/-- Membership in `addQuotientFrontierReachable`. -/
theorem mem_addQuotientFrontierReachable {p : Program (arithSignature K) n g} {m : ℕ}
    {u v : Wire n g} {kb : Fin g × Fin 2} :
    kb ∈ addQuotientFrontierReachable p m u v ↔
      kb ∈ addQuotientFrontier p m v ∧ RightReachable p u (.gate kb.1) ∧
        RightReachable p (gateChild p kb.1 kb.2) v := by
  classical
  simp [addQuotientFrontierReachable]

/-- Size bound on `mulFrontierReachable`. -/
theorem card_mulFrontierReachable_le (p : Program (arithSignature K) n g) (m : ℕ)
    (u : Wire n g) : (mulFrontierReachable p m u).card ≤ g := by
  classical
  exact (Finset.card_filter_le _ _).trans (card_mulFrontier_le p m)

/-- Size bound on `addFrontierReachable`. -/
theorem card_addFrontierReachable_le (p : Program (arithSignature K) n g) (m : ℕ) (u : Wire n g) :
    (addFrontierReachable p m u).card ≤ 2 * g := by
  classical
  exact (Finset.card_filter_le _ _).trans (card_addFrontier_le p m)

/-- Size bound on `mulQuotientFrontierReachable`. -/
theorem card_mulQuotientFrontierReachable_le (p : Program (arithSignature K) n g) (m : ℕ)
    (u v : Wire n g) : (mulQuotientFrontierReachable p m u v).card ≤ g := by
  classical
  exact (Finset.card_filter_le _ _).trans (card_mulQuotientFrontier_le p m v)

/-- Size bound on `addQuotientFrontierReachable`. -/
theorem card_addQuotientFrontierReachable_le (p : Program (arithSignature K) n g) (m : ℕ)
    (u v : Wire n g) : (addQuotientFrontierReachable p m u v).card ≤ 2 * g := by
  classical
  exact (Finset.card_filter_le _ _).trans (card_addQuotientFrontier_le p m v)

/-- Reachable-filtered version of Lemma 19(1): restricting the frontier sums to gates
right-reachable from `u` drops only zero terms. -/
theorem frontier_decomp_wire_reachable [CommSemiring K] (p : Program (arithSignature K) n g)
    {m : ℕ} (hm : 2 ≤ m) {u : Wire n g} (hu : m ≤ varNorm (wireVar p u)) :
    wirePoly p u =
      (∑ k ∈ mulFrontierReachable p m u,
        gateQuotient p u (.gate k) * wirePoly p (gateChild p k 0) *
          wirePoly p (gateChild p k 1)) +
      (∑ kb ∈ addFrontierReachable p m u,
        gateQuotient p u (.gate kb.1) * wirePoly p (gateChild p kb.1 kb.2)) := by
  rw [frontier_decomp_wire p hm hu]
  congr 1
  · symm
    refine Finset.sum_subset (fun k hk => (mem_mulFrontierReachable.mp hk).1) fun k hk hnot => ?_
    have hnr : ¬ RightReachable p u (.gate k) := fun h =>
      hnot (mem_mulFrontierReachable.mpr ⟨hk, h⟩)
    rw [gateQuotient_eq_zero_of_not_rightReachable p hnr]
    simp
  · symm
    refine Finset.sum_subset (fun kb hkb => (mem_addFrontierReachable.mp hkb).1)
      fun kb hkb hnot => ?_
    have hnr : ¬ RightReachable p u (.gate kb.1) := fun h =>
      hnot (mem_addFrontierReachable.mpr ⟨hkb, h⟩)
    rw [gateQuotient_eq_zero_of_not_rightReachable p hnr]
    simp

/-- Reachable-filtered version of Lemma 19(2): restricting the frontier sums to edges `(w, z)`
occurring on at least one `v`-snipped parse-tree rooted at `u` drops only zero terms. -/
theorem frontier_decomp_quotient_reachable [CommSemiring K] (p : Program (arithSignature K) n g)
    {m : ℕ} (hm : 1 ≤ m) {u v : Wire n g} (hu : m ≤ varNorm (quotientVar p u v)) :
    gateQuotient p u v =
      (∑ k ∈ mulQuotientFrontierReachable p m u v,
        gateQuotient p u (.gate k) * wirePoly p (gateChild p k 0) *
          gateQuotient p (gateChild p k 1) v) +
      (∑ kb ∈ addQuotientFrontierReachable p m u v,
        gateQuotient p u (.gate kb.1) * gateQuotient p (gateChild p kb.1 kb.2) v) := by
  rw [frontier_decomp_quotient p hm hu]
  congr 1
  · symm
    refine Finset.sum_subset (fun k hk => (mem_mulQuotientFrontierReachable.mp hk).1)
      fun k hk hnot => ?_
    by_cases h1 : RightReachable p u (.gate k)
    · have h2 : ¬ RightReachable p (gateChild p k 1) v := fun h =>
        hnot (mem_mulQuotientFrontierReachable.mpr ⟨hk, h1, h⟩)
      rw [gateQuotient_eq_zero_of_not_rightReachable p h2]
      simp
    · rw [gateQuotient_eq_zero_of_not_rightReachable p h1]
      simp
  · symm
    refine Finset.sum_subset (fun kb hkb => (mem_addQuotientFrontierReachable.mp hkb).1)
      fun kb hkb hnot => ?_
    by_cases h1 : RightReachable p u (.gate kb.1)
    · have h2 : ¬ RightReachable p (gateChild p kb.1 kb.2) v := fun h =>
        hnot (mem_addQuotientFrontierReachable.mpr ⟨hkb, h1, h⟩)
      rw [gateQuotient_eq_zero_of_not_rightReachable p h2]
      simp
    · rw [gateQuotient_eq_zero_of_not_rightReachable p h1]
      simp

end Papers.lipics_icalp_2019_78

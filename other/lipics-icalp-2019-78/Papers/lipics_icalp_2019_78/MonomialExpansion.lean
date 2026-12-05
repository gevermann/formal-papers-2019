module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kumar, Rafael Oliveira, and Ramprasad
   Saptharishi, "Towards Optimal Depth Reductions for Syntactically Multilinear Circuits",
   lipics-icalp-2019-78, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2019.78. Original paper
   copyright (c) the author(s), licensed under CC BY 3.0
   (https://creativecommons.org/licenses/by/3.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2019_78.Balancing
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Monomial Sparsity, Potential-Function Expansion, and Lemma 21 (Section 6)

This module formalizes the first part of Section 6 of Kumar–Oliveira–Saptharishi (ICALP 2019):

1. **Monomial sparsity and `ΣΠ` expansion**: any polynomial supported on exponent vectors bounded
   coordinatewise by `d : Fin n → ℕ` has at most `∏ i, (d i + 1) ≤ 2 ^ |d|` monomials and admits
   a `ΣΠ` formula (`productDepth ≤ 1`) with formal degree vector `≤ d`, gate count `≤ 2 ^ |d| + 1`,
   and node count `≤ (|d| + 1) * 2 ^ |d| + 1`.
2. **Potential-function balanced expansion (`expand_balanced_list`, `expand_balanced_wire`)**:
   given any circuit satisfying `HasBalancedStepOn C P B` and any threshold `t ≥ 1`, tracking the
   potential `Φ(L) = 16 * V(L) - t * N_big(L)` bounds the recursion depth by `16 * |Var(w)| / t`.
3. **Lemma 21** (`lemma_21_of_balanced`, `lemma_21_of_gateBalanced`, `lemma_21_of_productBalanced`):
   depth-4 `ΣΠ(ΣΠ)_t` reduction from balanced circuits (for both the sharp alternating invariant of
   Theorem 20 and literal product-balancing).
-/

namespace Papers.lipics_icalp_2019_78

open Cslib.Circuits
open Cslib.Circuits.Arithmetic

public section

universe u

variable {K : Type u} {n : ℕ}

/-! ### Monomial sparsity and explicit `ΣΠ` formula expansion -/

/-- Every monomial in `spWirePoly C w` is coordinatewise bounded by `spCircuitWireVar C w`. -/
theorem mem_support_spWirePoly_le_wireVar [CommSemiring K] (C : SPCircuit K n)
    (w : Wire n C.size) {m : Fin n →₀ ℕ} (hm : m ∈ (spWirePoly C w).support) (i : Fin n) :
    m i ≤ spCircuitWireVar C w i := by
  rw [spWirePoly_eq_trace] at hm
  exact mem_support_spCircuit_le_wireVar C w hm i

/-- Every natural number satisfies `a + 1 ≤ 2 ^ a`. -/
theorem nat_add_one_le_two_pow : ∀ a : ℕ, a + 1 ≤ 2 ^ a
  | 0 => le_rfl
  | a + 1 => by
    have ih := nat_add_one_le_two_pow a
    rw [pow_succ']
    omega

/-- The product `∏ i, (d i + 1)` is bounded above by `2 ^ (varNorm d)`. -/
theorem prod_add_one_le_two_pow_varNorm (d : Fin n → ℕ) :
    (∏ i : Fin n, (d i + 1)) ≤ 2 ^ varNorm d := by
  calc
    (∏ i : Fin n, (d i + 1)) ≤ ∏ i : Fin n, 2 ^ (d i) :=
      Finset.prod_le_prod fun i _ => nat_add_one_le_two_pow (d i)
    _ = 2 ^ (∑ i : Fin n, d i) := Finset.prod_pow_eq_pow_sum Finset.univ d 2
    _ = 2 ^ varNorm d := rfl

/-- Any multivariate polynomial whose support is coordinatewise bounded by `d` has at most
`∏ i, (d i + 1)` monomials. -/
theorem card_support_le_prod_add_one [CommSemiring K] (f : MvPolynomial (Fin n) K)
    (d : Fin n → ℕ) (hsupp : ∀ m ∈ f.support, ∀ i : Fin n, m i ≤ d i) :
    f.support.card ≤ ∏ i : Fin n, (d i + 1) := by
  classical
  let box : Finset (Fin n → ℕ) := Fintype.piFinset fun i : Fin n => Finset.range (d i + 1)
  have hsub : f.support ⊆ box.image (Finsupp.equivFunOnFinite.symm) := by
    intro m hm
    refine Finset.mem_image.mpr
      ⟨Finsupp.equivFunOnFinite m, ?_, Finsupp.equivFunOnFinite.symm_apply_apply m⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have hi := hsupp m hm i
    change m i < d i + 1
    omega
  calc
    f.support.card ≤ (box.image (Finsupp.equivFunOnFinite.symm)).card := Finset.card_le_card hsub
    _ ≤ box.card := Finset.card_image_le
    _ = ∏ i : Fin n, (Finset.range (d i + 1)).card := Fintype.card_piFinset _
    _ = ∏ i : Fin n, (d i + 1) := by simp

/-- Any multivariate polynomial whose support is coordinatewise bounded by `d` has at most
`2 ^ (varNorm d)` monomials. -/
theorem card_support_le_two_pow_varNorm [CommSemiring K] (f : MvPolynomial (Fin n) K)
    (d : Fin n → ℕ) (hsupp : ∀ m ∈ f.support, ∀ i : Fin n, m i ≤ d i) :
    f.support.card ≤ 2 ^ varNorm d :=
  (card_support_le_prod_add_one f d hsupp).trans (prod_add_one_le_two_pow_varNorm d)

private def monomialVarList (m : Fin n →₀ ℕ) : List (Fin n) :=
  (List.finRange n).flatMap fun i => List.replicate (m i) i

private theorem monomialVarList_length (m : Fin n →₀ ℕ) :
    (monomialVarList m).length = ∑ i : Fin n, m i := by
  simp only [monomialVarList, List.length_flatMap, List.length_replicate]
  exact Fin.sum_univ_def (fun i => m i) |>.symm

private def monomialFormula (m : Fin n →₀ ℕ) : SPFormula K n :=
  SPFormula.mul fun j : Fin (monomialVarList m).length => .input (monomialVarList m)[j.1]

private theorem monomialFormula_poly [CommSemiring K] (m : Fin n →₀ ℕ) :
    (monomialFormula (K := K) m).polynomial = MvPolynomial.monomial m 1 := by
  dsimp only [monomialFormula]
  rw [SPFormula.polynomial_mul]
  simp only [SPFormula.polynomial_input]
  rw [Fin.prod_univ_def]
  have hmap : ((List.finRange (monomialVarList m).length).map fun j =>
      (MvPolynomial.X (R := K) (monomialVarList m)[j.1])) =
      (monomialVarList m).map (MvPolynomial.X (R := K)) := by
    refine List.ext_getElem (by simp) fun j h₁ h₂ => by simp
  rw [hmap]
  have hflat : ∀ (L : List (Fin n)),
      ((L.flatMap fun i => List.replicate (m i) i).map (MvPolynomial.X (R := K))).prod =
        (L.map fun i => (MvPolynomial.X (R := K) i) ^ (m i)).prod := by
    intro L
    induction L with
    | nil => simp
    | cons i rest ih =>
      simp [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate,
        List.prod_replicate, ih]
  rw [monomialVarList, hflat, ← Fin.prod_univ_def]
  rw [MvPolynomial.monomial_eq, map_one, one_mul]
  exact (Finsupp.prod_fintype m (fun i e => (MvPolynomial.X (R := K) i) ^ e)
    (fun _ => pow_zero _)).symm

private theorem monomialFormula_var (m : Fin n →₀ ℕ) (i : Fin n) :
    spFormulaVar (monomialFormula (K := K) m) i = m i := by
  dsimp only [monomialFormula]
  rw [spFormulaVar_mul]
  simp only [spFormulaVar_input]
  rw [Fin.sum_univ_def]
  have hmap : ((List.finRange (monomialVarList m).length).map fun j =>
      (Pi.single (monomialVarList m)[j.1] 1 : Fin n → ℕ) i) =
      (monomialVarList m).map (fun r => (Pi.single r 1 : Fin n → ℕ) i) := by
    refine List.ext_getElem (by simp) fun j h₁ h₂ => by simp
  rw [hmap]
  have hflat : ∀ (L : List (Fin n)),
      ((L.flatMap fun r => List.replicate (m r) r).map
        (fun r => (Pi.single r 1 : Fin n → ℕ) i)).sum =
        (L.map fun r => m r * (Pi.single r 1 : Fin n → ℕ) i).sum := by
    intro L
    induction L with
    | nil => simp
    | cons r rest ih =>
      simp [List.flatMap_cons, List.map_append, List.sum_append, List.map_replicate,
        List.sum_replicate, smul_eq_mul, ih]
  rw [monomialVarList, hflat, ← Fin.sum_univ_def]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne (Ne.symm hji)]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private theorem monomialFormula_productDepth (m : Fin n →₀ ℕ) :
    (monomialFormula (K := K) m).productDepth = 1 := by
  dsimp only [monomialFormula]
  rw [SPFormula.productDepth_mul]
  simp

private theorem monomialFormula_size (m : Fin n →₀ ℕ) :
    (monomialFormula (K := K) m).size = 1 := by
  dsimp only [monomialFormula]
  rw [SPFormula.mul, Formula.size_gate]
  simp

private theorem monomialFormula_nodeCount (m : Fin n →₀ ℕ) :
    (monomialFormula (K := K) m).nodeCount = (∑ i : Fin n, m i) + 1 := by
  dsimp only [monomialFormula]
  rw [SPFormula.mul, Formula.nodeCount_gate]
  simp [monomialVarList_length]

/-- Explicit `ΣΠ` (`productDepth ≤ 1`) formula computing any multivariate polynomial `f` as the sum
of its monomials. -/
noncomputable def monomialExpandFormula [CommSemiring K] (f : MvPolynomial (Fin n) K) :
    SPFormula K n :=
  let ms : List (Fin n →₀ ℕ) := f.support.toList
  SPFormula.add (fun j : Fin ms.length => f.coeff ms[j.1])
    (fun j : Fin ms.length => monomialFormula ms[j.1])

/-- `monomialExpandFormula f` computes `f`. -/
theorem monomialExpandFormula_polynomial [CommSemiring K] (f : MvPolynomial (Fin n) K) :
    (monomialExpandFormula f).polynomial = f := by
  classical
  dsimp only [monomialExpandFormula]
  rw [SPFormula.polynomial_add]
  simp only [monomialFormula_poly, MvPolynomial.C_mul_monomial, mul_one]
  rw [Fin.sum_univ_def]
  let ms := f.support.toList
  have hmap : ((List.finRange ms.length).map fun j =>
      MvPolynomial.monomial ms[j.1] (f.coeff ms[j.1])) =
      ms.map (fun m => MvPolynomial.monomial m (f.coeff m)) := by
    refine List.ext_getElem (by simp) fun j h₁ h₂ => by simp
  rw [hmap]
  have hsum : (ms.map (fun m => MvPolynomial.monomial m (f.coeff m))).sum =
      ∑ m ∈ f.support, MvPolynomial.monomial m (f.coeff m) := by
    simp [ms]
  rw [hsum]
  exact f.as_sum.symm

/-- `monomialExpandFormula f` has product depth at most `1`. -/
theorem monomialExpandFormula_productDepth_le [CommSemiring K] (f : MvPolynomial (Fin n) K) :
    (monomialExpandFormula f).productDepth ≤ 1 := by
  dsimp only [monomialExpandFormula]
  rw [SPFormula.productDepth_add]
  refine Finset.sup_le fun j _ => ?_
  rw [monomialFormula_productDepth]

/-- If every monomial in `f.support` is coordinatewise bounded by `d`, then
`spFormulaVar (monomialExpandFormula f)` is coordinatewise bounded by `d`. -/
theorem monomialExpandFormula_var_le [CommSemiring K] (f : MvPolynomial (Fin n) K)
    (d : Fin n → ℕ) (hsupp : ∀ m ∈ f.support, ∀ i : Fin n, m i ≤ d i) (i : Fin n) :
    spFormulaVar (monomialExpandFormula f) i ≤ d i := by
  dsimp only [monomialExpandFormula]
  rw [spFormulaVar_add]
  refine Finset.sup_le fun j _ => ?_
  rw [monomialFormula_var]
  exact hsupp _ (Finset.mem_toList.mp (List.getElem_mem j.isLt)) i

/-- Gate count (`Formula.size`) bound for `monomialExpandFormula f`: at most `2 ^ |d| + 1`. -/
theorem monomialExpandFormula_size_le [CommSemiring K] (f : MvPolynomial (Fin n) K)
    (d : Fin n → ℕ) (hsupp : ∀ m ∈ f.support, ∀ i : Fin n, m i ≤ d i) :
    (monomialExpandFormula f).size ≤ 2 ^ varNorm d + 1 := by
  dsimp only [monomialExpandFormula]
  rw [SPFormula.add, Formula.size_gate]
  simp only [monomialFormula_size, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, Finset.length_toList]
  exact Nat.add_le_add_right (card_support_le_two_pow_varNorm f d hsupp) 1

/-- Node count bound for `monomialExpandFormula f`: at most `(|d| + 1) * 2 ^ |d| + 1`. -/
theorem monomialExpandFormula_nodeCount_le [CommSemiring K] (f : MvPolynomial (Fin n) K)
    (d : Fin n → ℕ) (hsupp : ∀ m ∈ f.support, ∀ i : Fin n, m i ≤ d i) :
    (monomialExpandFormula f).nodeCount ≤ (varNorm d + 1) * 2 ^ varNorm d + 1 := by
  dsimp only [monomialExpandFormula]
  rw [SPFormula.add, Formula.nodeCount_gate]
  have hterm : ∀ j : Fin f.support.toList.length,
      (monomialFormula (K := K) f.support.toList[j.1]).nodeCount ≤ varNorm d + 1 := by
    intro j
    rw [monomialFormula_nodeCount]
    have hmem : f.support.toList[j.1] ∈ f.support :=
      Finset.mem_toList.mp (List.getElem_mem j.isLt)
    have hsum : (∑ i : Fin n, f.support.toList[j.1] i) ≤ varNorm d :=
      Finset.sum_le_sum fun i _ => hsupp _ hmem i
    omega
  have hsum : (∑ j : Fin f.support.toList.length,
      (monomialFormula (K := K) f.support.toList[j.1]).nodeCount) ≤
      f.support.card * (varNorm d + 1) := by
    calc
      _ ≤ ∑ _j : Fin f.support.toList.length, (varNorm d + 1) :=
        Finset.sum_le_sum fun j _ => hterm j
      _ = f.support.toList.length * (varNorm d + 1) := by simp
      _ = f.support.card * (varNorm d + 1) := by rw [Finset.length_toList]
  have hcard := card_support_le_two_pow_varNorm f d hsupp
  nlinarith

/-! ### Potential-function balanced expansion (Section 6, Lemma 21 engine) -/

private def listVarSum (C : SPCircuit K n) (L : List (Wire n C.size)) : ℕ :=
  (L.map fun u => varNorm (spCircuitWireVar C u)).sum

private def listBigCount (C : SPCircuit K n) (t : ℕ) (L : List (Wire n C.size)) : ℕ :=
  (L.filter fun u => decide (t ≤ 16 * varNorm (spCircuitWireVar C u))).length

private theorem mul_listBigCount_le (C : SPCircuit K n) (t : ℕ) (L : List (Wire n C.size)) :
    t * listBigCount C t L ≤ 16 * listVarSum C L := by
  induction L with
  | nil => simp [listBigCount, listVarSum]
  | cons u rest ih =>
    dsimp only [listBigCount, listVarSum] at ih ⊢
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases h : t ≤ 16 * varNorm (spCircuitWireVar C u)
    · simp only [decide_eq_true h, ite_true, List.length_cons]
      nlinarith
    · simp only [decide_eq_false h, Bool.false_eq_true, ite_false]
      nlinarith

private def listPotential (C : SPCircuit K n) (t : ℕ) (L : List (Wire n C.size)) : ℕ :=
  16 * listVarSum C L - t * listBigCount C t L

private theorem listVarSum_append (C : SPCircuit K n) (L₁ L₂ : List (Wire n C.size)) :
    listVarSum C (L₁ ++ L₂) = listVarSum C L₁ + listVarSum C L₂ := by
  simp [listVarSum]

private theorem listBigCount_append (C : SPCircuit K n) (t : ℕ) (L₁ L₂ : List (Wire n C.size)) :
    listBigCount C t (L₁ ++ L₂) = listBigCount C t L₁ + listBigCount C t L₂ := by
  simp [listBigCount]

private theorem list_sum_mul {R : Type*} [Semiring R] (L : List R) (a : R) :
    L.sum * a = (L.map (· * a)).sum := by
  induction L with
  | nil => simp
  | cons x rest ih => simp [add_mul, ih]

private theorem list_mul_sum {R : Type*} [Semiring R] (a : R) (L : List R) :
    a * L.sum = (L.map (a * ·)).sum := by
  induction L with
  | nil => simp
  | cons x rest ih => simp [mul_add, ih]

private theorem list_sum_flatMap {α : Type*} {R : Type*} [AddCommMonoid R] (L : List α)
    (f : α → List R) : (L.flatMap f).sum = (L.map fun x => (f x).sum).sum := by
  induction L with
  | nil => simp
  | cons x rest ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Key local drop lemma: replacing a wire `g` with `|Var(g)| > t` by `fs` (of length `≤ 5`,
total `|Var|` at most `|Var(g)|`, and each factor having `2 * |Var| ≤ |Var(g)|`) strictly drops the
potential `16 * V - t * N_big` by at least `t`. -/
private theorem local_potential_drop (C : SPCircuit K n) {t : ℕ} (ht : 1 ≤ t)
    (g : Wire n C.size) (hg : t < varNorm (spCircuitWireVar C g))
    (fs : List (Wire n C.size))
    (hlen : fs.length ≤ 5)
    (hsum : listVarSum C fs ≤ varNorm (spCircuitWireVar C g))
    (hsmall : ∀ u ∈ fs, 2 * varNorm (spCircuitWireVar C u) ≤ varNorm (spCircuitWireVar C g)) :
    16 * listVarSum C fs + 2 * t ≤
      16 * varNorm (spCircuitWireVar C g) + t * listBigCount C t fs := by
  set vg := varNorm (spCircuitWireVar C g)
  set vfs := listVarSum C fs
  by_cases hdrop : 4 * vfs < 3 * vg
  · omega
  · have hge34 : 3 * vg ≤ 4 * vfs := by omega
    set pred : Wire n C.size → Bool := fun u => decide (t ≤ 16 * varNorm (spCircuitWireVar C u))
    have hsum_split : ∀ (M : List (Wire n C.size)),
        (∀ u ∈ M, 2 * varNorm (spCircuitWireVar C u) ≤ vg) →
        16 * listVarSum C M ≤
          8 * vg * listBigCount C t M + (M.length - listBigCount C t M) * (t - 1) := by
      intro M hM
      induction M with
      | nil => simp [listVarSum, listBigCount]
      | cons u rest ih =>
        have hu := hM u List.mem_cons_self
        have ihr := ih fun x hx => hM x (List.mem_cons_of_mem _ hx)
        have hbc_le : (rest.filter pred).length ≤ rest.length := List.length_filter_le _ _
        change 16 * (varNorm (spCircuitWireVar C u) + listVarSum C rest) ≤
          8 * vg * ((u :: rest).filter pred).length +
            ((rest.length + 1) - ((u :: rest).filter pred).length) * (t - 1)
        change 16 * listVarSum C rest ≤
          8 * vg * (rest.filter pred).length +
            (rest.length - (rest.filter pred).length) * (t - 1) at ihr
        rw [List.filter_cons]
        by_cases hbig : t ≤ 16 * varNorm (spCircuitWireVar C u)
        · have hp : pred u = true := decide_eq_true hbig
          rw [hp]
          simp only [ite_true, List.length_cons]
          have hsub : rest.length + 1 - ((rest.filter pred).length + 1) =
              rest.length - (rest.filter pred).length := by omega
          rw [hsub]
          nlinarith
        · have hp : pred u = false := decide_eq_false hbig
          rw [hp]
          simp only [Bool.false_eq_true, ite_false]
          have hsub : rest.length + 1 - (rest.filter pred).length =
              (rest.length - (rest.filter pred).length) + 1 := by omega
          rw [hsub]
          have hu_lt : 16 * varNorm (spCircuitWireVar C u) ≤ t - 1 := by omega
          nlinarith
    have hsp : 16 * vfs ≤
        8 * vg * listBigCount C t fs + (fs.length - listBigCount C t fs) * (t - 1) :=
      hsum_split fs hsmall
    have hbig2 : 2 ≤ listBigCount C t fs := by
      by_contra hlt2
      have hle1 : listBigCount C t fs ≤ 1 := by omega
      have ht1 : t - 1 < vg := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · rw [h0] at hsp
        have hfl : fs.length - 0 ≤ 5 := by omega
        nlinarith
      · rw [h1] at hsp
        have hfl : fs.length - 1 ≤ 4 := by omega
        nlinarith
    nlinarith

/-- Potential-function balanced expansion of a product of wires `L` in any circuit satisfying
`HasBalancedStepOn C P B` (`1 ≤ B`) down to factors with `|Var| ≤ t` (`1 ≤ t`). -/
private theorem expand_balanced_list [CommSemiring K] (C : SPCircuit K n) (P : Wire n C.size → Prop)
    {B t : ℕ} (hB : 1 ≤ B) (ht : 1 ≤ t) (hstep : HasBalancedStepOn C P B)
    (L : List (Wire n C.size)) (hL : ∀ u ∈ L, P u) :
    ∃ terms : List (K × List (Wire n C.size)),
      terms.length ≤ B ^ (listPotential C t L / t) ∧
      (L.map (spWirePoly C)).prod =
        (terms.map fun p => MvPolynomial.C p.1 * (p.2.map (spWirePoly C)).prod).sum ∧
      ∀ p ∈ terms,
        p.2.length ≤ L.length + 4 * (listPotential C t L / t) ∧
        (∀ i : Fin n, (p.2.map fun u => spCircuitWireVar C u i).sum ≤
          (L.map fun u => spCircuitWireVar C u i).sum) ∧
        (∀ u ∈ p.2, P u ∧ varNorm (spCircuitWireVar C u) ≤ t) := by
  classical
  suffices hmain : ∀ (d : ℕ) (L : List (Wire n C.size)),
      listPotential C t L / t ≤ d → (∀ u ∈ L, P u) →
      ∃ terms : List (K × List (Wire n C.size)),
        terms.length ≤ B ^ d ∧
        (L.map (spWirePoly C)).prod =
          (terms.map fun p => MvPolynomial.C p.1 * (p.2.map (spWirePoly C)).prod).sum ∧
        ∀ p ∈ terms,
          p.2.length ≤ L.length + 4 * d ∧
          (∀ i : Fin n, (p.2.map fun u => spCircuitWireVar C u i).sum ≤
            (L.map fun u => spCircuitWireVar C u i).sum) ∧
          (∀ u ∈ p.2, P u ∧ varNorm (spCircuitWireVar C u) ≤ t) by
    exact hmain (listPotential C t L / t) L le_rfl hL
  intro d
  induction d with
  | zero =>
    intro L hd hL
    have hall_le : ∀ u ∈ L, varNorm (spCircuitWireVar C u) ≤ t := by
      intro u hu
      by_contra hgt
      have hgt' : t < varNorm (spCircuitWireVar C u) := by omega
      obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hu
      have hge_pot : t ≤ listPotential C t (L₁ ++ u :: L₂) := by
        have hb1 := mul_listBigCount_le C t L₁
        have hb2 := mul_listBigCount_le C t L₂
        have hu_big : t ≤ 16 * varNorm (spCircuitWireVar C u) := by omega
        dsimp only [listPotential]
        rw [listVarSum_append, listBigCount_append]
        have hcons_v : listVarSum C (u :: L₂) = varNorm (spCircuitWireVar C u) + listVarSum C L₂ :=
          rfl
        have hcons_b : listBigCount C t (u :: L₂) = 1 + listBigCount C t L₂ := by
          simp [listBigCount, hu_big]; omega
        rw [hcons_v, hcons_b]
        simp only [mul_add, mul_one]
        omega
      have hdiv : 1 ≤ listPotential C t (L₁ ++ u :: L₂) / t := Nat.div_pos hge_pot (by omega)
      omega
    refine ⟨[(1, L)], by simp, by simp, fun p hp => ?_⟩
    simp only [List.mem_singleton] at hp
    subst hp
    exact ⟨by simp, fun _ => le_rfl, fun u hu => ⟨hL u hu, hall_le u hu⟩⟩
  | succ d ih =>
    intro L hd hL
    by_cases hall : ∀ u ∈ L, varNorm (spCircuitWireVar C u) ≤ t
    · refine ⟨[(1, L)], by simpa using Nat.one_le_pow (d + 1) B hB, by simp, fun p hp => ?_⟩
      simp only [List.mem_singleton] at hp
      subst hp
      exact ⟨by dsimp only; omega, fun _ => le_rfl, fun u hu => ⟨hL u hu, hall u hu⟩⟩
    · push Not at hall
      obtain ⟨g, hg_mem, hg_gt⟩ := hall
      obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hg_mem
      have hg_P : P g := hL g (by simp)
      have hg_ge2 : 2 ≤ varNorm (spCircuitWireVar C g) := by omega
      obtain ⟨stepTerms, hst_len, hst_poly, hst_props⟩ := hstep.2 g hg_P hg_ge2
      -- Recursively expand each child list `L₁ ++ fs ++ L₂`.
      have hchild : ∀ st ∈ stepTerms,
          ∃ sub : List (K × List (Wire n C.size)),
            sub.length ≤ B ^ d ∧
            ((L₁ ++ st.2 ++ L₂).map (spWirePoly C)).prod =
              (sub.map fun p => MvPolynomial.C p.1 * (p.2.map (spWirePoly C)).prod).sum ∧
            ∀ p ∈ sub,
              p.2.length ≤ (L₁ ++ g :: L₂).length + 4 * (d + 1) ∧
              (∀ i : Fin n, (p.2.map fun u => spCircuitWireVar C u i).sum ≤
                ((L₁ ++ g :: L₂).map fun u => spCircuitWireVar C u i).sum) ∧
              (∀ u ∈ p.2, P u ∧ varNorm (spCircuitWireVar C u) ≤ t) := by
        intro st hst
        obtain ⟨hfs_len, hfs_var, hfs_small⟩ := hst_props st hst
        have hP' : ∀ u ∈ L₁ ++ st.2 ++ L₂, P u := by
          intro u hu
          simp only [List.mem_append] at hu
          rcases hu with (h1 | h2) | h3
          · exact hL u (by simp [h1])
          · exact (hfs_small u h2).1
          · exact hL u (by simp [h3])
        have hsum_fs : listVarSum C st.2 ≤ varNorm (spCircuitWireVar C g) := by
          rw [show listVarSum C st.2 =
              varNorm (fun i => (st.2.map fun u => spCircuitWireVar C u i).sum) from
            varNorm_list_sum st.2 (spCircuitWireVar C)]
          exact varNorm_mono hfs_var
        have hdrop : listPotential C t (L₁ ++ st.2 ++ L₂) + t ≤
            listPotential C t (L₁ ++ g :: L₂) := by
          have hloc := local_potential_drop C ht g hg_gt st.2 hfs_len hsum_fs
            (fun u hu => (hfs_small u hu).2)
          have hb1 := mul_listBigCount_le C t L₁
          have hb2 := mul_listBigCount_le C t L₂
          have hbfs := mul_listBigCount_le C t st.2
          have hg_big : t ≤ 16 * varNorm (spCircuitWireVar C g) := by omega
          dsimp only [listPotential]
          rw [listVarSum_append, listVarSum_append, listVarSum_append,
            listBigCount_append, listBigCount_append, listBigCount_append]
          have hcv : listVarSum C (g :: L₂) = varNorm (spCircuitWireVar C g) + listVarSum C L₂ :=
            rfl
          have hcb : listBigCount C t (g :: L₂) = 1 + listBigCount C t L₂ := by
            simp [listBigCount, hg_big]; omega
          rw [hcv, hcb]
          simp only [mul_add, mul_one]
          omega
        have hd' : listPotential C t (L₁ ++ st.2 ++ L₂) / t ≤ d := by
          have hle : listPotential C t (L₁ ++ st.2 ++ L₂) / t + 1 ≤
              listPotential C t (L₁ ++ g :: L₂) / t := by
            rw [← Nat.add_div_right _ (by omega : 0 < t)]
            exact Nat.div_le_div_right hdrop
          omega
        obtain ⟨sub, hsub_len, hsub_poly, hsub_props⟩ := ih (L₁ ++ st.2 ++ L₂) hd' hP'
        refine ⟨sub, hsub_len, hsub_poly, fun p hp => ?_⟩
        obtain ⟨hp_len, hp_var, hp_small⟩ := hsub_props p hp
        refine ⟨?_, fun i => ?_, hp_small⟩
        · simp only [List.length_append, List.length_cons] at hp_len ⊢
          omega
        · refine (hp_var i).trans ?_
          simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
          have hv := hfs_var i
          omega
      choose subOf hsub_len hsub_poly hsub_props using hchild
      -- Combine scaled sub-expansions across `stepTerms`.
      let combined : List (K × List (Wire n C.size)) :=
        stepTerms.attach.flatMap fun ⟨st, hst⟩ =>
          (subOf st hst).map fun p => (st.1 * p.1, p.2)
      refine ⟨combined, ?_, ?_, ?_⟩
      · have hlen_flat : combined.length ≤ stepTerms.length * B ^ d := by
          dsimp only [combined]
          rw [List.length_flatMap]
          have hle : (stepTerms.attach.map fun x =>
              ((subOf x.1 x.2).map fun p => (x.1.1 * p.1, p.2)).length).sum ≤
              (stepTerms.attach.map fun _ => B ^ d).sum := by
            simp only [List.length_map]
            clear hst_poly hsub_poly hsub_props
            induction stepTerms.attach with
            | nil => simp
            | cons x rest ihr =>
              simp only [List.map_cons, List.sum_cons]
              exact Nat.add_le_add (hsub_len x.1 x.2) ihr
          refine hle.trans ?_
          simp [List.sum_replicate, smul_eq_mul]
        calc
          combined.length ≤ stepTerms.length * B ^ d := hlen_flat
          _ ≤ B * B ^ d := Nat.mul_le_mul_right _ hst_len
          _ = B ^ (d + 1) := by rw [pow_succ']
      · have hL_prod : ((L₁ ++ g :: L₂).map (spWirePoly C)).prod =
            (stepTerms.attach.map fun ⟨st, _⟩ =>
              MvPolynomial.C st.1 * ((L₁ ++ st.2 ++ L₂).map (spWirePoly C)).prod).sum := by
          simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons, hst_poly]
          rw [list_sum_mul, list_mul_sum]
          have haux : ∀ (ts : List (K × List (Wire n C.size))),
              (ts.map fun x => (L₁.map (spWirePoly C)).prod *
                ((MvPolynomial.C x.1 * (x.2.map (spWirePoly C)).prod) *
                  (L₂.map (spWirePoly C)).prod)).sum =
              (ts.attach.map fun ⟨st, _⟩ =>
                MvPolynomial.C st.1 * (((L₁.map (spWirePoly C)).prod *
                  (st.2.map (spWirePoly C)).prod) * (L₂.map (spWirePoly C)).prod)).sum := by
            intro ts
            induction ts with
            | nil => simp
            | cons x rest ihr =>
              simp only [List.map_cons, List.sum_cons, List.attach_cons, List.map_map]
              exact congrArg₂ (· + ·) (by ring) (by simpa [Function.comp_def] using ihr)
          simpa [List.map_map, Function.comp_def] using haux stepTerms
        rw [hL_prod]
        dsimp only [combined]
        rw [List.map_flatMap, list_sum_flatMap]
        congr 1
        refine List.map_congr_left fun ⟨st, hst⟩ _ => ?_
        rw [hsub_poly st hst, list_mul_sum, List.map_map, List.map_map]
        congr 1
        refine List.map_congr_left fun p _ => ?_
        simp only [Function.comp_def, map_mul, mul_assoc]
      · intro p hp
        dsimp only [combined] at hp
        obtain ⟨⟨st, hst⟩, _, hp'⟩ := List.mem_flatMap.mp hp
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp'
        exact hsub_props st hst q hq

/-- Specialization of `expand_balanced_list` to a single wire `w`. -/
theorem expand_balanced_wire [CommSemiring K] (C : SPCircuit K n) (P : Wire n C.size → Prop)
    {B t : ℕ} (hB : 1 ≤ B) (ht : 1 ≤ t) (hstep : HasBalancedStepOn C P B)
    (w : Wire n C.size) (hw : P w) :
    ∃ terms : List (K × List (Wire n C.size)),
      terms.length ≤ B ^ (16 * varNorm (spCircuitWireVar C w) / t) ∧
      spWirePoly C w =
        (terms.map fun p => MvPolynomial.C p.1 * (p.2.map (spWirePoly C)).prod).sum ∧
      ∀ p ∈ terms,
        p.2.length ≤ 1 + 4 * (16 * varNorm (spCircuitWireVar C w) / t) ∧
        (∀ i : Fin n, (p.2.map fun u => spCircuitWireVar C u i).sum ≤ spCircuitWireVar C w i) ∧
        (∀ u ∈ p.2, P u ∧ varNorm (spCircuitWireVar C u) ≤ t) := by
  obtain ⟨terms, hlen, hpoly, hprops⟩ := expand_balanced_list C P hB ht hstep [w] (by simpa)
  have hpot_le : listPotential C t [w] ≤ 16 * varNorm (spCircuitWireVar C w) := by
    dsimp only [listPotential, listVarSum]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    exact Nat.sub_le _ _
  have hdiv_le : listPotential C t [w] / t ≤ 16 * varNorm (spCircuitWireVar C w) / t :=
    Nat.div_le_div_right hpot_le
  refine ⟨terms, hlen.trans (Nat.pow_le_pow_right hB hdiv_le), ?_, fun p hp => ?_⟩
  · simpa using hpoly
  · obtain ⟨hl, hv, hs⟩ := hprops p hp
    refine ⟨?_, fun i => ?_, hs⟩
    · simp only [List.length_singleton] at hl
      omega
    · simpa using hv i

/-! ### Lemma 21: Depth-4 `ΣΠ(ΣΠ)_t` reduction from balanced circuits -/

private theorem lemma_21_arith_bound {B q D u topFanIn S : ℕ} (hB : 2 ≤ B) (hu : 1 ≤ u)
    (htop : topFanIn ≤ B ^ q) (hsum : S ≤ topFanIn * ((4 + 8 * q) * u)) (h3q : 3 * q ≤ D) :
    S + 1 ≤ u * B ^ (D + 3) := by
  have hlin : 5 + 8 * q ≤ B ^ (2 * q + 3) := by
    have h1 : 1 + 2 * q ≤ 2 ^ (2 * q) := by simpa [add_comm] using nat_add_one_le_two_pow (2 * q)
    have h2 : 5 + 8 * q ≤ 2 ^ 3 * 2 ^ (2 * q) := by nlinarith
    have h3 : 2 ^ 3 * 2 ^ (2 * q) = 2 ^ (2 * q + 3) := by rw [← pow_add, add_comm]
    exact (h2.trans_eq h3).trans (Nat.pow_le_pow_left hB _)
  have hBq : 1 ≤ B ^ q := Nat.one_le_pow q B (by omega)
  have h1_le : 1 ≤ B ^ q * u := by nlinarith
  calc
    S + 1 ≤ topFanIn * ((4 + 8 * q) * u) + 1 := Nat.add_le_add_right hsum 1
    _ ≤ B ^ q * ((4 + 8 * q) * u) + B ^ q * u :=
      Nat.add_le_add (Nat.mul_le_mul_right _ htop) h1_le
    _ = u * (B ^ q * (5 + 8 * q)) := by ring
    _ ≤ u * (B ^ q * B ^ (2 * q + 3)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlin)
    _ = u * B ^ (3 * q + 3) := by rw [← pow_add]; ring_nf
    _ ≤ u * B ^ (D + 3) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))

/-- **Lemma 21 (general balanced circuit)**: given a syntactically multi-`k`-ic circuit `C`
satisfying `HasBalancedStepOn C P B` (`2 ≤ B`) and any `t ≥ 1`, there is an equivalent
syntactically multi-`k`-ic `ΣΠ(ΣΠ)_t` formula `F = Σ_a c_a ∏_b G_{a,b}` (`C' = F.toCircuit`)
whose:
1. top fan-in is at most `B ^ (16 * (k * n) / t)`,
2. gate count is at most `2 ^ t * B ^ (48 * (k * n) / t + 3)` and edge count is at most
   `(t + 1) * 2 ^ t * B ^ (48 * (k * n) / t + 4)`,
3. bottom `ΣΠ` factors `G_{a,b}` each have `productDepth ≤ 1`, `|Var(G_{a,b})| ≤ t`, and compute
   the polynomial of some wire of `C`. -/
theorem lemma_21_of_balanced [CommSemiring K] (C : SPCircuit K n) (P : Wire n C.size → Prop)
    {B k t : ℕ} (hB : 2 ≤ B) (ht : 1 ≤ t) (hmk : IsSyntacticallyMultiKic C k)
    (hstep : HasBalancedStepOn C P B) :
    ∃ (topFanIn : ℕ) (coeffs : Fin topFanIn → K) (mulFanIn : Fin topFanIn → ℕ)
      (factors : ∀ a : Fin topFanIn, Fin (mulFanIn a) → SPFormula K n),
      let C' : SPCircuit K n := (SPFormula.add coeffs fun a => SPFormula.mul (factors a)).toCircuit
      C'.polynomial = C.polynomial ∧ C'.productDepth ≤ 2 ∧ IsSyntacticallyMultiKic C' k ∧
      topFanIn ≤ B ^ (16 * (k * n) / t) ∧
      C'.size ≤ 2 ^ t * B ^ (48 * (k * n) / t + 3) ∧
      spCircuitEdgeCount C' ≤ (t + 1) * 2 ^ t * B ^ (48 * (k * n) / t + 4) ∧
      ∀ a b, (factors a b).productDepth ≤ 1 ∧
        varNorm (spFormulaVar (factors a b)) ≤ t ∧
        ∃ w : Wire n C.size, (factors a b).polynomial = spWirePoly C w := by
  classical
  obtain ⟨terms, hterms_len, hterms_poly, hterms_props⟩ :=
    expand_balanced_wire C P (by omega : 1 ≤ B) ht hstep (C.outputs 0) hstep.1
  set M := varNorm (spCircuitWireVar C (C.outputs 0))
  have hM_le : M ≤ k * n :=
    varNorm_le_mul_of_le fun i => by rw [← spCircuitVar_eq]; exact hmk.out_le i
  set q := 16 * M / t
  have hq_le : q ≤ 16 * (k * n) / t := Nat.div_le_div_right (Nat.mul_le_mul_left 16 hM_le)
  let topFanIn := terms.length
  let coeffs : Fin topFanIn → K := fun a => terms[a.1].1
  let mulFanIn : Fin topFanIn → ℕ := fun a => terms[a.1].2.length
  let factors : ∀ a : Fin topFanIn, Fin (mulFanIn a) → SPFormula K n := fun a b =>
    monomialExpandFormula (spWirePoly C terms[a.1].2[b.1])
  let F : SPFormula K n := SPFormula.add coeffs fun a => SPFormula.mul (factors a)
  have hfac_var : ∀ a b i,
      spFormulaVar (factors a b) i ≤ spCircuitWireVar C terms[a.1].2[b.1] i := by
    intro a b i
    exact monomialExpandFormula_var_le _ _ (fun m hm => mem_support_spWirePoly_le_wireVar C _ hm) i
  have hF_poly : F.polynomial = C.polynomial := by
    rw [← spWirePoly_output, hterms_poly]
    dsimp only [F]
    rw [SPFormula.polynomial_add, Fin.sum_univ_def]
    have hmap : ((List.finRange topFanIn).map fun a =>
        MvPolynomial.C (coeffs a) * (SPFormula.mul (factors a)).polynomial) =
        terms.map fun p => MvPolynomial.C p.1 * (p.2.map (spWirePoly C)).prod := by
      refine List.ext_getElem (by simp [topFanIn]) fun a h₁ h₂ => ?_
      have ha_lt : a < topFanIn := by simpa [topFanIn] using h₂
      simp only [List.getElem_map, coeffs, SPFormula.polynomial_mul, Fin.prod_univ_def]
      have hfr : (List.finRange topFanIn)[a]'(by simpa using ha_lt) = ⟨a, ha_lt⟩ := by simp
      rw [hfr]
      congr 1
      have hm2 : ((List.finRange (mulFanIn ⟨a, ha_lt⟩)).map fun b =>
          (factors ⟨a, ha_lt⟩ b).polynomial) = terms[a].2.map (spWirePoly C) := by
        refine List.ext_getElem (by simp [mulFanIn]) fun b hb₁ hb₂ => ?_
        have hb_lt : b < terms[a].2.length := by simpa using hb₂
        simp only [List.getElem_map, List.getElem_finRange, factors,
          monomialExpandFormula_polynomial]
        rfl
      exact congrArg List.prod hm2
    rw [hmap]
  have hF_depth : F.productDepth ≤ 2 := by
    dsimp only [F]
    rw [SPFormula.productDepth_add]
    refine Finset.sup_le fun a _ => ?_
    rw [SPFormula.productDepth_mul]
    have hsup : (Finset.univ.sup fun b => (factors a b).productDepth) ≤ 1 :=
      Finset.sup_le fun b _ => monomialExpandFormula_productDepth_le _
    omega
  have hF_var : ∀ i, spFormulaVar F i ≤ spCircuitVar C i := by
    intro i
    rw [spCircuitVar_eq]
    dsimp only [F]
    rw [spFormulaVar_add]
    refine Finset.sup_le fun a _ => ?_
    rw [spFormulaVar_mul]
    have hsum : (∑ b : Fin (mulFanIn a), spFormulaVar (factors a b) i) ≤
        (terms[a.1].2.map fun u => spCircuitWireVar C u i).sum := by
      rw [Fin.sum_univ_def]
      have hle : ((List.finRange (mulFanIn a)).map fun b => spFormulaVar (factors a b) i).sum ≤
          ((List.finRange (mulFanIn a)).map fun b =>
            spCircuitWireVar C terms[a.1].2[b.1] i).sum := by
        have haux : ∀ (L : List (Fin (mulFanIn a))),
            (L.map fun b => spFormulaVar (factors a b) i).sum ≤
            (L.map fun b => spCircuitWireVar C terms[a.1].2[b.1] i).sum := by
          intro L
          induction L with
          | nil => simp
          | cons b rest ihr =>
            simp only [List.map_cons, List.sum_cons]
            exact Nat.add_le_add (hfac_var a b i) ihr
        exact haux _
      refine hle.trans (le_of_eq (congrArg List.sum ?_))
      refine List.ext_getElem (by simp [mulFanIn]) fun b hb₁ hb₂ => by simp
    exact hsum.trans ((hterms_props terms[a.1] (List.getElem_mem a.isLt)).2.1 i)
  have h3q : 3 * q ≤ 48 * (k * n) / t := by
    have h1 : 3 * (16 * M / t) ≤ (3 * (16 * M)) / t := by
      refine Nat.le_div_iff_mul_le (by omega : 0 < t) |>.mpr ?_
      have hmul := Nat.div_mul_le_self (16 * M) t
      nlinarith
    have h2 : 3 * (16 * M) ≤ 48 * (k * n) := by omega
    exact h1.trans (Nat.div_le_div_right h2)
  have htop_le_Bq : topFanIn ≤ B ^ q := hterms_len
  have h2t : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by omega)
  have hF_size : F.size ≤ 2 ^ t * B ^ (48 * (k * n) / t + 3) := by
    dsimp only [F]
    rw [SPFormula.add, Formula.size_gate]
    refine lemma_21_arith_bound hB h2t htop_le_Bq ?_ h3q
    have hmul_sz : ∀ a : Fin topFanIn,
        (SPFormula.mul (factors a)).size ≤ (4 + 8 * q) * 2 ^ t := by
      intro a
      rw [SPFormula.mul, Formula.size_gate]
      have hterm : ∀ b : Fin (mulFanIn a), (factors a b).size ≤ 2 ^ t + 1 := by
        intro b
        have hu_t : varNorm (spCircuitWireVar C terms[a.1].2[b.1]) ≤ t :=
          ((hterms_props terms[a.1] (List.getElem_mem a.isLt)).2.2 _ (List.getElem_mem b.isLt)).2
        have hsz := monomialExpandFormula_size_le (spWirePoly C terms[a.1].2[b.1])
          (spCircuitWireVar C terms[a.1].2[b.1])
          (fun m hm => mem_support_spWirePoly_le_wireVar C _ hm)
        exact hsz.trans (Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) hu_t) 1)
      have hlen_a : mulFanIn a ≤ 1 + 4 * q :=
        (hterms_props terms[a.1] (List.getElem_mem a.isLt)).1
      have hsum_a : (∑ b : Fin (mulFanIn a), (factors a b).size) ≤ mulFanIn a * (2 ^ t + 1) :=
        (Finset.sum_le_sum fun b _ => hterm b).trans_eq (by simp)
      nlinarith
    exact (Finset.sum_le_sum fun a _ => hmul_sz a).trans_eq (by simp)
  have hF_nc : F.nodeCount ≤ (t + 1) * 2 ^ t * B ^ (48 * (k * n) / t + 4) := by
    dsimp only [F]
    rw [SPFormula.add, Formula.nodeCount_gate]
    have ht2 : 1 ≤ (t + 1) * 2 ^ t := by nlinarith
    have h3 : (∑ a : Fin topFanIn, (SPFormula.mul (factors a)).nodeCount) + 1 ≤
        (t + 1) * 2 ^ t * B ^ (48 * (k * n) / t + 3) := by
      refine lemma_21_arith_bound hB ht2 htop_le_Bq ?_ h3q
      have hmul_nc : ∀ a : Fin topFanIn,
          (SPFormula.mul (factors a)).nodeCount ≤ (4 + 8 * q) * ((t + 1) * 2 ^ t) := by
        intro a
        rw [SPFormula.mul, Formula.nodeCount_gate]
        have hterm : ∀ b : Fin (mulFanIn a), (factors a b).nodeCount ≤ (t + 1) * 2 ^ t + 1 := by
          intro b
          have hu_t : varNorm (spCircuitWireVar C terms[a.1].2[b.1]) ≤ t :=
            ((hterms_props terms[a.1] (List.getElem_mem a.isLt)).2.2 _ (List.getElem_mem b.isLt)).2
          have hnc : (factors a b).nodeCount ≤
              (varNorm (spCircuitWireVar C terms[a.1].2[b.1]) + 1) *
                2 ^ varNorm (spCircuitWireVar C terms[a.1].2[b.1]) + 1 :=
            monomialExpandFormula_nodeCount_le (spWirePoly C terms[a.1].2[b.1])
              (spCircuitWireVar C terms[a.1].2[b.1])
              (fun m hm => mem_support_spWirePoly_le_wireVar C _ hm)
          have hmul := Nat.mul_le_mul (Nat.add_le_add_right hu_t 1)
            (Nat.pow_le_pow_right (by omega : 1 ≤ 2) hu_t)
          omega
        have hlen_a : mulFanIn a ≤ 1 + 4 * q :=
          (hterms_props terms[a.1] (List.getElem_mem a.isLt)).1
        have hsum_a : (∑ b : Fin (mulFanIn a), (factors a b).nodeCount) ≤
            mulFanIn a * ((t + 1) * 2 ^ t + 1) :=
          (Finset.sum_le_sum fun b _ => hterm b).trans_eq (by simp)
        nlinarith
      exact (Finset.sum_le_sum fun a _ => hmul_nc a).trans_eq (by simp)
    exact h3.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  let C' : SPCircuit K n := F.toCircuit
  have hC'_poly : C'.polynomial = C.polynomial :=
    (SPCircuit.polynomial_toCircuit F).trans hF_poly
  have hC'_depth : C'.productDepth ≤ 2 :=
    (SPCircuit.productDepth_toCircuit_le F).trans hF_depth
  have hC'_mk : IsSyntacticallyMultiKic C' k :=
    isSyntacticallyMultiKic_toCircuit
      (spFormulaIsMultiKic_of_root_le fun i => (hF_var i).trans (hmk.out_le i))
  have hC'_top : topFanIn ≤ B ^ (16 * (k * n) / t) :=
    htop_le_Bq.trans (Nat.pow_le_pow_right (by omega) hq_le)
  have hC'_sz : C'.size ≤ 2 ^ t * B ^ (48 * (k * n) / t + 3) := by
    dsimp only [C']; rw [Formula.size_toCircuit]; exact hF_size
  have hC'_ed : spCircuitEdgeCount C' ≤ (t + 1) * 2 ^ t * B ^ (48 * (k * n) / t + 4) :=
    (Nat.le_of_lt (spCircuitEdgeCount_toCircuit_lt F)).trans hF_nc
  have hC'_fac : ∀ a b, (factors a b).productDepth ≤ 1 ∧
      varNorm (spFormulaVar (factors a b)) ≤ t ∧
      ∃ w : Wire n C.size, (factors a b).polynomial = spWirePoly C w := by
    intro a b
    refine ⟨monomialExpandFormula_productDepth_le _, ?_, terms[a.1].2[b.1],
      monomialExpandFormula_polynomial _⟩
    have hle_w : varNorm (spFormulaVar (factors a b)) ≤
        varNorm (spCircuitWireVar C terms[a.1].2[b.1]) :=
      varNorm_mono fun i => hfac_var a b i
    have hprop := hterms_props terms[a.1] (List.getElem_mem a.isLt)
    exact hle_w.trans (hprop.2.2 terms[a.1].2[b.1] (List.getElem_mem b.isLt)).2
  exact ⟨topFanIn, coeffs, mulFanIn, factors, hC'_poly, hC'_depth, hC'_mk, hC'_top,
    hC'_sz, hC'_ed, hC'_fac⟩

/-- **Lemma 21 (for alternating `IsGateBalanced` circuits from Theorem 20)**. -/
theorem lemma_21_of_gateBalanced [CommSemiring K] (C : SPCircuit K n)
    {B k t : ℕ} (hB : 2 ≤ B) (ht : 1 ≤ t) (hmk : IsSyntacticallyMultiKic C k)
    (hbal : IsGateBalanced C B) :
    ∃ (topFanIn : ℕ) (coeffs : Fin topFanIn → K) (mulFanIn : Fin topFanIn → ℕ)
      (factors : ∀ a : Fin topFanIn, Fin (mulFanIn a) → SPFormula K n),
      let C' : SPCircuit K n := (SPFormula.add coeffs fun a => SPFormula.mul (factors a)).toCircuit
      C'.polynomial = C.polynomial ∧ C'.productDepth ≤ 2 ∧ IsSyntacticallyMultiKic C' k ∧
      topFanIn ≤ B ^ (16 * (k * n) / t) ∧
      C'.size ≤ 2 ^ t * B ^ (48 * (k * n) / t + 3) ∧
      spCircuitEdgeCount C' ≤ (t + 1) * 2 ^ t * B ^ (48 * (k * n) / t + 4) ∧
      ∀ a b, (factors a b).productDepth ≤ 1 ∧
        varNorm (spFormulaVar (factors a b)) ≤ t ∧
        ∃ w : Wire n C.size, (factors a b).polynomial = spWirePoly C w :=
  lemma_21_of_balanced C (IsNonMulWire C) hB ht hmk hbal.hasBalancedStepOn

/-- **Lemma 21 (for literal `IsProductBalanced` circuits)**: matches the verbatim statement of
Lemma 21 via sum-flattening with `B = spCircuitEdgeCount C + 1` (`1 ≤ spCircuitEdgeCount C`
so `B ≥ 2`). -/
theorem lemma_21_of_productBalanced [CommSemiring K] (C : SPCircuit K n)
    {k t : ℕ} (hs : 1 ≤ spCircuitEdgeCount C) (ht : 1 ≤ t) (hmk : IsSyntacticallyMultiKic C k)
    (hbal : IsProductBalanced C) :
    ∃ (topFanIn : ℕ) (coeffs : Fin topFanIn → K) (mulFanIn : Fin topFanIn → ℕ)
      (factors : ∀ a : Fin topFanIn, Fin (mulFanIn a) → SPFormula K n),
      let C' : SPCircuit K n := (SPFormula.add coeffs fun a => SPFormula.mul (factors a)).toCircuit
      C'.polynomial = C.polynomial ∧ C'.productDepth ≤ 2 ∧ IsSyntacticallyMultiKic C' k ∧
      topFanIn ≤ (spCircuitEdgeCount C + 1) ^ (16 * (k * n) / t) ∧
      C'.size ≤ 2 ^ t * (spCircuitEdgeCount C + 1) ^ (48 * (k * n) / t + 3) ∧
      spCircuitEdgeCount C' ≤
        (t + 1) * 2 ^ t * (spCircuitEdgeCount C + 1) ^ (48 * (k * n) / t + 4) ∧
      ∀ a b, (factors a b).productDepth ≤ 1 ∧
        varNorm (spFormulaVar (factors a b)) ≤ t ∧
        ∃ w : Wire n C.size, (factors a b).polynomial = spWirePoly C w :=
  lemma_21_of_balanced C (fun _ => True) (by omega) ht hmk hbal.hasBalancedStepOn


end

end Papers.lipics_icalp_2019_78

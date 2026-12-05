module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingkai Ouyang, David R. White, Earl T.
   Campbell, "Compilation by stochastic Hamiltonian sparsification", arXiv:1910.06255,
   https://arxiv.org/abs/1910.06255, DOI: https://doi.org/10.22331/q-2020-02-27-235. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Fin
public import Papers.arxiv_1910_06255.DiamondNorm
public import Papers.arxiv_1910_06255.DistinctSums

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Logic.Equiv.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SparSto random channels, Bernoulli expectations, and Appendix A identities

Defines the term-wise independent Bernoulli sparsification distribution over `Fin L → Bool`,
the random Liouvillian terms `L̂_j`, the SparSto channel `Ê_s = ½(T̂_{s,→} + T̂_{s,←})`, and its
deterministic R1oTrott counterpart (`main.tex:223-262`). Also proves the Section A.2 leading-order
algebraic decompositions (`A₂` and the nested-commutator identity for `D₅`, `main.tex:698-930`),
together with the public counterexample disproving the `n_j = 0` step in Section A.3 eqs.
(1110)–(1121) (`main.tex:1109-1121`).

## Main definitions

* `Papers.arxiv_1910_06255.termHamiltonian`, `Papers.arxiv_1910_06255.totalHamiltonian`,
  `Papers.arxiv_1910_06255.termLiouvillian`, `Papers.arxiv_1910_06255.totalLiouvillian`:
  Hamiltonian decomposition `H = ∑ h_j P_j` and Liouville generators `L_j`, `L`.
* `Papers.arxiv_1910_06255.bernoulliProdWeight`, `Papers.arxiv_1910_06255.expectBernoulli`:
  exact finite product probability distribution for independent Bernoulli sampling.
* `Papers.arxiv_1910_06255.randomLiouvillianTerm`, `Papers.arxiv_1910_06255.sparStoStep`,
  `Papers.arxiv_1910_06255.sparStoExpectedStep`, `Papers.arxiv_1910_06255.detR1oTrottStep`:
  SparSto and deterministic R1oTrott single-step channels.

## Main results

* `Papers.arxiv_1910_06255.sparStoExpectedStep_eq`: exact factored expectation
  `E[Ê_s] = ½ (∏_{j=1}^L M_j(s) + ∏_{j=L}^1 M_j(s))` with
  `M_j(s) = p_j exp((s/p_j) L_j) + (1 - p_j) id`.
* `Papers.arxiv_1910_06255.A2_diff_eq`, `Papers.arxiv_1910_06255.D5_eq_nested_commutator`:
  Section A.2 algebraic identities.
* `Papers.arxiv_1910_06255.sectionA3_zero_deriv_eq_false` and
  `Papers.arxiv_1910_06255.sectionA3_zero_deriv_norm_bound_false`: formal disproof of the
  `n_j = 0` step in Section A.3 (`main.tex:1109-1121`).
-/

public section

namespace Papers.arxiv_1910_06255

open Matrix

section HamiltonianAndLiouvillian

variable {ι : Type*} {L : ℕ}

/-- Individual Hamiltonian term `H_j = h_j P_j` (`main.tex:191`). -/
def termHamiltonian (P : Fin L → Matrix ι ι ℂ) (h : Fin L → ℝ) (j : Fin L) : Matrix ι ι ℂ :=
  (h j : ℂ) • P j

/-- Total Hamiltonian `H = ∑_{j=1}^L h_j P_j` (`main.tex:182`). -/
def totalHamiltonian (P : Fin L → Matrix ι ι ℂ) (h : Fin L → ℝ) : Matrix ι ι ℂ :=
  ∑ j : Fin L, termHamiltonian P h j

/-- Explicit finite-sum formula for `totalHamiltonian`. -/
theorem totalHamiltonian_eq_sum (P : Fin L → Matrix ι ι ℂ) (h : Fin L → ℝ) :
    totalHamiltonian P h = ∑ j : Fin L, termHamiltonian P h j := by
  rfl

/-- Each term Hamiltonian `h_j P_j` is Hermitian when `P_j` is Hermitian. -/
theorem termHamiltonian_isHermitian {P : Fin L → Matrix ι ι ℂ} {h : Fin L → ℝ}
    (hP : ∀ j, (P j).IsHermitian) (j : Fin L) :
    (termHamiltonian P h j).IsHermitian := by
  unfold termHamiltonian Matrix.IsHermitian
  rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hP j).eq]

/-- The total Hamiltonian `H = ∑ h_j P_j` is Hermitian when each `P_j` is Hermitian. -/
theorem totalHamiltonian_isHermitian {P : Fin L → Matrix ι ι ℂ} {h : Fin L → ℝ}
    (hP : ∀ j, (P j).IsHermitian) :
    (totalHamiltonian P h).IsHermitian := by
  unfold totalHamiltonian Matrix.IsHermitian
  rw [conjTranspose_sum]
  exact Finset.sum_congr rfl fun j _ ↦ termHamiltonian_isHermitian hP j

/-- Individual Liouville operator `L_j = h_j P_j^{Liou}` (`main.tex:227-228`). -/
def termLiouvillian [Fintype ι] (P : Fin L → Matrix ι ι ℂ) (h : Fin L → ℝ) (j : Fin L) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  liouvillian (termHamiltonian P h j)

/-- Explicit formula for `termLiouvillian`. -/
theorem termLiouvillian_eq_liouvillian [Fintype ι] (P : Fin L → Matrix ι ι ℂ) (h : Fin L → ℝ)
    (j : Fin L) :
    termLiouvillian P h j = liouvillian (termHamiltonian P h j) := by
  rfl

/-- Total Liouville operator `L = ∑_{j=1}^L L_j` (`main.tex:231`). -/
def totalLiouvillian [Fintype ι] (P : Fin L → Matrix ι ι ℂ) (h : Fin L → ℝ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  ∑ j : Fin L, termLiouvillian P h j

/-- `totalLiouvillian P h` equals `liouvillian (totalHamiltonian P h)`. -/
theorem totalLiouvillian_eq_liouvillian_totalHamiltonian [Fintype ι] (P : Fin L → Matrix ι ι ℂ)
    (h : Fin L → ℝ) :
    totalLiouvillian P h = liouvillian (totalHamiltonian P h) :=
  (liouvillian_sum Finset.univ (termHamiltonian P h)).symm

/-- Each term Hamiltonian satisfies `‖H_j‖_∞ ≤ h_j` when `‖P_j‖_∞ ≤ 1` and `0 ≤ h_j`. -/
theorem opNorm_termHamiltonian_le [Fintype ι] [DecidableEq ι] {P : Fin L → Matrix ι ι ℂ}
    {h : Fin L → ℝ} (hP_norm : ∀ j, ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (P j)‖ ≤ 1)
    (hh : ∀ j, 0 ≤ h j) (j : Fin L) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (termHamiltonian P h j)‖ ≤ h j := by
  unfold termHamiltonian
  rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hh j)]
  exact mul_le_of_le_one_right (hh j) (hP_norm j)

/-- Diamond-norm bound `‖L_j‖_◇ ≤ 2 h_j` (`main.tex:354, 1127`). -/
theorem diamondNorm_termLiouvillian_le [Fintype ι] [DecidableEq ι] {P : Fin L → Matrix ι ι ℂ}
    {h : Fin L → ℝ} (hP_norm : ∀ j, ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (P j)‖ ≤ 1)
    (hh : ∀ j, 0 ≤ h j) (j : Fin L) :
    diamondNorm (termLiouvillian P h j) ≤ 2 * h j :=
  (diamondNorm_liouvillian_le _).trans
    (mul_le_mul_of_nonneg_left (opNorm_termHamiltonian_le hP_norm hh j) zero_le_two)

end HamiltonianAndLiouvillian

section BernoulliExpectation

variable {L : ℕ}

/-- Product Bernoulli probability weight `∏_{j=1}^L (if ω j then p j else 1 - p j)`. -/
def bernoulliProdWeight (p : Fin L → ℝ) (ω : Fin L → Bool) : ℝ :=
  ∏ j : Fin L, if ω j then p j else 1 - p j

/-- Each product Bernoulli weight is nonnegative when `p j ∈ [0, 1]`. -/
theorem bernoulliProdWeight_nonneg {p : Fin L → ℝ} (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1)
    (ω : Fin L → Bool) : 0 ≤ bernoulliProdWeight p ω := by
  unfold bernoulliProdWeight
  refine Finset.prod_nonneg fun j _ ↦ ?_
  cases ω j
  · simp [sub_nonneg.mpr (hp1 j)]
  · simp [hp0 j]

/-- The product Bernoulli weights sum to `1` over all `ω : Fin L → Bool`. -/
theorem sum_bernoulliProdWeight_eq_one (p : Fin L → ℝ) :
    ∑ ω : Fin L → Bool, bernoulliProdWeight p ω = 1 := by
  unfold bernoulliProdWeight
  rw [← Fintype.prod_sum (fun (j : Fin L) (b : Bool) ↦ if b then p j else 1 - p j)]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  simp

/-- Exact finite expectation over independent Bernoulli coordinates `ω : Fin L → Bool`. -/
def expectBernoulli {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (p : Fin L → ℝ) (X : (Fin L → Bool) → M) : M :=
  ∑ ω : Fin L → Bool, bernoulliProdWeight p ω • X ω

/-- Linearity of `expectBernoulli` with respect to addition. -/
theorem expectBernoulli_add {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (p : Fin L → ℝ) (X Y : (Fin L → Bool) → M) :
    expectBernoulli p (fun ω ↦ X ω + Y ω) = expectBernoulli p X + expectBernoulli p Y := by
  unfold expectBernoulli
  simp_rw [smul_add, Finset.sum_add_distrib]

/-- Linearity of `expectBernoulli` with respect to subtraction. -/
theorem expectBernoulli_sub {M : Type*} [AddCommGroup M] [Module ℝ M]
    (p : Fin L → ℝ) (X Y : (Fin L → Bool) → M) :
    expectBernoulli p (fun ω ↦ X ω - Y ω) = expectBernoulli p X - expectBernoulli p Y := by
  unfold expectBernoulli
  simp_rw [smul_sub, Finset.sum_sub_distrib]

/-- Linearity of `expectBernoulli` with respect to real scalar multiplication. -/
theorem expectBernoulli_smul {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (p : Fin L → ℝ) (c : ℝ) (X : (Fin L → Bool) → M) :
    expectBernoulli p (fun ω ↦ c • X ω) = c • expectBernoulli p X := by
  unfold expectBernoulli
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [smul_comm]

/-- Linearity of `expectBernoulli` over finite sums. -/
theorem expectBernoulli_sum {α M : Type*} [AddCommMonoid M] [Module ℝ M]
    (p : Fin L → ℝ) (s : Finset α) (X : α → (Fin L → Bool) → M) :
    expectBernoulli p (fun ω ↦ ∑ a ∈ s, X a ω) = ∑ a ∈ s, expectBernoulli p (X a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold expectBernoulli
    simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [expectBernoulli_add, ih]

/-- Expectation of a constant random variable equals that constant. -/
theorem expectBernoulli_const {M : Type*} [AddCommMonoid M] [Module ℝ M]
    (p : Fin L → ℝ) (c : M) :
    expectBernoulli p (fun _ ↦ c) = c := by
  unfold expectBernoulli
  rw [← Finset.sum_smul, sum_bernoulliProdWeight_eq_one, one_smul]

/-- Key independence factorization lemma: if `X` does not depend on coordinate `a`, then
`E[g(ω a) * X(ω)] = (p a • g true + (1 - p a) • g false) * E[X]`. -/
theorem expectBernoulli_mul_of_indep {R : Type*} [Semiring R] [Module ℝ R]
    [IsScalarTower ℝ R R] [SMulCommClass ℝ R R]
    (p : Fin L → ℝ) (a : Fin L) (g : Bool → R) (X : (Fin L → Bool) → R)
    (hX : ∀ ω : Fin L → Bool, X (Function.update ω a true) = X ω ∧
      X (Function.update ω a false) = X ω) :
    expectBernoulli p (fun ω ↦ g (ω a) * X ω) =
      (p a • g true + (1 - p a) • g false) * expectBernoulli p X := by
  let e : (Fin L → Bool) ≃ Bool × ({j : Fin L // j ≠ a} → Bool) :=
    Equiv.piSplitAt a (fun _ : Fin L ↦ Bool)
  have he_eq : ∀ (b : Bool) (ω' : {j : Fin L // j ≠ a} → Bool), e.symm (b, ω') a = b := by
    intro b ω'; simp [e, Equiv.piSplitAt]
  have he_ne : ∀ (b : Bool) (ω' : {j : Fin L // j ≠ a} → Bool) (j : Fin L) (hja : j ≠ a),
      e.symm (b, ω') j = ω' ⟨j, hja⟩ := by
    intro b ω' j hja; simp [e, Equiv.piSplitAt, hja]
  let restWeight (ω' : {j : Fin L // j ≠ a} → Bool) : ℝ :=
    ∏ j : {j : Fin L // j ≠ a}, if ω' j then p j.1 else 1 - p j.1
  have hweight : ∀ (b : Bool) (ω' : {j : Fin L // j ≠ a} → Bool),
      bernoulliProdWeight p (e.symm (b, ω')) =
        (if b then p a else 1 - p a) * restWeight ω' := fun b ω' ↦ by
    unfold bernoulliProdWeight restWeight
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
    congr 1
    · rw [he_eq]
    · rw [Finset.prod_subtype (Finset.univ.erase a) (p := fun j ↦ j ≠ a)
        (fun j ↦ by simp [Finset.mem_erase])]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [he_ne b ω' j.1 j.2]
  have hX_const : ∀ (b : Bool) (ω' : {j : Fin L // j ≠ a} → Bool),
      X (e.symm (b, ω')) = X (e.symm (true, ω')) := fun b ω' ↦ by
    have hupd : Function.update (e.symm (b, ω')) a true = e.symm (true, ω') := by
      ext j
      by_cases hja : j = a
      · subst hja
        rw [Function.update_self, he_eq]
      · rw [Function.update_of_ne hja, he_ne b ω' j hja, he_ne true ω' j hja]
    rw [← hupd, (hX (e.symm (b, ω'))).1]
  have hLHS : expectBernoulli p (fun ω ↦ g (ω a) * X ω) =
      ∑ ω' : {j : Fin L // j ≠ a} → Bool,
        (p a • g true + (1 - p a) • g false) * (restWeight ω' • X (e.symm (true, ω'))) := by
    unfold expectBernoulli
    rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun ω' _ ↦ ?_
    rw [Fintype.sum_bool]
    dsimp only
    rw [hweight true ω', hweight false ω', hX_const false ω', he_eq true ω', he_eq false ω']
    simp only [↓reduceIte, Bool.false_eq_true, mul_smul, smul_mul_assoc, mul_smul_comm, add_mul]
    rw [smul_add, smul_comm (restWeight ω'), smul_comm (restWeight ω')]
  have hRHS : expectBernoulli p X =
      ∑ ω' : {j : Fin L // j ≠ a} → Bool, restWeight ω' • X (e.symm (true, ω')) := by
    unfold expectBernoulli
    rw [← e.symm.sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun ω' _ ↦ ?_
    rw [Fintype.sum_bool, hweight true ω', hweight false ω', hX_const false ω']
    simp only [↓reduceIte, Bool.false_eq_true, ← add_smul, ← add_mul, add_sub_cancel, one_mul]
  rw [hLHS, hRHS, Finset.mul_sum]

/-- Product of expectations over any duplicate-free list of coordinate indices. -/
theorem expectBernoulli_listProd_nodup {R : Type*} [Semiring R] [Module ℝ R]
    [IsScalarTower ℝ R R] [SMulCommClass ℝ R R]
    (p : Fin L → ℝ) (f : Fin L → Bool → R) (l : List (Fin L)) (hl : l.Nodup) :
    expectBernoulli p (fun ω ↦ (l.map fun j ↦ f j (ω j)).prod) =
      (l.map fun j ↦ p j • f j true + (1 - p j) • f j false).prod := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    exact expectBernoulli_const p 1
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.prod_cons]
    have hind : ∀ ω : Fin L → Bool,
        (t.map fun j ↦ f j (Function.update ω a true j)).prod =
          (t.map fun j ↦ f j (ω j)).prod ∧
        (t.map fun j ↦ f j (Function.update ω a false j)).prod =
          (t.map fun j ↦ f j (ω j)).prod := fun ω ↦ by
      constructor <;>
      · congr 1
        refine List.map_congr_left fun j hj ↦ ?_
        have hja : j ≠ a := fun heq ↦ hl.1 (heq ▸ hj)
        rw [Function.update_of_ne hja]
    rw [expectBernoulli_mul_of_indep p a (f a) (fun ω ↦ (t.map fun j ↦ f j (ω j)).prod) hind,
      ih hl.2]

/-- Expectation of a function of a single coordinate `ω j`. -/
theorem expectBernoulli_single {R : Type*} [Semiring R] [Module ℝ R]
    [IsScalarTower ℝ R R] [SMulCommClass ℝ R R]
    (p : Fin L → ℝ) (j : Fin L) (g : Bool → R) :
    expectBernoulli p (fun ω ↦ g (ω j)) = p j • g true + (1 - p j) • g false := by
  have h := expectBernoulli_listProd_nodup p (fun _ ↦ g) [j] (List.nodup_singleton j)
  simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using h

/-- Expectation of a product of two distinct coordinates factors. -/
theorem expectBernoulli_pair_ne {R : Type*} [Semiring R] [Module ℝ R]
    [IsScalarTower ℝ R R] [SMulCommClass ℝ R R]
    (p : Fin L → ℝ) {j k : Fin L} (hjk : j ≠ k) (g₁ g₂ : Bool → R) :
    expectBernoulli p (fun ω ↦ g₁ (ω j) * g₂ (ω k)) =
      (p j • g₁ true + (1 - p j) • g₁ false) * (p k • g₂ true + (1 - p k) • g₂ false) := by
  have hnd : ([j, k] : List (Fin L)).Nodup := by simp [hjk]
  let f : Fin L → Bool → R := fun i b ↦ if i = j then g₁ b else g₂ b
  have h := expectBernoulli_listProd_nodup p f [j, k] hnd
  have hjk' : k ≠ j := hjk.symm
  simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, f,
    ↓reduceIte, hjk'] using h

/-- Expectation of a product of three pairwise-distinct coordinates factors. -/
theorem expectBernoulli_triple_distinct {R : Type*} [Semiring R] [Module ℝ R]
    [IsScalarTower ℝ R R] [SMulCommClass ℝ R R]
    (p : Fin L → ℝ) {j k l : Fin L} (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (g₁ g₂ g₃ : Bool → R) :
    expectBernoulli p (fun ω ↦ g₁ (ω j) * g₂ (ω k) * g₃ (ω l)) =
      (p j • g₁ true + (1 - p j) • g₁ false) *
      (p k • g₂ true + (1 - p k) • g₂ false) *
      (p l • g₃ true + (1 - p l) • g₃ false) := by
  have hnd : ([j, k, l] : List (Fin L)).Nodup := by simp [hjk, hjl, hkl]
  let f : Fin L → Bool → R := fun i b ↦ if i = j then g₁ b else if i = k then g₂ b else g₃ b
  have h := expectBernoulli_listProd_nodup p f [j, k, l] hnd
  have hkj : k ≠ j := hjk.symm
  have hlj : l ≠ j := hjl.symm
  have hlk : l ≠ k := hkl.symm
  simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc, f,
    ↓reduceIte, hkj, hlj, hlk] using h

end BernoulliExpectation

section SparStoChannels

variable {ι : Type*} [Fintype ι] {L : ℕ}

/-- Random sparsified Liouville term `L̂_j(ω)` (`main.tex:239-244`):
equals `(1 / p_j) • L_j` when `ω j = true` (probability `p_j`) and `0` otherwise. -/
noncomputable def randomLiouvillianTerm (P : Fin L → Matrix ι ι ℂ) (h p : Fin L → ℝ)
    (ω : Fin L → Bool) (j : Fin L) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  if ω j then (p j)⁻¹ • termLiouvillian P h j else 0

/-- Unbiasedness `E[L̂_j] = L_j` (`main.tex:246`). -/
theorem expectBernoulli_randomLiouvillianTerm (P : Fin L → Matrix ι ι ℂ) (h : Fin L → ℝ)
    {p : Fin L → ℝ} (hp : ∀ j, p j ≠ 0) (j : Fin L) :
    expectBernoulli p (fun ω ↦ randomLiouvillianTerm P h p ω j) = termLiouvillian P h j := by
  have h1 := expectBernoulli_single p j
    (fun b ↦ if b then (p j)⁻¹ • termLiouvillian P h j else 0)
  simpa [randomLiouvillianTerm, smul_smul, mul_inv_cancel₀ (hp j)] using h1

/-- Higher-moment expectation `E[L̂_j^(k+1)] = (p_j^k)⁻¹ • L_j^(k+1)` (`main.tex:343, 736, 783`). -/
theorem expectBernoulli_randomLiouvillianTerm_pow (P : Fin L → Matrix ι ι ℂ) (h : Fin L → ℝ)
    {p : Fin L → ℝ} (hp : ∀ j, p j ≠ 0) (j : Fin L) (k : ℕ) :
    expectBernoulli p (fun ω ↦ randomLiouvillianTerm P h p ω j ^ (k + 1)) =
      (p j ^ k)⁻¹ • termLiouvillian P h j ^ (k + 1) := by
  have hpow : ∀ b : Bool,
      (if b then (p j)⁻¹ • termLiouvillian P h j else (0 : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) ^
          (k + 1) =
        if b then (p j ^ (k + 1))⁻¹ • termLiouvillian P h j ^ (k + 1) else 0 := fun b ↦ by
    cases b
    · simp [zero_pow (Nat.succ_ne_zero k)]
    · simp [smul_pow, inv_pow]
  have h1 := expectBernoulli_single p j
    (fun b ↦ if b then (p j ^ (k + 1))⁻¹ • termLiouvillian P h j ^ (k + 1) else 0)
  have h2 : expectBernoulli p (fun ω ↦ randomLiouvillianTerm P h p ω j ^ (k + 1)) =
      p j • ((p j ^ (k + 1))⁻¹ • termLiouvillian P h j ^ (k + 1)) := by
    simp_rw [randomLiouvillianTerm, hpow]
    simpa using h1
  rw [h2, smul_smul]
  congr 1
  rw [pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ (hp j), one_mul]

section ChannelExponentials

variable [DecidableEq ι]

/-- Forward SparSto Trotter product `T̂_{s,→}(ω) = ∏_{j=1}^L exp(s L̂_j(ω))` (`main.tex:248`). -/
noncomputable def sparStoForward (P : Fin L → Matrix ι ι ℂ) (h p : Fin L → ℝ) (s : ℝ)
    (ω : Fin L → Bool) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  ((List.finRange L).map fun j ↦ superOpExp (s • randomLiouvillianTerm P h p ω j)).prod

/-- Backward SparSto Trotter product `T̂_{s,←}(ω) = ∏_{j=L}^1 exp(s L̂_j(ω))` (`main.tex:249`). -/
noncomputable def sparStoBackward (P : Fin L → Matrix ι ι ℂ) (h p : Fin L → ℝ) (s : ℝ)
    (ω : Fin L → Bool) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  ((List.finRange L).reverse.map fun j ↦ superOpExp (s • randomLiouvillianTerm P h p ω j)).prod

/-- Single random step of SparSto `Ê_s(ω) = ½ (T̂_{s,→}(ω) + T̂_{s,←}(ω))` (`main.tex:253`). -/
noncomputable def sparStoStep (P : Fin L → Matrix ι ι ℂ) (h p : Fin L → ℝ) (s : ℝ)
    (ω : Fin L → Bool) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  ((1 / 2 : ℝ)) • (sparStoForward P h p s ω + sparStoBackward P h p s ω)

/-- Expected single step of SparSto `E[Ê_s]` (`main.tex:269, 324`). -/
noncomputable def sparStoExpectedStep (P : Fin L → Matrix ι ι ℂ) (h p : Fin L → ℝ) (s : ℝ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  expectBernoulli p (sparStoStep P h p s)

/-- Expected single-term factor `M_j(s) = p_j exp((s / p_j) L_j) + (1 - p_j) id`. -/
noncomputable def expectedFactor (P : Fin L → Matrix ι ι ℂ) (h p : Fin L → ℝ) (s : ℝ)
    (j : Fin L) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  p j • superOpExp ((s / p j) • termLiouvillian P h j) + (1 - p j) • LinearMap.id

/-- Explicit formula for `expectedFactor`. -/
theorem expectedFactor_eq (P : Fin L → Matrix ι ι ℂ) (h p : Fin L → ℝ) (s : ℝ) (j : Fin L) :
    expectedFactor P h p s j =
      p j • superOpExp ((s / p j) • termLiouvillian P h j) + (1 - p j) • LinearMap.id := by
  rfl

/-- Deterministic forward Trotter step `T_{s,→} = ∏_{j=1}^L exp(s L_j)` (`main.tex:233`). -/
noncomputable def detForward (P : Fin L → Matrix ι ι ℂ) (h : Fin L → ℝ) (s : ℝ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  ((List.finRange L).map fun j ↦ superOpExp (s • termLiouvillian P h j)).prod

/-- Explicit list-product formula for `detForward`. -/
theorem detForward_eq (P : Fin L → Matrix ι ι ℂ) (h : Fin L → ℝ) (s : ℝ) :
    detForward P h s =
      ((List.finRange L).map fun j ↦ superOpExp (s • termLiouvillian P h j)).prod := by
  rfl

/-- Deterministic backward Trotter step `T_{s,←} = ∏_{j=L}^1 exp(s L_j)` (`main.tex:234`). -/
noncomputable def detBackward (P : Fin L → Matrix ι ι ℂ) (h : Fin L → ℝ) (s : ℝ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  ((List.finRange L).reverse.map fun j ↦ superOpExp (s • termLiouvillian P h j)).prod

/-- Explicit list-product formula for `detBackward`. -/
theorem detBackward_eq (P : Fin L → Matrix ι ι ℂ) (h : Fin L → ℝ) (s : ℝ) :
    detBackward P h s =
      ((List.finRange L).reverse.map fun j ↦ superOpExp (s • termLiouvillian P h j)).prod := by
  rfl

/-- Deterministic randomized first-order Trotter (`R1oTrott`) single step
`½ (T_{s,→} + T_{s,←})` (`main.tex:234`). -/
noncomputable def detR1oTrottStep (P : Fin L → Matrix ι ι ℂ) (h : Fin L → ℝ) (s : ℝ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  ((1 / 2 : ℝ)) • (detForward P h s + detBackward P h s)

/-- Explicit symmetrized average formula for `detR1oTrottStep`. -/
theorem detR1oTrottStep_eq (P : Fin L → Matrix ι ι ℂ) (h : Fin L → ℝ) (s : ℝ) :
    detR1oTrottStep P h s = ((1 / 2 : ℝ)) • (detForward P h s + detBackward P h s) := by
  rfl

/-- Exact single-factor expectation:
`E[exp(s • L̂_j)] = p_j • exp((s / p_j) • L_j) + (1 - p_j) • id`. -/
theorem expectBernoulli_exp_randomLiouvillianTerm (P : Fin L → Matrix ι ι ℂ) (h p : Fin L → ℝ)
    (s : ℝ) (j : Fin L) :
    expectBernoulli p (fun ω ↦ superOpExp (s • randomLiouvillianTerm P h p ω j)) =
      expectedFactor P h p s j := by
  have h1 := expectBernoulli_single p j
    (fun b ↦ superOpExp (s • if b then (p j)⁻¹ • termLiouvillian P h j else 0))
  simpa [randomLiouvillianTerm, expectedFactor, smul_smul, div_eq_mul_inv] using h1

/-- Exact factored form of the expected SparSto single step `E[Ê_s]`. -/
theorem sparStoExpectedStep_eq (P : Fin L → Matrix ι ι ℂ) (h p : Fin L → ℝ) (s : ℝ) :
    sparStoExpectedStep P h p s =
      ((1 / 2 : ℝ)) • (((List.finRange L).map (expectedFactor P h p s)).prod +
        ((List.finRange L).reverse.map (expectedFactor P h p s)).prod) := by
  unfold sparStoExpectedStep sparStoStep
  rw [expectBernoulli_smul, expectBernoulli_add]
  have hterm : ∀ j : Fin L,
      p j • superOpExp (s • if true then (p j)⁻¹ • termLiouvillian P h j else 0) +
        (1 - p j) • superOpExp (s • if false then (p j)⁻¹ • termLiouvillian P h j else 0) =
      expectedFactor P h p s j := fun j ↦ by
    unfold expectedFactor
    simp only [↓reduceIte, Bool.false_eq_true, smul_zero, superOpExp_zero, smul_smul,
      div_eq_mul_inv]
  have hfwd : expectBernoulli p (sparStoForward P h p s) =
      ((List.finRange L).map (expectedFactor P h p s)).prod := by
    unfold sparStoForward randomLiouvillianTerm
    rw [expectBernoulli_listProd_nodup p
      (fun j b ↦ superOpExp (s • if b then (p j)⁻¹ • termLiouvillian P h j else 0))
      (List.finRange L) (List.nodup_finRange L)]
    congr 1
    exact List.map_congr_left fun j _ ↦ hterm j
  have hbwd : expectBernoulli p (sparStoBackward P h p s) =
      ((List.finRange L).reverse.map (expectedFactor P h p s)).prod := by
    unfold sparStoBackward randomLiouvillianTerm
    rw [expectBernoulli_listProd_nodup p
      (fun j b ↦ superOpExp (s • if b then (p j)⁻¹ • termLiouvillian P h j else 0))
      (List.finRange L).reverse (List.nodup_reverse.mpr (List.nodup_finRange L))]
    congr 1
    exact List.map_congr_left fun j _ ↦ hterm j
  rw [hfwd, hbwd]

/-- When all probabilities equal `1`, `sparStoExpectedStep` equals `detR1oTrottStep`
(`main.tex:361`). -/
theorem sparStoExpectedStep_eq_detR1oTrottStep_of_prob_one (P : Fin L → Matrix ι ι ℂ)
    (h : Fin L → ℝ) (s : ℝ) :
    sparStoExpectedStep P h (fun _ ↦ 1) s = detR1oTrottStep P h s := by
  rw [sparStoExpectedStep_eq]
  have hfac : expectedFactor P h (fun _ ↦ 1) s =
      fun j ↦ superOpExp (s • termLiouvillian P h j) :=
    funext fun j ↦ by simp [expectedFactor]
  unfold detR1oTrottStep detForward detBackward
  rw [hfac]

/-- Each expected factor `M_j(s)` is a diamond-norm contraction. -/
theorem diamondNorm_expectedFactor_le_one {P : Fin L → Matrix ι ι ℂ} {h p : Fin L → ℝ}
    (hP : ∀ j, (P j).IsHermitian) (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1)
    (s : ℝ) (j : Fin L) :
    diamondNorm (expectedFactor P h p s j) ≤ 1 := by
  unfold expectedFactor
  refine (diamondNorm_add_le _ _).trans ?_
  rw [diamondNorm_real_smul, diamondNorm_real_smul, abs_of_nonneg (hp0 j),
    abs_of_nonneg (sub_nonneg.mpr (hp1 j))]
  have h1 : diamondNorm (superOpExp ((s / p j) • termLiouvillian P h j)) ≤ 1 :=
    diamondNorm_superOpExp_smul_liouvillian_le_one (termHamiltonian_isHermitian hP j) (s / p j)
  have h2 : diamondNorm (LinearMap.id : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) ≤ 1 :=
    diamondNorm_id_le_one
  nlinarith [hp0 j, hp1 j]

/-- The expected SparSto single step `E[Ê_s]` is a diamond-norm contraction. -/
theorem diamondNorm_sparStoExpectedStep_le_one {P : Fin L → Matrix ι ι ℂ} {h p : Fin L → ℝ}
    (hP : ∀ j, (P j).IsHermitian) (hp0 : ∀ j, 0 ≤ p j) (hp1 : ∀ j, p j ≤ 1) (s : ℝ) :
    diamondNorm (sparStoExpectedStep P h p s) ≤ 1 := by
  rw [sparStoExpectedStep_eq, diamondNorm_real_smul, abs_of_nonneg (by positivity)]
  have hfwd : diamondNorm ((List.finRange L).map (expectedFactor P h p s)).prod ≤ 1 :=
    diamondNorm_listProd_le_one _ fun Φ hΦ ↦ by
      rcases List.mem_map.mp hΦ with ⟨j, _, rfl⟩
      exact diamondNorm_expectedFactor_le_one hP hp0 hp1 s j
  have hbwd : diamondNorm ((List.finRange L).reverse.map (expectedFactor P h p s)).prod ≤ 1 :=
    diamondNorm_listProd_le_one _ fun Φ hΦ ↦ by
      rcases List.mem_map.mp hΦ with ⟨j, _, rfl⟩
      exact diamondNorm_expectedFactor_le_one hP hp0 hp1 s j
  have hsum := diamondNorm_add_le
    ((List.finRange L).map (expectedFactor P h p s)).prod
    ((List.finRange L).reverse.map (expectedFactor P h p s)).prod
  linarith

/-- The deterministic R1oTrott single step is a diamond-norm contraction. -/
theorem diamondNorm_detR1oTrottStep_le_one {P : Fin L → Matrix ι ι ℂ} {h : Fin L → ℝ}
    (hP : ∀ j, (P j).IsHermitian) (s : ℝ) :
    diamondNorm (detR1oTrottStep P h s) ≤ 1 := by
  rw [← sparStoExpectedStep_eq_detR1oTrottStep_of_prob_one]
  exact diamondNorm_sparStoExpectedStep_le_one hP (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl) s

end ChannelExponentials

end SparStoChannels

section AppendixA2Algebra

variable {ι : Type*} [Fintype ι] {L : ℕ}

/-- Scaled second-order series coefficient `2! Â₂(ω)` (`main.tex:698`). -/
noncomputable def twoFactA2Hat (P : Fin L → Matrix ι ι ℂ) (h p : Fin L → ℝ)
    (ω : Fin L → Bool) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  (∑ j : Fin L, randomLiouvillianTerm P h p ω j ^ 2) +
    ∑ j : Fin L, ∑ k ∈ Finset.univ.erase j,
      randomLiouvillianTerm P h p ω j * randomLiouvillianTerm P h p ω k

/-- Scaled third-order series coefficient `3! Â₃(ω)` (`main.tex:699-706`). -/
noncomputable def threeFactA3Hat (P : Fin L → Matrix ι ι ℂ) (h p : Fin L → ℝ)
    (ω : Fin L → Bool) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  (∑ j : Fin L, randomLiouvillianTerm P h p ω j ^ 3) +
  ((3 / 2 : ℝ)) • (∑ j : Fin L, ∑ k ∈ Finset.univ.erase j,
    (randomLiouvillianTerm P h p ω j ^ 2 * randomLiouvillianTerm P h p ω k +
      randomLiouvillianTerm P h p ω j * randomLiouvillianTerm P h p ω k ^ 2)) +
  (3 : ℝ) • (∑ j : Fin L, ∑ k : Fin L, ∑ l : Fin L,
    if (j < k ∧ k < l) ∨ (l < k ∧ k < j) then
      randomLiouvillianTerm P h p ω j * randomLiouvillianTerm P h p ω k *
        randomLiouvillianTerm P h p ω l
    else 0)

/-- **Section A.2, eq. (A.14) (`\label{eq:diff-order2}`, `main.tex:738-741`)**:
`L² - E[2! Â₂] = ∑_{j=1}^L (1 - 1 / p_j) L_j²`. -/
theorem A2_diff_eq (P : Fin L → Matrix ι ι ℂ) (h : Fin L → ℝ) {p : Fin L → ℝ}
    (hp : ∀ j, p j ≠ 0) :
    totalLiouvillian P h ^ 2 - expectBernoulli p (twoFactA2Hat P h p) =
      ∑ j : Fin L, (1 - (p j)⁻¹) • termLiouvillian P h j ^ 2 := by
  have hL2 : totalLiouvillian P h ^ 2 =
      (∑ j : Fin L, termLiouvillian P h j ^ 2) +
        ∑ j : Fin L, ∑ k ∈ Finset.univ.erase j,
          termLiouvillian P h j * termLiouvillian P h k := by
    unfold totalLiouvillian
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hsplit : ∀ j : Fin L,
        ∑ k : Fin L, termLiouvillian P h j * termLiouvillian P h k =
          termLiouvillian P h j ^ 2 +
            ∑ k ∈ Finset.univ.erase j, termLiouvillian P h j * termLiouvillian P h k := fun j ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), sq]
    simp_rw [hsplit, Finset.sum_add_distrib]
  have hE : expectBernoulli p (twoFactA2Hat P h p) =
      (∑ j : Fin L, (p j)⁻¹ • termLiouvillian P h j ^ 2) +
        ∑ j : Fin L, ∑ k ∈ Finset.univ.erase j,
          termLiouvillian P h j * termLiouvillian P h k := by
    unfold twoFactA2Hat
    rw [expectBernoulli_add, expectBernoulli_sum, expectBernoulli_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simpa only [pow_one] using expectBernoulli_randomLiouvillianTerm_pow P h hp j 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [expectBernoulli_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hjk : j ≠ k := (Finset.ne_of_mem_erase hk).symm
      have hpair := expectBernoulli_pair_ne p hjk
        (fun b ↦ if b then (p j)⁻¹ • termLiouvillian P h j else 0)
        (fun b ↦ if b then (p k)⁻¹ • termLiouvillian P h k else 0)
      simpa [randomLiouvillianTerm, smul_smul, mul_inv_cancel₀ (hp j),
        mul_inv_cancel₀ (hp k)] using hpair
  rw [hL2, hE, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sub_smul, one_smul]

/-- The triple-distinct third-order discrepancy term `D₅` (`main.tex:774-779`). -/
noncomputable def D5Term (P : Fin L → Matrix ι ι ℂ) (h : Fin L → ℝ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  ∑ j : Fin L, ∑ k : Fin L, ∑ l : Fin L,
    if j < k ∧ k < l then
      termLiouvillian P h k * termLiouvillian P h j * termLiouvillian P h l +
      termLiouvillian P h l * termLiouvillian P h j * termLiouvillian P h k +
      termLiouvillian P h j * termLiouvillian P h l * termLiouvillian P h k +
      termLiouvillian P h k * termLiouvillian P h l * termLiouvillian P h j -
      (2 : ℝ) • (termLiouvillian P h j * termLiouvillian P h k * termLiouvillian P h l +
        termLiouvillian P h l * termLiouvillian P h k * termLiouvillian P h j)
    else 0

/-- **Section A.2, eq. (A.40) (`\label{eq:commutator-bound}`, `main.tex:923-929`)**:
`D₅ = ∑_{j < k < l} ([L_l, [L_j, L_k]] + [[L_k, L_l], L_j])`. -/
theorem D5_eq_nested_commutator (P : Fin L → Matrix ι ι ℂ) (h : Fin L → ℝ) :
    D5Term P h =
      ∑ j : Fin L, ∑ k : Fin L, ∑ l : Fin L,
        if j < k ∧ k < l then
          let Lj := termLiouvillian P h j
          let Lk := termLiouvillian P h k
          let Ll := termLiouvillian P h l
          (Ll * (Lj * Lk - Lk * Lj) - (Lj * Lk - Lk * Lj) * Ll) +
            ((Lk * Ll - Ll * Lk) * Lj - Lj * (Lk * Ll - Ll * Lk))
        else 0 := by
  unfold D5Term
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun l _ ↦ ?_
  split_ifs
  · set Lj := termLiouvillian P h j
    set Lk := termLiouvillian P h k
    set Ll := termLiouvillian P h l
    have h2 : (2 : ℝ) • (Lj * Lk * Ll + Ll * Lk * Lj) =
        (Lj * Lk * Ll + Lj * Lk * Ll) + (Ll * Lk * Lj + Ll * Lk * Lj) := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
      abel
    rw [h2]
    simp only [mul_sub, sub_mul, mul_assoc]
    abel
  · rfl

end AppendixA2Algebra

section AppendixA3Counterexample

/-- **Refutation of Section A.3 eq. (1110)/(1112) (`main.tex:1109-1112`) for `n_j = 0`**:
Whenever `0 < p_j < 1` on any nonempty Hilbert space, `E[exp(s • L̂_j)]` is strictly different from
`p_j • exp((s / p_j) • L_j)` because the dropped `(1 - p_j) • id` term is nonzero. -/
theorem sectionA3_zero_deriv_eq_false {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {L : ℕ} (P : Fin L → Matrix ι ι ℂ) (h p : Fin L → ℝ) (s : ℝ) (j : Fin L)
    (hp_lt : p j < 1) :
    expectBernoulli p (fun ω ↦ superOpExp (s • randomLiouvillianTerm P h p ω j)) ≠
      p j • superOpExp ((s / p j) • termLiouvillian P h j) := by
  rw [expectBernoulli_exp_randomLiouvillianTerm]
  unfold expectedFactor
  intro heq
  have hzero : ((1 - p j : ℝ)) • (LinearMap.id : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) = 0 := by
    have h1 := sub_eq_zero.mpr heq
    simpa only [add_sub_cancel_left] using h1
  have hdn : diamondNorm (((1 - p j : ℝ)) • (LinearMap.id : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)) = 0 :=
    by rw [hzero, diamondNorm_zero]
  rw [diamondNorm_real_smul, diamondNorm_id, mul_one, abs_of_pos (sub_pos.mpr hp_lt)] at hdn
  linarith

/-- Single-qubit Pauli-`Z` matrix `diag(1, -1)` on `Fin 2`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![1, -1]

/-- Pauli-`Z` is Hermitian. -/
theorem pauliZ_isHermitian : pauliZ.IsHermitian := by
  unfold pauliZ Matrix.IsHermitian
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]

/-- Pauli-`Z` has `L²` operator norm at most `1` (in fact equal to `1`). -/
theorem opNorm_pauliZ_le_one :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) pauliZ‖ ≤ 1 := by
  open scoped Matrix.Norms.L2Operator in
  have h : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) pauliZ‖ = ‖(![1, -1] : Fin 2 → ℂ)‖ := by
    unfold pauliZ
    simpa only [Matrix.cstar_norm_def] using Matrix.l2_opNorm_diagonal (![1, -1] : Fin 2 → ℂ)
  rw [h]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
  fin_cases i <;> simp

/-- **Refutation of Section A.3 eq. (1120) (`main.tex:1115-1121`) for `n_j = 0`**:
On the genuine qubit Hamiltonian with `L = 3`, `P_j = Z` (Hermitian, `‖P_j‖_∞ ≤ 1`), `h_j = 1`,
`p_j = 1/2`, and `s = 1` (satisfying all standing hypotheses of `arXiv:1910.06255`), the exact
diamond norm `‖E[exp(s • L̂₀)]‖_◇` equals `1`, contradicting the claimed upper bound `p₀ = 1/2`. -/
theorem sectionA3_zero_deriv_norm_bound_false :
    let P : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ pauliZ
    let h : Fin 3 → ℝ := fun _ ↦ 1
    let p : Fin 3 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let s : ℝ := 1
    (∀ j, (P j).IsHermitian) ∧
    (∀ j, ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (P j)‖ ≤ 1) ∧
    (∀ j, 0 < h j) ∧
    (∀ j, 0 < p j ∧ p j ≤ 1) ∧
    diamondNorm (expectBernoulli p (fun ω ↦ superOpExp (s • randomLiouvillianTerm P h p ω 0))) =
      1 ∧
    ¬ (diamondNorm
        (expectBernoulli p (fun ω ↦ superOpExp (s • randomLiouvillianTerm P h p ω 0))) ≤ p 0) := by
  open scoped MatrixOrder ComplexOrder Kronecker in
  intro P h p s
  have heq :
      diamondNorm
        (expectBernoulli p (fun ω ↦ superOpExp (s • randomLiouvillianTerm P h p ω 0))) = 1 := by
    rw [expectBernoulli_exp_randomLiouvillianTerm]
    refine le_antisymm
      (diamondNorm_expectedFactor_le_one (fun _ ↦ pauliZ_isHermitian)
        (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) s 0) ?_
    set E : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.single (0, 0) (0, 0) (1 : ℂ)
    have hE_herm : E.IsHermitian := by
      ext a b; simp [E, Matrix.single, and_comm]
    have hE_sq : E * E = E := by
      ext a b
      simp only [Matrix.mul_apply, E, Matrix.single, Matrix.of_apply]
      rw [Finset.sum_eq_single (0, 0)]
      · by_cases ha : (0, 0) = a <;> by_cases hb : (0, 0) = b <;> simp [ha, hb]
      · intro r _ hr; simp [Ne.symm hr]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hE_psd : E.PosSemidef := by
      have hE2 : Eᴴ * E = E := by rw [hE_herm.eq, hE_sq]
      exact hE2 ▸ Matrix.posSemidef_conjTranspose_mul_self E
    have hE_norm : E.traceNorm = 1 := by
      have hsqrt : CFC.sqrt (Eᴴ * E) = E := by
        apply CFC.sqrt_unique _ hE_psd.nonneg
        rw [hE_herm.eq, hE_sq]
      unfold Matrix.traceNorm
      rw [hsqrt]
      simp [Matrix.trace, Matrix.diag, E, Matrix.single]
    have hfix_exp :
        superOpExp ((s / p 0) • termLiouvillian P h 0) (Matrix.single 0 0 (1 : ℂ)) =
          Matrix.single 0 0 (1 : ℂ) := by
      unfold termLiouvillian
      rw [superOpExp_smul_liouvillian
        (termHamiltonian_isHermitian (fun _ ↦ pauliZ_isHermitian) 0)]
      have hdiag : ((-Complex.I * ((s / p 0 : ℝ) : ℂ)) • termHamiltonian P h 0) =
          Matrix.diagonal (fun i : Fin 2 ↦ (-Complex.I * ((s / p 0 : ℝ) : ℂ)) *
            (![1, -1] : Fin 2 → ℂ) i) := by
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [termHamiltonian, P, h, pauliZ, Matrix.diagonal]
      have hU : NormedSpace.exp ((-Complex.I * ((s / p 0 : ℝ) : ℂ)) • termHamiltonian P h 0) ∈
          unitaryGroup (Fin 2) ℂ :=
        exp_neg_I_smul_mem_unitaryGroup
          (termHamiltonian_isHermitian (fun _ ↦ pauliZ_isHermitian) 0) _
      have hUU : NormedSpace.exp ((-Complex.I * ((s / p 0 : ℝ) : ℂ)) • termHamiltonian P h 0) *
          (NormedSpace.exp ((-Complex.I * ((s / p 0 : ℝ) : ℂ)) • termHamiltonian P h 0))ᴴ = 1 := by
        simpa [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hU
      rw [hdiag, Matrix.exp_diagonal] at hUU
      have h00 := congrFun (congrFun hUU 0) 0
      rw [unitaryChannel_apply, hdiag, Matrix.exp_diagonal]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, Matrix.diagonal, Matrix.single, Fin.sum_univ_two]
      simpa [Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_two] using h00
    have hfix_fac :
        expectedFactor P h p s 0 (Matrix.single 0 0 (1 : ℂ)) = Matrix.single 0 0 (1 : ℂ) := by
      unfold expectedFactor
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, hfix_exp,
        ← add_smul, add_sub_cancel, one_smul]
    have hE_kron :
        E = Matrix.single (0 : Fin 2) 0 (1 : ℂ) ⊗ₖ Matrix.single (0 : Fin 2) 0 (1 : ℂ) := by
      ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
        simp [E, Matrix.single, Matrix.kroneckerMap_apply]
    have hfix_E : tensorId (Fin 2) (expectedFactor P h p s 0) E = E := by
      rw [hE_kron, tensorId_kronecker, hfix_fac]
    have hle := traceNorm_tensorId_le_diamondNorm_mul (expectedFactor P h p s 0) E
    rw [hfix_E, hE_norm, mul_one] at hle
    exact hle
  refine ⟨fun _ ↦ pauliZ_isHermitian, fun _ ↦ opNorm_pauliZ_le_one, fun _ ↦ zero_lt_one,
    fun _ ↦ ⟨by norm_num, by norm_num⟩, heq, ?_⟩
  rw [heq]
  norm_num [p]

end AppendixA3Counterexample

end Papers.arxiv_1910_06255

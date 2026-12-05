module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zekun Ye, Yunqi Huang, Lvzhou Li, and
   Yuyi Wang, "Query complexity of generalized Simon's problem", arXiv:1907.07367v6
   (Information and Computation, 104790, 2021; DOI: 10.1016/j.ic.2021.104790),
   https://arxiv.org/abs/1907.07367v6. Original paper copyright (c) 2019-2021 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_07367.QuantumSubroutines

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Quantum Algorithm for Generalized Simon's Problem

This module formalizes the iterated subgroup-shrinking routine $\mathcal{A}_m$, the 1-query stage
subroutine $\mathcal{A}'_m$, the 3-query exact amplitude-amplification step $\mathcal{A}''_m$,
and the complete $(n - k)$-stage exact quantum query algorithm for generalized Simon's problem
$\mathsf{GSP}(p, n, k)$ (`arXiv:1907.07367v6`, Appendix A, `GSP_new.tex:852-956`) under standard
Lean axioms, building on `Papers.arxiv_1907_07367.QuantumSubroutines`.

## Main definitions

- `Papers.arxiv_1907_07367.shrinkKernel`: successive coordinate-vanishing kernels
  $K_m \le S^\perp$.
- `Papers.arxiv_1907_07367.iteratedShrink`, `Papers.arxiv_1907_07367.algPrime`,
  `Papers.arxiv_1907_07367.algDoublePrime`: iterated 0-query subgroup shrinking $\mathcal{A}_m$,
  1-query stage subroutine $\mathcal{A}'_m$, and 3-query exact amplitude amplification
  $\mathcal{A}''_m$.
- `Papers.arxiv_1907_07367.IsExactGSPTrace`, `Papers.arxiv_1907_07367.exactQuantumGSPSeq`,
  `Papers.arxiv_1907_07367.exactQuantumGSP`: trace predicate and $(n - k)$-stage exact quantum
  algorithm returning $\langle y_0, \dots, y_{n-k-1}\rangle^\perp$.

## Main results

- `Papers.arxiv_1907_07367.natCard_shrinkKernel_zmodOrtho`: cardinality identity
  $|K_m| = p^{n - k - m}$.
- `Papers.arxiv_1907_07367.iteratedShrink_apply_phaseSubgroupState`,
  `Papers.arxiv_1907_07367.algPrime_apply_zero`,
  `Papers.arxiv_1907_07367.algPrime_support_subset_K`,
  `Papers.arxiv_1907_07367.algPrime_nonzero_prob`: exact state evolution and success probability
  $1 - p^{-(n - k - m)}$ of $\mathcal{A}'_m$.
- `Papers.arxiv_1907_07367.algDoublePrime_three_query_decomp`,
  `Papers.arxiv_1907_07367.algDoublePrime_exact`: explicit 3-query factorization and unit
  success probability of $\mathcal{A}''_m$ on $K_m \setminus \{0\}$.
- `Papers.arxiv_1907_07367.exactQuantumGSP_stage`,
  `Papers.arxiv_1907_07367.exactQuantumGSP_induction`,
  `Papers.arxiv_1907_07367.exactQuantumGSP_correct`: $(n - k)$-stage correctness ($3(n - k)$
  quantum queries total) recovering the hidden subgroup $S$ with probability $1$ for every
  positive-probability execution trace.
- `Papers.arxiv_1907_07367.exactQuantumGSP_mod2_witness`,
  `Papers.arxiv_1907_07367.exactQuantumGSP_mod3_witness`: non-vacuity witnesses on genuine
  $\mathsf{GSP}(2, 2, 1)$ and $\mathsf{GSP}(3, 2, 1)$ instances.
- `Papers.arxiv_1907_07367.erratum_appendixA_sub2_u1_witness`: concrete $\mathsf{GSP}(3, 2, 1)$
  counterexample to the unscaled Step 1 gate $U_1 |x\rangle|z\rangle = |x\rangle|x + z\rangle$ in
   (`GSP_new.tex:906-910`) when $y_j \neq 1$, paired with exact recovery by the
  repaired `Papers.arxiv_1907_07367.shrinkSubgroup`.

## Formalization notes

- In `arXiv:1907.07367v6` (`GSP_new.tex:852-956`), the Appendix A
  state normalizations ($1/\sqrt{|X|}$, $1/\sqrt{|G|}$, $1/\sqrt{|T_0|}$), the bitwise-XOR oracle
  convention ($O_f^2 = I$), the Step 2 shift $U_2 |x\rangle|i\rangle = |x - i y\rangle|i\rangle$,
  and the Step 3 inverse QFT $F_{\mathbb{Z}_p}^\dagger$ match the formalization.
- The remaining statement discrepancy in Appendix A of `arXiv:1907.07367v6` is Step 1 of
  Algorithm  (`GSP_new.tex:906-910`), where
  $U_1 |x\rangle|z\rangle = |x\rangle|x + z\rangle$ on the $j$-th qudit omits the factor
  $y_j^{-1}$. For any odd prime $p$ and pivot coordinate $y_j \neq 1$ (witnessed at
  $(p, n, k) = (3, 2, 1)$ and $y = (2, 0)$ in
  `Papers.arxiv_1907_07367.erratum_appendixA_sub2_u1_witness`), applying this unscaled $U_1$
  disagrees with the displayed Step 1 target state and leaves Step 2 amplitude outside $K$; the
  repaired `Papers.arxiv_1907_07367.shrinkU1` multiplies by $y_j^{-1}$ and achieves exact
  shrinking for all primes $p$ and all $y_j \neq 0$.
- In the concluding remark of Appendix A (`GSP_new.tex:955`), "$1 \le i \le k$" stands for the
  loop range $0 \le i \le n - k - 1$ of  (`GSP_new.tex:946`), yielding
  $3(n - k) = O(n - k)$ queries in total.

## Source correspondence

- `GSP_new.tex` (`arXiv:1907.07367v6`, Appendix A,
  , `GSP_new.tex:852-956`):
  -  (`GSP_new.tex:899-927`, Step 1 `GSP_new.tex:906-910`):
    `Papers.arxiv_1907_07367.erratum_appendixA_sub2_u1_witness`.
  - Routines $\mathcal{A}_m, \mathcal{A}'_m, \mathcal{A}''_m$ (`GSP_new.tex:929-937`):
    `Papers.arxiv_1907_07367.iteratedShrink`, `Papers.arxiv_1907_07367.algPrime`,
    `Papers.arxiv_1907_07367.algPrime_apply_zero`,
    `Papers.arxiv_1907_07367.algPrime_nonzero_prob`,
    `Papers.arxiv_1907_07367.algDoublePrime`,
    `Papers.arxiv_1907_07367.algDoublePrime_three_query_decomp`,
    `Papers.arxiv_1907_07367.algDoublePrime_exact`.
  -  (`GSP_new.tex:940-954`):
    `Papers.arxiv_1907_07367.IsExactGSPTrace`,
    `Papers.arxiv_1907_07367.exactQuantumGSP_stage`,
    `Papers.arxiv_1907_07367.exactQuantumGSP_induction`,
    `Papers.arxiv_1907_07367.exactQuantumGSP`,
    `Papers.arxiv_1907_07367.exactQuantumGSP_correct`.
-/

public section

namespace Papers.arxiv_1907_07367

open PaperLib.QuantumQuery

section IteratedShrinkingAndAlgDoublePrime

variable {p n : ℕ} [Fact p.Prime]

/-- Successive coordinate-vanishing kernels
$K_l = \{h \in H_0 \mid \forall i < l,\, h_{j_i} = 0\}$. -/
def shrinkKernel {m : ℕ} (H₀ : Submodule (ZMod p) (Fin n → ZMod p))
    (js : Fin m → Fin n) (l : ℕ) : Submodule (ZMod p) (Fin n → ZMod p) where
  carrier := {h | h ∈ H₀ ∧ ∀ i : Fin m, i.1 < l → h (js i) = 0}
  add_mem' ha hb := ⟨H₀.add_mem ha.1 hb.1, fun i hi ↦ by simp [ha.2 i hi, hb.2 i hi]⟩
  zero_mem' := ⟨H₀.zero_mem, fun _ _ ↦ rfl⟩
  smul_mem' c _ ha := ⟨H₀.smul_mem c ha.1, fun i hi ↦ by simp [ha.2 i hi]⟩

/-- Definitional equality for `Papers.arxiv_1907_07367.shrinkKernel`. -/
lemma shrinkKernel_def {m : ℕ} (H₀ : Submodule (ZMod p) (Fin n → ZMod p))
    (js : Fin m → Fin n) (l : ℕ) :
    (shrinkKernel H₀ js l : Set (Fin n → ZMod p)) =
      {h | h ∈ H₀ ∧ ∀ i : Fin m, i.1 < l → h (js i) = 0} := by
  rfl

/-- Membership characterization of `Papers.arxiv_1907_07367.shrinkKernel`. -/
lemma mem_shrinkKernel_iff {m : ℕ} {H₀ : Submodule (ZMod p) (Fin n → ZMod p)}
    {js : Fin m → Fin n} {l : ℕ} {h : Fin n → ZMod p} :
    h ∈ shrinkKernel H₀ js l ↔ h ∈ H₀ ∧ ∀ i : Fin m, i.1 < l → h (js i) = 0 := by
  rfl

@[simp, grind =]
lemma shrinkKernel_zero {m : ℕ} (H₀ : Submodule (ZMod p) (Fin n → ZMod p))
    (js : Fin m → Fin n) :
    shrinkKernel H₀ js 0 = H₀ := by
  ext h
  simp [mem_shrinkKernel_iff]

lemma shrinkKernel_succ {m : ℕ} (H₀ : Submodule (ZMod p) (Fin n → ZMod p))
    (js : Fin m → Fin n) {l : ℕ} (hl : l < m) :
    shrinkKernel H₀ js (l + 1) = coordKernel (shrinkKernel H₀ js l) (js ⟨l, hl⟩) := by
  ext h
  simp only [mem_shrinkKernel_iff, mem_coordKernel_iff]
  constructor
  · rintro ⟨hh₀, hlt⟩
    exact ⟨⟨hh₀, fun i hi ↦ hlt i (Nat.lt_succ_of_lt hi)⟩, hlt ⟨l, hl⟩ (Nat.lt_succ_self l)⟩
  · rintro ⟨⟨hh₀, hlt⟩, hlast⟩
    refine ⟨hh₀, fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt' | heq
    · exact hlt i hlt'
    · have hieq : i = ⟨l, hl⟩ := Fin.ext heq
      subst hieq
      exact hlast

private lemma natCard_shrinkKernel_aux {m : ℕ}
    (H₀ : Submodule (ZMod p) (Fin n → ZMod p))
    (ys : Fin m → (Fin n → ZMod p)) (js : Fin m → Fin n)
    (hys : ∀ i : Fin m, ys i ∈ H₀) (hpivot : ∀ i : Fin m, ys i (js i) ≠ 0)
    (hlower : ∀ i l : Fin m, i < l → ys l (js i) = 0) :
    ∀ (r : ℕ), r ≤ m →
      Nat.card (shrinkKernel H₀ js r) * p ^ r = Nat.card H₀
  | 0, _ => by simp
  | r + 1, hr => by
    have hrm : r < m := hr
    have hmem : ys ⟨r, hrm⟩ ∈ shrinkKernel H₀ js r :=
      mem_shrinkKernel_iff.mpr ⟨hys ⟨r, hrm⟩, fun i hi ↦ hlower i ⟨r, hrm⟩ hi⟩
    have hcard := natCard_coordKernel hmem (hpivot ⟨r, hrm⟩)
    rw [← shrinkKernel_succ H₀ js hrm] at hcard
    have ih := natCard_shrinkKernel_aux H₀ ys js hys hpivot hlower r (Nat.le_of_succ_le hr)
    calc Nat.card (shrinkKernel H₀ js (r + 1)) * p ^ (r + 1)
        = (p * Nat.card (shrinkKernel H₀ js (r + 1))) * p ^ r := by ring
      _ = Nat.card (shrinkKernel H₀ js r) * p ^ r := by rw [← hcard]
      _ = Nat.card H₀ := ih

lemma natCard_shrinkKernel_zmodOrtho {k m : ℕ} {Y : Type*}
    {S : Submodule (ZMod p) (Fin n → ZMod p)} {f : (Fin n → ZMod p) → Y}
    (hf : IsGSPFunction p n k S f)
    {ys : Fin m → (Fin n → ZMod p)} {js : Fin m → Fin n}
    (hys : ∀ i : Fin m, ys i ∈ zmodOrtho S)
    (hpivot : ∀ i : Fin m, ys i (js i) ≠ 0)
    (hlower : ∀ i l : Fin m, i < l → ys l (js i) = 0) (hm : m ≤ n - k) :
    Nat.card (shrinkKernel (zmodOrtho S) js m) = p ^ (n - k - m) := by
  have hcard_prod := natCard_shrinkKernel_aux (zmodOrtho S) ys js hys hpivot
    hlower m le_rfl
  have hH₀ : Nat.card (zmodOrtho S) = p ^ (n - k) := by
    rw [natCard_submodule, finrank_zmodOrtho, hf.finrank_eq]
  rw [hH₀] at hcard_prod
  have hp_pos : 0 < p ^ m := Nat.pow_pos (Fact.out : p.Prime).pos
  have hsplit : p ^ (n - k) = p ^ (n - k - m) * p ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hm]
  rw [hsplit] at hcard_prod
  exact Nat.eq_of_mul_eq_mul_right hp_pos hcard_prod

/-- Recursive step helper implementing `r ≤ m` applications of `liftShrinkStep`. -/
noncomputable def iteratedShrinkAux {m : ℕ}
    (ys : Fin m → (Fin n → ZMod p)) (js : Fin m → Fin n) :
    (r : ℕ) → r ≤ m →
      EuclideanSpace ℂ ((Fin n → ZMod p) × (Fin m → ZMod p)) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ ((Fin n → ZMod p) × (Fin m → ZMod p))
  | 0, _ => LinearIsometryEquiv.refl ℂ _
  | r + 1, hr =>
    (iteratedShrinkAux ys js r (Nat.le_of_succ_le hr)).trans
      (liftShrinkStep ⟨r, hr⟩ (shrinkSubgroup (ys ⟨r, hr⟩) (js ⟨r, hr⟩)))

/-- Iterated 0-query subgroup-shrinking unitary $\mathcal{A}_m$ applying
`Papers.arxiv_1907_07367.shrinkSubgroup` sequentially to the $m$ ancilla coordinates. -/
noncomputable def iteratedShrink {m : ℕ}
    (ys : Fin m → (Fin n → ZMod p)) (js : Fin m → Fin n) :
    EuclideanSpace ℂ ((Fin n → ZMod p) × (Fin m → ZMod p)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin n → ZMod p) × (Fin m → ZMod p)) :=
  iteratedShrinkAux ys js m le_rfl

/-- Definitional equality for `Papers.arxiv_1907_07367.iteratedShrink`. -/
lemma iteratedShrink_def {m : ℕ}
    (ys : Fin m → (Fin n → ZMod p)) (js : Fin m → Fin n) :
    iteratedShrink ys js = iteratedShrinkAux ys js m le_rfl := by
  rfl

private lemma iteratedShrinkAux_apply {m : ℕ}
    (H₀ : Submodule (ZMod p) (Fin n → ZMod p))
    (ys : Fin m → (Fin n → ZMod p)) (js : Fin m → Fin n)
    (hys : ∀ i : Fin m, ys i ∈ H₀) (hpivot : ∀ i : Fin m, ys i (js i) ≠ 0)
    (hlower : ∀ i l : Fin m, i < l → ys l (js i) = 0)
    (g : Fin n → ZMod p) :
    ∀ (r : ℕ) (hr : r ≤ m),
      iteratedShrinkAux ys js r hr
          (tensorProd (phaseSubgroupState g H₀) (EuclideanSpace.single 0 1)) =
        tensorProd (phaseSubgroupState g (shrinkKernel H₀ js r))
          (prodVec (fun i : Fin m ↦
            EuclideanSpace.single (if i.1 < r then zmodDot g (ys i) else 0) 1))
  | 0, _ => by
    simp only [iteratedShrinkAux, LinearIsometryEquiv.coe_refl, id_eq, shrinkKernel_zero,
      Nat.not_lt_zero, ↓reduceIte]
    rw [prodVec_single]
    rfl
  | r + 1, hr => by
    have ih := iteratedShrinkAux_apply H₀ ys js hys hpivot hlower g r (Nat.le_of_succ_le hr)
    change liftShrinkStep ⟨r, hr⟩ (shrinkSubgroup (ys ⟨r, hr⟩) (js ⟨r, hr⟩))
      (iteratedShrinkAux ys js r (Nat.le_of_succ_le hr)
        (tensorProd (phaseSubgroupState g H₀) (EuclideanSpace.single 0 1))) = _
    rw [ih]
    have hmem : ys ⟨r, hr⟩ ∈ shrinkKernel H₀ js r :=
      mem_shrinkKernel_iff.mpr ⟨hys ⟨r, hr⟩, fun i hi ↦ hlower i ⟨r, hr⟩ hi⟩
    have hstep := shrinkSubgroup_apply_phaseSubgroupState_eq hmem (hpivot ⟨r, hr⟩) g
    have hsub : coordKernel (shrinkKernel H₀ js r) (js ⟨r, hr⟩) =
        shrinkKernel H₀ js (r + 1) := (shrinkKernel_succ H₀ js hr).symm
    rw [hsub] at hstep
    have hres := liftShrinkStep_tensorProd_prodVec (⟨r, hr⟩ : Fin m)
      (shrinkSubgroup (ys ⟨r, hr⟩) (js ⟨r, hr⟩))
      (phaseSubgroupState g (shrinkKernel H₀ js r))
      (phaseSubgroupState g (shrinkKernel H₀ js (r + 1)))
      (fun i : Fin m ↦
        EuclideanSpace.single (if i.1 < r then zmodDot g (ys i) else 0) 1)
      (EuclideanSpace.single (zmodDot g (ys ⟨r, hr⟩)) 1)
      (by simpa using hstep)
    rw [hres]
    congr 2
    funext i
    by_cases hi : i = ⟨r, hr⟩
    · subst hi
      simp [Function.update_self]
    · rw [Function.update_of_ne hi]
      have hne : i.1 ≠ r := fun h ↦ hi (Fin.ext h)
      have hiff : i.1 < r ↔ i.1 < r + 1 := by omega
      simp [hiff]

/-- Exact action of `Papers.arxiv_1907_07367.iteratedShrink` mapping
$|\phi_g H_0\rangle|0^m\rangle \mapsto
|\phi_g K_m\rangle|g \cdot y_0, \dots, g \cdot y_{m-1}\rangle$. -/
theorem iteratedShrink_apply_phaseSubgroupState {m : ℕ}
    (H₀ : Submodule (ZMod p) (Fin n → ZMod p))
    (ys : Fin m → (Fin n → ZMod p)) (js : Fin m → Fin n)
    (hys : ∀ i : Fin m, ys i ∈ H₀) (hpivot : ∀ i : Fin m, ys i (js i) ≠ 0)
    (hlower : ∀ i l : Fin m, i < l → ys l (js i) = 0)
    (g : Fin n → ZMod p) :
    iteratedShrink ys js (tensorProd (phaseSubgroupState g H₀) (EuclideanSpace.single 0 1)) =
      tensorProd (phaseSubgroupState g (shrinkKernel H₀ js m))
        (EuclideanSpace.single (fun i ↦ zmodDot g (ys i)) 1) := by
  rw [iteratedShrink_def, iteratedShrinkAux_apply H₀ ys js hys hpivot hlower g m le_rfl]
  congr 1
  have hif : (fun i : Fin m ↦
      EuclideanSpace.single (if i.1 < m then zmodDot g (ys i) else 0) (1 : ℂ)) =
      fun i : Fin m ↦ EuclideanSpace.single (zmodDot g (ys i)) 1 := by
    funext i
    simp [i.isLt]
  rw [hif, prodVec_single]

/-- 1-query stage subroutine $\mathcal{A}'_m$, composing `Papers.arxiv_1907_07367.simonSubroutine`
on the first two registers with `Papers.arxiv_1907_07367.iteratedShrink` on the first and third
registers. -/
noncomputable def algPrime {m : ℕ} {Y : Type*} [AddCommGroup Y] [Fintype Y]
    (f : (Fin n → ZMod p) → Y) (ys : Fin m → (Fin n → ZMod p)) (js : Fin m → Fin n) :
    EuclideanSpace ℂ ((Fin n → ZMod p) × Y × (Fin m → ZMod p)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin n → ZMod p) × Y × (Fin m → ZMod p)) :=
  (liftReg12 (simonSubroutine f)).trans (liftReg13 (iteratedShrink ys js))

/-- Definitional equality for `Papers.arxiv_1907_07367.algPrime`. -/
lemma algPrime_def {m : ℕ} {Y : Type*} [AddCommGroup Y] [Fintype Y]
    (f : (Fin n → ZMod p) → Y) (ys : Fin m → (Fin n → ZMod p)) (js : Fin m → Fin n) :
    algPrime f ys js =
      (liftReg12 (simonSubroutine f)).trans (liftReg13 (iteratedShrink ys js)) := by
  rfl

/-- Exact output state of `Papers.arxiv_1907_07367.algPrime` on
$|0^n\rangle|0\rangle|0^m\rangle$. -/
theorem algPrime_apply_zero {k m : ℕ} {Y : Type*} [AddCommGroup Y] [Fintype Y]
    [DecidableEq Y] {S : Submodule (ZMod p) (Fin n → ZMod p)} {f : (Fin n → ZMod p) → Y}
    (hf : IsGSPFunction p n k S f) {T₀ : Finset (Fin n → ZMod p)}
    (hT : IsTransversal S T₀)
    {ys : Fin m → (Fin n → ZMod p)} {js : Fin m → Fin n}
    (hys : ∀ i : Fin m, ys i ∈ zmodOrtho S)
    (hpivot : ∀ i : Fin m, ys i (js i) ≠ 0)
    (hlower : ∀ i l : Fin m, i < l → ys l (js i) = 0) :
    algPrime f ys js (EuclideanSpace.single (0, 0, 0) 1) =
      (Real.sqrt (T₀.card : ℝ) : ℂ)⁻¹ •
        ∑ t ∈ T₀,
          tensorProd (phaseSubgroupState t (shrinkKernel (zmodOrtho S) js m))
            (tensorProd (EuclideanSpace.single (f t) 1)
              (EuclideanSpace.single (fun i ↦ zmodDot t (ys i)) 1)) := by
  rw [algPrime_def, LinearIsometryEquiv.trans_apply, ← prodSplit12_single,
    liftReg12_prodSplit12, simonSubroutine_apply_zero_eq hf hT, ← smul_prodSplit12,
    sum_prodSplit12, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [prodSplit12_tensorProd, ← prodSplit13_tensorProd, liftReg13_prodSplit13,
    iteratedShrink_apply_phaseSubgroupState (zmodOrtho S) ys js hys hpivot hlower t,
    prodSplit13_tensorProd]

/-- Every outcome `w` with nonzero amplitude in `algPrime f ys js |0, 0, 0⟩` satisfies
$w_1 \in K_m$. -/
theorem algPrime_support_subset_K {k m : ℕ} {Y : Type*} [AddCommGroup Y] [Fintype Y]
    [DecidableEq Y] {S : Submodule (ZMod p) (Fin n → ZMod p)} {f : (Fin n → ZMod p) → Y}
    (hf : IsGSPFunction p n k S f)
    {ys : Fin m → (Fin n → ZMod p)} {js : Fin m → Fin n}
    (hys : ∀ i : Fin m, ys i ∈ zmodOrtho S)
    (hpivot : ∀ i : Fin m, ys i (js i) ≠ 0)
    (hlower : ∀ i l : Fin m, i < l → ys l (js i) = 0)
    {w : (Fin n → ZMod p) × Y × (Fin m → ZMod p)}
    (hne : (algPrime f ys js (EuclideanSpace.single (0, 0, 0) 1)).ofLp w ≠ 0) :
    w.1 ∈ shrinkKernel (zmodOrtho S) js m := by
  by_contra hmem
  obtain ⟨T₀, hT⟩ := exists_isTransversal S
  rw [algPrime_apply_zero hf hT hys hpivot hlower, PiLp.smul_apply, smul_eq_mul,
    WithLp.ofLp_sum, Finset.sum_apply] at hne
  have hzero :
      (∑ t ∈ T₀, (tensorProd
        (phaseSubgroupState t (shrinkKernel (zmodOrtho S) js m))
        (tensorProd (EuclideanSpace.single (f t) 1)
          (EuclideanSpace.single (fun i ↦ zmodDot t (ys i)) 1))).ofLp w) = 0 :=
    Finset.sum_eq_zero fun t _ ↦ by
      simp [tensorProd_apply, phaseSubgroupState_apply_notMem t hmem]
  rw [hzero, mul_zero] at hne
  exact hne rfl

/-- Exact success probability of measuring a nonzero vector in the first register of
`algPrime f ys js |0, 0, 0⟩`: $1 - p^{-(n - k - m)}$. -/
theorem algPrime_nonzero_prob {k m : ℕ} {Y : Type*} [AddCommGroup Y] [Fintype Y]
    [DecidableEq Y] {S : Submodule (ZMod p) (Fin n → ZMod p)} {f : (Fin n → ZMod p) → Y}
    (hf : IsGSPFunction p n k S f)
    {ys : Fin m → (Fin n → ZMod p)} {js : Fin m → Fin n}
    (hys : ∀ i : Fin m, ys i ∈ zmodOrtho S)
    (hpivot : ∀ i : Fin m, ys i (js i) ≠ 0)
    (hlower : ∀ i l : Fin m, i < l → ys l (js i) = 0) (hm : m ≤ n - k) :
    ∑ w ∈ Finset.univ.filter
        (fun w : (Fin n → ZMod p) × Y × (Fin m → ZMod p) ↦ w.1 ≠ 0),
      ‖(algPrime f ys js (EuclideanSpace.single (0, 0, 0) 1)).ofLp w‖ ^ 2 =
      1 - ((p ^ (n - k - m) : ℕ) : ℝ)⁻¹ := by
  classical
  obtain ⟨T₀, hT⟩ := exists_isTransversal S
  set K := shrinkKernel (zmodOrtho S) js m
  set ψ := algPrime f ys js (EuclideanSpace.single (0, 0, 0) 1)
  have htot :
      ∑ w : (Fin n → ZMod p) × Y × (Fin m → ZMod p), ‖ψ.ofLp w‖ ^ 2 = 1 := by
    have hsq := EuclideanSpace.norm_sq_eq ψ
    have h1 : ‖ψ‖ = 1 := by
      rw [show ψ = algPrime f ys js (EuclideanSpace.single (0, 0, 0) 1) from rfl,
        LinearIsometryEquiv.norm_map]
      simp [EuclideanSpace.single, PiLp.norm_single]
    rw [h1, one_pow] at hsq
    exact hsq.symm
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset ((Fin n → ZMod p) × Y × (Fin m → ZMod p))))
    (p := fun w ↦ w.1 ≠ 0) (f := fun w ↦ ‖ψ.ofLp w‖ ^ 2)
  have hK_card : Nat.card K = p ^ (n - k - m) :=
    natCard_shrinkKernel_zmodOrtho hf hys hpivot hlower hm
  have hK_pos : (0 : ℝ) < (Nat.card K : ℝ) := by
    rw [hK_card]
    exact_mod_cast Nat.pow_pos (Fact.out : p.Prime).pos
  have hT_pos : (0 : ℝ) < (T₀.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  have hzero_val : ∀ y z,
      ψ.ofLp (0, y, z) =
        (Real.sqrt (T₀.card : ℝ) : ℂ)⁻¹ * (Real.sqrt (Nat.card K : ℝ) : ℂ)⁻¹ *
          ∑ t ∈ T₀, if f t = y ∧ (fun i ↦ zmodDot t (ys i)) = z then 1 else 0 :=
    fun y z ↦ by
      rw [show ψ = algPrime f ys js (EuclideanSpace.single (0, 0, 0) 1) from rfl,
        algPrime_apply_zero hf hT hys hpivot hlower, PiLp.smul_apply, smul_eq_mul,
        WithLp.ofLp_sum, Finset.sum_apply]
      have hterm : ∀ t ∈ T₀,
          (tensorProd (phaseSubgroupState t K)
            (tensorProd (EuclideanSpace.single (f t) 1)
              (EuclideanSpace.single (fun i ↦ zmodDot t (ys i)) 1))).ofLp
              (0, y, z) =
            (Real.sqrt (Nat.card K : ℝ) : ℂ)⁻¹ *
              if f t = y ∧ (fun i ↦ zmodDot t (ys i)) = z then 1 else 0 :=
        fun t _ ↦ by
          rw [tensorProd_apply, tensorProd_apply, phaseSubgroupState_apply_mem t K.zero_mem,
            zmodDot_zero_right, zmodChar_zero, mul_one]
          by_cases h1 : f t = y <;> by_cases h2 : (fun i ↦ zmodDot t (ys i)) = z
          · subst h1; subst h2
            simp [EuclideanSpace.single]
          · simp [EuclideanSpace.single, h1, h2, Ne.symm h2]
          · simp [EuclideanSpace.single, h1, Ne.symm h1]
          · simp [EuclideanSpace.single, h1, h2, Ne.symm h1]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, mul_assoc]
  have hzero_norm : ∀ y z,
      ‖ψ.ofLp (0, y, z)‖ ^ 2 =
        if ∃ t ∈ T₀, f t = y ∧ (fun i ↦ zmodDot t (ys i)) = z then
          (T₀.card : ℝ)⁻¹ * (Nat.card K : ℝ)⁻¹
        else 0 := fun y z ↦ by
    rw [hzero_val y z]
    by_cases hex : ∃ t ∈ T₀, f t = y ∧ (fun i ↦ zmodDot t (ys i)) = z
    · simp only [hex, ↓reduceIte]
      obtain ⟨t₀, ht₀, hft₀, hzt₀⟩ := hex
      have hsum1 :
          (∑ t ∈ T₀,
              if f t = y ∧ (fun i ↦ zmodDot t (ys i)) = z then (1 : ℂ) else 0) =
            1 := by
        rw [Finset.sum_eq_single t₀]
        · simp [hft₀, hzt₀]
        · intro t ht hne
          have hne_f : f t ≠ y := fun heq ↦
            hne (hT.injOn_of_isGSPFunction hf ht ht₀ (heq.trans hft₀.symm))
          simp [hne_f]
        · intro hnot
          exact False.elim (hnot ht₀)
      rw [hsum1, mul_one, norm_mul, norm_inv, norm_inv, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, inv_pow, inv_pow, Real.sq_sqrt (le_of_lt hT_pos),
        Real.sq_sqrt (le_of_lt hK_pos)]
    · simp only [hex, ↓reduceIte]
      have hsum0 :
          (∑ t ∈ T₀,
              if f t = y ∧ (fun i ↦ zmodDot t (ys i)) = z then (1 : ℂ) else 0) =
            0 :=
        Finset.sum_eq_zero fun t ht ↦ by
          have hnot : ¬ (f t = y ∧ (fun i ↦ zmodDot t (ys i)) = z) :=
            fun h ↦ hex ⟨t, ht, h⟩
          simp [hnot]
      simp [hsum0]
  have hbad :
      ∑ w ∈ Finset.univ.filter
          (fun w : (Fin n → ZMod p) × Y × (Fin m → ZMod p) ↦ ¬ w.1 ≠ 0),
        ‖ψ.ofLp w‖ ^ 2 = ((p ^ (n - k - m) : ℕ) : ℝ)⁻¹ := by
    have hfilt :
        Finset.univ.filter
            (fun w : (Fin n → ZMod p) × Y × (Fin m → ZMod p) ↦ ¬ w.1 ≠ 0) =
          (Finset.univ : Finset (Y × (Fin m → ZMod p))).image (fun q ↦ (0, q)) := by
      ext ⟨x, y, z⟩
      simp [eq_comm]
    rw [hfilt, Finset.sum_image (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).2),
      Fintype.sum_prod_type]
    simp_rw [hzero_norm]
    have hbad_filter :
        (∑ q : Y × (Fin m → ZMod p),
            if ∃ t ∈ T₀, f t = q.1 ∧ (fun i ↦ zmodDot t (ys i)) = q.2 then
              (T₀.card : ℝ)⁻¹ * (Nat.card K : ℝ)⁻¹
            else 0) =
          ∑ t ∈ T₀, ((T₀.card : ℝ)⁻¹ * (Nat.card K : ℝ)⁻¹) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij
        (fun q hq ↦ Classical.choose (Finset.mem_filter.mp hq).2)
        (fun q hq ↦ (Classical.choose_spec (Finset.mem_filter.mp hq).2).1)
        ?_ ?_ ?_
      · intro q₁ hq₁ q₂ hq₂ heq
        have h1 := (Classical.choose_spec (Finset.mem_filter.mp hq₁).2).2
        have h2 := (Classical.choose_spec (Finset.mem_filter.mp hq₂).2).2
        rw [heq] at h1
        exact Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)
      · intro t ht
        refine ⟨(f t, fun i ↦ zmodDot t (ys i)),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t, ht, rfl, rfl⟩⟩, ?_⟩
        have hspec := Classical.choose_spec (⟨t, ht, rfl, rfl⟩ :
          ∃ t' ∈ T₀, f t' = f t ∧
            (fun i ↦ zmodDot t' (ys i)) = (fun i ↦ zmodDot t (ys i)))
        exact hT.injOn_of_isGSPFunction hf hspec.1 ht hspec.2.1
      · intro q _
        rfl
    rw [Fintype.sum_prod_type] at hbad_filter
    dsimp only at hbad_filter
    rw [hbad_filter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (ne_of_gt hT_pos), one_mul, hK_card]
  rw [htot, hbad] at hsplit
  linarith

/-- Exact single-step amplitude amplification $\mathcal{A}''_m$ applied to `algPrime f ys js`,
making 3 queries to $O_f$. -/
noncomputable def algDoublePrime {m : ℕ} {Y : Type*} [AddCommGroup Y] [Fintype Y]
    [DecidableEq Y] (k : ℕ) (f : (Fin n → ZMod p) → Y)
    (ys : Fin m → (Fin n → ZMod p)) (js : Fin m → Fin n) :
    EuclideanSpace ℂ ((Fin n → ZMod p) × Y × (Fin m → ZMod p)) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Fin n → ZMod p) × Y × (Fin m → ZMod p)) :=
  exactAmpOp (algPrime f ys js) (0, 0, 0) (fun w ↦ w.1 ≠ 0)
    (exactAmpAngle (1 - ((p ^ (n - k - m) : ℕ) : ℝ)⁻¹))

/-- Definitional equality for `Papers.arxiv_1907_07367.algDoublePrime`. -/
lemma algDoublePrime_def {m : ℕ} {Y : Type*} [AddCommGroup Y] [Fintype Y]
    [DecidableEq Y] (k : ℕ) (f : (Fin n → ZMod p) → Y)
    (ys : Fin m → (Fin n → ZMod p)) (js : Fin m → Fin n) :
    algDoublePrime k f ys js =
      exactAmpOp (algPrime f ys js) (0, 0, 0) (fun w ↦ w.1 ≠ 0)
        (exactAmpAngle (1 - ((p ^ (n - k - m) : ℕ) : ℝ)⁻¹)) := by
  rfl

private lemma symm_algPrime_assoc {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Vpre Qf Vpost Neg : H ≃ₗᵢ[ℂ] H) (hQ : Qf.symm = Neg.trans (Qf.trans Neg)) :
    (Vpre.trans (Qf.trans Vpost)).symm =
      (Vpost.symm.trans Neg).trans (Qf.trans (Neg.trans Vpre.symm)) := by
  rw [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.symm_trans, hQ]
  exact LinearIsometryEquiv.ext fun _ ↦ rfl

private lemma exactAmpOp_three_query_assoc {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A Vpre Qf Vpost Neg Rgood R0 : H ≃ₗᵢ[ℂ] H)
    (hA : A = Vpre.trans (Qf.trans Vpost))
    (hQ : Qf.symm = Neg.trans (Qf.trans Neg)) :
    A.trans (Rgood.trans (A.symm.trans (R0.trans A))) =
      Vpre.trans (Qf.trans ((Vpost.trans (Rgood.trans (Vpost.symm.trans Neg))).trans
        (Qf.trans (((Neg.trans Vpre.symm).trans (R0.trans Vpre)).trans (Qf.trans Vpost))))) := by
  subst hA
  rw [symm_algPrime_assoc Vpre Qf Vpost Neg hQ]
  exact LinearIsometryEquiv.ext fun _ ↦ rfl

private lemma trans4_assoc {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a b c d : H ≃ₗᵢ[ℂ] H) :
    ((a.trans (b.trans c)).trans d) = a.trans (b.trans (c.trans d)) :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

private lemma algPrime_factor {m : ℕ} {Y : Type*} [AddCommGroup Y] [Fintype Y]
    (f : (Fin n → ZMod p) → Y) (ys : Fin m → (Fin n → ZMod p)) (js : Fin m → Fin n) :
    algPrime f ys js =
      (liftReg12 (qftZModOnFirst p n Y).symm).trans
        ((liftReg12 (oracleUnitary f)).trans
          ((liftReg12 (qftZModOnFirst p n Y)).trans (liftReg13 (iteratedShrink ys js)))) := by
  rw [algPrime_def, simonSubroutine_def, ← liftReg12_trans, ← liftReg12_trans]
  exact trans4_assoc _ _ _ _

/-- Explicit 3-query factorization of `Papers.arxiv_1907_07367.algDoublePrime`: it factors as an
alternating composition of 4 oracle-independent unitaries and 3 calls to `O_f` on registers 1
and 2. -/
theorem algDoublePrime_three_query_decomp {m : ℕ} {Y : Type*} [AddCommGroup Y] [Fintype Y]
    [DecidableEq Y] (k : ℕ) (f : (Fin n → ZMod p) → Y)
    (ys : Fin m → (Fin n → ZMod p)) (js : Fin m → Fin n) :
    let Qf : EuclideanSpace ℂ ((Fin n → ZMod p) × Y × (Fin m → ZMod p)) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ ((Fin n → ZMod p) × Y × (Fin m → ZMod p)) :=
      liftReg12 (oracleUnitary f)
    let Vpre : EuclideanSpace ℂ ((Fin n → ZMod p) × Y × (Fin m → ZMod p)) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ ((Fin n → ZMod p) × Y × (Fin m → ZMod p)) :=
      liftReg12 (qftZModOnFirst p n Y).symm
    let Vpost : EuclideanSpace ℂ ((Fin n → ZMod p) × Y × (Fin m → ZMod p)) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ ((Fin n → ZMod p) × Y × (Fin m → ZMod p)) :=
      (liftReg12 (qftZModOnFirst p n Y)).trans (liftReg13 (iteratedShrink ys js))
    let Neg := liftReg12 (negSecondRegUnitary (p := p) (n := n) (Y := Y))
    let φ := exactAmpAngle (1 - ((p ^ (n - k - m) : ℕ) : ℝ)⁻¹)
    let Rgood := phaseReflection
      (W := (Fin n → ZMod p) × Y × (Fin m → ZMod p)) (fun w ↦ w.1 ≠ 0) φ
    let R0 := phaseReflection
      (W := (Fin n → ZMod p) × Y × (Fin m → ZMod p)) (· = (0, 0, 0)) φ
    let U0 := Vpre
    let U1 := Vpost.trans (Rgood.trans (Vpost.symm.trans Neg))
    let U2 := (Neg.trans Vpre.symm).trans (R0.trans Vpre)
    let U3 := Vpost
    algDoublePrime k f ys js =
      U0.trans (Qf.trans (U1.trans (Qf.trans (U2.trans (Qf.trans U3))))) := by
  intro Qf Vpre Vpost Neg φ Rgood R0 U0 U1 U2 U3
  have hQ : Qf.symm = Neg.trans (Qf.trans Neg) := by
    dsimp only [Qf, Neg]
    rw [liftReg12_symm, ← negSecondReg_conj_oracleUnitary f, liftReg12_trans, liftReg12_trans]
  have hexact : exactAmpOp (algPrime f ys js) (0, 0, 0) (fun w ↦ w.1 ≠ 0) φ =
      (algPrime f ys js).trans (Rgood.trans ((algPrime f ys js).symm.trans
        (R0.trans (algPrime f ys js)))) :=
    LinearIsometryEquiv.ext (exactAmpOp_apply (algPrime f ys js) (0, 0, 0) (fun w ↦ w.1 ≠ 0) φ)
  rw [algDoublePrime_def, hexact]
  exact exactAmpOp_three_query_assoc (algPrime f ys js) Vpre Qf Vpost Neg Rgood R0
    (algPrime_factor f ys js) hQ

private lemma exactAmpOp_support_subset {W : Type*} [Fintype W] [DecidableEq W]
    (A : EuclideanSpace ℂ W ≃ₗᵢ[ℂ] EuclideanSpace ℂ W) (w₀ : W)
    (Good : W → Prop) [DecidablePred Good] (φ : ℝ) {w : W}
    (h0 : (A (EuclideanSpace.single w₀ 1)).ofLp w = 0) :
    ((exactAmpOp A w₀ Good φ) (EuclideanSpace.single w₀ 1)).ofLp w = 0 := by
  set ψ := A (EuclideanSpace.single w₀ 1)
  set v := phaseReflection Good φ ψ
  have hrefl : ∀ u : EuclideanSpace ℂ W,
      phaseReflection (· = w₀) φ u =
        u + ((Complex.exp ((φ : ℂ) * Complex.I) - 1) * u.ofLp w₀) •
          EuclideanSpace.single w₀ 1 := fun u ↦ by
    ext x
    simp only [phaseReflection_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
    by_cases hx : x = w₀
    · subst hx; simp; ring
    · simp [hx]
  rw [exactAmpOp_apply, show A (EuclideanSpace.single w₀ 1) = ψ from rfl,
    show phaseReflection Good φ ψ = v from rfl, hrefl, map_add, map_smul,
    LinearIsometryEquiv.apply_symm_apply, show A (EuclideanSpace.single w₀ 1) = ψ from rfl,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hvw : v.ofLp w = 0 := by
    rw [show v = phaseReflection Good φ ψ from rfl,
      phaseReflection_apply, h0, mul_zero]
  rw [hvw, h0, mul_zero, add_zero]

/-- Exact amplification theorem for $\mathcal{A}''_m$: when $m < n - k$, measuring the first
register of `algDoublePrime k f ys js |0, 0, 0⟩` produces a nonzero element of $K_m$ with
probability $1$, and every positive-probability outcome satisfies $w_1 \in K_m \setminus \{0\}$. -/
theorem algDoublePrime_exact {k m : ℕ} {Y : Type*} [AddCommGroup Y] [Fintype Y]
    [DecidableEq Y] {S : Submodule (ZMod p) (Fin n → ZMod p)} {f : (Fin n → ZMod p) → Y}
    (hf : IsGSPFunction p n k S f) (hm : m < n - k)
    {ys : Fin m → (Fin n → ZMod p)} {js : Fin m → Fin n}
    (hys : ∀ i : Fin m, ys i ∈ zmodOrtho S)
    (hpivot : ∀ i : Fin m, ys i (js i) ≠ 0)
    (hlower : ∀ i l : Fin m, i < l → ys l (js i) = 0) :
    (∑ w ∈ Finset.univ.filter
        (fun w : (Fin n → ZMod p) × Y × (Fin m → ZMod p) ↦ w.1 ≠ 0),
      ‖(algDoublePrime k f ys js (EuclideanSpace.single (0, 0, 0) 1)).ofLp w‖ ^ 2 = 1) ∧
    (∀ w : (Fin n → ZMod p) × Y × (Fin m → ZMod p),
      (algDoublePrime k f ys js (EuclideanSpace.single (0, 0, 0) 1)).ofLp w ≠ 0 →
        w.1 ∈ shrinkKernel (zmodOrtho S) js m ∧ w.1 ≠ 0) := by
  have ha_eq :
      ∑ u ∈ Finset.univ.filter
          (fun w : (Fin n → ZMod p) × Y × (Fin m → ZMod p) ↦ w.1 ≠ 0),
        ‖(algPrime f ys js (EuclideanSpace.single (0, 0, 0) 1)).ofLp u‖ ^ 2 =
        1 - ((p ^ (n - k - m) : ℕ) : ℝ)⁻¹ :=
    algPrime_nonzero_prob hf hys hpivot hlower (Nat.le_of_lt hm)
  have hpow_ge : 2 ≤ p ^ (n - k - m) := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hexp : 1 ≤ n - k - m := by omega
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (n - k - m) := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hexp
  have hinv_le : ((p ^ (n - k - m) : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := by
    have h2le : (2 : ℝ) ≤ ((p ^ (n - k - m) : ℕ) : ℝ) := by exact_mod_cast hpow_ge
    rw [one_div]
    exact inv_anti₀ (by norm_num) h2le
  have ha_ge : (1 / 4 : ℝ) ≤
      ∑ u ∈ Finset.univ.filter
          (fun w : (Fin n → ZMod p) × Y × (Fin m → ZMod p) ↦ w.1 ≠ 0),
        ‖(algPrime f ys js (EuclideanSpace.single (0, 0, 0) 1)).ofLp u‖ ^ 2 := by
    rw [ha_eq]
    linarith
  refine ⟨?_, ?_⟩
  · have hgood := exactAmpOp_good_prob_eq_one (algPrime f ys js) (0, 0, 0)
      (fun w ↦ w.1 ≠ 0) ha_ge
    simpa only [algDoublePrime_def, ha_eq] using hgood
  · intro w hne
    have hgood_w : w.1 ≠ 0 := by
      by_contra hbad
      have h0 := exactAmpOp_bad_eq_zero (algPrime f ys js) (0, 0, 0)
        (fun w ↦ w.1 ≠ 0) ha_ge (not_not.mpr hbad)
      rw [ha_eq] at h0
      exact hne (by simpa only [algDoublePrime_def] using h0)
    have hA_ne : (algPrime f ys js (EuclideanSpace.single (0, 0, 0) 1)).ofLp w ≠ 0 := by
      intro hA0
      exact hne (exactAmpOp_support_subset (algPrime f ys js) (0, 0, 0)
        (fun w ↦ w.1 ≠ 0) _ hA0)
    exact ⟨algPrime_support_subset_K hf hys hpivot hlower hA_ne, hgood_w⟩

end IteratedShrinkingAndAlgDoublePrime

section MainQuantumAlgorithm

variable {p n : ℕ} [Fact p.Prime]

/-- Inductive trace predicate for `m` stages of the exact quantum algorithm for $\mathsf{GSP}$:
at each stage $r < m$, `algDoublePrime` returns a positive-probability outcome $w$ and a nonzero
coordinate $j_r$ of $y_r = w_1$ is recorded. -/
def IsExactGSPTrace {Y : Type*} [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
    (k : ℕ) (f : (Fin n → ZMod p) → Y) :
    ∀ {m : ℕ}, (Fin m → (Fin n → ZMod p)) → (Fin m → Fin n) → Prop
  | 0, _, _ => True
  | m + 1, ys, js =>
    let ys' : Fin m → (Fin n → ZMod p) := fun i ↦ ys i.castSucc
    let js' : Fin m → Fin n := fun i ↦ js i.castSucc
    IsExactGSPTrace k f ys' js' ∧
    (∃ w : (Fin n → ZMod p) × Y × (Fin m → ZMod p),
      0 < ‖(algDoublePrime k f ys' js' (EuclideanSpace.single (0, 0, 0) 1)).ofLp w‖ ^ 2 ∧
      ys (Fin.last m) = w.1) ∧
    ys (Fin.last m) (js (Fin.last m)) ≠ 0

private lemma isExactGSPTrace_invariant {k : ℕ} {Y : Type*} [AddCommGroup Y] [Fintype Y]
    [DecidableEq Y] {S : Submodule (ZMod p) (Fin n → ZMod p)} {f : (Fin n → ZMod p) → Y}
    (hf : IsGSPFunction p n k S f) :
    ∀ {m : ℕ}, m ≤ n - k →
      ∀ {ys : Fin m → (Fin n → ZMod p)} {js : Fin m → Fin n},
      IsExactGSPTrace k f ys js →
      (∀ i : Fin m, ys i ∈ zmodOrtho S) ∧
      (∀ i : Fin m, ys i (js i) ≠ 0) ∧
      (∀ i l : Fin m, i < l → ys l (js i) = 0)
  | 0, _, _, _, _ => ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | m + 1, hm, ys, js, ⟨htr, ⟨w, hwpos, hlast⟩, hpivlast⟩ => by
    let ys' : Fin m → (Fin n → ZMod p) := fun i ↦ ys i.castSucc
    let js' : Fin m → Fin n := fun i ↦ js i.castSucc
    have ⟨hys', hpiv', hlow'⟩ := isExactGSPTrace_invariant hf (Nat.le_of_succ_le hm) htr
    have hw_ne : (algDoublePrime k f ys' js' (EuclideanSpace.single (0, 0, 0) 1)).ofLp w ≠ 0 := by
      intro h0
      change 0 < ‖(algDoublePrime k f ys' js'
        (EuclideanSpace.single (0, 0, 0) 1)).ofLp w‖ ^ 2 at hwpos
      rw [h0] at hwpos
      simp at hwpos
    have hK := (algDoublePrime_exact hf hm hys' hpiv' hlow').2 w hw_ne
    have hlast_mem : ys (Fin.last m) ∈ shrinkKernel (zmodOrtho S) js' m := by
      rw [hlast]
      exact hK.1
    obtain ⟨hlast_ortho, hlast_zero⟩ := mem_shrinkKernel_iff.mp hlast_mem
    refine ⟨?_, ?_, ?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last => exact hlast_ortho
      | cast i' => exact hys' i'
    · intro i
      induction i using Fin.lastCases with
      | last => exact hpivlast
      | cast i' => exact hpiv' i'
    · intro i l hil
      induction l using Fin.lastCases with
      | last =>
        have hi_lt : i.1 < m := Fin.lt_def.mp hil
        let i' : Fin m := ⟨i.1, hi_lt⟩
        have hieq : i = i'.castSucc := Fin.ext rfl
        rw [hieq]
        exact hlast_zero i' i'.isLt
      | cast l' =>
        have hi_lt : i.1 < l'.1 := Fin.lt_def.mp hil
        let i' : Fin m := ⟨i.1, lt_trans hi_lt l'.isLt⟩
        have hieq : i = i'.castSucc := Fin.ext rfl
        rw [hieq]
        exact hlow' i' l' (Fin.lt_def.mpr hi_lt)

private lemma pivot_linearIndependent {m : ℕ}
    (ys : Fin m → (Fin n → ZMod p)) (js : Fin m → Fin n)
    (hpivot : ∀ i : Fin m, ys i (js i) ≠ 0)
    (hlower : ∀ i l : Fin m, i < l → ys l (js i) = 0) :
    LinearIndependent (ZMod p) ys := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hzero : ∀ r : ℕ, ∀ (i : Fin m), i.1 < r → c i = 0 := by
    intro r
    induction r with
    | zero => intro i hi; omega
    | succ r ih =>
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact ih i hlt
      · have heval := congr_fun hc (js i)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
        have hsingle : (∑ l : Fin m, c l * ys l (js i)) = c i * ys i (js i) := by
          rw [Finset.sum_eq_single i]
          · intro l _ hne
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
            · rw [ih l (by omega), zero_mul]
            · rw [hlower i l (Fin.lt_def.mpr hgt'), mul_zero]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
        rw [hsingle] at heval
        exact (mul_eq_zero.mp heval).resolve_right (hpivot i)
  intro i
  exact hzero (m + 1) i (Nat.lt_succ_of_lt i.isLt)

/-- Single-stage step of the exact quantum $\mathsf{GSP}$ algorithm: at stage $m < n - k$,
`algDoublePrime` yields a nonzero vector in $K_m$ with probability $1$, and any
positive-probability outcome with a nonzero pivot coordinate extends `IsExactGSPTrace`. -/
theorem exactQuantumGSP_stage {k m : ℕ} {Y : Type*} [AddCommGroup Y] [Fintype Y]
    [DecidableEq Y] {S : Submodule (ZMod p) (Fin n → ZMod p)} {f : (Fin n → ZMod p) → Y}
    (hf : IsGSPFunction p n k S f) (hm : m < n - k)
    {ys : Fin m → (Fin n → ZMod p)} {js : Fin m → Fin n}
    (htr : IsExactGSPTrace k f ys js) :
    (∑ w ∈ Finset.univ.filter
        (fun w : (Fin n → ZMod p) × Y × (Fin m → ZMod p) ↦ w.1 ≠ 0),
      ‖(algDoublePrime k f ys js (EuclideanSpace.single (0, 0, 0) 1)).ofLp w‖ ^ 2 = 1) ∧
    (∃ w : (Fin n → ZMod p) × Y × (Fin m → ZMod p),
      0 < ‖(algDoublePrime k f ys js (EuclideanSpace.single (0, 0, 0) 1)).ofLp w‖ ^ 2 ∧
      w.1 ∈ shrinkKernel (zmodOrtho S) js m ∧ w.1 ≠ 0) ∧
    (∀ (w : (Fin n → ZMod p) × Y × (Fin m → ZMod p)) (j : Fin n),
      0 < ‖(algDoublePrime k f ys js (EuclideanSpace.single (0, 0, 0) 1)).ofLp w‖ ^ 2 →
      w.1 j ≠ 0 →
      IsExactGSPTrace k f (Fin.snoc ys w.1) (Fin.snoc js j)) := by
  have ⟨hys, hpiv, hlow⟩ := isExactGSPTrace_invariant hf (Nat.le_of_succ_le hm) htr
  obtain ⟨hprob, hsupp⟩ := algDoublePrime_exact hf hm hys hpiv hlow
  refine ⟨hprob, ?_, ?_⟩
  · by_contra hno
    push Not at hno
    have hzero :
        ∑ w ∈ Finset.univ.filter
            (fun w : (Fin n → ZMod p) × Y × (Fin m → ZMod p) ↦ w.1 ≠ 0),
          ‖(algDoublePrime k f ys js (EuclideanSpace.single (0, 0, 0) 1)).ofLp w‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun w hw ↦ by
        have hw1 : w.1 ≠ 0 := (Finset.mem_filter.mp hw).2
        by_contra hne0
        have hpos : 0 < ‖(algDoublePrime k f ys js
            (EuclideanSpace.single (0, 0, 0) 1)).ofLp w‖ ^ 2 :=
          lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne0)
        have hamp_ne : (algDoublePrime k f ys js
            (EuclideanSpace.single (0, 0, 0) 1)).ofLp w ≠ 0 := by
          intro h0
          simp [h0] at hpos
        exact hw1 (hno w hpos (hsupp w hamp_ne).1)
    linarith
  · intro w j hwpos hj
    refine ⟨?_, ⟨w, ?_, by simp [Fin.snoc]⟩, ?_⟩
    · simpa [Fin.snoc] using htr
    · simpa [Fin.snoc] using hwpos
    · simpa [Fin.snoc] using hj

/-- Inductive correctness of `m ≤ n - k` stages of the exact quantum $\mathsf{GSP}$ algorithm:
every valid trace produces $m$ linearly independent vectors in $S^\perp$ spanning a rank-$m$
subspace complementary to $K_m$ in $S^\perp$, and at least one such trace exists. -/
theorem exactQuantumGSP_induction {k : ℕ} {Y : Type*} [AddCommGroup Y] [Fintype Y]
    [DecidableEq Y] {S : Submodule (ZMod p) (Fin n → ZMod p)} {f : (Fin n → ZMod p) → Y}
    (hf : IsGSPFunction p n k S f) :
    ∀ (m : ℕ), m ≤ n - k →
      (∃ (ys : Fin m → (Fin n → ZMod p)) (js : Fin m → Fin n), IsExactGSPTrace k f ys js) ∧
      (∀ (ys : Fin m → (Fin n → ZMod p)) (js : Fin m → Fin n),
        IsExactGSPTrace k f ys js →
        LinearIndependent (ZMod p) ys ∧
        Submodule.span (ZMod p) (Set.range ys) ≤ zmodOrtho S ∧
        Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range ys)) = m)
  | 0, _ => by
    refine ⟨⟨Fin.elim0, Fin.elim0, trivial⟩, fun ys js _ ↦ ?_⟩
    have hr : Set.range ys = ∅ := Set.range_eq_empty ys
    refine ⟨linearIndependent_empty_type, ?_, ?_⟩
    · rw [hr, Submodule.span_empty]
      exact bot_le
    · rw [hr, Submodule.span_empty, finrank_bot]
  | m + 1, hm => by
    obtain ⟨⟨ys, js, htr⟩, _⟩ := exactQuantumGSP_induction hf m (Nat.le_of_succ_le hm)
    obtain ⟨_, ⟨w, hwpos, _, hwne⟩, hext⟩ := exactQuantumGSP_stage hf hm htr
    have hex_j : ∃ j : Fin n, w.1 j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hwne (funext hall)
    obtain ⟨j, hj⟩ := hex_j
    refine ⟨⟨Fin.snoc ys w.1, Fin.snoc js j, hext w j hwpos hj⟩, fun ys' js' htr' ↦ ?_⟩
    have ⟨hys', hpiv', hlow'⟩ := isExactGSPTrace_invariant hf hm htr'
    have hli := pivot_linearIndependent ys' js' hpiv' hlow'
    refine ⟨hli, Submodule.span_le.mpr ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩
      exact hys' i
    · rw [finrank_span_eq_card hli, Fintype.card_fin]

/-- Positive-probability pivot predicate used by
`Papers.arxiv_1907_07367.exactQuantumGSPStep`. -/
def exactQuantumGSPStepPred {Y : Type*} [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
    (k : ℕ) (f : (Fin n → ZMod p) → Y) (m : ℕ)
    (ys : Fin m → (Fin n → ZMod p)) (js : Fin m → Fin n)
    (w : (Fin n → ZMod p) × Y × (Fin m → ZMod p)) (j : Fin n) : Prop :=
  0 < ‖(algDoublePrime k f ys js (EuclideanSpace.single (0, 0, 0) 1)).ofLp w‖ ^ 2 ∧ w.1 j ≠ 0

/-- Single-step update helper for `Papers.arxiv_1907_07367.exactQuantumGSPSeq`. -/
noncomputable def exactQuantumGSPStep {Y : Type*} [AddCommGroup Y] [Fintype Y]
    [DecidableEq Y] (k : ℕ) (f : (Fin n → ZMod p) → Y) (m : ℕ) (hn : 0 < n)
    (ys : Fin m → (Fin n → ZMod p)) (js : Fin m → Fin n) :
    (Fin (m + 1) → (Fin n → ZMod p)) × (Fin (m + 1) → Fin n) :=
  @dite _ (∃ w j, exactQuantumGSPStepPred k f m ys js w j) (Classical.propDecidable _)
    (fun h ↦
      (Fin.snoc (α := fun _ ↦ (Fin n → ZMod p)) ys (Classical.choose h).1,
        Fin.snoc (α := fun _ ↦ Fin n) js (Classical.choose (Classical.choose_spec h))))
    (fun _ ↦
      (Fin.snoc (α := fun _ ↦ (Fin n → ZMod p)) ys (0 : Fin n → ZMod p),
        Fin.snoc (α := fun _ ↦ Fin n) js ⟨0, hn⟩))

private lemma exactQuantumGSPStep_spec {Y : Type*} [AddCommGroup Y] [Fintype Y]
    [DecidableEq Y] (k : ℕ) (f : (Fin n → ZMod p) → Y) (m : ℕ) (hn : 0 < n)
    (ys : Fin m → (Fin n → ZMod p)) (js : Fin m → Fin n)
    (h : ∃ (w : (Fin n → ZMod p) × Y × (Fin m → ZMod p)) (j : Fin n),
      0 < ‖(algDoublePrime k f ys js (EuclideanSpace.single (0, 0, 0) 1)).ofLp w‖ ^ 2 ∧
        w.1 j ≠ 0) :
    ∃ (w : (Fin n → ZMod p) × Y × (Fin m → ZMod p)) (j : Fin n),
      0 < ‖(algDoublePrime k f ys js (EuclideanSpace.single (0, 0, 0) 1)).ofLp w‖ ^ 2 ∧
        w.1 j ≠ 0 ∧
        exactQuantumGSPStep k f m hn ys js =
          (Fin.snoc (α := fun _ ↦ (Fin n → ZMod p)) ys w.1,
            Fin.snoc (α := fun _ ↦ Fin n) js j) := by
  have h' : ∃ w j, exactQuantumGSPStepPred k f m ys js w j := h
  refine ⟨Classical.choose h', Classical.choose (Classical.choose_spec h'),
    (Classical.choose_spec (Classical.choose_spec h')).1,
    (Classical.choose_spec (Classical.choose_spec h')).2, ?_⟩
  exact dite_eq_left h'

/-- Canonical $(n - k)$-stage sequence of vectors and pivot coordinates produced by the exact
quantum $\mathsf{GSP}$ algorithm, extending stage by stage using positive-probability measurement
outcomes of `algDoublePrime`. -/
noncomputable def exactQuantumGSPSeq {Y : Type*} [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
    (k : ℕ) (f : (Fin n → ZMod p) → Y) :
    ∀ (m : ℕ), m ≤ n → (Fin m → (Fin n → ZMod p)) × (Fin m → Fin n)
  | 0, _ => (Fin.elim0, Fin.elim0)
  | m + 1, hm =>
    let prev := exactQuantumGSPSeq k f m (Nat.le_of_succ_le hm)
    exactQuantumGSPStep k f m (Nat.lt_of_lt_of_le (Nat.zero_lt_succ m) hm) prev.1 prev.2

/-- Exact quantum algorithm for $\mathsf{GSP}(p, n, k)$: runs $n - k$ stages of `algDoublePrime`
and returns $\langle y_0, \dots, y_{n-k-1} \rangle^\perp$. -/
noncomputable def exactQuantumGSP {Y : Type*} [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
    (k : ℕ) (f : (Fin n → ZMod p) → Y) : Submodule (ZMod p) (Fin n → ZMod p) :=
  zmodOrtho
    (Submodule.span (ZMod p) (Set.range (exactQuantumGSPSeq k f (n - k) (Nat.sub_le n k)).1))

/-- Definitional equality for `Papers.arxiv_1907_07367.exactQuantumGSP`. -/
lemma exactQuantumGSP_def {Y : Type*} [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
    (k : ℕ) (f : (Fin n → ZMod p) → Y) :
    exactQuantumGSP k f = zmodOrtho
      (Submodule.span (ZMod p) (Set.range (exactQuantumGSPSeq k f (n - k) (Nat.sub_le n k)).1)) :=
  by rfl

private lemma exactQuantumGSPSeq_succ {Y : Type*} [AddCommGroup Y] [Fintype Y] [DecidableEq Y]
    (k : ℕ) (f : (Fin n → ZMod p) → Y) (m : ℕ) (hm : m + 1 ≤ n) (hm' : m ≤ n) :
    exactQuantumGSPSeq k f (m + 1) hm =
      exactQuantumGSPStep k f m (Nat.lt_of_lt_of_le (Nat.zero_lt_succ m) hm)
        (exactQuantumGSPSeq k f m hm').1
        (exactQuantumGSPSeq k f m hm').2 := by
  cases Subsingleton.elim hm' (Nat.le_of_succ_le hm)
  rfl

private lemma isExactGSPTrace_exactQuantumGSPSeq {k : ℕ} {Y : Type*} [AddCommGroup Y]
    [Fintype Y] [DecidableEq Y] {S : Submodule (ZMod p) (Fin n → ZMod p)}
    {f : (Fin n → ZMod p) → Y} (hf : IsGSPFunction p n k S f) :
    ∀ (m : ℕ) (hm : m ≤ n - k),
      IsExactGSPTrace k f
        (exactQuantumGSPSeq k f m (le_trans hm (Nat.sub_le n k))).1
        (exactQuantumGSPSeq k f m (le_trans hm (Nat.sub_le n k))).2
  | 0, _ => trivial
  | m + 1, hm => by
    have ih := isExactGSPTrace_exactQuantumGSPSeq hf m (Nat.le_of_succ_le hm)
    obtain ⟨_, ⟨w, hwpos, _, hwne⟩, hext⟩ := exactQuantumGSP_stage hf hm ih
    have hex_j : ∃ j : Fin n, w.1 j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hwne (funext hall)
    obtain ⟨j, hj⟩ := hex_j
    set ys := (exactQuantumGSPSeq k f m (le_trans (Nat.le_of_succ_le hm) (Nat.sub_le n k))).1
    set js := (exactQuantumGSPSeq k f m (le_trans (Nat.le_of_succ_le hm) (Nat.sub_le n k))).2
    have hex : ∃ (w' : (Fin n → ZMod p) × Y × (Fin m → ZMod p)) (j' : Fin n),
        0 < ‖(algDoublePrime k f ys js (EuclideanSpace.single (0, 0, 0) 1)).ofLp w'‖ ^ 2 ∧
          w'.1 j' ≠ 0 := ⟨w, j, hwpos, hj⟩
    obtain ⟨w', j', hw'pos, hj', hstep⟩ := exactQuantumGSPStep_spec k f m _ ys js hex
    rw [exactQuantumGSPSeq_succ k f m (le_trans hm (Nat.sub_le n k))
        (le_trans (Nat.le_of_succ_le hm) (Nat.sub_le n k)), hstep]
    exact hext w' j' hw'pos hj'

/-- Correctness of the exact quantum $\mathsf{GSP}$ algorithm: for every $\mathsf{GSP}(p, n, k)$
oracle $f$ with hidden subgroup $S$, every stage $m < n - k$ of `algDoublePrime` makes 3 queries
to $O_f$ (total $3(n - k)$ queries) and succeeds with probability $1$; every valid $(n - k)$-stage
trace spans $S^\perp$ and recovers $(\langle y_0, \dots, y_{n-k-1} \rangle)^\perp = S$; and
`exactQuantumGSP k f = S`. -/
theorem exactQuantumGSP_correct {k : ℕ} {Y : Type*} [AddCommGroup Y] [Fintype Y]
    [DecidableEq Y] {S : Submodule (ZMod p) (Fin n → ZMod p)} {f : (Fin n → ZMod p) → Y}
    (hf : IsGSPFunction p n k S f) :
    (∀ (m : ℕ), m < n - k →
      ∀ (ys : Fin m → (Fin n → ZMod p)) (js : Fin m → Fin n),
      IsExactGSPTrace k f ys js →
      ∑ w ∈ Finset.univ.filter
          (fun w : (Fin n → ZMod p) × Y × (Fin m → ZMod p) ↦ w.1 ≠ 0),
        ‖(algDoublePrime k f ys js (EuclideanSpace.single (0, 0, 0) 1)).ofLp w‖ ^ 2 = 1) ∧
    (∀ (ys : Fin (n - k) → (Fin n → ZMod p)) (js : Fin (n - k) → Fin n),
      IsExactGSPTrace k f ys js →
      LinearIndependent (ZMod p) ys ∧
      Submodule.span (ZMod p) (Set.range ys) = zmodOrtho S ∧
      zmodOrtho (Submodule.span (ZMod p) (Set.range ys)) = S) ∧
    exactQuantumGSP k f = S := by
  have htrace : ∀ (ys : Fin (n - k) → (Fin n → ZMod p)) (js : Fin (n - k) → Fin n),
      IsExactGSPTrace k f ys js →
      LinearIndependent (ZMod p) ys ∧
      Submodule.span (ZMod p) (Set.range ys) = zmodOrtho S ∧
      zmodOrtho (Submodule.span (ZMod p) (Set.range ys)) = S := by
    intro ys js htr
    obtain ⟨hli, hle, hfin⟩ := (exactQuantumGSP_induction hf (n - k) le_rfl).2 ys js htr
    have hortho_fin : Module.finrank (ZMod p) (zmodOrtho S) = n - k := by
      rw [finrank_zmodOrtho, hf.finrank_eq]
    have hspan_eq : Submodule.span (ZMod p) (Set.range ys) = zmodOrtho S :=
      Submodule.eq_of_le_of_finrank_eq hle (hfin.trans hortho_fin.symm)
    refine ⟨hli, hspan_eq, ?_⟩
    rw [hspan_eq, zmodOrtho_zmodOrtho]
  refine ⟨fun m hm ys js htr ↦ (exactQuantumGSP_stage hf hm htr).1, htrace, ?_⟩
  rw [exactQuantumGSP_def]
  exact (htrace _ _ (isExactGSPTrace_exactQuantumGSPSeq hf (n - k) le_rfl)).2.2

end MainQuantumAlgorithm

section NonVacuityAndAppendixAWitnesses

private lemma isGSP_mod2 :
    let S : Submodule (ZMod 2) (Fin 2 → ZMod 2) := ZMod 2 ∙ ![0, 1]
    let f : (Fin 2 → ZMod 2) → ZMod 2 := fun v ↦ v 0
    IsGSPFunction 2 2 1 S f := by
  intro S f
  have h01_ne : (![0, 1] : Fin 2 → ZMod 2) ≠ 0 := fun h ↦
    (by decide : (1 : ZMod 2) ≠ 0) (congr_fun h 1)
  have hS_iff : ∀ v : Fin 2 → ZMod 2, v ∈ S ↔ v 0 = 0 := fun v ↦ by
    constructor
    · intro hv
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv
      rw [← hc]
      simp
    · intro hv0
      refine Submodule.mem_span_singleton.mpr ⟨v 1, funext fun i ↦ ?_⟩
      fin_cases i <;> simp [hv0]
  refine ⟨finrank_span_singleton h01_ne, fun x y ↦ ?_⟩
  rw [hS_iff]
  simp [f, sub_eq_zero]

private lemma isGSP_mod3 :
    let S : Submodule (ZMod 3) (Fin 2 → ZMod 3) := ZMod 3 ∙ ![0, 1]
    let f : (Fin 2 → ZMod 3) → ZMod 3 := fun v ↦ v 0
    IsGSPFunction 3 2 1 S f := by
  intro S f
  have h01_ne : (![0, 1] : Fin 2 → ZMod 3) ≠ 0 := fun h ↦
    (by decide : (1 : ZMod 3) ≠ 0) (congr_fun h 1)
  have hS_iff : ∀ v : Fin 2 → ZMod 3, v ∈ S ↔ v 0 = 0 := fun v ↦ by
    constructor
    · intro hv
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv
      rw [← hc]
      simp
    · intro hv0
      refine Submodule.mem_span_singleton.mpr ⟨v 1, funext fun i ↦ ?_⟩
      fin_cases i <;> simp [hv0]
  refine ⟨finrank_span_singleton h01_ne, fun x y ↦ ?_⟩
  rw [hS_iff]
  simp [f, sub_eq_zero]

/-- Concrete non-vacuity witness for `Papers.arxiv_1907_07367.exactQuantumGSP` on a genuine
$\mathsf{GSP}(2, 2, 1)$ instance with bitwise-XOR codomain `ZMod 2`: `IsGSPFunction` holds on the
nontrivial subgroup $S = \langle (0, 1) \rangle$, $O_f^2 = I$, a valid 1-stage trace exists, and
`exactQuantumGSP 1 f = S`. -/
theorem exactQuantumGSP_mod2_witness :
    let S : Submodule (ZMod 2) (Fin 2 → ZMod 2) := ZMod 2 ∙ ![0, 1]
    let f : (Fin 2 → ZMod 2) → ZMod 2 := fun v ↦ v 0
    IsGSPFunction 2 2 1 S f ∧
      S ≠ ⊥ ∧
      (oracleUnitary f).trans (oracleUnitary f) =
        LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ ((Fin 2 → ZMod 2) × ZMod 2)) ∧
      (∃ (ys : Fin 1 → (Fin 2 → ZMod 2)) (js : Fin 1 → Fin 2), IsExactGSPTrace 1 f ys js) ∧
      exactQuantumGSP 1 f = S := by
  intro S f
  have hf : IsGSPFunction 2 2 1 S f := isGSP_mod2
  have hS_ne : S ≠ ⊥ := fun hbot ↦ by
    have hmem : (![0, 1] : Fin 2 → ZMod 2) ∈ S := Submodule.subset_span rfl
    rw [hbot, Submodule.mem_bot] at hmem
    exact (by decide : (1 : ZMod 2) ≠ 0) (congr_fun hmem 1)
  have hsq : (oracleUnitary f).trans (oracleUnitary f) =
      LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ ((Fin 2 → ZMod 2) × ZMod 2)) :=
    oracleUnitary_sq_eq_refl_of_two_smul_eq_zero (by decide : ∀ y : ZMod 2, y + y = 0) f
  exact ⟨hf, hS_ne, hsq, (exactQuantumGSP_induction hf 1 le_rfl).1,
    (exactQuantumGSP_correct hf).2.2⟩

/-- Concrete non-vacuity witness for `Papers.arxiv_1907_07367.exactQuantumGSP` on a genuine
odd-prime $\mathsf{GSP}(3, 2, 1)$ instance: `IsGSPFunction` holds on the nontrivial subgroup
$S = \langle (0, 1) \rangle$, conjugating $O_f$ by second-register negation recovers $O_f^{-1}$,
a valid 1-stage trace exists, and `exactQuantumGSP 1 f = S`. -/
theorem exactQuantumGSP_mod3_witness :
    let S : Submodule (ZMod 3) (Fin 2 → ZMod 3) := ZMod 3 ∙ ![0, 1]
    let f : (Fin 2 → ZMod 3) → ZMod 3 := fun v ↦ v 0
    IsGSPFunction 3 2 1 S f ∧
      S ≠ ⊥ ∧
      negSecondRegUnitary.trans ((oracleUnitary f).trans negSecondRegUnitary) =
        (oracleUnitary f).symm ∧
      (∃ (ys : Fin 1 → (Fin 2 → ZMod 3)) (js : Fin 1 → Fin 2), IsExactGSPTrace 1 f ys js) ∧
      exactQuantumGSP 1 f = S := by
  intro S f
  have hf : IsGSPFunction 3 2 1 S f := isGSP_mod3
  have hS_ne : S ≠ ⊥ := fun hbot ↦ by
    have hmem : (![0, 1] : Fin 2 → ZMod 3) ∈ S := Submodule.subset_span rfl
    rw [hbot, Submodule.mem_bot] at hmem
    exact (by decide : (1 : ZMod 3) ≠ 0) (congr_fun hmem 1)
  exact ⟨hf, hS_ne, negSecondReg_conj_oracleUnitary f, (exactQuantumGSP_induction hf 1 le_rfl).1,
    (exactQuantumGSP_correct hf).2.2⟩

/-- Concrete $\mathsf{GSP}(3, 2, 1)$ counterexample refuting the unscaled Step 1 gate
$U_1 |x\rangle|z\rangle = |x\rangle|x + z\rangle$ in the subgroup-shrinking subroutine
(`GSP_new.tex:906-910`, `arXiv:1907.07367v6`) for $p = 3$ and
$y = (2, 0)$ (where $y_0 = 2 \neq 1$): `U1orig` disagrees with the displayed Step 1 target state
and leaves Step 2 amplitude outside $K$, whereas the repaired
`Papers.arxiv_1907_07367.shrinkSubgroup` produces the exact target state
$|\phi_g K\rangle|g \cdot y\rangle = |0\rangle|2\rangle$. -/
theorem erratum_appendixA_sub2_u1_witness :
    let S : Submodule (ZMod 3) (Fin 2 → ZMod 3) := ZMod 3 ∙ ![0, 1]
    let H : Submodule (ZMod 3) (Fin 2 → ZMod 3) := zmodOrtho S
    let f : (Fin 2 → ZMod 3) → ZMod 3 := fun v ↦ v 0
    let y : Fin 2 → ZMod 3 := ![2, 0]
    let g : Fin 2 → ZMod 3 := ![1, 0]
    let K : Submodule (ZMod 3) (Fin 2 → ZMod 3) := coordKernel H 0
    let U1orig : EuclideanSpace ℂ ((Fin 2 → ZMod 3) × ZMod 3) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ ((Fin 2 → ZMod 3) × ZMod 3) :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
        { toFun := fun q ↦ (q.1, q.2 + q.1 0)
          invFun := fun q ↦ (q.1, q.2 - q.1 0)
          left_inv := fun q ↦ by simp
          right_inv := fun q ↦ by simp }
    let init : EuclideanSpace ℂ ((Fin 2 → ZMod 3) × ZMod 3) :=
      tensorProd (phaseSubgroupState g H) (EuclideanSpace.single 0 1)
    let step1Displayed : EuclideanSpace ℂ ((Fin 2 → ZMod 3) × ZMod 3) :=
      (Real.sqrt (3 : ℝ) : ℂ)⁻¹ •
        ∑ i : ZMod 3, zmodChar 3 (zmodDot g (i • y)) •
          tensorProd (WithLp.toLp 2 (fun x ↦ (phaseSubgroupState g K).ofLp (x - i • y)))
            (EuclideanSpace.single i 1)
    IsGSPFunction 3 2 1 S f ∧
      H ≠ ⊥ ∧
      y ∈ H ∧ y ≠ 0 ∧ y 0 ≠ 0 ∧
      K = ⊥ ∧
      ((U1orig init).ofLp (![2, 0], 1) = 0 ∧ step1Displayed.ofLp (![2, 0], 1) ≠ 0) ∧
      U1orig init ≠ step1Displayed ∧
      ((shrinkU2 y (U1orig init)).ofLp (![1, 0], 2) ≠ 0 ∧ ![1, 0] ∉ K) ∧
      shrinkSubgroup y 0 init =
        tensorProd (phaseSubgroupState g K) (EuclideanSpace.single (zmodDot g y) 1) ∧
      ((shrinkSubgroup y 0 init).ofLp (0, 2) = 1 ∧ (shrinkSubgroup y 0 init).ofLp (0, 1) = 0) := by
  intro S H f y g K U1orig init step1Displayed
  have hf : IsGSPFunction 3 2 1 S f := isGSP_mod3
  have hdot_01 : ∀ v : Fin 2 → ZMod 3, zmodDot v ![0, 1] = v 1 := fun v ↦ by
    change ∑ i : Fin 2, v i * (![0, 1] : Fin 2 → ZMod 3) i = v 1
    simp [Fin.sum_univ_two]
  have hH_iff : ∀ v : Fin 2 → ZMod 3, v ∈ H ↔ v 1 = 0 := fun v ↦ by
    rw [mem_zmodOrtho_iff]
    constructor
    · intro hv
      have hd := hv ![0, 1] (Submodule.subset_span rfl)
      rwa [hdot_01] at hd
    · intro hv1 s hs
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hs
      rw [zmodDot_smul_right, hdot_01, hv1, mul_zero]
  have hy_mem : y ∈ H := (hH_iff y).mpr rfl
  have hy_ne : y ≠ 0 := fun h ↦ (by decide : (2 : ZMod 3) ≠ 0) (congr_fun h 0)
  have hy0_ne : y 0 ≠ 0 := by decide
  have hH_ne : H ≠ ⊥ := fun hbot ↦ hy_ne ((Submodule.mem_bot (ZMod 3)).mp (hbot ▸ hy_mem))
  have hK_bot : K = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    obtain ⟨hvH, hv0⟩ := mem_coordKernel_iff.mp hv
    have hv1 : v 1 = 0 := (hH_iff v).mp hvH
    ext i
    fin_cases i
    · exact hv0
    · exact hv1
  have hK1 : Nat.card K = 1 := by rw [hK_bot, natCard_submodule, finrank_bot, pow_zero]
  have hH_card : Nat.card H = 3 := by
    rw [natCard_submodule, finrank_zmodOrtho, hf.finrank_eq]
    norm_num
  have hstep1_zero : (U1orig init).ofLp (![2, 0], 1) = 0 := by
    have hcoord : (1 : ZMod 3) - 2 ≠ 0 := by decide
    simp [U1orig, init, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
      EuclideanSpace.single, hcoord]
  have hstep1_ne : step1Displayed.ofLp (![2, 0], 1) ≠ 0 := by
    rw [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single 1]
    · have hsub : (![2, 0] : Fin 2 → ZMod 3) - (1 : ZMod 3) • y = 0 := by
        ext i; fin_cases i <;> decide
      simp only [PiLp.smul_apply, smul_eq_mul, tensorProd_apply, hsub,
        phaseSubgroupState_apply_mem g K.zero_mem, hK1, Nat.cast_one, Real.sqrt_one,
        Complex.ofReal_one, inv_one, zmodDot_zero_right, zmodChar_zero, mul_one,
        EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, ↓reduceIte]
      have hsq3 : (Real.sqrt (3 : ℝ) : ℂ)⁻¹ ≠ 0 :=
        inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))))
      exact mul_ne_zero hsq3 (Complex.exp_ne_zero _)
    · intro i _ hi
      simp [EuclideanSpace.single, Ne.symm hi]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  have hstep1_diff : U1orig init ≠ step1Displayed := fun heq ↦ by
    have hcoord := congrArg (fun v : EuclideanSpace ℂ ((Fin 2 → ZMod 3) × ZMod 3) ↦
      v.ofLp (![2, 0], 1)) heq
    rw [hstep1_zero] at hcoord
    exact hstep1_ne hcoord.symm
  have hstep2_ne : (shrinkU2 y (U1orig init)).ofLp (![1, 0], 2) ≠ 0 := by
    have hvec : (![1, 0] : Fin 2 → ZMod 3) + (2 : ZMod 3) • y = y := by
      ext i; fin_cases i <;> decide
    have hcoord : (2 : ZMod 3) - y 0 = 0 := by decide
    have hval :
        (shrinkU2 y (U1orig init)).ofLp (![1, 0], 2) =
          (Real.sqrt (Nat.card H : ℝ) : ℂ)⁻¹ * zmodChar 3 (zmodDot g y) := by
      rw [shrinkU2_apply, hvec]
      simp only [U1orig, init, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply,
        Equiv.coe_fn_symm_mk, hcoord, tensorProd_apply, phaseSubgroupState_apply_mem g hy_mem,
        EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply, ↓reduceIte, mul_one]
    rw [hval, hH_card]
    have hsq3 : (Real.sqrt ((3 : ℕ) : ℝ) : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))))
    exact mul_ne_zero hsq3 (Complex.exp_ne_zero _)
  have h10_not_K : ![1, 0] ∉ K := fun hmem ↦ by
    rw [hK_bot] at hmem
    exact (by decide : (1 : ZMod 3) ≠ 0) (congr_fun ((Submodule.mem_bot (ZMod 3)).mp hmem) 0)
  have hrepaired : shrinkSubgroup y 0 init =
      tensorProd (phaseSubgroupState g K) (EuclideanSpace.single (zmodDot g y) 1) :=
    shrinkSubgroup_apply_phaseSubgroupState_eq hy_mem hy0_ne g
  have hdot : zmodDot g y = 2 := by
    decide
  have hphiK0 : (phaseSubgroupState g K).ofLp 0 = 1 := by
    simp [hK1]
  refine ⟨hf, hH_ne, hy_mem, hy_ne, hy0_ne, hK_bot, ⟨hstep1_zero, hstep1_ne⟩, hstep1_diff,
    ⟨hstep2_ne, h10_not_K⟩, hrepaired, ?_, ?_⟩
  · rw [shrinkSubgroup_apply_phaseSubgroupState hy_mem hy0_ne g 0 2, hdot, hphiK0]
    simp
  · rw [shrinkSubgroup_apply_phaseSubgroupState hy_mem hy0_ne g 0 1, hdot, hphiK0]
    simp only [one_mul, ite_eq_right_iff, one_ne_zero, imp_false]
    decide

end NonVacuityAndAppendixAWitnesses

end Papers.arxiv_1907_07367

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sherry H. F. Yan, Yao Yu, Hao Zhou, "On
   self-conjugate $(s, s+1,\ldots, s+k)$-core partitions", arXiv:1905.00570v1,
   https://arxiv.org/abs/1905.00570v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1905_00570.PhiBijection
public import Papers.arxiv_1905_00570.PsiBijection
public import Papers.arxiv_1905_00570.OddSymmetricBijections
public import PaperLib.Combinatorics.LatticePath.Motzkin

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Main Equinumerosity Theorems and Cho–Huh–Sohn $k = 2$ Specialization

This module combines the poset and path-decomposition bijections across all parameter regimes to
prove the four main results of Sherry H. F. Yan, Yao Yu, and Hao Zhou (`arXiv:1905.00570v1`),
establishes the $k = 2$ isomorphism with symmetric Motzkin paths and the Cho–Huh–Sohn binomial
enumeration formula, and records supplementary worked examples and statement-discrepancy witnesses
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1905_00570.selfConjugateCorePartitionEvenEquiv`,
  `Papers.arxiv_1905_00570.theven`: explicit bijection and cardinality equality for
  self-conjugate $(s, s + 1, \ldots, s + 2k)$-core partitions and symmetric $(s, 2k)$-Dyck paths
  ($s \ge 1, k \ge 1$).
- `Papers.arxiv_1905_00570.selfConjugateCorePartitionOddEvenEquiv`,
  `Papers.arxiv_1905_00570.thodd`: explicit bijection and cardinality equality for
  self-conjugate $(2m, \ldots, 2m + 2k + 1)$-core partitions and symmetric $(2m, 2k + 1)$-Dyck
  paths ($m \ge 1, k \ge 0$).
- `Papers.arxiv_1905_00570.selfConjugateCorePartitionOddSuccEquiv`,
  `Papers.arxiv_1905_00570.thodd1`: explicit bijection and cardinality equality for
  self-conjugate $(2m + 1, \ldots, 2m + 2k + 2)$-core partitions and symmetric $(2m + 1, 2k + 1)$-
  Dyck paths ($m \ge 1, k \ge 0$, together with `selfConjugateCorePartitionOddSuccEquivAll` for
  all $m \ge 0$).
- `Papers.arxiv_1905_00570.selfConjugateCorePartitionEquivSymmDyck`,
  `Papers.arxiv_1905_00570.con1`: full proof of Conjecture 1.1 for all
  positive integers $s \ge 1, k \ge 1$ (covering $s = 1$ as well as $s \ge 2$).
- `Papers.arxiv_1905_00570.dyckPathTwoEquivMotzkin`,
  `Papers.arxiv_1905_00570.symmDyckPathTwoEquivSymmMotzkin`,
  `Papers.arxiv_1905_00570.cho_huh_sohn_k_two`: identification of $(s, 2)$-Dyck paths with
  Motzkin paths of length $s$ and proof of the Cho–Huh–Sohn $k = 2$ binomial sum.

## Source correspondence

Source file: `main.tex`:
- Section 1, lines 135 & 178–183: $(s, 2)$-Dyck paths as Motzkin paths and Cho–Huh–Sohn $k = 2$
  enumeration formula.
- Section 1, lines 172–175 and line 1330: Conjecture 1.1.
- Section 2.1, line 1067: complement and reverse complement example
  $P = H_1 U_3 D_3 D_3 U_3 D_3 H_2$.
- Section 2.1, lines 1148–1151: even-step-width theorem.
- Section 2.2, lines 1279–1282 and lines 1324–1327:
  odd-step-width theorems.
-/

public section

namespace Papers.arxiv_1905_00570

/-! ### Auxiliary Ideal-to-Path Bijections Across All Parameter Regimes -/

private def niceCoordIdealCast {s₁ s₂ K : ℕ} (h : s₁ = s₂) :
    NiceCoordIdeal s₁ K ≃ NiceCoordIdeal s₂ K :=
  Equiv.cast (by rw [h])

private def symmDyckPathCast {s₁ s₂ K : ℕ} (h : s₁ = s₂) :
    SymmDyckPath s₁ K ≃ SymmDyckPath s₂ K :=
  Equiv.cast (by rw [h])

private def selfConjugateCorePartitionCast {s K₁ K₂ : ℕ} (h : K₁ = K₂) :
    SelfConjugateCorePartition s K₁ ≃ SelfConjugateCorePartition s K₂ :=
  Equiv.cast (by rw [h])

private def selfConjugateCoreDiagramCast {s K₁ K₂ : ℕ} (h : K₁ = K₂) :
    SelfConjugateCoreDiagram s K₁ ≃ SelfConjugateCoreDiagram s K₂ :=
  Equiv.cast (by rw [h])

/-- Explicit bijection $J(P'(s, 2k)) \simeq \mathcal{SD}(s, 2k)$ valid for all $s \in \mathbb{N}$
and $1 \le k$, combining $\varphi$, $\delta$, $\xi$, and the small-span powerset bijection when
$s < 2k$. -/
noncomputable def niceCoordIdealEvenEquivSymmDyck (s k : ℕ) (hk : 1 ≤ k) :
    NiceCoordIdeal s (2 * k) ≃ SymmDyckPath s (2 * k) :=
  if hlt : s < 2 * k then
    (niceCoordIdealSmallEquivPowerset hlt).trans
      (symmDyckSmallEquivPowerset s (2 * k) (by omega) hlt).symm
  else
    let m := s / 2
    if hev : s % 2 = 0 then
      (niceCoordIdealCast (show s = 2 * m by omega)).trans
        (((phiEquiv (m := m) (k := k) hk (by omega)).trans
          (deltaEquiv m k hk (by omega))).trans
          (symmDyckPathCast (show 2 * m = s by omega)))
    else
      (niceCoordIdealCast (show s = 2 * m + 1 by omega)).trans
        ((niceCoordIdealEvenEquivOdd m k).symm.trans
          (((phiEquiv (m := m) (k := k) hk (by omega)).trans
            ((deltaEquiv m k hk (by omega)).trans (xiEquiv m k hk))).trans
            (symmDyckPathCast (show 2 * m + 1 = s by omega))))

/-- Explicit bijection $J(P'(2m, 2k + 1)) \simeq \mathcal{SD}(2m, 2k + 1)$ valid for all
$m, k \in \mathbb{N}$, combining $\psi$ and $\gamma$ for $k \le m$ with the small-span powerset
bijection for $m < k$. -/
noncomputable def niceCoordIdealOddEvenEquivSymmDyck (m k : ℕ) :
    NiceCoordIdeal (2 * m) (2 * k + 1) ≃ SymmDyckPath (2 * m) (2 * k + 1) :=
  if hkm : k ≤ m then
    (psiEquiv hkm).trans (gammaEquiv m k hkm)
  else
    (niceCoordIdealSmallEquivPowerset (by omega : 2 * m < 2 * k + 1)).trans
      (symmDyckSmallEquivPowerset (2 * m) (2 * k + 1) (by omega) (by omega)).symm

/-- Explicit bijection $J(P'(2m + 1, 2k + 1)) \simeq \mathcal{SD}(2m + 1, 2k + 1)$ valid for all
$m, k \in \mathbb{N}$, handling $k = 0$, $1 \le k \le m + 1$ ($\psi'$ and $\eta$), and $m + 1 < k$
(small-span powerset bijection). -/
noncomputable def niceCoordIdealOddSuccEquivSymmDyck (m : ℕ) :
    ∀ k : ℕ, NiceCoordIdeal (2 * m + 1) (2 * k + 1) ≃ SymmDyckPath (2 * m + 1) (2 * k + 1)
  | 0 => (niceCoordIdealOddZeroEquivFreeBallot m).trans (symmDyckKOneOddEquiv m)
  | k' + 1 =>
    if hkm : k' + 1 ≤ m + 1 then
      (niceCoordIdealOddSuccEquivStar m (k' + 1)).trans
        ((psiStarEquiv (Nat.succ_pos k') hkm).trans
          (etaEquiv m (k' + 1) (Nat.succ_pos k') hkm))
    else
      (niceCoordIdealSmallEquivPowerset (by omega : 2 * m + 1 < 2 * (k' + 1) + 1)).trans
        (symmDyckSmallEquivPowerset (2 * m + 1) (2 * (k' + 1) + 1) (by omega) (by omega)).symm

/-! ### Main Enumeration Theorems: `theven`, `thodd`, `thodd1`, and `con1` -/

/-- Explicit bijection between self-conjugate $(s, s + 1, \ldots, s + 2k)$-core Young diagrams and
symmetric $(s, 2k)$-Dyck paths for all $1 \le s, 1 \le k$. -/
noncomputable def selfConjugateCoreDiagramEvenEquiv (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    SelfConjugateCoreDiagram s (2 * k) ≃ SymmDyckPath s (2 * k) :=
  (selfConjugateCoreDiagramEquivNiceCoordIdeal s (2 * k) hs (by omega)).trans
    (niceCoordIdealEvenEquivSymmDyck s k hk)

/-- Explicit bijection between self-conjugate $(s, s + 1, \ldots, s + 2k)$-core integer partitions
and symmetric $(s, 2k)$-Dyck paths for all $1 \le s, 1 \le k$. -/
noncomputable def selfConjugateCorePartitionEvenEquiv (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    SelfConjugateCorePartition s (2 * k) ≃ SymmDyckPath s (2 * k) :=
  (selfConjugateCorePartitionEquivDiagram s (2 * k)).trans
    (selfConjugateCoreDiagramEvenEquiv s k hs hk)

/-- Theorem : for positive integers $s$ and $k$, the number of self-conjugate
$(s, s + 1, \ldots, s + 2k)$-core partitions equals the number of symmetric $(s, 2k)$-Dyck paths.
-/
theorem theven (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    Nat.card (SelfConjugateCorePartition s (2 * k)) = Nat.card (SymmDyckPath s (2 * k)) :=
  Nat.card_congr (selfConjugateCorePartitionEvenEquiv s k hs hk)

/-- Explicit bijection between self-conjugate $(2m, 2m + 1, \ldots, 2m + 2k + 1)$-core Young
diagrams and symmetric $(2m, 2k + 1)$-Dyck paths for all $1 \le m, k \in \mathbb{N}$. -/
noncomputable def selfConjugateCoreDiagramOddEvenEquiv (m k : ℕ) (hm : 1 ≤ m) :
    SelfConjugateCoreDiagram (2 * m) (2 * k + 1) ≃ SymmDyckPath (2 * m) (2 * k + 1) :=
  (selfConjugateCoreDiagramEquivNiceCoordIdeal (2 * m) (2 * k + 1) (by omega) (by omega)).trans
    (niceCoordIdealOddEvenEquivSymmDyck m k)

/-- Explicit bijection between self-conjugate $(2m, 2m + 1, \ldots, 2m + 2k + 1)$-core integer
partitions and symmetric $(2m, 2k + 1)$-Dyck paths for all $1 \le m, k \in \mathbb{N}$. -/
noncomputable def selfConjugateCorePartitionOddEvenEquiv (m k : ℕ) (hm : 1 ≤ m) :
    SelfConjugateCorePartition (2 * m) (2 * k + 1) ≃ SymmDyckPath (2 * m) (2 * k + 1) :=
  (selfConjugateCorePartitionEquivDiagram (2 * m) (2 * k + 1)).trans
    (selfConjugateCoreDiagramOddEvenEquiv m k hm)

/-- Theorem : for positive $m$ and nonnegative $k$, the number of self-conjugate
$(2m, 2m + 1, \ldots, 2m + 2k + 1)$-core partitions equals the number of symmetric
$(2m, 2k + 1)$-Dyck paths. -/
theorem thodd (m k : ℕ) (hm : 1 ≤ m) :
    Nat.card (SelfConjugateCorePartition (2 * m) (2 * k + 1)) =
      Nat.card (SymmDyckPath (2 * m) (2 * k + 1)) :=
  Nat.card_congr (selfConjugateCorePartitionOddEvenEquiv m k hm)

/-- Explicit bijection between self-conjugate $(2m + 1, \ldots, 2m + 2k + 2)$-core Young diagrams
and symmetric $(2m + 1, 2k + 1)$-Dyck paths valid for all $m, k \in \mathbb{N}$ (including
$m = 0$, i.e., $s = 1$). -/
noncomputable def selfConjugateCoreDiagramOddSuccEquivAll (m k : ℕ) :
    SelfConjugateCoreDiagram (2 * m + 1) (2 * k + 1) ≃ SymmDyckPath (2 * m + 1) (2 * k + 1) :=
  (selfConjugateCoreDiagramEquivNiceCoordIdeal (2 * m + 1) (2 * k + 1) (by omega) (by omega)).trans
    (niceCoordIdealOddSuccEquivSymmDyck m k)

/-- Explicit bijection between self-conjugate $(2m + 1, \ldots, 2m + 2k + 2)$-core integer
partitions and symmetric $(2m + 1, 2k + 1)$-Dyck paths valid for all $m, k \in \mathbb{N}$
(including $m = 0$, i.e., $s = 1$). -/
noncomputable def selfConjugateCorePartitionOddSuccEquivAll (m k : ℕ) :
    SelfConjugateCorePartition (2 * m + 1) (2 * k + 1) ≃ SymmDyckPath (2 * m + 1) (2 * k + 1) :=
  (selfConjugateCorePartitionEquivDiagram (2 * m + 1) (2 * k + 1)).trans
    (selfConjugateCoreDiagramOddSuccEquivAll m k)

/-- Explicit bijection between self-conjugate $(2m + 1, \ldots, 2m + 2k + 2)$-core integer
partitions and symmetric $(2m + 1, 2k + 1)$-Dyck paths for $1 \le m, k \in \mathbb{N}$. -/
noncomputable def selfConjugateCorePartitionOddSuccEquiv (m k : ℕ) (_hm : 1 ≤ m) :
    SelfConjugateCorePartition (2 * m + 1) (2 * k + 1) ≃ SymmDyckPath (2 * m + 1) (2 * k + 1) :=
  selfConjugateCorePartitionOddSuccEquivAll m k

/-- Theorem : for positive $m$ and nonnegative $k$, the number of self-conjugate
$(2m + 1, 2m + 2, \ldots, 2m + 2k + 2)$-core partitions equals the number of symmetric
$(2m + 1, 2k + 1)$-Dyck paths. -/
theorem thodd1 (m k : ℕ) (hm : 1 ≤ m) :
    Nat.card (SelfConjugateCorePartition (2 * m + 1) (2 * k + 1)) =
      Nat.card (SymmDyckPath (2 * m + 1) (2 * k + 1)) :=
  Nat.card_congr (selfConjugateCorePartitionOddSuccEquiv m k hm)

/-- Main bijection (Conjecture ): for all positive integers $s, k \ge 1$, there is an
explicit bijection between self-conjugate $(s, s + 1, \ldots, s + k)$-core Young diagrams and
symmetric $(s, k)$-Dyck paths. -/
noncomputable def selfConjugateCoreDiagramEquivSymmDyck (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    SelfConjugateCoreDiagram s k ≃ SymmDyckPath s k :=
  if hk2 : k % 2 = 0 then
    let k' := k / 2
    have hk_eq : k = 2 * k' := by omega
    (selfConjugateCoreDiagramCast hk_eq).trans
      ((selfConjugateCoreDiagramEvenEquiv s k' hs (by omega)).trans
        (Equiv.cast (congrArg₂ SymmDyckPath rfl hk_eq.symm)))
  else
    let k' := k / 2
    let s' := s / 2
    have hk_eq : k = 2 * k' + 1 := by omega
    if hs2 : s % 2 = 0 then
      have hs_eq : s = 2 * s' := by omega
      (Equiv.cast (congrArg₂ SelfConjugateCoreDiagram hs_eq hk_eq)).trans
        ((selfConjugateCoreDiagramOddEvenEquiv s' k' (by omega)).trans
          (Equiv.cast (congrArg₂ SymmDyckPath hs_eq.symm hk_eq.symm)))
    else
      have hs_eq : s = 2 * s' + 1 := by omega
      (Equiv.cast (congrArg₂ SelfConjugateCoreDiagram hs_eq hk_eq)).trans
        ((selfConjugateCoreDiagramOddSuccEquivAll s' k').trans
          (Equiv.cast (congrArg₂ SymmDyckPath hs_eq.symm hk_eq.symm)))

/-- Main bijection (Conjecture ): for all positive integers $s, k \ge 1$, there is an
explicit bijection between self-conjugate $(s, s + 1, \ldots, s + k)$-core integer partitions and
symmetric $(s, k)$-Dyck paths. -/
noncomputable def selfConjugateCorePartitionEquivSymmDyck (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    SelfConjugateCorePartition s k ≃ SymmDyckPath s k :=
  (selfConjugateCorePartitionEquivDiagram s k).trans
    (selfConjugateCoreDiagramEquivSymmDyck s k hs hk)

/-- Finiteness of `SelfConjugateCoreDiagram s k` for all $s \ge 1, k \ge 1$. -/
theorem finite_selfConjugateCoreDiagram (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    Finite (SelfConjugateCoreDiagram s k) :=
  let _ : NeZero k := ⟨by omega⟩
  Finite.of_equiv (SymmDyckPath s k) (selfConjugateCoreDiagramEquivSymmDyck s k hs hk).symm

/-- Finiteness of `SelfConjugateCorePartition s k` for all $s \ge 1, k \ge 1$. -/
theorem finite_selfConjugateCorePartition (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    Finite (SelfConjugateCorePartition s k) :=
  let _ : NeZero k := ⟨by omega⟩
  Finite.of_equiv (SymmDyckPath s k) (selfConjugateCorePartitionEquivSymmDyck s k hs hk).symm

/-- Conjecture  (Main Theorem): for all positive integers $s$ and $k$, the number of
self-conjugate $(s, s + 1, \ldots, s + k)$-core integer partitions equals the number of symmetric
$(s, k)$-Dyck paths. -/
theorem con1 (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    Nat.card (SelfConjugateCorePartition s k) = Nat.card (SymmDyckPath s k) :=
  Nat.card_congr (selfConjugateCorePartitionEquivSymmDyck s k hs hk)

/-- Diagram form of Conjecture  for all positive integers $s$ and $k$. -/
theorem con1_diagram (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) :
    Nat.card (SelfConjugateCoreDiagram s k) = Nat.card (SymmDyckPath s k) :=
  Nat.card_congr (selfConjugateCoreDiagramEquivSymmDyck s k hs hk)

/-- `Fintype.card` form of Conjecture  on symmetric $(s, k)$-Dyck paths. -/
theorem con1_fintype (s k : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) [NeZero k] :
    Nat.card (SelfConjugateCorePartition s k) = Fintype.card (SymmDyckPath s k) := by
  rw [con1 s k hs hk, Nat.card_eq_fintype_card]

/-! ### Specialization $k = 2$: Symmetric Motzkin Paths and Cho–Huh–Sohn Formula -/

/-- Equivalence between width-`2` ballot steps and elementary Motzkin steps (`up`, `level`, `down`).
-/
def ballotStepTwoEquivMotzkin : BallotStep 2 ≃ Combinatorics.MotzkinStep where
  toFun
    | .up => .up
    | .horiz _ _ _ => .level
    | .down => .down
  invFun
    | .up => .up
    | .level => .horiz 1 (by decide) (by decide)
    | .down => .down
  left_inv
    | .up => rfl
    | .horiz len hp hl => by
      obtain rfl : len = 1 := by omega
      rfl
    | .down => rfl
  right_inv
    | .up => rfl
    | .level => rfl
    | .down => rfl

private theorem ballotStepTwo_twiceDx (s : BallotStep 2) : s.twiceDx = 2 := by
  cases s with
  | up | down => rfl
  | horiz len hp hl =>
    obtain rfl : len = 1 := by omega
    rfl

private theorem twiceLen_two_eq_two_mul_length (steps : List (BallotStep 2)) :
    twiceLen steps = 2 * steps.length := by
  induction steps with
  | nil => simp
  | cons s rest ih =>
    rw [twiceLen_cons, List.length_cons, ballotStepTwo_twiceDx s, ih]; ring

private theorem ballotStepTwoEquivMotzkin_symm_reverse (s : Combinatorics.MotzkinStep) :
    ballotStepTwoEquivMotzkin.symm s.reverse = (ballotStepTwoEquivMotzkin.symm s).complement := by
  cases s <;> rfl

private def motzkinPathToSteps {p j l : ℕ} :
    Combinatorics.MotzkinPath p j l → List (BallotStep 2)
  | .nil _ => []
  | .cons s _ tail => ballotStepTwoEquivMotzkin.symm s :: motzkinPathToSteps tail

private theorem motzkinPathToSteps_eq_nil_of_zero {j l : ℕ}
    (ω : Combinatorics.MotzkinPath 0 j l) : motzkinPathToSteps ω = [] := by
  cases ω; rfl

private theorem length_motzkinPathToSteps {p j l : ℕ} (ω : Combinatorics.MotzkinPath p j l) :
    (motzkinPathToSteps ω).length = p := by
  induction ω with
  | nil _ => rfl
  | cons _ _ _ ih => simp [motzkinPathToSteps, ih]

private theorem motzkinPathToSteps_getElem {p j l : ℕ} (ω : Combinatorics.MotzkinPath p j l)
    (t : Fin p) :
    (motzkinPathToSteps ω)[t.1]'(by rw [length_motzkinPathToSteps]; exact t.2) =
      ballotStepTwoEquivMotzkin.symm (ω.step t) := by
  induction ω with
  | nil _ => exact t.elim0
  | cons s hs tail ih =>
    refine Fin.cases ?_ ?_ t
    · rfl
    · intro i; exact ih i

private theorem motzkinPathToSteps_nonneg_and_height {p j l : ℕ}
    (ω : Combinatorics.MotzkinPath p j l) :
    (∀ r q : List (BallotStep 2), motzkinPathToSteps ω = r ++ q → 0 ≤ (j : ℤ) + pathHeight r) ∧
      (j : ℤ) + pathHeight (motzkinPathToSteps ω) = (l : ℤ) := by
  induction ω with
  | nil j =>
    refine ⟨fun r q hrq => ?_, by simp [motzkinPathToSteps]⟩
    obtain ⟨rfl, _⟩ := List.append_eq_nil_iff.mp hrq.symm
    simp
  | @cons p j k l s hs tail ih =>
    have hstep : (j : ℤ) + (ballotStepTwoEquivMotzkin.symm s).dy = (k : ℤ) := by
      cases s with
      | up =>
        simp only [Combinatorics.MotzkinStep.nextHeight?_up, Option.some.injEq] at hs
        subst hs
        simp [ballotStepTwoEquivMotzkin]
      | level =>
        simp only [Combinatorics.MotzkinStep.nextHeight?_level, Option.some.injEq] at hs
        subst hs
        simp [ballotStepTwoEquivMotzkin]
      | down =>
        cases j with
        | zero => simp at hs
        | succ j' =>
          simp only [Combinatorics.MotzkinStep.nextHeight?_down_succ, Option.some.injEq] at hs
          subst hs
          simp [ballotStepTwoEquivMotzkin]
    refine ⟨fun r q hrq => ?_, ?_⟩
    · cases r with
      | nil => simp
      | cons a r' =>
        simp only [motzkinPathToSteps, List.cons_append, List.cons.injEq] at hrq
        obtain ⟨rfl, hrest⟩ := hrq
        rw [pathHeight_cons]
        have := ih.1 r' q hrest
        omega
    · simp only [motzkinPathToSteps, pathHeight_cons]; omega

private theorem motzkinPathToSteps_snoc {p j k l : ℕ} (ω : Combinatorics.MotzkinPath p j k)
    (s : Combinatorics.MotzkinStep) (hs : s.nextHeight? k = some l) :
    motzkinPathToSteps (ω.snoc s hs) =
      motzkinPathToSteps ω ++ [ballotStepTwoEquivMotzkin.symm s] := by
  induction ω with
  | nil _ => rfl
  | cons s₀ hs₀ tail ih =>
    simp only [Combinatorics.MotzkinPath.snoc_cons, motzkinPathToSteps, List.cons_append, ih]

private theorem motzkinPathToSteps_reverse {p j l : ℕ} (ω : Combinatorics.MotzkinPath p j l) :
    motzkinPathToSteps ω.reverse = pathRevComplement (motzkinPathToSteps ω) := by
  induction ω with
  | nil _ => rfl
  | cons s hs tail ih =>
    simp only [Combinatorics.MotzkinPath.reverse_cons, motzkinPathToSteps, pathRevComplement_cons,
      motzkinPathToSteps_snoc, ih, ballotStepTwoEquivMotzkin_symm_reverse]

private def stepsToMotzkinPath :
    (steps : List (BallotStep 2)) → ∀ {j l : ℕ},
      (∀ r q : List (BallotStep 2), steps = r ++ q → 0 ≤ (j : ℤ) + pathHeight r) →
      (j : ℤ) + pathHeight steps = (l : ℤ) →
      Combinatorics.MotzkinPath steps.length j l
  | [], j, l, _, htot => by
    simp only [pathHeight_nil, add_zero, Int.ofNat_inj] at htot
    subst htot
    exact .nil j
  | s :: rest, j, l, hnn, htot => by
    have h1 : 0 ≤ (j : ℤ) + s.dy := by simpa using hnn [s] rest rfl
    have hrest_nn : ∀ r q, rest = r ++ q → 0 ≤ (((j : ℤ) + s.dy).toNat : ℤ) + pathHeight r := by
      intro r q hrq
      have h := hnn (s :: r) q (by rw [hrq]; rfl)
      simp only [pathHeight_cons] at h
      omega
    have hs : (ballotStepTwoEquivMotzkin s).nextHeight? j =
        some ((j : ℤ) + s.dy).toNat := by
      cases s with
      | up =>
        rw [BallotStep.dy_up]
        have hcoe : ballotStepTwoEquivMotzkin .up = .up := rfl
        rw [hcoe, Combinatorics.MotzkinStep.nextHeight?_up]
        congr 1
      | down =>
        simp only [BallotStep.dy_down] at h1 ⊢
        rcases j with _ | j'
        · omega
        · have hcoe : ballotStepTwoEquivMotzkin .down = .down := rfl
          rw [hcoe, Combinatorics.MotzkinStep.nextHeight?_down_succ]
          congr 1; omega
      | horiz _ hpos hlt =>
        rw [BallotStep.dy_horiz]
        have hcoe : ballotStepTwoEquivMotzkin (.horiz _ hpos hlt) = .level := rfl
        rw [hcoe, Combinatorics.MotzkinStep.nextHeight?_level]
        congr 1
    have hrest_ht : (((j : ℤ) + s.dy).toNat : ℤ) + pathHeight rest = (l : ℤ) := by
      simp only [pathHeight_cons] at htot
      omega
    exact .cons (ballotStepTwoEquivMotzkin s) hs (stepsToMotzkinPath rest hrest_nn hrest_ht)

private theorem stepsToMotzkinPath_step (steps : List (BallotStep 2)) :
    ∀ {j l : ℕ} (hnn : ∀ r q, steps = r ++ q → 0 ≤ (j : ℤ) + pathHeight r)
      (htot : (j : ℤ) + pathHeight steps = (l : ℤ)) (t : Fin steps.length),
      (stepsToMotzkinPath steps hnn htot).step t = ballotStepTwoEquivMotzkin (steps[t.1]) := by
  induction steps with
  | nil => intro j l _ _ t; exact t.elim0
  | cons s rest ih =>
    intro j l hnn htot t
    refine Fin.cases ?_ ?_ t
    · rfl
    · intro i
      dsimp only [stepsToMotzkinPath]
      rw [Combinatorics.MotzkinPath.step_cons_succ]
      exact ih _ _ i

private theorem motzkinPathToSteps_stepsToMotzkinPath (steps : List (BallotStep 2)) :
    ∀ {j l : ℕ} (hnn : ∀ r q, steps = r ++ q → 0 ≤ (j : ℤ) + pathHeight r)
      (htot : (j : ℤ) + pathHeight steps = (l : ℤ)),
      motzkinPathToSteps (stepsToMotzkinPath steps hnn htot) = steps := by
  induction steps with
  | nil => intro j l hnn htot; exact motzkinPathToSteps_eq_nil_of_zero _
  | cons s rest ih =>
    intro j l hnn htot
    dsimp only [stepsToMotzkinPath, motzkinPathToSteps]
    rw [ballotStepTwoEquivMotzkin.symm_apply_apply, ih]

private def motzkinCastLen {p q j l : ℕ} (h : p = q) (ω : Combinatorics.MotzkinPath p j l) :
    Combinatorics.MotzkinPath q j l :=
  h ▸ ω

private theorem motzkinCastLen_step {p q j l : ℕ} (h : p = q)
    (ω : Combinatorics.MotzkinPath p j l) (t : Fin q) :
    (motzkinCastLen h ω).step t = ω.step (t.cast h.symm) := by
  subst h; rfl

private theorem dyckToSteps_right_inv {s : ℕ} (ω : Combinatorics.MotzkinPath s 0 0)
    (hlen : (motzkinPathToSteps ω).length = s)
    (hnn : ∀ r q, motzkinPathToSteps ω = r ++ q → 0 ≤ ((0 : ℕ) : ℤ) + pathHeight r)
    (hht : ((0 : ℕ) : ℤ) + pathHeight (motzkinPathToSteps ω) = ((0 : ℕ) : ℤ)) (t : Fin s) :
    (motzkinCastLen hlen (stepsToMotzkinPath (motzkinPathToSteps ω) hnn hht)).step t =
      ω.step t := by
  rw [motzkinCastLen_step, stepsToMotzkinPath_step]
  simp only [Fin.val_cast]
  rw [motzkinPathToSteps_getElem, ballotStepTwoEquivMotzkin.apply_symm_apply]

/-- Explicit equivalence between $(s, 2)$-Dyck paths and Motzkin paths of length $s$. -/
def dyckPathTwoEquivMotzkin (s : ℕ) : DyckPath s 2 ≃ Combinatorics.MotzkinPath s 0 0 where
  toFun p :=
    have hlen : p.steps.length = s := by
      have htw := p.toFreeBallotPath.twiceLen_eq
      change twiceLen p.steps = 2 * s at htw
      rw [twiceLen_two_eq_two_mul_length] at htw; omega
    have hnn : ∀ r q, p.steps = r ++ q → 0 ≤ ((0 : ℕ) : ℤ) + pathHeight r := fun r q hrq => by
      simpa using p.nonneg r q hrq
    have hht : ((0 : ℕ) : ℤ) + pathHeight p.steps = ((0 : ℕ) : ℤ) := by
      simpa using p.toFreeBallotPath.height_eq
    motzkinCastLen hlen (stepsToMotzkinPath p.steps hnn hht)
  invFun ω :=
    { toFreeBallotPath :=
        { steps := motzkinPathToSteps ω
          twiceLen_eq := by
            rw [twiceLen_two_eq_two_mul_length, length_motzkinPathToSteps]
          height_eq := by
            have := (motzkinPathToSteps_nonneg_and_height ω).2
            omega }
      nonneg := fun r q hrq => by
        simpa using (motzkinPathToSteps_nonneg_and_height ω).1 r q hrq }
  left_inv p := by
    apply BallotPath.ext_steps
    dsimp only
    have hlen : p.steps.length = s := by
      have htw := p.toFreeBallotPath.twiceLen_eq
      change twiceLen p.steps = 2 * s at htw
      rw [twiceLen_two_eq_two_mul_length] at htw; omega
    have hcast : ∀ {a b : ℕ} (h : a = b) (ω : Combinatorics.MotzkinPath a 0 0),
        motzkinPathToSteps (motzkinCastLen h ω) = motzkinPathToSteps ω := by
      rintro a _ rfl ω; rfl
    rw [hcast, motzkinPathToSteps_stepsToMotzkinPath]
  right_inv ω := by
    apply Combinatorics.MotzkinPath.step_injective
    funext t
    exact dyckToSteps_right_inv ω _ _ _ t

/-- Explicit equivalence between symmetric $(s, 2)$-Dyck paths and symmetric Motzkin paths of
length $s$. -/
def symmDyckPathTwoEquivSymmMotzkin (s : ℕ) :
    SymmDyckPath s 2 ≃ {ω : Combinatorics.MotzkinPath s 0 0 // ω.reverse = ω} :=
  Equiv.subtypeEquiv (dyckPathTwoEquivMotzkin s) fun p => by
    have hinv : motzkinPathToSteps (dyckPathTwoEquivMotzkin s p) = p.steps :=
      congrArg BallotPath.steps ((dyckPathTwoEquivMotzkin s).left_inv p)
    constructor
    · intro hrc
      apply (dyckPathTwoEquivMotzkin s).symm.injective
      apply BallotPath.ext_steps
      change motzkinPathToSteps (dyckPathTwoEquivMotzkin s p).reverse =
        motzkinPathToSteps (dyckPathTwoEquivMotzkin s p)
      rw [motzkinPathToSteps_reverse, hinv]
      exact hrc
    · intro hrev
      calc pathRevComplement p.toFreeBallotPath.steps
          = pathRevComplement (motzkinPathToSteps (dyckPathTwoEquivMotzkin s p)) := by rw [hinv]
        _ = motzkinPathToSteps (dyckPathTwoEquivMotzkin s p).reverse :=
          (motzkinPathToSteps_reverse _).symm
        _ = motzkinPathToSteps (dyckPathTwoEquivMotzkin s p) := by rw [hrev]
        _ = p.toFreeBallotPath.steps := hinv

private theorem symmDyckMid_ext {s K : ℕ} {a b : SymmDyckMid s K}
    (hc : a.1.1 = b.1.1) (hh : a.2.1 = b.2.1) (hs : a.2.2.steps = b.2.2.steps) : a = b := by
  rcases a with ⟨⟨c₁, hc₁1, hc₁2⟩, h₁, q₁⟩
  rcases b with ⟨⟨c₂, hc₂1, hc₂2⟩, h₂, q₂⟩
  dsimp only at hc hh hs
  subst hc hh
  exact congrArg (fun q => (⟨⟨c₁, hc₁1, hc₁2⟩, h₁, q⟩ : SymmDyckMid s K))
    (BallotPath.ext_steps hs)

private def symmDyckTwoEquivBallotSum (s : ℕ) :
    SymmDyckPath s 2 ≃ (Σ h : ℕ, BallotPath (2 * (s / 2)) 2 (h : ℤ)) :=
  (symmDyckMidEquiv s 2 (by decide)).trans
    { toFun := fun ⟨⟨c, hc_lt, hc_le⟩, h, q⟩ =>
        have htw : twiceLen q.steps = s - c := q.toFreeBallotPath.twiceLen_eq
        have hev : (s - c) % 2 = 0 := by rw [← htw, twiceLen_two_eq_two_mul_length]; omega
        have hsc : s - c = 2 * (s / 2) := by
          rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> omega
        ⟨h, q.castTwoS hsc⟩
      invFun := fun ⟨h, q⟩ =>
        ⟨⟨s % 2, Nat.mod_lt s (by decide), Nat.mod_le s 2⟩, h,
          q.castTwoS (by dsimp only; omega)⟩
      left_inv := fun ⟨⟨c, hc_lt, hc_le⟩, h, q⟩ => by
        have htw : twiceLen q.steps = s - c := q.toFreeBallotPath.twiceLen_eq
        have hev : (s - c) % 2 = 0 := by rw [← htw, twiceLen_two_eq_two_mul_length]; omega
        have hc_eq : s % 2 = c := by
          rcases (show c = 0 ∨ c = 1 by omega) with rfl | rfl <;> omega
        exact symmDyckMid_ext hc_eq rfl rfl
      right_inv := fun ⟨_, _⟩ => rfl }

private def ballotStepOneToTwo : BallotStep 1 → BallotStep 2
  | .up => .up
  | .down => .down
  | .horiz _ _ hl => False.elim (by omega)

private theorem twiceLen_one_eq_len (l : List (BallotStep 1)) : twiceLen l = l.length := by
  induction l with
  | nil => simp
  | cons s rest ih =>
    rw [twiceLen_cons, List.length_cons, ih]
    cases s with | up | down => simp; omega | horiz _ _ hl => omega

private def finsetTail {m : ℕ} (A : Finset (Fin (m + 1))) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m => i.succ ∈ A

private theorem mem_map_succEmb_zero {m : ℕ} (B : Finset (Fin m)) :
    (0 : Fin (m + 1)) ∉ B.map (Fin.succEmb m) := by
  simp [Fin.succEmb, Fin.succ_ne_zero]

private theorem mem_map_succEmb_succ {m : ℕ} (B : Finset (Fin m)) (i : Fin m) :
    i.succ ∈ B.map (Fin.succEmb m) ↔ i ∈ B := by
  simp [Fin.succEmb]

private theorem card_finsetTail_not_mem {m : ℕ} {A : Finset (Fin (m + 1))} (h0 : 0 ∉ A) :
    (finsetTail A).card = A.card := by
  have heq : A = (finsetTail A).map (Fin.succEmb m) := by
    ext j
    refine Fin.cases (by simp [h0]) (fun i => by simp [finsetTail]) j
  conv_rhs => rw [heq, Finset.card_map]

private theorem card_finsetTail_mem {m : ℕ} {A : Finset (Fin (m + 1))} (h0 : 0 ∈ A) :
    (finsetTail A).card + 1 = A.card := by
  have heq : A = insert 0 ((finsetTail A).map (Fin.succEmb m)) := by
    ext j
    refine Fin.cases (by simp [h0]) (fun i => by simp [finsetTail]) j
  conv_rhs => rw [heq, Finset.card_insert_of_notMem (mem_map_succEmb_zero _), Finset.card_map]

private theorem finsetTail_map_succ {m : ℕ} (A : Finset (Fin m)) :
    finsetTail (A.map (Fin.succEmb m)) = A := by
  ext i; simp [finsetTail]

private theorem finsetTail_insert_zero_map_succ {m : ℕ} (A : Finset (Fin m)) :
    finsetTail (insert 0 (A.map (Fin.succEmb m))) = A := by
  ext i; simp [finsetTail, Fin.succ_ne_zero]

private def splitHorizToFun :
    ∀ m : ℕ, {l : List (BallotStep 2) // l.length = m} →
      Σ A : Finset (Fin m), {g : List (BallotStep 1) // g.length = A.card}
  | 0, ⟨_, _⟩ => ⟨∅, ⟨[], rfl⟩⟩
  | m + 1, ⟨[], hl⟩ => False.elim (by simp at hl)
  | m + 1, ⟨s :: rest, hl⟩ =>
    let ih := splitHorizToFun m ⟨rest, by simp at hl; omega⟩
    match s with
    | .horiz _ _ _ => ⟨ih.1.map (Fin.succEmb m), ⟨ih.2.1, by simp [ih.2.2]⟩⟩
    | .up =>
      ⟨insert 0 (ih.1.map (Fin.succEmb m)),
        ⟨.up :: ih.2.1, by
          simp [Finset.card_insert_of_notMem (mem_map_succEmb_zero _), ih.2.2]⟩⟩
    | .down =>
      ⟨insert 0 (ih.1.map (Fin.succEmb m)),
        ⟨.down :: ih.2.1, by
          simp [Finset.card_insert_of_notMem (mem_map_succEmb_zero _), ih.2.2]⟩⟩

private def splitHorizInvFun :
    ∀ m : ℕ, (Σ A : Finset (Fin m), {g : List (BallotStep 1) // g.length = A.card}) →
      {l : List (BallotStep 2) // l.length = m}
  | 0, _ => ⟨[], rfl⟩
  | m + 1, ⟨A, ⟨g, hg⟩⟩ =>
    if h0 : 0 ∈ A then
      match h_eq : g with
      | [] =>
        False.elim (by
          have hcard := card_finsetTail_mem h0
          rw [h_eq, List.length_nil] at hg
          omega)
      | t :: rest =>
        let r := splitHorizInvFun m
          ⟨finsetTail A, ⟨rest, by
            have hcard := card_finsetTail_mem h0
            rw [h_eq, List.length_cons] at hg
            omega⟩⟩
        ⟨ballotStepOneToTwo t :: r.1, by simp [r.2]⟩
    else
      let r := splitHorizInvFun m
        ⟨finsetTail A, ⟨g, by rw [card_finsetTail_not_mem h0, hg]⟩⟩
      ⟨BallotStep.horiz 1 (by decide) (by decide) :: r.1, by simp [r.2]⟩

private theorem splitHorizInvFun_val_congr {m : ℕ} {A₁ A₂ : Finset (Fin m)}
    {g₁ g₂ : List (BallotStep 1)} (hg₁ : g₁.length = A₁.card) (hg₂ : g₂.length = A₂.card)
    (hA : A₁ = A₂) (hg : g₁ = g₂) :
    (splitHorizInvFun m ⟨A₁, ⟨g₁, hg₁⟩⟩).1 = (splitHorizInvFun m ⟨A₂, ⟨g₂, hg₂⟩⟩).1 := by
  subst hA hg; rfl

private theorem splitHorizInv_toFun (m : ℕ) (x : {l : List (BallotStep 2) // l.length = m}) :
    splitHorizInvFun m (splitHorizToFun m x) = x := by
  induction m with
  | zero =>
    rcases x with ⟨l, hl⟩; cases l with
    | nil => rfl
    | cons _ _ => simp at hl
  | succ m ih =>
    rcases x with ⟨_ | ⟨s, rest⟩, hl⟩
    · simp at hl
    · have hrec := congrArg Subtype.val (ih ⟨rest, by simp at hl; omega⟩)
      dsimp only at hrec
      cases s with
      | horiz len hp hl' =>
        obtain rfl : len = 1 := by omega
        apply Subtype.ext
        dsimp only [splitHorizToFun, splitHorizInvFun]
        have hnot : (0 : Fin (m + 1)) ∉
            (splitHorizToFun m ⟨rest, by simp at hl; omega⟩).1.map (Fin.succEmb m) :=
          mem_map_succEmb_zero _
        simp only [hnot, ↓reduceDIte]
        exact congrArg (BallotStep.horiz 1 (by decide) (by decide) :: ·)
          ((splitHorizInvFun_val_congr _ _ (finsetTail_map_succ _) rfl).trans hrec)
      | up =>
        apply Subtype.ext
        dsimp only [splitHorizToFun, splitHorizInvFun]
        have hmem : (0 : Fin (m + 1)) ∈
            insert 0 ((splitHorizToFun m ⟨rest, by simp at hl; omega⟩).1.map
              (Fin.succEmb m)) := by simp
        simp only [hmem, ↓reduceDIte, ballotStepOneToTwo]
        exact congrArg (BallotStep.up :: ·)
          ((splitHorizInvFun_val_congr _ _ (finsetTail_insert_zero_map_succ _) rfl).trans hrec)
      | down =>
        apply Subtype.ext
        dsimp only [splitHorizToFun, splitHorizInvFun]
        have hmem : (0 : Fin (m + 1)) ∈
            insert 0 ((splitHorizToFun m ⟨rest, by simp at hl; omega⟩).1.map
              (Fin.succEmb m)) := by simp
        simp only [hmem, ↓reduceDIte, ballotStepOneToTwo]
        exact congrArg (BallotStep.down :: ·)
          ((splitHorizInvFun_val_congr _ _ (finsetTail_insert_zero_map_succ _) rfl).trans hrec)

private theorem sigma_finset_list_ext {m : ℕ}
    {x y : Σ A : Finset (Fin m), {g : List (BallotStep 1) // g.length = A.card}}
    (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) : x = y := by
  rcases x with ⟨A₁, ⟨g₁, hg₁⟩⟩
  rcases y with ⟨A₂, ⟨g₂, hg₂⟩⟩
  dsimp only at h1 h2
  subst h1 h2
  rfl

private theorem splitHorizToFun_invFun (m : ℕ)
    (y : Σ A : Finset (Fin m), {g : List (BallotStep 1) // g.length = A.card}) :
    splitHorizToFun m (splitHorizInvFun m y) = y := by
  induction m with
  | zero =>
    rcases y with ⟨A, ⟨g, hg⟩⟩
    have hA : A = ∅ := Subsingleton.elim _ _
    subst hA
    cases g with
    | nil => rfl
    | cons _ _ => simp at hg
  | succ m ih =>
    rcases y with ⟨A, ⟨g, hg⟩⟩
    dsimp only [splitHorizInvFun]
    by_cases h0 : 0 ∈ A
    · simp only [h0, ↓reduceDIte]
      cases g with
      | nil =>
        exfalso; have hcard := card_finsetTail_mem h0; rw [List.length_nil] at hg; omega
      | cons t rest =>
        dsimp only
        have hrec := ih ⟨finsetTail A, ⟨rest, by
          have hcard := card_finsetTail_mem h0; rw [List.length_cons] at hg; omega⟩⟩
        have hA : insert 0 ((finsetTail A).map (Fin.succEmb m)) = A := by
          ext j
          refine Fin.cases (by simp [h0]) (fun i => by simp [finsetTail]) j
        have h1 := congrArg Sigma.fst hrec
        have h2 := congrArg (fun z : Σ B : Finset (Fin m),
          {g : List (BallotStep 1) // g.length = B.card} => z.2.1) hrec
        dsimp only at h1 h2
        cases t with
        | horiz _ _ hl' => omega
        | up =>
          dsimp only [ballotStepOneToTwo, splitHorizToFun]
          exact sigma_finset_list_ext (by dsimp only; rw [h1, hA]) (by dsimp only; rw [h2])
        | down =>
          dsimp only [ballotStepOneToTwo, splitHorizToFun]
          exact sigma_finset_list_ext (by dsimp only; rw [h1, hA]) (by dsimp only; rw [h2])
    · simp only [h0, ↓reduceDIte]
      dsimp only [splitHorizToFun]
      have hrec := ih ⟨finsetTail A, ⟨g, by rw [card_finsetTail_not_mem h0, hg]⟩⟩
      have hA : (finsetTail A).map (Fin.succEmb m) = A := by
        ext j
        refine Fin.cases (by simp [h0]) (fun i => by simp [finsetTail]) j
      have h1 := congrArg Sigma.fst hrec
      have h2 := congrArg (fun z : Σ B : Finset (Fin m),
        {g : List (BallotStep 1) // g.length = B.card} => z.2.1) hrec
      dsimp only at h1 h2
      exact sigma_finset_list_ext (by dsimp only; rw [h1, hA]) (by dsimp only; exact h2)

private theorem nonneg_cons_iff {k : ℕ} (s : BallotStep k) (rest : List (BallotStep k)) (y₀ : ℤ) :
    (∀ r q, s :: rest = r ++ q → 0 ≤ y₀ + pathHeight r) ↔
      0 ≤ y₀ ∧ ∀ r q, rest = r ++ q → 0 ≤ (y₀ + s.dy) + pathHeight r := by
  constructor
  · intro h
    refine ⟨by simpa using h [] (s :: rest) rfl, fun r q hrq => ?_⟩
    have := h (s :: r) q (by rw [hrq]; rfl)
    simp only [pathHeight_cons] at this; omega
  · rintro ⟨h0, hrest⟩ (_ | ⟨a, r'⟩) q hrq
    · simpa using h0
    · simp only [List.cons_append, List.cons.injEq] at hrq
      obtain ⟨rfl, rfl⟩ := hrq
      have := hrest r' q rfl
      simp only [pathHeight_cons]; omega

private theorem splitHoriz_nonneg_from :
    ∀ (m : ℕ) (x : {l : List (BallotStep 2) // l.length = m}) (y₀ : ℤ),
      (∀ r q : List (BallotStep 2), x.1 = r ++ q → 0 ≤ y₀ + pathHeight r) ↔
        (∀ r q : List (BallotStep 1), (splitHorizToFun m x).2.1 = r ++ q →
          0 ≤ y₀ + pathHeight r)
  | 0, ⟨[], _⟩, y₀ => by
    constructor
    · intro h r q hrq
      obtain ⟨rfl, _⟩ := List.append_eq_nil_iff.mp hrq.symm
      simpa using h [] [] rfl
    · intro h r q hrq
      obtain ⟨rfl, _⟩ := List.append_eq_nil_iff.mp hrq.symm
      simpa using h [] [] rfl
  | 0, ⟨_ :: _, hl⟩, _ => False.elim (by simp at hl)
  | m + 1, ⟨[], hl⟩, _ => False.elim (by simp at hl)
  | m + 1, ⟨s :: rest, hl⟩, y₀ => by
    have ih := splitHoriz_nonneg_from m ⟨rest, by simp at hl; omega⟩
    cases s with
    | horiz len hp hl' =>
      dsimp only [splitHorizToFun]
      rw [nonneg_cons_iff, BallotStep.dy_horiz, add_zero, ← ih y₀]
      exact ⟨fun h => h.2, fun h => ⟨by simpa using h [] rest rfl, h⟩⟩
    | up =>
      dsimp only [splitHorizToFun]
      rw [nonneg_cons_iff, nonneg_cons_iff, BallotStep.dy_up, BallotStep.dy_up, ih (y₀ + 1)]
    | down =>
      dsimp only [splitHorizToFun]
      rw [nonneg_cons_iff, nonneg_cons_iff, BallotStep.dy_down, BallotStep.dy_down, ih (y₀ + (-1))]

private def ballotSumTwoEquivSplitOne (m : ℕ) :
    (Σ h : ℕ, BallotPath (2 * m) 2 (h : ℤ)) ≃
      Σ A : Finset (Fin m), Σ h : ℕ, BallotPath A.card 1 (h : ℤ) :=
  let eL : (Σ h : ℕ, BallotPath (2 * m) 2 (h : ℤ)) ≃
      {x : {l : List (BallotStep 2) // l.length = m} // IsNonnegPath x.1} :=
    { toFun := fun ⟨_, q⟩ =>
        ⟨⟨q.steps, by
          have htw := q.toFreeBallotPath.twiceLen_eq
          change twiceLen q.steps = 2 * m at htw
          rw [twiceLen_two_eq_two_mul_length] at htw; omega⟩, q.nonneg⟩
      invFun := fun ⟨⟨l, hl⟩, hnn⟩ =>
        ⟨(pathHeight l).toNat,
          ⟨⟨l, by rw [twiceLen_two_eq_two_mul_length, hl],
            by have h0 := hnn.height_nonneg; dsimp only at h0; omega⟩, hnn⟩⟩
      left_inv := fun ⟨h, q⟩ => by
        have hht := q.toFreeBallotPath.height_eq
        change pathHeight q.steps = (h : ℤ) at hht
        apply Sigma.ext (by dsimp only; omega)
        exact BallotPath.heq_of_steps rfl (by dsimp only; omega) rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let eSplit : {x : {l : List (BallotStep 2) // l.length = m} // IsNonnegPath x.1} ≃
      {y : Σ A : Finset (Fin m), {g : List (BallotStep 1) // g.length = A.card} //
        IsNonnegPath y.2.1} :=
    Equiv.subtypeEquiv
      { toFun := splitHorizToFun m
        invFun := splitHorizInvFun m
        left_inv := splitHorizInv_toFun m
        right_inv := splitHorizToFun_invFun m }
      fun x => by
        change IsNonnegPath x.1 ↔ IsNonnegPath (splitHorizToFun m x).2.1
        simp only [isNonnegPath_def]
        simpa using splitHoriz_nonneg_from m x 0
  let eR : {y : Σ A : Finset (Fin m), {g : List (BallotStep 1) // g.length = A.card} //
        IsNonnegPath y.2.1} ≃
      Σ A : Finset (Fin m), Σ h : ℕ, BallotPath A.card 1 (h : ℤ) :=
    { toFun := fun ⟨⟨A, ⟨g, hg⟩⟩, hnn⟩ =>
        ⟨A, (pathHeight g).toNat,
          ⟨⟨g, by rw [twiceLen_one_eq_len, hg],
            by have h0 := hnn.height_nonneg; dsimp only at h0; omega⟩, hnn⟩⟩
      invFun := fun ⟨A, ⟨_, q⟩⟩ =>
        ⟨⟨A, ⟨q.steps, by
          have htw := q.toFreeBallotPath.twiceLen_eq
          change twiceLen q.steps = A.card at htw
          rw [twiceLen_one_eq_len] at htw
          exact htw⟩⟩, q.nonneg⟩
      left_inv := fun ⟨⟨A, ⟨g, hg⟩⟩, hnn⟩ => rfl
      right_inv := fun ⟨A, ⟨h, q⟩⟩ => by
        have hht := q.toFreeBallotPath.height_eq
        change pathHeight q.steps = (h : ℤ) at hht
        refine Sigma.ext rfl (heq_of_eq ?_)
        apply Sigma.ext (by dsimp only; omega)
        exact BallotPath.heq_of_steps rfl (by dsimp only; omega) rfl }
  eL.trans (eSplit.trans eR)

private def countUp : List (BallotStep 1) → ℕ
  | [] => 0
  | .up :: rest => countUp rest + 1
  | .down :: rest => countUp rest
  | .horiz _ _ hl :: _ => False.elim (by omega)

private theorem pathHeight_one_eq_two_mul_countUp (l : List (BallotStep 1)) :
    pathHeight l = 2 * (countUp l : ℤ) - (l.length : ℤ) := by
  induction l with
  | nil => simp [countUp]
  | cons s rest ih =>
    rw [pathHeight_cons, List.length_cons, ih]
    cases s with
    | up => simp [countUp]; omega
    | down => simp [countUp]; omega
    | horiz _ _ hl => omega

private def mkUpSet : ∀ (p : List (BallotStep 1)) {i : ℕ}, p.length = i → Finset (Fin i)
  | [], 0, _ => ∅
  | [], _ + 1, h => False.elim (by simp at h)
  | _ :: _, 0, h => False.elim (by simp at h)
  | s :: rest, m + 1, h =>
    let tail := (mkUpSet rest (by simp at h; omega)).map (Fin.succEmb m)
    match s with
    | .up => insert 0 tail
    | .down => tail
    | .horiz _ _ hl => False.elim (by omega)

private theorem card_mkUpSet_eq_countUp :
    ∀ (p : List (BallotStep 1)) {i : ℕ} (hp : p.length = i), (mkUpSet p hp).card = countUp p
  | [], 0, _ => rfl
  | [], _ + 1, h => False.elim (by simp at h)
  | _ :: _, 0, h => False.elim (by simp at h)
  | s :: rest, m + 1, h => by
    have ih := card_mkUpSet_eq_countUp rest (by simp at h; omega)
    cases s with
    | up =>
      simp only [mkUpSet, countUp,
        Finset.card_insert_of_notMem (mem_map_succEmb_zero _), Finset.card_map, ih]
    | down =>
      simp only [mkUpSet, countUp, Finset.card_map, ih]
    | horiz _ _ hl => omega

private theorem list_ofFn_mkUpSet :
    ∀ (p : List (BallotStep 1)) {i : ℕ} (hp : p.length = i),
      List.ofFn (fun j : Fin i => if j ∈ mkUpSet p hp then BallotStep.up else .down) = p
  | [], 0, _ => rfl
  | [], _ + 1, h => False.elim (by simp at h)
  | _ :: _, 0, h => False.elim (by simp at h)
  | s :: rest, m + 1, h => by
    have ih := list_ofFn_mkUpSet rest (by simp at h; omega)
    rw [List.ofFn_succ]
    cases s with
    | up =>
      have h0 : (0 : Fin (m + 1)) ∈ mkUpSet (BallotStep.up :: rest) h := by simp [mkUpSet]
      have hsucc : ∀ j : Fin m,
          j.succ ∈ mkUpSet (BallotStep.up :: rest) h ↔
            j ∈ mkUpSet rest (by simp at h; omega) := fun j => by
        simp [mkUpSet, Fin.succ_ne_zero]
      simp only [h0, ↓reduceIte, List.cons.injEq, true_and]
      simpa [hsucc] using ih
    | down =>
      have h0 : (0 : Fin (m + 1)) ∉ mkUpSet (BallotStep.down :: rest) h :=
        mem_map_succEmb_zero _
      have hsucc : ∀ j : Fin m,
          j.succ ∈ mkUpSet (BallotStep.down :: rest) h ↔
            j ∈ mkUpSet rest (by simp at h; omega) := fun j => by
        simp [mkUpSet]
      simp only [h0, ↓reduceIte, List.cons.injEq, true_and]
      simpa [hsucc] using ih
    | horiz _ _ hl => omega

private theorem countUp_ofFn (i : ℕ) (S : Finset (Fin i)) :
    countUp (List.ofFn fun j : Fin i => if j ∈ S then (BallotStep.up : BallotStep 1) else .down) =
      S.card := by
  induction i with
  | zero =>
    have hS : S = ∅ := Subsingleton.elim _ _
    subst hS; rfl
  | succ m ih =>
    rw [List.ofFn_succ]
    have ih' := ih (finsetTail S)
    have hfn : (fun j : Fin m =>
          if j.succ ∈ S then (BallotStep.up : BallotStep 1) else .down) =
        (fun j : Fin m =>
          if j ∈ finsetTail S then (BallotStep.up : BallotStep 1) else .down) := by
      ext j; simp [finsetTail]
    rw [hfn]
    by_cases h0 : 0 ∈ S
    · simp only [h0, ↓reduceIte, countUp, ih', card_finsetTail_mem h0]
    · simp only [h0, ↓reduceIte, countUp, ih', card_finsetTail_not_mem h0]

private theorem mkUpSet_ofFn (i : ℕ) (S : Finset (Fin i)) :
    mkUpSet (List.ofFn fun j : Fin i => if j ∈ S then (BallotStep.up : BallotStep 1) else .down)
      (List.length_ofFn) = S := by
  induction i with
  | zero => exact Subsingleton.elim _ _
  | succ m ih =>
    have hlen : (List.ofFn fun j : Fin (m + 1) =>
        if j ∈ S then (BallotStep.up : BallotStep 1) else .down).length = m + 1 :=
      List.length_ofFn
    have hrec := ih (finsetTail S)
    have htail_mk : ∀ (p : List (BallotStep 1)) (hp₁ hp₂ : p.length = m),
        mkUpSet p hp₁ = mkUpSet p hp₂ := fun _ _ _ => rfl
    have hfn : (List.ofFn fun j : Fin (m + 1) =>
          if j ∈ S then (BallotStep.up : BallotStep 1) else .down) =
        (if (0 : Fin (m + 1)) ∈ S then (BallotStep.up : BallotStep 1) else .down) ::
          List.ofFn (fun j : Fin m =>
            if j ∈ finsetTail S then (BallotStep.up : BallotStep 1) else .down) := by
      rw [List.ofFn_succ]
      congr 1; ext j; simp [finsetTail]
    by_cases h0 : (0 : Fin (m + 1)) ∈ S
    · have hA : insert 0 ((finsetTail S).map (Fin.succEmb m)) = S := by
        ext j
        refine Fin.cases (by simp [h0]) (fun k => by simp [finsetTail]) j
      calc mkUpSet (List.ofFn fun j : Fin (m + 1) =>
              if j ∈ S then (BallotStep.up : BallotStep 1) else .down) hlen
          = mkUpSet (.up :: List.ofFn (fun j : Fin m =>
              if j ∈ finsetTail S then (BallotStep.up : BallotStep 1) else .down)) (by simp) := by
            congr 1; simpa [h0] using hfn
        _ = insert 0 ((mkUpSet (List.ofFn (fun j : Fin m =>
              if j ∈ finsetTail S then (BallotStep.up : BallotStep 1) else .down)) _).map
              (Fin.succEmb m)) := rfl
        _ = insert 0 ((finsetTail S).map (Fin.succEmb m)) := by
            rw [htail_mk _ _ List.length_ofFn, hrec]
        _ = S := hA
    · have hA : (finsetTail S).map (Fin.succEmb m) = S := by
        ext j
        refine Fin.cases (by simp [h0]) (fun k => by simp [finsetTail]) j
      calc mkUpSet (List.ofFn fun j : Fin (m + 1) =>
              if j ∈ S then (BallotStep.up : BallotStep 1) else .down) hlen
          = mkUpSet (.down :: List.ofFn (fun j : Fin m =>
              if j ∈ finsetTail S then (BallotStep.up : BallotStep 1) else .down)) (by simp) := by
            congr 1; simpa [h0] using hfn
        _ = (mkUpSet (List.ofFn (fun j : Fin m =>
              if j ∈ finsetTail S then (BallotStep.up : BallotStep 1) else .down)) _).map
              (Fin.succEmb m) := rfl
        _ = (finsetTail S).map (Fin.succEmb m) := by
            rw [htail_mk _ _ List.length_ofFn, hrec]
        _ = S := hA

private def ballotOneSumEquivPowerset (i : ℕ) :
    (Σ h : ℕ, BallotPath i 1 (h : ℤ)) ≃
      ↥((Finset.univ : Finset (Fin i)).powersetCard (i / 2)) :=
  let e1 : (Σ h : ℕ, BallotPath i 1 (h : ℤ)) ≃
      FreeBallotPath i 1 0 ⊕ FreeBallotPath i 1 (-1) :=
    (ballotParityEquiv i 1).trans
      (Equiv.sumCongr (alphaEquiv i 1).symm (betaEquiv i 1).symm)
  let e2 : FreeBallotPath i 1 0 ⊕ FreeBallotPath i 1 (-1) ≃
      ↥((Finset.univ : Finset (Fin i)).powersetCard (i / 2)) :=
    { toFun := fun
        | .inl p =>
          have hlen : p.steps.length = i := by
            rw [← twiceLen_one_eq_len, p.twiceLen_eq]
          let S : Finset (Fin i) := mkUpSet p.steps hlen
          have hcard_eq : S.card = countUp p.steps := card_mkUpSet_eq_countUp p.steps hlen
          have hcard : S.card = i / 2 := by
            have hh := pathHeight_one_eq_two_mul_countUp p.steps
            rw [p.height_eq, hlen, ← hcard_eq] at hh
            omega
          ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩⟩
        | .inr p =>
          have hlen : p.steps.length = i := by
            rw [← twiceLen_one_eq_len, p.twiceLen_eq]
          let S : Finset (Fin i) := mkUpSet p.steps hlen
          have hcard_eq : S.card = countUp p.steps := card_mkUpSet_eq_countUp p.steps hlen
          have hcard : S.card = i / 2 := by
            have hh := pathHeight_one_eq_two_mul_countUp p.steps
            rw [p.height_eq, hlen, ← hcard_eq] at hh
            omega
          ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩⟩
      invFun := fun ⟨S, hS⟩ =>
        let steps : List (BallotStep 1) :=
          List.ofFn fun j : Fin i => if j ∈ S then BallotStep.up else BallotStep.down
        have hlen : steps.length = i := by simp [steps]
        have htw : twiceLen steps = i := by rw [twiceLen_one_eq_len, hlen]
        have hcard : S.card = i / 2 := (Finset.mem_powersetCard.mp hS).2
        have hht : pathHeight steps = if i % 2 = 0 then 0 else -1 := by
          rw [pathHeight_one_eq_two_mul_countUp, countUp_ofFn, hlen, hcard]
          split_ifs <;> omega
        if hev : i % 2 = 0 then
          .inl ⟨steps, htw, by simpa [hev] using hht⟩
        else
          .inr ⟨steps, htw, by simpa [hev] using hht⟩
      left_inv := by
        rintro (p | p)
        · have hlen : p.steps.length = i := by rw [← twiceLen_one_eq_len, p.twiceLen_eq]
          have hh := pathHeight_one_eq_two_mul_countUp p.steps
          rw [p.height_eq, hlen] at hh
          have hev : i % 2 = 0 := by omega
          simp only [hev, ↓reduceDIte, Sum.inl.injEq]
          exact FreeBallotPath.ext (list_ofFn_mkUpSet p.steps hlen)
        · have hlen : p.steps.length = i := by rw [← twiceLen_one_eq_len, p.twiceLen_eq]
          have hh := pathHeight_one_eq_two_mul_countUp p.steps
          rw [p.height_eq, hlen] at hh
          have hev : ¬ i % 2 = 0 := by omega
          simp only [hev, ↓reduceDIte, Sum.inr.injEq]
          exact FreeBallotPath.ext (list_ofFn_mkUpSet p.steps hlen)
      right_inv := fun ⟨S, hS⟩ => by
        dsimp only
        split_ifs
        · exact Subtype.ext (mkUpSet_ofFn i S)
        · exact Subtype.ext (mkUpSet_ofFn i S) }
  e1.trans e2

private theorem card_ballotOneSum_eq (i : ℕ) :
    Nat.card (Σ h : ℕ, BallotPath i 1 (h : ℤ)) = i.choose (i / 2) := by
  rw [Nat.card_congr (ballotOneSumEquivPowerset i), Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact binomial-sum enumeration of symmetric $(s, 2)$-Dyck paths:
$|\mathcal{SD}(s, 2)| = \sum_{i = 0}^{\lfloor s / 2 \rfloor} \binom{\lfloor s / 2 \rfloor}{i}
\binom{i}{\lfloor i / 2 \rfloor}$. -/
theorem natCard_symmDyckPath_two_eq (s : ℕ) :
    Nat.card (SymmDyckPath s 2) =
      ∑ i ∈ Finset.range (s / 2 + 1), (s / 2).choose i * i.choose (i / 2) := by
  let _ : ∀ A : Finset (Fin (s / 2)), Fintype (Σ h : ℕ, BallotPath A.card 1 (h : ℤ)) :=
    fun A => Fintype.ofEquiv _ (ballotOneSumEquivPowerset A.card).symm
  rw [Nat.card_congr ((symmDyckTwoEquivBallotSum s).trans (ballotSumTwoEquivSplitOne (s / 2))),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hcard_fn : ∀ A : Finset (Fin (s / 2)),
      Fintype.card (Σ h : ℕ, BallotPath A.card 1 (h : ℤ)) = A.card.choose (A.card / 2) :=
    fun A => by rw [← Nat.card_eq_fintype_card, card_ballotOneSum_eq]
  simp only [hcard_fn]
  have hsum : (∑ A : Finset (Fin (s / 2)), A.card.choose (A.card / 2)) =
      ∑ i ∈ Finset.range (s / 2 + 1),
        ∑ A ∈ (Finset.univ : Finset (Finset (Fin (s / 2)))).filter (fun A => A.card = i),
          A.card.choose (A.card / 2) := by
    simpa using (Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Finset (Fin (s / 2)))))
      (t := Finset.range (s / 2 + 1)) (g := Finset.card)
      (fun A _ => Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Finset.card_le_univ A).trans_eq (Fintype.card_fin (s / 2)))))
      (fun A : Finset (Fin (s / 2)) => A.card.choose (A.card / 2))).symm
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfilter : Finset.univ.filter (fun A : Finset (Fin (s / 2)) => A.card = i) =
      (Finset.univ : Finset (Fin (s / 2))).powersetCard i := by
    ext A; simp [Finset.mem_powersetCard]
  have hcongr : ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin (s / 2)) => A.card = i),
      A.card.choose (A.card / 2) =
      ∑ _A ∈ (Finset.univ : Finset (Fin (s / 2))).powersetCard i, i.choose (i / 2) := by
    rw [hfilter]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [(Finset.mem_powersetCard.mp hA).2]
  rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- Cho–Huh–Sohn specialization ($k = 2$): for every $s \ge 1$, the number of self-conjugate
$(s, s + 1, s + 2)$-core partitions equals
$\sum_{i = 0}^{\lfloor s / 2 \rfloor} \binom{\lfloor s / 2 \rfloor}{i} \binom{i}{\lfloor i / 2
\rfloor}$. -/
theorem cho_huh_sohn_k_two (s : ℕ) (hs : 1 ≤ s) :
    Nat.card (SelfConjugateCorePartition s 2) =
      ∑ i ∈ Finset.range (s / 2 + 1), (s / 2).choose i * i.choose (i / 2) := by
  rw [con1 s 2 hs (by decide), natCard_symmDyckPath_two_eq]

/-- Symmetric Motzkin path count of length $s$:
$|\{\omega \in \mathrm{Motzkin}(s) : \omega^{rev} = \omega\}| =
\sum_{i = 0}^{\lfloor s / 2 \rfloor} \binom{\lfloor s / 2 \rfloor}{i} \binom{i}{\lfloor i / 2
\rfloor}$. -/
theorem natCard_symmMotzkinPath_eq (s : ℕ) :
    Nat.card {ω : Combinatorics.MotzkinPath s 0 0 // ω.reverse = ω} =
      ∑ i ∈ Finset.range (s / 2 + 1), (s / 2).choose i * i.choose (i / 2) := by
  rw [← Nat.card_congr (symmDyckPathTwoEquivSymmMotzkin s), natCard_symmDyckPath_two_eq]

/-! ### Worked Examples and Supplementary Statement-Discrepancy Witnesses -/

/-- Shorthand horizontal step $H_1$ for $k = 6$. -/
abbrev stepH1_6 : BallotStep 6 := .horiz 1 (by decide) (by decide)
/-- Shorthand horizontal step $H_2$ for $k = 6$. -/
abbrev stepH2_6 : BallotStep 6 := .horiz 2 (by decide) (by decide)

/-- The worked ballot path $P = H_1 U_3 D_3 D_3 U_3 D_3 H_2$ of Section 2.1. -/
def exampleCompPath : List (BallotStep 6) :=
  [stepH1_6, .up, .down, .down, .up, .down, stepH2_6]

/-- Complement $P^c = H_1 D_3 U_3 U_3 D_3 U_3 H_2$ of `exampleCompPath`. -/
theorem pathComplement_exampleCompPath :
    pathComplement exampleCompPath =
      [stepH1_6, .down, .up, .up, .down, .up, stepH2_6] := by decide

/-- Reverse complement $P^{rc} = H_2 U_3 D_3 U_3 U_3 D_3 H_1$ of `exampleCompPath`. -/
theorem pathRevComplement_exampleCompPath :
    pathRevComplement exampleCompPath =
      [stepH2_6, .up, .down, .up, .up, .down, stepH1_6] := by decide

/-- Direct refutation of  at $(m, k) = (1, 3)$: `phiSteps 1 3 ⊥ = []` is not
the step sequence of any path in $\mathcal{Q}(1, 3)$. -/
theorem phiSteps_one_three_bot_not_mem_qEven :
    phiSteps 1 3 (emptyNiceCoordIdeal 2 6) = [] ∧
      ∀ P : QEvenSet 1 3, qEvenSteps P ≠ phiSteps 1 3 (emptyNiceCoordIdeal 2 6) := by
  have hnil : phiSteps 1 3 (emptyNiceCoordIdeal 2 6) = [] := phi_k_gt_m_add_one_counterexample.1
  refine ⟨hnil, fun P hP => ?_⟩
  rw [hnil] at hP
  rcases P with ⟨_, p⟩ | p
  · exact FreeBallotPath'.steps_ne_nil p hP
  · exact FreeBallotPath'.steps_ne_nil p hP

/-- Direct refutation of  at $(m, k) = (1, 2)$: `psiSteps 1 2 ⊥ = []` is not
the step sequence of any path in $\mathcal{Q}'(1, 2)$. -/
theorem psiSteps_one_two_bot_not_mem_qOdd :
    psiSteps 1 2 (emptyNiceCoordIdeal 2 5) = [] ∧
      ∀ P : QOddSet 1 2, qOddSteps P ≠ psiSteps 1 2 (emptyNiceCoordIdeal 2 5) := by
  have hnil : psiSteps 1 2 (emptyNiceCoordIdeal 2 5) = [] := by
    classical
    have hemp : ∀ twoA b : ℤ, isBlackOdd 1 2 (emptyNiceCoordIdeal 2 5) twoA b ↔
        0 ≤ twoA ∧ twoA ≤ 3 ∧ (twoA - b) % 2 = 0 ∧ b < 0 := fun twoA b => by
      rw [isBlackOdd_def, isVisibleOdd_def]
      constructor
      · rintro ⟨h0, hm, hv, hnn, _⟩
        refine ⟨h0, hm, hv, ?_⟩
        by_contra! hb
        exact (hnn hb).2
      · rintro ⟨h0, hm, hv, hb⟩
        exact ⟨h0, hm, hv, fun h => by omega, fun _ ⟨_, hbot⟩ => hbot⟩
    rw [psiSteps_def,
      psiStepsFrom_unfold (m := 1) (k := 2) (emptyNiceCoordIdeal 2 5) (twoA := 0) (b := 0)
        (by omega)]
    simp only [Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat, Int.reduceMul, Int.reduceAdd,
      zero_add, hemp, Nat.ofNat_nonneg, Int.reduceLE, Int.reduceSub, Int.reduceMod, Int.reduceLT,
      and_false, and_self, ↓reduceIte, Order.lt_two_iff, zero_le_one,
      mul_nonneg_iff_of_pos_left, Nat.cast_nonneg, sub_zero, Int.mul_emod_right,
      lt_self_iff_false, decide_false, List.find?_map, Function.comp_apply, zero_sub,
      Int.reduceNeg, sub_neg_eq_add, Int.neg_neg_iff_pos, zero_lt_one, and_true]
    have hnone : List.find? (fun _ : ℕ => false) (List.range 4) = none := by decide
    rw [hnone]
    rfl
  refine ⟨hnil, fun P hP => ?_⟩
  rw [hnil] at hP
  rcases P with ⟨_, p⟩ | p
  · exact FreeBallotPath'.steps_ne_nil p hP
  · exact FreeBallotPath'.steps_ne_nil p hP

end Papers.arxiv_1905_00570

end

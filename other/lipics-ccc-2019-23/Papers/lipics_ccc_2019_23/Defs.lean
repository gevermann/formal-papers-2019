module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Carboni Oliveira, Rahul Santhanam,
   Srikanth Srinivasan, "Parity Helps to Compute Majority", lipics-ccc-2019-23, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2019.23. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.PartialAssignment.Counting
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import PaperLib.Computability.Circuit.ProbabilisticDegree
public import PaperLib.Computability.Circuit.RazborovSmolenskyShannon.ShannonRazborovSmolensky
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for "Parity Helps to Compute Majority"

This module defines the shared circuit, Boolean function, two-sided probabilistic polynomial,
certifying polynomial, and balanced random restriction notions used throughout the formalization
of Oliveira, Santhanam, and Srinivasan (CCC 2019), building directly on canonical `PaperLib` and
`CslibFrontier` carriers (`Computability.RazborovYaoKleene.ModPCircuit`, `Cslib.majority`,
`Cslib.BooleanFunction.IsSymmetric`, `PaperLib.BooleanCube.ProbPoly`, and
`Cslib.BitString.PartialAssignment`).

## Main definitions

* `AC0ParityCircuit`: `AC⁰[⊕]` circuits as `Computability.RazborovYaoKleene.ModPCircuit 2 (Fin n)`.
* `exactWeightFun`: exact Hamming weight Boolean function $E_{n,i}$.
* `SeparatesWeights`: partial Boolean function $D_{i,j}$ separating weights $i$ and $j$.
* `PromiseThreshold`: promise threshold predicate $\mathrm{Promise\text{-}Th}_{a,b}^m$.
* `IsLinearThresholdFun`, `IsExactThresholdFun`: linear and exact threshold Boolean functions.
* `ApproximatesTwoSided`, `twoSidedProbDegree`: $(\varepsilon_0, \varepsilon_1)$-error
  probabilistic polynomials and probabilistic degree $\mathrm{pdeg}_{\varepsilon_0,\varepsilon_1}$
  over $\mathbb{F}_2$ (Definition 13).
* `IsCertifyingPoly`: certifying multilinear polynomials over $\mathbb{F}_2$ (Definition 17).
* `errorProb_eq_prob`, `expect_eq_sum`: unfolding lemmas for `ProbPoly.errorProb` and
  `ProbPoly.expect`.
* `IsBalanced`, `uniformWithFreeProb`, `balancedWithFreeProb`: balanced restrictions and
  random restriction distributions $\mathcal{R}_p^n$ and $\mathcal{R}_{p,\mathrm{bal}}^n$.
-/

public section

namespace Papers.lipics_ccc_2019_23

open Finset PaperLib.BooleanCube
open Cslib (BitString BooleanFunction)
open Cslib.BitString (PartialAssignment weight)

/-! ### Circuits and Boolean functions -/

/-- An `AC⁰[⊕]` circuit on `n` input variables, represented canonically as a `MOD₂` unbounded-fan-in
circuit `Computability.RazborovYaoKleene.ModPCircuit 2 (Fin n)`. Its depth is `C.altDepth`
(negation gates are free; unbounded AND, OR, and Parity gates each contribute `1`) and its size is
`C.size`. -/
abbrev AC0ParityCircuit (n : ℕ) : Type :=
  Computability.RazborovYaoKleene.ModPCircuit 2 (Fin n)

/-- Whether the output wire of an `AC⁰[⊕]` circuit comes directly from an unbounded OR gate. -/
@[expose] def HasOrOutput {n : ℕ} (C : AC0ParityCircuit n) : Prop :=
  ∃ k : Fin C.size, C.output = .gate k ∧ ∃ s, C.gates k = .sup s

/-- Whether the output wire of an `AC⁰[⊕]` circuit comes directly from an unbounded AND gate. -/
@[expose] def HasAndOutput {n : ℕ} (C : AC0ParityCircuit n) : Prop :=
  ∃ k : Fin C.size, C.output = .gate k ∧ ∃ s, C.gates k = .inf s

/-- Whether the output wire of an `AC⁰[⊕]` circuit comes directly from a Parity (`MOD₂`) gate. -/
@[expose] def HasParityOutput {n : ℕ} (C : AC0ParityCircuit n) : Prop :=
  ∃ k : Fin C.size, C.output = .gate k ∧ ∃ s, C.gates k = .modP s

/-- The exact Hamming weight function $E_{n,i} : \{0,1\}^n \to \{0,1\}$ accepting inputs of
Hamming weight exactly `i`. -/
def exactWeightFun (n i : ℕ) : BooleanFunction n :=
  fun x ↦ decide (weight x = i)

@[simp]
theorem exactWeightFun_eq_true_iff {n i : ℕ} {x : BitString n} :
    exactWeightFun n i x = true ↔ weight x = i := by
  simp [exactWeightFun]

theorem isSymmetric_exactWeightFun (n i : ℕ) : (exactWeightFun n i).IsSymmetric := by
  intro x y hxy
  simp [exactWeightFun, hxy]

/-- Predicate that a Boolean function `f` separates Hamming weights `i` and `j`, i.e.,
$f(y) = 1$ when $|y|_1 = i$ and $f(y) = 0$ when $|y|_1 = j$ (Section 2.1, $D_{i,j}$). -/
@[expose] def SeparatesWeights (n i j : ℕ) (f : BooleanFunction n) : Prop :=
  (∀ x : BitString n, weight x = i → f x = true) ∧
  (∀ x : BitString n, weight x = j → f x = false)

/-- Predicate that a Boolean function `f` solves $\mathrm{Promise\text{-}Th}_{a,b}^m$:
outputs `false` for $|y|_1 \le a$ and `true` for $|y|_1 \ge b$ (Section 2.1). -/
@[expose] def PromiseThreshold (m a b : ℕ) (f : BooleanFunction m) : Prop :=
  (∀ x : BitString m, weight x ≤ a → f x = false) ∧
  (∀ x : BitString m, b ≤ weight x → f x = true)

/-- Linear threshold Boolean function on `n` variables: $f(x) = 1 \iff \sum_i w_i x_i \ge t$
for real weights $w_1, \dots, w_n, t \in \mathbb{R}$ (Section 2.2). -/
@[expose] def IsLinearThresholdFun (n : ℕ) (f : BooleanFunction n) : Prop :=
  ∃ (w : Fin n → ℝ) (t : ℝ), ∀ x : BitString n,
    f x = true ↔ t ≤ ∑ i : Fin n, if x i then w i else 0

/-- Exact threshold Boolean function on `n` variables: $f(x) = 1 \iff \sum_i w_i x_i = t$
for real weights $w_1, \dots, w_n, t \in \mathbb{R}$ (Section 2.2). -/
@[expose] def IsExactThresholdFun (n : ℕ) (f : BooleanFunction n) : Prop :=
  ∃ (w : Fin n → ℝ) (t : ℝ), ∀ x : BitString n,
    f x = true ↔ ∑ i : Fin n, (if x i then w i else 0) = t

/-- The `m`-input AND Boolean function. -/
def andFun (m : ℕ) : BooleanFunction m :=
  fun x ↦ decide (∀ i : Fin m, x i = true)

/-- The `m`-input OR Boolean function. -/
def orFun (m : ℕ) : BooleanFunction m :=
  fun x ↦ decide (∃ i : Fin m, x i = true)

@[simp]
theorem andFun_eq_true_iff {m : ℕ} {x : BitString m} :
    andFun m x = true ↔ ∀ i : Fin m, x i = true := by
  simp [andFun]

@[simp]
theorem orFun_eq_true_iff {m : ℕ} {x : BitString m} :
    orFun m x = true ↔ ∃ i : Fin m, x i = true := by
  simp [orFun]

/-! ### Definition 13: Two-sided probabilistic polynomials over $\mathbb{F}_2$ -/

/-- **Definition 13.** A probabilistic polynomial `P : ProbPoly (ZMod 2) n` is an
`(ε₀, ε₁)`-error probabilistic polynomial for `f` if its support consists of multilinear
polynomials in $\mathbb{F}_2[x_1,\dots,x_n]$ and $\Pr[P(a) \neq f(a)] \le \varepsilon_b$
for every $a \in f^{-1}(b)$ ($b \in \{0, 1\}$). -/
@[expose] def ApproximatesTwoSided {n : ℕ} (P : ProbPoly (ZMod 2) n) (ε₀ ε₁ : ℝ)
    (f : BooleanFunction n) : Prop :=
  (∀ Q ∈ P.dist.support, Q ∈ MvPolynomial.restrictDegree (Fin n) (ZMod 2) 1) ∧
  (∀ a : BitString n, f a = false → P.errorProb f a ≤ ε₀) ∧
  (∀ a : BitString n, f a = true → P.errorProb f a ≤ ε₁)

theorem ApproximatesTwoSided.mono {n : ℕ} {P : ProbPoly (ZMod 2) n}
    {ε₀ ε₁ δ₀ δ₁ : ℝ} {f : BooleanFunction n}
    (hP : ApproximatesTwoSided P ε₀ ε₁ f) (h₀ : ε₀ ≤ δ₀) (h₁ : ε₁ ≤ δ₁) :
    ApproximatesTwoSided P δ₀ δ₁ f :=
  ⟨hP.1, fun a ha ↦ (hP.2.1 a ha).trans h₀, fun a ha ↦ (hP.2.2 a ha).trans h₁⟩

theorem ApproximatesTwoSided.of_approximates {n : ℕ} {P : ProbPoly (ZMod 2) n}
    {ε : ℝ} {f : BooleanFunction n}
    (hmlin : ∀ Q ∈ P.dist.support, Q ∈ MvPolynomial.restrictDegree (Fin n) (ZMod 2) 1)
    (hP : P.Approximates ε f) :
    ApproximatesTwoSided P ε ε f :=
  ⟨hmlin, fun a _ ↦ hP a, fun a _ ↦ hP a⟩

/-- Multilinearizing a probabilistic polynomial preserves its pointwise error probability and
does not increase its degree. -/
noncomputable def multilinearizeProbPoly {n : ℕ} (P : ProbPoly (ZMod 2) n) :
    ProbPoly (ZMod 2) n :=
  P.mapPoly multilinearize

theorem degree_multilinearizeProbPoly_le {n : ℕ} (P : ProbPoly (ZMod 2) n) :
    (multilinearizeProbPoly P).degree ≤ P.degree :=
  ProbPoly.degree_mapPoly_le P multilinearize fun Q hQ ↦
    (totalDegree_multilinearize_le Q).trans (P.totalDegree_le_degree hQ)

theorem errorProb_eq_prob {n : ℕ} (P : ProbPoly (ZMod 2) n) (f : BooleanFunction n)
    (x : BitString n) :
    P.errorProb f x = P.prob (fun Q ↦ evalBitString Q x ≠ Cslib.BitString.bitVal (ZMod 2) (f x)) :=
  rfl

theorem expect_eq_sum {n : ℕ} (P : ProbPoly (ZMod 2) n)
    (g : MvPolynomial (Fin n) (ZMod 2) → ℝ) :
    P.expect g = ∑ Q ∈ P.dist.support, P.dist Q * g Q :=
  rfl

theorem mem_restrictDegree_multilinearizeProbPoly {n : ℕ} (P : ProbPoly (ZMod 2) n)
    {Q : MvPolynomial (Fin n) (ZMod 2)}
    (hQ : Q ∈ (multilinearizeProbPoly P).dist.support) :
    Q ∈ MvPolynomial.restrictDegree (Fin n) (ZMod 2) 1 := by
  classical
  have hne : (multilinearizeProbPoly P).prob (fun R ↦ R = Q) ≠ 0 := by
    have hpos := (multilinearizeProbPoly P).weight_pos_of_mem_support hQ
    rw [ProbPoly.prob_eq_expect, expect_eq_sum]
    have heq : ∑ R ∈ (multilinearizeProbPoly P).dist.support,
        (multilinearizeProbPoly P).dist R * (if R = Q then (1 : ℝ) else 0) =
        (multilinearizeProbPoly P).dist Q := by
      rw [Finset.sum_eq_single Q]
      · simp
      · intro R _ hRQ; simp [hRQ]
      · intro hnot; exact absurd hQ hnot
    linarith
  rw [multilinearizeProbPoly, ProbPoly.prob_mapPoly] at hne
  by_contra hnot
  apply hne
  rw [ProbPoly.prob_eq_expect, expect_eq_sum]
  apply Finset.sum_eq_zero
  intro R _
  have hneq : multilinearize R ≠ Q := fun h ↦ hnot (h ▸ multilinearize_mem_restrictDegree R)
  simp [hneq]

theorem errorProb_multilinearizeProbPoly {n : ℕ} (P : ProbPoly (ZMod 2) n)
    (f : BooleanFunction n) (x : BitString n) :
    (multilinearizeProbPoly P).errorProb f x = P.errorProb f x := by
  rw [errorProb_eq_prob, errorProb_eq_prob, multilinearizeProbPoly, ProbPoly.prob_mapPoly]
  simp only [evalBitString_multilinearize]

theorem exists_exact_twoSided {n : ℕ} (f : BooleanFunction n)
    {ε₀ ε₁ : ℝ} (h₀ : 0 ≤ ε₀) (h₁ : 0 ≤ ε₁) :
    ∃ P : ProbPoly (ZMod 2) n, P.degree ≤ n ∧ ApproximatesTwoSided P ε₀ ε₁ f := by
  obtain ⟨P, hdeg, happrox⟩ := exists_exact_probPoly (R := ZMod 2) f (le_refl 0)
  refine ⟨multilinearizeProbPoly P, (degree_multilinearizeProbPoly_le P).trans hdeg, ?_⟩
  refine ⟨fun Q hQ ↦ mem_restrictDegree_multilinearizeProbPoly P hQ, ?_, ?_⟩
  · intro a _
    rw [errorProb_multilinearizeProbPoly]
    exact (happrox a).trans h₀
  · intro a _
    rw [errorProb_multilinearizeProbPoly]
    exact (happrox a).trans h₁

/-- **Definition 13.** The `(ε₀, ε₁)`-error probabilistic degree $\mathrm{pdeg}_{\varepsilon_0,
\varepsilon_1}(f)$ of a Boolean function `f` over $\mathbb{F}_2$. -/
noncomputable def twoSidedProbDegree {n : ℕ} (ε₀ ε₁ : ℝ) (f : BooleanFunction n) : ℕ :=
  sInf {d : ℕ | ∃ P : ProbPoly (ZMod 2) n, P.degree ≤ d ∧ ApproximatesTwoSided P ε₀ ε₁ f}

theorem twoSidedProbDegree_le_of_approximates {n d : ℕ} {ε₀ ε₁ : ℝ}
    {f : BooleanFunction n} {P : ProbPoly (ZMod 2) n}
    (hd : P.degree ≤ d) (hP : ApproximatesTwoSided P ε₀ ε₁ f) :
    twoSidedProbDegree ε₀ ε₁ f ≤ d :=
  Nat.sInf_le ⟨P, hd, hP⟩

theorem exists_probPoly_twoSidedProbDegree {n : ℕ} {ε₀ ε₁ : ℝ} (h₀ : 0 ≤ ε₀) (h₁ : 0 ≤ ε₁)
    (f : BooleanFunction n) :
    ∃ P : ProbPoly (ZMod 2) n,
      P.degree ≤ twoSidedProbDegree ε₀ ε₁ f ∧ ApproximatesTwoSided P ε₀ ε₁ f := by
  have hne : {d : ℕ | ∃ P : ProbPoly (ZMod 2) n,
      P.degree ≤ d ∧ ApproximatesTwoSided P ε₀ ε₁ f}.Nonempty :=
    ⟨n, exists_exact_twoSided f h₀ h₁⟩
  exact Nat.sInf_mem hne

theorem twoSidedProbDegree_le_iff {n d : ℕ} {ε₀ ε₁ : ℝ} (h₀ : 0 ≤ ε₀) (h₁ : 0 ≤ ε₁)
    {f : BooleanFunction n} :
    twoSidedProbDegree ε₀ ε₁ f ≤ d ↔
      ∃ P : ProbPoly (ZMod 2) n, P.degree ≤ d ∧ ApproximatesTwoSided P ε₀ ε₁ f := by
  constructor
  · intro h
    obtain ⟨P, hdeg, hP⟩ := exists_probPoly_twoSidedProbDegree h₀ h₁ f
    exact ⟨P, hdeg.trans h, hP⟩
  · rintro ⟨P, hdeg, hP⟩
    exact twoSidedProbDegree_le_of_approximates hdeg hP

theorem twoSidedProbDegree_antitone {n : ℕ} {ε₀ ε₁ δ₀ δ₁ : ℝ}
    (h₀ : 0 ≤ ε₀) (h₁ : 0 ≤ ε₁) (h₀' : ε₀ ≤ δ₀) (h₁' : ε₁ ≤ δ₁) (f : BooleanFunction n) :
    twoSidedProbDegree δ₀ δ₁ f ≤ twoSidedProbDegree ε₀ ε₁ f := by
  obtain ⟨P, hdeg, hP⟩ := exists_probPoly_twoSidedProbDegree h₀ h₁ f
  exact twoSidedProbDegree_le_of_approximates hdeg (hP.mono h₀' h₁')

theorem twoSidedProbDegree_not {n : ℕ} {ε₀ ε₁ : ℝ} (h₀ : 0 ≤ ε₀) (h₁ : 0 ≤ ε₁)
    (f : BooleanFunction n) :
    twoSidedProbDegree ε₁ ε₀ (fun x ↦ !(f x)) = twoSidedProbDegree ε₀ ε₁ f := by
  have hle : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → ∀ (g : BooleanFunction n),
      twoSidedProbDegree b a (fun x ↦ !(g x)) ≤ twoSidedProbDegree a b g := by
    intro a b ha hb g
    obtain ⟨P, hdeg, hP⟩ := exists_probPoly_twoSidedProbDegree ha hb g
    let P' : ProbPoly (ZMod 2) n := multilinearizeProbPoly (P.mapPoly (fun Q ↦ 1 - Q))
    refine twoSidedProbDegree_le_of_approximates (P := P') ?_ ?_
    · refine (degree_multilinearizeProbPoly_le _).trans ?_
      refine ProbPoly.degree_mapPoly_le P (fun Q ↦ 1 - Q) fun Q hQ ↦ ?_
      calc (1 - Q).totalDegree
          ≤ max (1 : MvPolynomial (Fin n) (ZMod 2)).totalDegree Q.totalDegree :=
            MvPolynomial.totalDegree_sub _ _
        _ = Q.totalDegree := by simp
        _ ≤ P.degree := P.totalDegree_le_degree hQ
        _ ≤ twoSidedProbDegree a b g := hdeg
    · refine ⟨fun Q hQ ↦ mem_restrictDegree_multilinearizeProbPoly _ hQ, ?_, ?_⟩
      · intro x hx
        have hgx : g x = true := by cases h : g x <;> simp_all
        have herr : P'.errorProb (fun y ↦ !(g y)) x = P.errorProb g x := by
          dsimp only [P']
          rw [errorProb_multilinearizeProbPoly, errorProb_eq_prob, errorProb_eq_prob,
            ProbPoly.prob_mapPoly]
          congr 1; ext Q
          rw [evalBitString_sub, evalBitString_one, hgx]
          simp only [Bool.not_true, Cslib.BitString.bitVal, Bool.false_eq_true, ↓reduceIte]
          rw [ne_eq, ne_eq, sub_eq_zero, eq_comm]
        rw [herr]; exact hP.2.2 x hgx
      · intro x hx
        have hgx : g x = false := by cases h : g x <;> simp_all
        have herr : P'.errorProb (fun y ↦ !(g y)) x = P.errorProb g x := by
          dsimp only [P']
          rw [errorProb_multilinearizeProbPoly, errorProb_eq_prob, errorProb_eq_prob,
            ProbPoly.prob_mapPoly]
          congr 1; ext Q
          rw [evalBitString_sub, evalBitString_one, hgx]
          simp only [Bool.not_false, Cslib.BitString.bitVal, ↓reduceIte, Bool.false_eq_true]
          rw [ne_eq, ne_eq, sub_eq_self]
        rw [herr]; exact hP.2.1 x hgx
  refine le_antisymm (hle h₀ h₁ f) ?_
  have := hle h₁ h₀ (fun x ↦ !(f x))
  simpa [Bool.not_not] using this

/-! ### Definition 17: Certifying polynomials -/

/-- **Definition 17.** A non-zero multilinear polynomial $R \in \mathbb{F}_2[x_1,\dots,x_n]$ is
a certifying polynomial for $f : \{0,1\}^n \to \{0,1\}$ if $f$ is constant on
$\mathrm{Supp}(R) = \{a \in \mathbb{F}_2^n \mid R(a) \neq 0\}$. -/
@[expose] def IsCertifyingPoly {n : ℕ} (R : MvPolynomial (Fin n) (ZMod 2))
    (f : BooleanFunction n) : Prop :=
  R ∈ MvPolynomial.restrictDegree (Fin n) (ZMod 2) 1 ∧
  R ≠ 0 ∧
  ∃ b : Bool, ∀ a : BitString n, evalBitString R a ≠ 0 → f a = b

/-! ### Section 3.2: Balanced restrictions and $\mathcal{R}_p^n$ -/

/-- A partial assignment $\rho : \{0,1\}^n \to \{0,1,*\}$ is *balanced* if it fixes equally many
variables to `1` (`true`) and to `0` (`false`). -/
@[expose] def IsBalanced {ι : Type*} [Fintype ι] (ρ : PartialAssignment ι) : Prop :=
  #{i : ι | ρ i = some true} = #{i : ι | ρ i = some false}

/-- The Finset of balanced partial assignments on `Fin n` leaving exactly `ℓ` variables free. -/
noncomputable def balancedWithFree (n ℓ : ℕ) : Finset (PartialAssignment (Fin n)) :=
  @Finset.filter _ IsBalanced (Classical.decPred _) (PartialAssignment.withFree (ι := Fin n) ℓ)

/-- Uniform probability of event `ev` over restrictions on `Fin n` leaving exactly `ℓ` variables
free ($\mathcal{R}_p^n$ with $\ell = \lfloor p n \rfloor$). -/
noncomputable def uniformWithFreeProb (n ℓ : ℕ)
    (ev : PartialAssignment (Fin n) → Prop) : ℝ :=
  (#(@Finset.filter _ ev (Classical.decPred _) (PartialAssignment.withFree (ι := Fin n) ℓ)) : ℝ) /
    (#(PartialAssignment.withFree (ι := Fin n) ℓ) : ℝ)

/-- Uniform probability of event `ev` over *balanced* restrictions on `Fin n` leaving exactly `ℓ`
variables free ($\mathcal{R}_{p,\mathrm{bal}}^n$ with $\ell = \lfloor p n \rfloor$). -/
noncomputable def balancedWithFreeProb (n ℓ : ℕ)
    (ev : PartialAssignment (Fin n) → Prop) : ℝ :=
  (#(@Finset.filter _ ev (Classical.decPred _) (balancedWithFree n ℓ)) : ℝ) /
    (#(balancedWithFree n ℓ) : ℝ)

@[simp]
theorem mem_balancedWithFree {n ℓ : ℕ} {ρ : PartialAssignment (Fin n)} :
    ρ ∈ balancedWithFree n ℓ ↔
      ρ ∈ PartialAssignment.withFree (ι := Fin n) ℓ ∧ IsBalanced ρ := by
  classical
  simp [balancedWithFree]

theorem balancedWithFree_subset_withFree (n ℓ : ℕ) :
    balancedWithFree n ℓ ⊆ PartialAssignment.withFree (ι := Fin n) ℓ :=
  fun _ h ↦ (mem_balancedWithFree.mp h).1

theorem uniformWithFreeProb_eq_card_div (n ℓ : ℕ)
    (ev : PartialAssignment (Fin n) → Prop) [DecidablePred ev] :
    uniformWithFreeProb n ℓ ev =
      (#((PartialAssignment.withFree (ι := Fin n) ℓ).filter ev) : ℝ) /
        (#(PartialAssignment.withFree (ι := Fin n) ℓ) : ℝ) := by
  unfold uniformWithFreeProb
  congr 3
  ext ρ
  simp

theorem balancedWithFreeProb_eq_card_div (n ℓ : ℕ)
    (ev : PartialAssignment (Fin n) → Prop) [DecidablePred ev] :
    balancedWithFreeProb n ℓ ev =
      (#((balancedWithFree n ℓ).filter ev) : ℝ) / (#(balancedWithFree n ℓ) : ℝ) := by
  unfold balancedWithFreeProb
  congr 3
  ext ρ
  simp

theorem uniformWithFreeProb_nonneg (n ℓ : ℕ) (ev : PartialAssignment (Fin n) → Prop) :
    0 ≤ uniformWithFreeProb n ℓ ev := by
  classical
  rw [uniformWithFreeProb_eq_card_div]
  positivity

theorem balancedWithFreeProb_nonneg (n ℓ : ℕ) (ev : PartialAssignment (Fin n) → Prop) :
    0 ≤ balancedWithFreeProb n ℓ ev := by
  classical
  rw [balancedWithFreeProb_eq_card_div]
  positivity

theorem uniformWithFreeProb_mono {n ℓ : ℕ} {ev₁ ev₂ : PartialAssignment (Fin n) → Prop}
    (h : ∀ ρ ∈ PartialAssignment.withFree (ι := Fin n) ℓ, ev₁ ρ → ev₂ ρ) :
    uniformWithFreeProb n ℓ ev₁ ≤ uniformWithFreeProb n ℓ ev₂ := by
  classical
  rw [uniformWithFreeProb_eq_card_div, uniformWithFreeProb_eq_card_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun ρ hρ ↦ by
    rw [mem_filter] at hρ ⊢
    exact ⟨hρ.1, h ρ hρ.1 hρ.2⟩

theorem balancedWithFreeProb_mono {n ℓ : ℕ} {ev₁ ev₂ : PartialAssignment (Fin n) → Prop}
    (h : ∀ ρ ∈ balancedWithFree n ℓ, ev₁ ρ → ev₂ ρ) :
    balancedWithFreeProb n ℓ ev₁ ≤ balancedWithFreeProb n ℓ ev₂ := by
  classical
  rw [balancedWithFreeProb_eq_card_div, balancedWithFreeProb_eq_card_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card fun ρ hρ ↦ by
    rw [mem_filter] at hρ ⊢
    exact ⟨hρ.1, h ρ hρ.1 hρ.2⟩

/-- Under a balanced restriction `ρ`, the Majority function $\mathrm{Maj}_n|_{\rho}$ agrees with
Majority on the free coordinates of `ρ`. -/
theorem majority_fill_of_isBalanced {n : ℕ} {ρ : PartialAssignment (Fin n)}
    (hbal : IsBalanced ρ) (x : BitString n) :
    Cslib.majority n (ρ.fill x) =
      decide ((#ρ.free + 1) / 2 ≤ #{i ∈ ρ.free | x i = true}) := by
  classical
  rw [Cslib.majority, Cslib.threshold_apply]
  congr 1
  have hpart : weight (ρ.fill x) =
      #{i : Fin n | ρ i = some true} + #{i ∈ ρ.free | x i = true} := by
    rw [Cslib.BitString.weight]
    have hdisj : Disjoint (univ.filter fun i : Fin n ↦ ρ i = some true)
        (ρ.free.filter fun i : Fin n ↦ x i = true) := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      simp only [mem_filter, mem_univ, true_and, PartialAssignment.mem_free] at h1 h2
      simp [h2.1] at h1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_union, PartialAssignment.mem_free]
    rcases hρ : ρ i with _ | b
    · simp [PartialAssignment.fill, hρ]
    · cases b <;> simp [PartialAssignment.fill, hρ]
  have htot : #{i : Fin n | ρ i = some true} + #{i : Fin n | ρ i = some false} + #ρ.free = n := by
    have h12 : Disjoint (univ.filter fun i : Fin n ↦ ρ i = some true)
        (univ.filter fun i : Fin n ↦ ρ i = some false) := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; simp [h1] at h2
    have h123 : Disjoint
        ((univ.filter fun i : Fin n ↦ ρ i = some true) ∪
          (univ.filter fun i : Fin n ↦ ρ i = some false))
        ρ.free := by
      rw [Finset.disjoint_left]
      intro i hi hfree
      have hnone := PartialAssignment.mem_free.mp hfree
      simp only [mem_union, mem_filter, mem_univ, true_and] at hi
      rcases hi with h | h <;> simp [hnone] at h
    rw [← Finset.card_union_of_disjoint h12, ← Finset.card_union_of_disjoint h123]
    have huniv : ((univ.filter fun i : Fin n ↦ ρ i = some true) ∪
        (univ.filter fun i : Fin n ↦ ρ i = some false)) ∪ ρ.free = univ := by
      ext i
      simp only [mem_union, mem_filter, mem_univ, true_and, PartialAssignment.mem_free, iff_true]
      rcases ρ i with _ | (_ | _) <;> simp
    rw [huniv, card_univ, Fintype.card_fin]
  have hbal' : #{i : Fin n | ρ i = some true} = #{i : Fin n | ρ i = some false} := hbal
  rw [hpart]
  exact propext (by omega)

/-- Non-vacuity witness for `IsLinearThresholdFun`, `IsExactThresholdFun`, `IsCertifyingPoly`,
and `IsBalanced` on non-degenerate `n = 2` objects. -/
theorem defs_nonvacuity :
    IsLinearThresholdFun 2 (Cslib.majority 2) ∧
    IsExactThresholdFun 2 (exactWeightFun 2 1) ∧
    IsCertifyingPoly (MvPolynomial.X 0 * MvPolynomial.X 1) (Cslib.majority 2) ∧
    ∃ ρ : PartialAssignment (Fin 2), IsBalanced ρ ∧ #ρ.free = 0 := by
  refine ⟨⟨fun _ ↦ 1, 1, ?_⟩, ⟨fun _ ↦ 1, 1, ?_⟩, ?_, ?_⟩
  · intro x
    rw [Cslib.majority_eq_true_iff]
    have hsum : (∑ i : Fin 2, if x i then (1 : ℝ) else 0) = (weight x : ℝ) := by
      simp [Cslib.BitString.weight, Finset.sum_boole]
    rw [hsum]
    change 1 ≤ weight x ↔ (1 : ℝ) ≤ (weight x : ℝ)
    exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
  · intro x
    rw [exactWeightFun_eq_true_iff]
    have hsum : (∑ i : Fin 2, if x i then (1 : ℝ) else 0) = (weight x : ℝ) := by
      simp [Cslib.BitString.weight, Finset.sum_boole]
    rw [hsum]
    exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
  · refine ⟨?_, ?_, true, ?_⟩
    · have hX : MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) =
          cubeMonomialPoly (R := ZMod 2) ({0, 1} : Finset (Fin 2)) := by
        change MvPolynomial.X (0 : Fin 2) * MvPolynomial.X (1 : Fin 2) =
          ∏ i ∈ ({0, 1} : Finset (Fin 2)), MvPolynomial.X i
        simp
      rw [hX]
      exact cubeMonomialPoly_mem_restrictDegree _
    · intro h0
      have := congr_arg (fun P ↦ evalBitString P (fun _ ↦ true)) h0
      simp [evalBitString_mul, evalBitString_X, evalBitString_zero] at this
    · intro a ha
      rw [evalBitString_mul, evalBitString_X, evalBitString_X] at ha
      have h0 : a 0 = true := by cases h : a 0 <;> simp_all
      have h1 : a 1 = true := by cases h : a 1 <;> simp_all
      rw [Cslib.majority_eq_true_iff, Cslib.BitString.weight]
      have : (univ.filter fun i : Fin 2 ↦ a i = true) = univ := by
        ext i; fin_cases i <;> simp [h0, h1]
      rw [this]; decide
  · refine ⟨fun i ↦ if i.val = 0 then some true else some false, ?_, ?_⟩
    · unfold IsBalanced; decide
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      rw [PartialAssignment.mem_free] at hi
      fin_cases i <;> simp at hi

end Papers.lipics_ccc_2019_23

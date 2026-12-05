module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohit Agrawal, Yi-Hsiu Chen, Thibaut Horel,
   Salil Vadhan, "Unifying computational entropies via Kullback-Leibler divergence",
   arXiv:1902.11202, https://arxiv.org/abs/1902.11202, DOI:
   https://doi.org/10.1007/978-3-030-26951-7_28. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Distributional.Search
public import Papers.arxiv_1902_11202.ComputationalModel
public import Papers.arxiv_1902_11202.InformationTheory
import Cslib.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Section 3: Search Problems, Hardness in Relative Entropy, and Witness Hardness

This module formalizes Section 3 (`sections/search.tex`) and Appendix A Theorem 3.8
(`sections/appendix.tex:22-54`) of *Unifying computational entropies via Kullback--Leibler
divergence* (`arXiv:1902.11202`).

## Main definitions

* `Papers.arxiv_1902_11202.SearchProblem`: a distributional search problem $(\Pi, Y)$
  (Definition 3.1, `defn:search`), bridged to `Cslib.Probability.DistributionalSearchProblem`.
* `Papers.arxiv_1902_11202.owfSearchProblem`, `Papers.arxiv_1902_11202.IsOneWayCircuit`:
  one-way functions and their inversion search problem $(\Pi^f, f(X))$ (Example 3.2, `ex:invf`).
* `Papers.arxiv_1902_11202.HasKLHardness`, `Papers.arxiv_1902_11202.HasKLHardnessStrict`,
  `Papers.arxiv_1902_11202.HasMinKLHardness`,
  `Papers.arxiv_1902_11202.HasMinKLHardnessStrict`: hardness in relative entropy and
  $\delta$-min relative entropy (Definition 3.3, `def:kl-hard`).
* `Papers.arxiv_1902_11202.HasRelativePseudoentropy`: relative pseudoentropy (Definition 3.6,
  Def. 3.4 in [VZ12]).
* `Papers.arxiv_1902_11202.HasWitnessKLHardness`,
  `Papers.arxiv_1902_11202.HasWitnessMinKLHardness`: witness hardness in relative entropy and
  $\delta$-min relative entropy (Definition 3.7, `def:dist-hard`).

## Main results

* `Papers.arxiv_1902_11202.lemma_kl_hard_expected`,
  `Papers.arxiv_1902_11202.lemma_kl_hard_min`: Lemma 3.5 (`lem:kl-hard`).
* `Papers.arxiv_1902_11202.thm_kl_hard_ge`,
  `Papers.arxiv_1902_11202.thm_kl_hard_strict_of_strict`: Theorem 3.4 (`thm:kl-hard`), together
  with boundary counterexamples `thm_kl_hard_strict_counterexample_eps_one` and
  `thm_kl_hard_strict_counterexample_delta_zero` documented in `README.md`.
* `Papers.arxiv_1902_11202.corollary_owf_kl_hard_and_relative_pseudoentropy`: Corollary 3.7
  (`sections/search.tex:211-217`).
* `Papers.arxiv_1902_11202.lemma_witness_kl_hard_expected`,
  `Papers.arxiv_1902_11202.lemma_witness_kl_hard_min`,
  `Papers.arxiv_1902_11202.thm_witness_kl_hard_ge`,
  `Papers.arxiv_1902_11202.thm_witness_kl_hard_strict_of_strict`: Theorem 3.8
  (`thm:witness-kl-hard`, `sections/appendix.tex:22-54`).
-/

public section

namespace Papers.arxiv_1902_11202

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

/-! ### Distributional search problems and one-way functions -/

/-- A **distributional search problem** $(\Pi, Y)$ (Definition 3.1, `defn:search`): a binary
relation $\Pi$ on bit-strings together with an instance distribution $Y$ supported on
$L_\Pi = \{y \mid \exists w, \Pi(y, w)\}$. -/
structure SearchProblem (yLen wLen : ℕ) where
  /-- Binary search relation $\Pi(y, w)$. -/
  rel : BitString yLen → BitString wLen → Prop
  /-- Distribution $Y$ over instances. -/
  instDist : PMF (BitString yLen)
  /-- Promise that $Y$ is supported on $L_\Pi$. -/
  supported : ∀ y ∈ instDist.support, ∃ w : BitString wLen, rel y w

namespace SearchProblem

variable {yLen wLen : ℕ}

/-- View a `SearchProblem` as a `Cslib.Probability.DistributionalSearchProblem`. -/
def toCslib (P : SearchProblem yLen wLen) :
    Cslib.Probability.DistributionalSearchProblem
      (BitString yLen) (BitString yLen) (BitString wLen) :=
  Cslib.Probability.DistributionalSearchProblem.ofRelation P.instDist P.rel

/-- Success probability $\Pr[\Pi(Y, \mathsf{A}(Y))]$ of a randomized solver `A` on `P`. -/
noncomputable def solveProb (P : SearchProblem yLen wLen)
    (A : BitString yLen → PMF (BitString wLen)) : ℝ :=
  (P.toCslib.experiment A true).toReal

/-- Explicit finite-sum formula for `solveProb`. -/
theorem solveProb_eq_sum (P : SearchProblem yLen wLen) [DecidableRel P.rel]
    (A : BitString yLen → PMF (BitString wLen)) :
    P.solveProb A =
      ∑ y : BitString yLen, ∑ w : BitString wLen,
        if P.rel y w then (P.instDist y).toReal * (A y w).toReal else 0 := by
  unfold solveProb toCslib Cslib.Probability.DistributionalSearchProblem.experiment
    Cslib.Probability.DistributionalSearchProblem.ofRelation
  simp only [id_eq, PMF.bind_apply, PMF.map_apply, tsum_fintype]
  have hdec (y : BitString yLen) (w : BitString wLen) :
      (@decide (P.rel y w) (Classical.propDecidable (P.rel y w))) = decide (P.rel y w) := by
    congr 1
  rw [ENNReal.toReal_sum fun y _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    (ne_top_of_le_ne_top ENNReal.one_ne_top
      (le_trans (Finset.sum_le_sum fun w _ => by
          split_ifs
          · exact le_rfl
          · exact zero_le)
        (le_of_eq (by simpa [tsum_fintype] using (A y).tsum_coe))))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum fun w _ => by
    split_ifs <;> simp [PMF.apply_ne_top], Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hdec]
  by_cases h : P.rel y w <;> simp [h]

/-- `P` is **$(t, \varepsilon)$-hard** (Definition 3.1, `defn:search`): every randomized circuit
of cost at most $t$ solves `P` with probability at most $\varepsilon$. -/
@[expose] def IsHard (P : SearchProblem yLen wLen) (t : ℕ) (ε : ℝ) : Prop :=
  ∀ A : RandCircuit yLen wLen, A.cost ≤ t → P.solveProb A.evalPMF ≤ ε

/-- Strict variant of $(t, \varepsilon)$-hardness ($\Pr[\Pi(Y, \mathsf{A}(Y))] < \varepsilon$). -/
@[expose] def IsStrictlyHard (P : SearchProblem yLen wLen) (t : ℕ) (ε : ℝ) : Prop :=
  ∀ A : RandCircuit yLen wLen, A.cost ≤ t → P.solveProb A.evalPMF < ε

theorem IsStrictlyHard.isHard {P : SearchProblem yLen wLen} {t : ℕ} {ε : ℝ}
    (h : P.IsStrictlyHard t ε) : P.IsHard t ε :=
  fun A hA => (h A hA).le

end SearchProblem

/-- Inversion relation $\Pi^f = \{(f(x), x) \mid x \in \{0, 1\}^n\}$ of a function
$f : \{0, 1\}^n \to \{0, 1\}^n$ (Example 3.2, `ex:invf`). -/
@[expose] def owfRel {n : ℕ} (f : BitString n → BitString n) (y x : BitString n) : Prop :=
  f x = y

/-- Distributional search problem $(\Pi^f, f(X))$ of inverting $f$ on uniform $X \in \{0, 1\}^n$. -/
@[expose] noncomputable def owfSearchProblem {n : ℕ} (f : BitString n → BitString n) :
    SearchProblem n n where
  rel := owfRel f
  instDist := (PMF.uniformOfFintype (BitString n)).map f
  supported y hy := by
    obtain ⟨x, _, rfl⟩ := (PMF.mem_support_map_iff f _ y).mp hy
    exact ⟨x, rfl⟩

theorem owfSearchProblem_instDist {n : ℕ} (f : BitString n → BitString n) :
    (owfSearchProblem f).instDist = (PMF.uniformOfFintype (BitString n)).map f := rfl

/-- Concrete $(t, \varepsilon)$-one-wayness of $f : \{0, 1\}^n \to \{0, 1\}^n$ in the randomized
circuit model (Definition 2.12). -/
@[expose] def IsOneWayCircuit {n : ℕ} (f : BitString n → BitString n) (t : ℕ) (ε : ℝ) : Prop :=
  ∀ A : RandCircuit n n, A.cost ≤ t →
    (((PMF.uniformOfFintype (BitString n)).bind fun x =>
      (A.evalPMF (f x)).map fun x' => decide (f x' = f x)) true).toReal ≤ ε

/-- **Example 3.2** (`ex:invf`, `sections/search.tex:37-45`): if $f$ is $(t, \varepsilon)$-one-way,
then $(\Pi^f, f(X))$ is $(t, \varepsilon)$-hard. -/
theorem owfSearchProblem_isHard_of_isOneWay {n : ℕ} {f : BitString n → BitString n}
    {t : ℕ} {ε : ℝ} (hf : IsOneWayCircuit f t ε) :
    (owfSearchProblem f).IsHard t ε := by
  intro A hA
  have h := hf A hA
  have heq : (owfSearchProblem f).solveProb A.evalPMF =
      (((PMF.uniformOfFintype (BitString n)).bind fun x =>
        (A.evalPMF (f x)).map fun x' => decide (f x' = f x)) true).toReal := by
    unfold SearchProblem.solveProb SearchProblem.toCslib
      Cslib.Probability.DistributionalSearchProblem.experiment
      Cslib.Probability.DistributionalSearchProblem.ofRelation owfSearchProblem owfRel
    simp only [id_eq, PMF.bind_map, Function.comp_def]
    congr 1; congr 1; congr 1
    funext x
    congr 1
    funext x'
    exact decide_eq_decide.mpr Iff.rfl
  rwa [heq]

/-! ### Simulator joint distributions and hardness in relative entropy -/

/-- Lift $(\widetilde{R}, \widetilde{\mathsf{G}}_1(\widetilde{R}))$ into
`Option (BitString G.randLen) × BitString yLen` via `Option.some`. -/
@[expose] noncomputable def TwoBlockGen.randInstOptPMF {yLen wLen : ℕ} (G : TwoBlockGen yLen wLen) :
    PMF (Option (BitString G.randLen) × BitString yLen) :=
  G.randInstPMF.map fun p => (some p.1, p.2)

theorem TwoBlockGen.randInstOptPMF_eq {yLen wLen : ℕ} (G : TwoBlockGen yLen wLen) :
    G.randInstOptPMF = G.randInstPMF.map fun p => (some p.1, p.2) := rfl

/-- Lift $(\widetilde{R}, \widetilde{\mathsf{G}}_1(\widetilde{R}),
\widetilde{\mathsf{G}}_{\mathsf{w}}(\widetilde{R}))$ into
`Option (BitString G.randLen) × BitString yLen × BitString wLen` via `Option.some`. -/
@[expose] noncomputable def TwoBlockGen.jointOptPMF {yLen wLen : ℕ} (G : TwoBlockGen yLen wLen) :
    PMF (Option (BitString G.randLen) × BitString yLen × BitString wLen) :=
  G.jointPMF.map fun t => (some t.1, t.2.1, t.2.2)

theorem TwoBlockGen.jointOptPMF_eq {yLen wLen : ℕ} (G : TwoBlockGen yLen wLen) :
    G.jointOptPMF = G.jointPMF.map fun t => (some t.1, t.2.1, t.2.2) := rfl

/-- Simulated joint distribution $(\mathsf{S}(Y), Y)$ for an instance distribution `Y` and
failure-capable simulator `S`. -/
@[expose] noncomputable def simInstPMF {α β : Type*} (Y : PMF α) (S : α → PMF (Option β)) :
    PMF (Option β × α) :=
  Y.bind fun y => (S y).map fun o => (o, y)

theorem simInstPMF_eq {α β : Type*} (Y : PMF α) (S : α → PMF (Option β)) :
    simInstPMF Y S = Y.bind fun y => (S y).map fun o => (o, y) := rfl

/-- Simulated joint distribution $(\mathsf{S}(Y), Y, W)$ for a joint `(Y, W)` and
failure-capable simulator `S` taking only `Y`. -/
@[expose] noncomputable def simJointPMF {α β γ : Type*} (YW : PMF (α × γ))
    (S : α → PMF (Option β)) :
    PMF (Option β × α × γ) :=
  YW.bind fun p => (S p.1).map fun o => (o, p.1, p.2)

theorem simJointPMF_eq {α β γ : Type*} (YW : PMF (α × γ)) (S : α → PMF (Option β)) :
    simJointPMF YW S = YW.bind fun p => (S p.1).map fun o => (o, p.1, p.2) := rfl

/-- **Hardness $(t, \Delta)$ in relative entropy** (Definition 3.3, `def:kl-hard`, strict `>`). -/
@[expose] def HasKLHardnessStrict {yLen wLen : ℕ} (P : SearchProblem yLen wLen)
    (t : ℕ) (Δ : ℝ) : Prop :=
  ∀ (G : TwoBlockGen yLen wLen), G.SupportedOn P.rel → G.cost ≤ t →
    ∀ (S : RandOptCircuit yLen G.randLen), S.cost ≤ t →
      (Δ : EReal) < klDivBits G.randInstOptPMF (simInstPMF P.instDist S.evalOptPMF)

/-- Non-strict hardness $(t, \Delta)$ in relative entropy ($\mathrm{KL} \ge \Delta$, matching
Section 1 Definition `def:KL-hard-intro`). -/
@[expose] def HasKLHardness {yLen wLen : ℕ} (P : SearchProblem yLen wLen)
    (t : ℕ) (Δ : ℝ) : Prop :=
  ∀ (G : TwoBlockGen yLen wLen), G.SupportedOn P.rel → G.cost ≤ t →
    ∀ (S : RandOptCircuit yLen G.randLen), S.cost ≤ t →
      (Δ : EReal) ≤ klDivBits G.randInstOptPMF (simInstPMF P.instDist S.evalOptPMF)

/-- **Hardness $(t, \Delta)$ in $\delta$-min relative entropy** (Definition 3.3, `def:kl-hard`,
strict `>`). -/
@[expose] def HasMinKLHardnessStrict {yLen wLen : ℕ} (P : SearchProblem yLen wLen)
    (t : ℕ) (δ Δ : ℝ) : Prop :=
  ∀ (G : TwoBlockGen yLen wLen), G.SupportedOn P.rel → G.cost ≤ t →
    ∀ (S : RandOptCircuit yLen G.randLen), S.cost ≤ t →
      (Δ : EReal) < minKLDiv δ G.randInstOptPMF (simInstPMF P.instDist S.evalOptPMF)

/-- Non-strict hardness $(t, \Delta)$ in $\delta$-min relative entropy
($\mathrm{KL}_{\min}^\delta \ge \Delta$). -/
@[expose] def HasMinKLHardness {yLen wLen : ℕ} (P : SearchProblem yLen wLen)
    (t : ℕ) (δ Δ : ℝ) : Prop :=
  ∀ (G : TwoBlockGen yLen wLen), G.SupportedOn P.rel → G.cost ≤ t →
    ∀ (S : RandOptCircuit yLen G.randLen), S.cost ≤ t →
      (Δ : EReal) ≤ minKLDiv δ G.randInstOptPMF (simInstPMF P.instDist S.evalOptPMF)

/-! ### Core Jensen & Markov reductions (Lemma 3.5 and Appendix A witness reduction) -/

/-- Convexity of $x \mapsto 2^{-x}$ on $\mathbb{R}$. -/
private theorem convexOn_two_rpow_neg :
    ConvexOn ℝ Set.univ (fun x : ℝ => (2 : ℝ) ^ (-x)) := by
  have heq : (fun x : ℝ => (2 : ℝ) ^ (-x)) = fun x => Real.exp ((-Real.log 2) * x) := by
    funext x
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  rw [heq]
  exact ⟨convex_univ, fun x _ y _ a b ha hb hab => by
    have h := (convexOn_exp.2 (Set.mem_univ ((-Real.log 2) * x))
      (Set.mem_univ ((-Real.log 2) * y)) ha hb hab)
    simpa only [smul_eq_mul, mul_add, mul_left_comm] using h⟩

/-- Generic Jensen lower bound: if
$E \ge \sum_{z \in \mathrm{Supp}(p)} p(z) \cdot 2^{-\mathrm{KL}^*_z(p \| q)}$
and $\mathrm{KL}(p \| q) \le \Delta$, then $2^{-\Delta} \le E$. -/
private theorem rpow_neg_le_of_klDivBits_le {α : Type*} [Fintype α] {p q : PMF α} {Δ E : ℝ}
    (hkl : klDivBits p q ≤ (Δ : EReal))
    (hE : (∑ z : α, (p z).toReal *
      (if sampleKLDiv p q z = ⊤ then (0 : ℝ) else (2 : ℝ) ^ (-(sampleKLDiv p q z).toReal))) ≤ E) :
    (2 : ℝ) ^ (-Δ) ≤ E := by
  have hne_top : klDivBits p q ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top Δ) hkl
  have hsub : p.support ⊆ q.support := klDivBits_ne_top_iff.mp hne_top
  rw [klDivBits_eq_sum hsub, EReal.coe_le_coe_iff] at hkl
  have hjensen := convexOn_two_rpow_neg.map_sum_le (t := Finset.univ)
    (w := fun z => (p z).toReal)
    (p := fun z => (sampleKLDiv p q z).toReal)
    (fun _ _ => ENNReal.toReal_nonneg) (sum_toReal p) (fun _ _ => Set.mem_univ _)
  have hsum_kl : (∑ z : α, (p z).toReal * (sampleKLDiv p q z).toReal) =
      ∑ z : α, (p z).toReal * Real.logb 2 ((p z).toReal / (q z).toReal) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : z ∈ p.support
    · rw [sampleKLDiv_of_mem_support hz (hsub hz), EReal.toReal_coe]
    · simp [(PMF.apply_eq_zero_iff p z).mpr hz]
  have hrhs_eq : (∑ z : α, (p z).toReal * (2 : ℝ) ^ (-(sampleKLDiv p q z).toReal)) =
      ∑ z : α, (p z).toReal *
        (if sampleKLDiv p q z = ⊤ then (0 : ℝ) else (2 : ℝ) ^ (-(sampleKLDiv p q z).toReal)) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : z ∈ p.support
    · rw [sampleKLDiv_of_mem_support hz (hsub hz)]
      simp [EReal.coe_ne_top]
    · simp [(PMF.apply_eq_zero_iff p z).mpr hz]
  have hmono : (2 : ℝ) ^ (-Δ) ≤
      (2 : ℝ) ^ (-(∑ z : α, (p z).toReal * (sampleKLDiv p q z).toReal)) := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
    linarith
  calc (2 : ℝ) ^ (-Δ)
      ≤ (2 : ℝ) ^ (-(∑ z : α, (p z).toReal * (sampleKLDiv p q z).toReal)) := hmono
    _ ≤ ∑ z : α, (p z).toReal * (2 : ℝ) ^ (-(sampleKLDiv p q z).toReal) := by
        simpa only [smul_eq_mul] using hjensen
    _ = ∑ z : α, (p z).toReal *
          (if sampleKLDiv p q z = ⊤ then (0 : ℝ) else (2 : ℝ) ^ (-(sampleKLDiv p q z).toReal)) :=
        hrhs_eq
    _ ≤ E := hE

/-- Generic Markov lower bound: if $E \ge \sum_{z} p(z) \cdot 2^{-\mathrm{KL}^*_z(p \| q)}$
and $\mathrm{KL}_{\min}^\delta(p \| q) \le \Delta$ ($\delta \ge 0$), then
$\delta \cdot 2^{-\Delta} \le E$. -/
private theorem mul_rpow_neg_le_of_minKLDiv_le {α : Type*} [Fintype α] {p q : PMF α}
    {δ Δ E : ℝ} (hkl : minKLDiv δ p q ≤ (Δ : EReal))
    (hE : (∑ z : α, (p z).toReal *
      (if sampleKLDiv p q z = ⊤ then (0 : ℝ) else (2 : ℝ) ^ (-(sampleKLDiv p q z).toReal))) ≤ E) :
    δ * (2 : ℝ) ^ (-Δ) ≤ E := by
  classical
  have hprob : δ ≤ (p.toOuterMeasure { z | sampleKLDiv p q z ≤ (Δ : EReal) }).toReal :=
    (minKLDiv_le_iff δ p q Δ).mp hkl
  rw [toOuterMeasure_toReal_eq_sum_ite] at hprob
  have hpos : 0 ≤ (2 : ℝ) ^ (-Δ) := Real.rpow_nonneg (by norm_num) _
  calc δ * (2 : ℝ) ^ (-Δ)
      ≤ (∑ z : α, (p z).toReal *
          if sampleKLDiv p q z ≤ (Δ : EReal) then (1 : ℝ) else 0) * (2 : ℝ) ^ (-Δ) :=
        mul_le_mul_of_nonneg_right hprob hpos
    _ = ∑ z : α, (p z).toReal *
          (if sampleKLDiv p q z ≤ (Δ : EReal) then (2 : ℝ) ^ (-Δ) else 0) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ => ?_
        split_ifs <;> ring
    _ ≤ ∑ z : α, (p z).toReal *
          (if sampleKLDiv p q z = ⊤ then (0 : ℝ) else (2 : ℝ) ^ (-(sampleKLDiv p q z).toReal)) := by
        refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        split_ifs with hle htop htop
        · exact absurd (top_le_iff.mp (htop ▸ hle)) (EReal.coe_ne_top Δ)
        · refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
          have hne_bot := sampleKLDiv_ne_bot p q z
          have hreal : (sampleKLDiv p q z).toReal ≤ Δ := by
            rw [← EReal.coe_le_coe_iff, EReal.coe_toReal htop hne_bot]
            exact hle
          linarith
        · exact le_rfl
        · exact Real.rpow_nonneg (by norm_num) _
    _ ≤ E := hE

/-- Key expectation lower bound for Lemma 3.5 (`lem:kl-hard`, `sections/search.tex:157-166`). -/
theorem solveProb_ge_sum_rpow_neg_sampleKLDiv {yLen wLen : ℕ}
    (P : SearchProblem yLen wLen) (G : TwoBlockGen yLen wLen) (hG : G.SupportedOn P.rel)
    (S : RandOptCircuit yLen G.randLen) :
    (∑ z : Option (BitString G.randLen) × BitString yLen,
      (G.randInstOptPMF z).toReal *
        (if sampleKLDiv G.randInstOptPMF (simInstPMF P.instDist S.evalOptPMF) z = ⊤ then (0 : ℝ)
         else (2 : ℝ) ^ (-(sampleKLDiv G.randInstOptPMF
           (simInstPMF P.instDist S.evalOptPMF) z).toReal))) ≤
      P.solveProb (G.witCircuit.compOpt S).evalPMF := by
  classical
  -- Simplify LHS to `∑ r, Pr[S(Y) = some r ∧ Y = G₁(r)]`.
  have hlhs :
      (∑ z : Option (BitString G.randLen) × BitString yLen,
        (G.randInstOptPMF z).toReal *
          (if sampleKLDiv G.randInstOptPMF (simInstPMF P.instDist S.evalOptPMF) z = ⊤ then (0 : ℝ)
           else (2 : ℝ) ^ (-(sampleKLDiv G.randInstOptPMF
             (simInstPMF P.instDist S.evalOptPMF) z).toReal))) =
      ∑ r : BitString G.randLen,
        (P.instDist (G.evalInst r)).toReal * (S.evalOptPMF (G.evalInst r) (some r)).toReal := by
    have hstep1 :
        (∑ z : Option (BitString G.randLen) × BitString yLen,
          (G.randInstOptPMF z).toReal *
            (if sampleKLDiv G.randInstOptPMF (simInstPMF P.instDist S.evalOptPMF) z = ⊤ then (0 : ℝ)
             else (2 : ℝ) ^ (-(sampleKLDiv G.randInstOptPMF
               (simInstPMF P.instDist S.evalOptPMF) z).toReal))) =
        ∑ z : Option (BitString G.randLen) × BitString yLen,
          if z ∈ G.randInstOptPMF.support then
            (simInstPMF P.instDist S.evalOptPMF z).toReal else 0 := by
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : z ∈ G.randInstOptPMF.support
      · simp only [hz, ↓reduceIte]
        rw [rpow_neg_sampleKLDiv_eq_div hz]
        have hp_ne : (G.randInstOptPMF z).toReal ≠ 0 := by
          ennreal_to_real using (PMF.mem_support_iff _ _).mp hz
        exact mul_div_cancel₀ _ hp_ne
      · simp [(PMF.apply_eq_zero_iff _ _).mpr hz, hz]
    rw [hstep1]
    -- The support of `G.randInstOptPMF` is exactly the image of `r ↦ (some r, G.evalInst r)`.
    let emb : BitString G.randLen ↪ Option (BitString G.randLen) × BitString yLen :=
      ⟨fun r => (some r, G.evalInst r), fun r₁ r₂ h => Option.some.inj (Prod.mk.inj h).1⟩
    have hsupp : ∀ z, z ∈ G.randInstOptPMF.support ↔ z ∈ Finset.univ.map emb := by
      intro z
      simp only [TwoBlockGen.randInstOptPMF, TwoBlockGen.randInstPMF_eq, PMF.map_comp,
        PMF.mem_support_map_iff, PMF.mem_support_uniformOfFintype, true_and, Finset.mem_map,
        Finset.mem_univ, emb]
      exact ⟨fun ⟨r, hr⟩ => ⟨r, hr⟩, fun ⟨r, hr⟩ => ⟨r, hr⟩⟩
    have hsim (r : BitString G.randLen) :
        (simInstPMF P.instDist S.evalOptPMF (some r, G.evalInst r)).toReal =
          (P.instDist (G.evalInst r)).toReal * (S.evalOptPMF (G.evalInst r) (some r)).toReal := by
      unfold simInstPMF
      rw [PMF.bind_apply, tsum_fintype]
      have hterm (y : BitString yLen) :
          P.instDist y * ((S.evalOptPMF y).map fun o => (o, y)) (some r, G.evalInst r) =
            if y = G.evalInst r then
              P.instDist (G.evalInst r) * S.evalOptPMF (G.evalInst r) (some r)
            else 0 := by
        by_cases hy : y = G.evalInst r
        · subst hy
          simp only [↓reduceIte]
          rw [Cslib.Probability.PMF.map_apply_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
        · simp only [hy, ↓reduceIte]
          rw [PMF.map_apply, tsum_fintype,
            Finset.sum_eq_zero fun o _ => by simp [Ne.symm hy], mul_zero]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ENNReal.toReal_mul]
    calc ∑ z, (if z ∈ G.randInstOptPMF.support then
          (simInstPMF P.instDist S.evalOptPMF z).toReal else 0)
        = ∑ z ∈ Finset.univ.map emb, (simInstPMF P.instDist S.evalOptPMF z).toReal := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext z; simp [hsupp]
      _ = ∑ r : BitString G.randLen,
            (simInstPMF P.instDist S.evalOptPMF (some r, G.evalInst r)).toReal := by
          rw [Finset.sum_map]; rfl
      _ = ∑ r : BitString G.randLen,
            (P.instDist (G.evalInst r)).toReal * (S.evalOptPMF (G.evalInst r) (some r)).toReal :=
          Finset.sum_congr rfl fun r _ => hsim r
  rw [hlhs, SearchProblem.solveProb_eq_sum]
  -- Lower bound `solveProb` by summing over `y = G.evalInst r` using `evalPMF_compOpt_ge_some`.
  calc ∑ r : BitString G.randLen,
        (P.instDist (G.evalInst r)).toReal * (S.evalOptPMF (G.evalInst r) (some r)).toReal
      = ∑ r : BitString G.randLen, ∑ w : BitString wLen,
          (P.instDist (G.evalInst r)).toReal *
            ((S.evalOptPMF (G.evalInst r) (some r)).toReal * (G.evalWitPMF r w).toReal) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.mul_sum, ← Finset.mul_sum, sum_toReal, mul_one]
    _ = ∑ y : BitString yLen, ∑ r : BitString G.randLen, ∑ w : BitString wLen,
          if G.evalInst r = y then
            (P.instDist y).toReal * ((S.evalOptPMF y (some r)).toReal * (G.evalWitPMF r w).toReal)
          else 0 := by
        symm
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp
    _ ≤ ∑ y : BitString yLen, ∑ w : BitString wLen,
          if P.rel y w then
            (P.instDist y).toReal * ((G.witCircuit.compOpt S).evalPMF y w).toReal
          else 0 := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun w _ => ?_
        by_cases hrel : P.rel y w
        · simp only [hrel, ↓reduceIte]
          have hcomp_le : (∑ r : BitString G.randLen,
              (S.evalOptPMF y (some r)).toReal * (G.evalWitPMF r w).toReal) ≤
              ((G.witCircuit.compOpt S).evalPMF y w).toReal := by
            have h := RandCircuit.evalPMF_compOpt_ge_some G.witCircuit S y w
            have h' := ENNReal.toReal_mono (PMF.apply_ne_top _ _) h
            rw [ENNReal.toReal_sum fun r _ =>
              ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at h'
            simpa only [ENNReal.toReal_mul, TwoBlockGen.evalWitPMF_eq] using h'
          calc ∑ r : BitString G.randLen,
                (if G.evalInst r = y then
                  (P.instDist y).toReal *
                    ((S.evalOptPMF y (some r)).toReal * (G.evalWitPMF r w).toReal)
                else 0)
              ≤ ∑ r : BitString G.randLen,
                  (P.instDist y).toReal *
                    ((S.evalOptPMF y (some r)).toReal * (G.evalWitPMF r w).toReal) :=
                Finset.sum_le_sum fun r _ => by
                  split_ifs
                  · exact le_rfl
                  · positivity
            _ = (P.instDist y).toReal * ∑ r : BitString G.randLen,
                  (S.evalOptPMF y (some r)).toReal * (G.evalWitPMF r w).toReal := by
                rw [Finset.mul_sum]
            _ ≤ (P.instDist y).toReal * ((G.witCircuit.compOpt S).evalPMF y w).toReal :=
                mul_le_mul_of_nonneg_left hcomp_le ENNReal.toReal_nonneg
        · simp only [hrel, ↓reduceIte]
          refine Finset.sum_nonpos fun r _ => ?_
          split_ifs with hy
          · have hzero : G.evalWitPMF r w = 0 := by
              rw [PMF.apply_eq_zero_iff]
              intro hw
              exact hrel (hy ▸ hG r w hw)
            simp [hzero]
          · exact le_rfl

/-- **Lemma 3.5, Part 1** (`lem:kl-hard`, `sections/search.tex:139-153`):
if $\mathrm{KL}(\widetilde{R}, \widetilde{\mathsf{G}}_1(\widetilde{R}) \|
\mathsf{S}(Y), Y) \le \Delta$, then
$\Pr[\Pi(Y, \mathsf{A}^{\widetilde{\mathsf{G}}_{\mathsf{w}}, \mathsf{S}}(Y))] \ge 2^{-\Delta}$. -/
theorem lemma_kl_hard_expected {yLen wLen : ℕ} (P : SearchProblem yLen wLen)
    (G : TwoBlockGen yLen wLen) (hG : G.SupportedOn P.rel)
    (S : RandOptCircuit yLen G.randLen) {Δ : ℝ}
    (hkl : klDivBits G.randInstOptPMF (simInstPMF P.instDist S.evalOptPMF) ≤ (Δ : EReal)) :
    (2 : ℝ) ^ (-Δ) ≤ P.solveProb (G.witCircuit.compOpt S).evalPMF :=
  rpow_neg_le_of_klDivBits_le hkl (solveProb_ge_sum_rpow_neg_sampleKLDiv P G hG S)

/-- **Lemma 3.5, Part 2** (`lem:kl-hard`, `sections/search.tex:139-153`):
if $\mathrm{KL}_{\min}^\delta(\widetilde{R}, \widetilde{\mathsf{G}}_1(\widetilde{R}) \|
\mathsf{S}(Y), Y) \le \Delta$, then
$\Pr[\Pi(Y, \mathsf{A}^{\widetilde{\mathsf{G}}_{\mathsf{w}}, \mathsf{S}}(Y))]
\ge \delta / 2^{\Delta}$. -/
theorem lemma_kl_hard_min {yLen wLen : ℕ} (P : SearchProblem yLen wLen)
    (G : TwoBlockGen yLen wLen) (hG : G.SupportedOn P.rel)
    (S : RandOptCircuit yLen G.randLen) {δ Δ : ℝ}
    (hkl : minKLDiv δ G.randInstOptPMF (simInstPMF P.instDist S.evalOptPMF) ≤ (Δ : EReal)) :
    δ * (2 : ℝ) ^ (-Δ) ≤ P.solveProb (G.witCircuit.compOpt S).evalPMF :=
  mul_rpow_neg_le_of_minKLDiv_le hkl (solveProb_ge_sum_rpow_neg_sampleKLDiv P G hG S)

/-! ### Theorem 3.4 (`thm:kl-hard`) and boundary counterexamples -/

private theorem mul_rpow_neg_sub_logb {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    δ * (2 : ℝ) ^ (-(Real.logb 2 (1 / ε) - Real.logb 2 (1 / δ))) = ε := by
  rw [neg_sub, sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (one_div_pos.mpr hδ),
    Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (one_div_pos.mpr hε)]
  field_simp [hδ.ne', hε.ne']

/-- **Theorem 3.4** (`thm:kl-hard`, non-strict boundary from non-strict
$(t, \varepsilon)$-hardness):
if $(\Pi, Y)$ is $(t, \varepsilon)$-hard ($\varepsilon > 0$), then for $2 t' \le t$ and every
$\delta \in (0, 1]$, $(\Pi, Y)$ has hardness $(t', \log_2(1/\varepsilon))$ in relative entropy
and hardness $(t', \log_2(1/\varepsilon) - \log_2(1/\delta))$ in $\delta$-min relative entropy. -/
theorem thm_kl_hard_ge {yLen wLen : ℕ} {P : SearchProblem yLen wLen} {t t' : ℕ}
    {ε δ : ℝ} (hP : P.IsHard t ε) (hε : 0 < ε) (hδ : 0 < δ) (ht : 2 * t' ≤ t) :
    HasKLHardness P t' (Real.logb 2 (1 / ε)) ∧
      HasMinKLHardness P t' δ (Real.logb 2 (1 / ε) - Real.logb 2 (1 / δ)) := by
  refine ⟨fun G hG hGcost S hScost => ?_, fun G hG hGcost S hScost => ?_⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨Δ, hkl_lt, hΔ_lt⟩ := EReal.exists_between_coe_real hlt
    have hΔ_real : Δ < Real.logb 2 (1 / ε) := EReal.coe_lt_coe_iff.mp hΔ_lt
    have hcost : (G.witCircuit.compOpt S).cost ≤ t :=
      (RandCircuit.cost_compOpt_le G.witCircuit S).trans
        (by have := G.witCircuit_cost_le; omega)
    have h1 := lemma_kl_hard_expected P G hG S hkl_lt.le
    have h2 := hP (G.witCircuit.compOpt S) hcost
    have h3 : ε < (2 : ℝ) ^ (-Δ) := by
      have hΔ' : -Real.logb 2 (1 / ε) < -Δ := by linarith
      have hpow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hΔ'
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
          (one_div_pos.mpr hε), one_div, inv_inv] at hpow
      exact hpow
    linarith
  · by_contra hlt
    push Not at hlt
    have hcost : (G.witCircuit.compOpt S).cost ≤ t :=
      (RandCircuit.cost_compOpt_le G.witCircuit S).trans
        (by have := G.witCircuit_cost_le; omega)
    have h2 := hP (G.witCircuit.compOpt S) hcost
    set B : ℝ := Real.logb 2 (1 / ε) - Real.logb 2 (1 / δ)
    obtain ⟨Δ, hkl_lt, hΔ_lt⟩ := EReal.exists_between_coe_real hlt
    have hΔ_real : Δ < B := EReal.coe_lt_coe_iff.mp hΔ_lt
    have h1 := lemma_kl_hard_min P G hG S hkl_lt.le
    have hB_eq : δ * (2 : ℝ) ^ (-B) = ε := mul_rpow_neg_sub_logb hε hδ
    have h3 : ε < δ * (2 : ℝ) ^ (-Δ) := by
      rw [← hB_eq]
      exact mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith)) hδ
    linarith

/-- Strict **Theorem 3.4** (`thm:kl-hard`): under strict $(t, \varepsilon)$-hardness
($\Pr[\Pi(Y, \mathsf{A}(Y))] < \varepsilon$, $\varepsilon > 0$, $\delta > 0$, $2 t' \le t$),
both strict inequalities $\mathrm{KL} > \log_2(1/\varepsilon)$ and
$\mathrm{KL}_{\min}^\delta > \log_2(1/\varepsilon) - \log_2(1/\delta)$ hold. -/
theorem thm_kl_hard_strict_of_strict {yLen wLen : ℕ} {P : SearchProblem yLen wLen} {t t' : ℕ}
    {ε δ : ℝ} (hP : P.IsStrictlyHard t ε) (hε : 0 < ε) (hδ : 0 < δ) (ht : 2 * t' ≤ t) :
    HasKLHardnessStrict P t' (Real.logb 2 (1 / ε)) ∧
      HasMinKLHardnessStrict P t' δ (Real.logb 2 (1 / ε) - Real.logb 2 (1 / δ)) := by
  refine ⟨fun G hG hGcost S hScost => ?_, fun G hG hGcost S hScost => ?_⟩
  · by_contra hle
    push Not at hle
    have hcost : (G.witCircuit.compOpt S).cost ≤ t :=
      (RandCircuit.cost_compOpt_le G.witCircuit S).trans
        (by have := G.witCircuit_cost_le; omega)
    have h1 := lemma_kl_hard_expected P G hG S hle
    have h2 := hP (G.witCircuit.compOpt S) hcost
    have hpow : (2 : ℝ) ^ (-Real.logb 2 (1 / ε)) = ε := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (one_div_pos.mpr hε),
        one_div, inv_inv]
    linarith
  · by_contra hle
    push Not at hle
    have hcost : (G.witCircuit.compOpt S).cost ≤ t :=
      (RandCircuit.cost_compOpt_le G.witCircuit S).trans
        (by have := G.witCircuit_cost_le; omega)
    have h1 := lemma_kl_hard_min P G hG S hle
    have h2 := hP (G.witCircuit.compOpt S) hcost
    have hpow : δ * (2 : ℝ) ^ (-(Real.logb 2 (1 / ε) - Real.logb 2 (1 / δ))) = ε :=
      mul_rpow_neg_sub_logb hε hδ
    linarith

private theorem supportedOn_ofPair_id {n : ℕ} (cf : Circuit Boolean.signature n n) :
    (TwoBlockGen.ofPair cf (Circuit.id Boolean.signature n)).SupportedOn
      (owfSearchProblem (cf.eval interpretation)).rel := by
  intro (r : BitString n) w hw
  rw [TwoBlockGen.evalWitPMF_ofPair] at hw
  have hw' : w = r := by
    change w ∈ (PMF.pure r).support at hw
    exact (PMF.mem_support_pure_iff _ _).mp hw
  subst hw'
  exact (TwoBlockGen.evalInst_ofPair cf (Circuit.id Boolean.signature n) w).symm

/-- **Boundary counterexample 1 for Theorem 3.4 (`thm:kl-hard`)**: for the identity function on
$\{0, 1\}^n$, $(\Pi^{\mathrm{id}}, Y)$ is $(t, 1)$-hard under the non-strict definition
($\Pr \le 1$), yet at $\varepsilon = 1$ ($\log_2(1/\varepsilon) = 0$) the honest generator and
identity simulator achieve $\mathrm{KL} = 0 \not> 0$. -/
theorem thm_kl_hard_strict_counterexample_eps_one (n t' : ℕ) (ht' : 3 * n + 3 ≤ t') :
    (owfSearchProblem (id : BitString n → BitString n)).IsHard (2 * t') 1 ∧
      ¬ HasKLHardnessStrict (owfSearchProblem (id : BitString n → BitString n)) t'
        (Real.logb 2 (1 / 1)) := by
  refine ⟨fun A _ => ?_, fun hstrict => ?_⟩
  · unfold SearchProblem.solveProb
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using PMF.coe_le_one _ true)
  · let cId : Circuit Boolean.signature n n := Circuit.id Boolean.signature n
    have hcId_sz : cId.size = 0 := rfl
    have hGsupp : (TwoBlockGen.ofPair cId cId).SupportedOn
        (owfSearchProblem (id : BitString n → BitString n)).rel :=
      supportedOn_ofPair_id cId
    have hGcost : (TwoBlockGen.ofPair cId cId).cost ≤ t' := by
      rw [TwoBlockGen.cost_ofPair, hcId_sz]; omega
    obtain ⟨cTrue, hcTrue, hszTrue⟩ := (Synthesis.const (n := n) true).exists_circuit
    let S : RandOptCircuit n n := RandCircuit.ofCircuit (cTrue.append cId)
    have hScost : S.cost ≤ t' := by
      rw [show S.cost = (cTrue.append cId).size + (1 + n) + 1 from RandCircuit.cost_ofCircuit _,
        Circuit.size_append, hcId_sz]
      omega
    have hkl := hstrict (TwoBlockGen.ofPair cId cId) hGsupp hGcost S hScost
    have hsame :
        simInstPMF (owfSearchProblem (id : BitString n → BitString n)).instDist S.evalOptPMF =
        (TwoBlockGen.ofPair cId cId).randInstOptPMF := by
      have hSeval (y : BitString n) : S.evalOptPMF y = PMF.pure (some y) := by
        rw [RandOptCircuit.evalOptPMF_eq]
        dsimp only [S]
        rw [RandCircuit.evalPMF_ofCircuit, PMF.pure_map]
        congr 1
        rw [Circuit.eval_append]
        have hTrue0 : cTrue.eval interpretation y 0 = true := by
          simpa using congrFun (hcTrue y) 0
        exact decodeOpt_append_true _ hTrue0 _
      simp only [simInstPMF, hSeval, PMF.pure_map, owfSearchProblem, PMF.map_id,
        TwoBlockGen.randInstOptPMF, TwoBlockGen.randInstPMF_eq, PMF.map_comp]
      change (PMF.uniformOfFintype (BitString n)).bind
        (PMF.pure ∘ fun y : BitString n => (some y, y)) =
        (PMF.uniformOfFintype (BitString n)).map
          (fun r : BitString n => (some r, (TwoBlockGen.ofPair cId cId).evalInst r))
      rw [PMF.bind_pure_comp]
      rfl
    have hkl' : (Real.logb 2 (1 / 1) : EReal) <
        klDivBits (TwoBlockGen.ofPair cId cId).randInstOptPMF
          (TwoBlockGen.ofPair cId cId).randInstOptPMF :=
      hsame ▸ hkl
    rw [klDivBits_self] at hkl'
    simp at hkl'

/-- **Boundary counterexample 2 for Theorem 3.4 (`thm:kl-hard`)**: at $\delta = 0$,
`minKLDiv 0 p q = ⊥`, so `HasMinKLHardnessStrict P t' 0 Δ` fails whenever any admissible pair
`(G, S)` exists. -/
theorem thm_kl_hard_strict_counterexample_delta_zero (n t' : ℕ) (ht' : 3 * n + 3 ≤ t') (Δ : ℝ) :
    ¬ HasMinKLHardnessStrict (owfSearchProblem (id : BitString n → BitString n)) t' 0 Δ := by
  intro hstrict
  let cId : Circuit Boolean.signature n n := Circuit.id Boolean.signature n
  have hcId_sz : cId.size = 0 := rfl
  have hGsupp : (TwoBlockGen.ofPair cId cId).SupportedOn
      (owfSearchProblem (id : BitString n → BitString n)).rel :=
    supportedOn_ofPair_id cId
  have hGcost : (TwoBlockGen.ofPair cId cId).cost ≤ t' := by
    rw [TwoBlockGen.cost_ofPair, hcId_sz]; omega
  obtain ⟨cTrue, _, hszTrue⟩ := (Synthesis.const (n := n) true).exists_circuit
  let S : RandOptCircuit n n := RandCircuit.ofCircuit (cTrue.append cId)
  have hScost : S.cost ≤ t' := by
    rw [show S.cost = (cTrue.append cId).size + (1 + n) + 1 from RandCircuit.cost_ofCircuit _,
      Circuit.size_append, hcId_sz]
    omega
  have hlt := hstrict (TwoBlockGen.ofPair cId cId) hGsupp hGcost S hScost
  rw [minKLDiv_zero] at hlt
  exact not_lt_bot hlt

/-! ### Relative pseudoentropy and Corollary 3.7 -/

/-- **Relative pseudoentropy** (Definition 3.6, Def. 3.4 in [VZ12], non-strict $\ge \Delta$):
$W$ has relative pseudoentropy $(t, \Delta)$ given $Y$ if every randomized simulator of cost at
most $t$ satisfies $\mathrm{KL}(W, Y \| \mathsf{S}(Y), Y) \ge \Delta$. -/
@[expose] def HasRelativePseudoentropy {yLen wLen : ℕ}
    (YW : PMF (BitString yLen × BitString wLen)) (t : ℕ) (Δ : ℝ) : Prop :=
  ∀ S : RandOptCircuit yLen wLen, S.cost ≤ t →
    (Δ : EReal) ≤ klDivBits (YW.map fun p => (some p.2, p.1))
      (simInstPMF (YW.map Prod.fst) S.evalOptPMF)

/-- Strict relative pseudoentropy ($\mathrm{KL}(W, Y \| \mathsf{S}(Y), Y) > \Delta$). -/
@[expose] def HasRelativePseudoentropyStrict {yLen wLen : ℕ}
    (YW : PMF (BitString yLen × BitString wLen)) (t : ℕ) (Δ : ℝ) : Prop :=
  ∀ S : RandOptCircuit yLen wLen, S.cost ≤ t →
    (Δ : EReal) < klDivBits (YW.map fun p => (some p.2, p.1))
      (simInstPMF (YW.map Prod.fst) S.evalOptPMF)

/-- **Corollary 3.7** (`sections/search.tex:211-217`): if $f : \{0, 1\}^n \to \{0, 1\}^n$ is
computed by a circuit `cf` and is $(t, \varepsilon)$-one-way ($\varepsilon > 0$), then for
$2 t' \le t$ with `cf.size + 3 * n + 1 ≤ t'`, $(\Pi^f, f(X))$ has hardness
$(t', \log_2(1/\varepsilon))$ in relative entropy and $X$ has relative pseudoentropy
$(t', \log_2(1/\varepsilon))$ given $f(X)$. -/
theorem corollary_owf_kl_hard_and_relative_pseudoentropy {n t t' : ℕ} {ε : ℝ}
    (cf : Circuit Boolean.signature n n)
    (hf : IsOneWayCircuit (cf.eval interpretation) t ε) (hε : 0 < ε)
    (ht : 2 * t' ≤ t) (hcf : cf.size + 3 * n + 1 ≤ t') :
    HasKLHardness (owfSearchProblem (cf.eval interpretation)) t' (Real.logb 2 (1 / ε)) ∧
      HasRelativePseudoentropy
        ((PMF.uniformOfFintype (BitString n)).map fun x => (cf.eval interpretation x, x))
        t' (Real.logb 2 (1 / ε)) := by
  have hP : (owfSearchProblem (cf.eval interpretation)).IsHard t ε :=
    owfSearchProblem_isHard_of_isOneWay hf
  have hKL := (thm_kl_hard_ge hP hε one_pos ht).1
  refine ⟨hKL, fun S hScost => ?_⟩
  let cId : Circuit Boolean.signature n n := Circuit.id Boolean.signature n
  have hcId_sz : cId.size = 0 := rfl
  have hGsupp : (TwoBlockGen.ofPair cf cId).SupportedOn
      (owfSearchProblem (cf.eval interpretation)).rel :=
    supportedOn_ofPair_id cf
  have hGcost : (TwoBlockGen.ofPair cf cId).cost ≤ t' := by
    rw [TwoBlockGen.cost_ofPair, hcId_sz]; omega
  have h := hKL (TwoBlockGen.ofPair cf cId) hGsupp hGcost S hScost
  have hL : (TwoBlockGen.ofPair cf cId).randInstOptPMF =
      ((PMF.uniformOfFintype (BitString n)).map fun x => (cf.eval interpretation x, x)).map
        fun p => (some p.2, p.1) := by
    simp only [TwoBlockGen.randInstOptPMF, TwoBlockGen.randInstPMF_eq, PMF.map_comp]
    change (PMF.uniformOfFintype (BitString n)).map
      (fun x : BitString n => (some x, (TwoBlockGen.ofPair cf cId).evalInst x)) = _
    rfl
  have hR : (owfSearchProblem (cf.eval interpretation)).instDist =
      ((PMF.uniformOfFintype (BitString n)).map fun x => (cf.eval interpretation x, x)).map
        Prod.fst := by
    simp [owfSearchProblem, PMF.map_comp, Function.comp_def]
  rwa [hL, hR] at h

/-! ### Witness hardness in relative entropy (Definition 3.7 and Theorem 3.8) -/

/-- **Witness hardness $(t, \Delta)$ in relative entropy** (Definition 3.7, `def:dist-hard`,
non-strict $\ge \Delta$). -/
@[expose] def HasWitnessKLHardness {yLen wLen : ℕ}
    (rel : BitString yLen → BitString wLen → Prop)
    (YW : PMF (BitString yLen × BitString wLen)) (t : ℕ) (Δ : ℝ) : Prop :=
  ∀ (G : TwoBlockGen yLen wLen), G.SupportedOn rel → G.cost ≤ t →
    ∀ (S : RandOptCircuit yLen G.randLen), S.cost ≤ t →
      (Δ : EReal) ≤ klDivBits G.jointOptPMF (simJointPMF YW S.evalOptPMF)

/-- Strict witness hardness $(t, \Delta)$ in relative entropy ($\mathrm{KL} > \Delta$). -/
@[expose] def HasWitnessKLHardnessStrict {yLen wLen : ℕ}
    (rel : BitString yLen → BitString wLen → Prop)
    (YW : PMF (BitString yLen × BitString wLen)) (t : ℕ) (Δ : ℝ) : Prop :=
  ∀ (G : TwoBlockGen yLen wLen), G.SupportedOn rel → G.cost ≤ t →
    ∀ (S : RandOptCircuit yLen G.randLen), S.cost ≤ t →
      (Δ : EReal) < klDivBits G.jointOptPMF (simJointPMF YW S.evalOptPMF)

/-- **Witness hardness $(t, \Delta)$ in $\delta$-min relative entropy** (Definition 3.7,
non-strict $\ge \Delta$). -/
@[expose] def HasWitnessMinKLHardness {yLen wLen : ℕ}
    (rel : BitString yLen → BitString wLen → Prop)
    (YW : PMF (BitString yLen × BitString wLen)) (t : ℕ) (δ Δ : ℝ) : Prop :=
  ∀ (G : TwoBlockGen yLen wLen), G.SupportedOn rel → G.cost ≤ t →
    ∀ (S : RandOptCircuit yLen G.randLen), S.cost ≤ t →
      (Δ : EReal) ≤ minKLDiv δ G.jointOptPMF (simJointPMF YW S.evalOptPMF)

/-- Strict witness hardness $(t, \Delta)$ in $\delta$-min relative entropy
($\mathrm{KL}_{\min}^\delta > \Delta$). -/
@[expose] def HasWitnessMinKLHardnessStrict {yLen wLen : ℕ}
    (rel : BitString yLen → BitString wLen → Prop)
    (YW : PMF (BitString yLen × BitString wLen)) (t : ℕ) (δ Δ : ℝ) : Prop :=
  ∀ (G : TwoBlockGen yLen wLen), G.SupportedOn rel → G.cost ≤ t →
    ∀ (S : RandOptCircuit yLen G.randLen), S.cost ≤ t →
      (Δ : EReal) < minKLDiv δ G.jointOptPMF (simJointPMF YW S.evalOptPMF)

/-- Key expectation lower bound for Appendix A Theorem 3.8 (`sections/appendix.tex:36-48`). -/
theorem solveProb_ge_sum_rpow_neg_witness_sampleKLDiv {yLen wLen : ℕ}
    (rel : BitString yLen → BitString wLen → Prop)
    (YW : PMF (BitString yLen × BitString wLen))
    (hYW : ∀ p ∈ YW.support, rel p.1 p.2)
    (G : TwoBlockGen yLen wLen) (hG : G.SupportedOn rel)
    (S : RandOptCircuit yLen G.randLen) :
    let P : SearchProblem yLen wLen :=
      { rel := rel
        instDist := YW.map Prod.fst
        supported := fun y hy => by
          obtain ⟨⟨y', w⟩, hp, rfl⟩ := (PMF.mem_support_map_iff Prod.fst YW y).mp hy
          exact ⟨w, hYW (y', w) hp⟩ }
    (∑ z : Option (BitString G.randLen) × BitString yLen × BitString wLen,
      (G.jointOptPMF z).toReal *
        (if sampleKLDiv G.jointOptPMF (simJointPMF YW S.evalOptPMF) z = ⊤ then (0 : ℝ)
         else (2 : ℝ) ^ (-(sampleKLDiv G.jointOptPMF
           (simJointPMF YW S.evalOptPMF) z).toReal))) ≤
      P.solveProb (G.witCircuit.compOpt S).evalPMF := by
  classical
  intro P
  -- Step 1: reduce LHS to `∑_{r, w ∈ Supp(G_w(r))} Pr[S(Y) = some r ∧ Y = G₁(r) ∧ W = w]`.
  have h1 :
      (∑ z : Option (BitString G.randLen) × BitString yLen × BitString wLen,
        (G.jointOptPMF z).toReal *
          (if sampleKLDiv G.jointOptPMF (simJointPMF YW S.evalOptPMF) z = ⊤ then (0 : ℝ)
           else (2 : ℝ) ^ (-(sampleKLDiv G.jointOptPMF
             (simJointPMF YW S.evalOptPMF) z).toReal))) =
      ∑ z : Option (BitString G.randLen) × BitString yLen × BitString wLen,
        if z ∈ G.jointOptPMF.support then (simJointPMF YW S.evalOptPMF z).toReal else 0 := by
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : z ∈ G.jointOptPMF.support
    · simp only [hz, ↓reduceIte]
      rw [rpow_neg_sampleKLDiv_eq_div hz]
      have hp_ne : (G.jointOptPMF z).toReal ≠ 0 := by
        ennreal_to_real using (PMF.mem_support_iff _ _).mp hz
      exact mul_div_cancel₀ _ hp_ne
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hz, hz]
  rw [h1]
  -- Step 2: every supported `z = (some r, G₁ r, w)` contributes `YW (G₁ r, w) * S(G₁ r) (some r)`.
  have hsim_apply (r : BitString G.randLen) (y : BitString yLen) (w : BitString wLen) :
      (simJointPMF YW S.evalOptPMF (some r, y, w)).toReal =
        (YW (y, w)).toReal * (S.evalOptPMF y (some r)).toReal := by
    unfold simJointPMF
    rw [PMF.bind_apply, tsum_fintype]
    have hterm (p : BitString yLen × BitString wLen) :
        YW p * ((S.evalOptPMF p.1).map fun o => (o, p.1, p.2)) (some r, y, w) =
          if p = (y, w) then YW (y, w) * S.evalOptPMF y (some r) else 0 := by
      by_cases hp : p = (y, w)
      · subst hp
        simp only [↓reduceIte]
        rw [Cslib.Probability.PMF.map_apply_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
      · simp only [hp, ↓reduceIte]
        rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero fun o _ => by
          have : (some r, y, w) ≠ (o, p.1, p.2) := fun h =>
            hp (Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1.symm
              (Prod.mk.inj (Prod.mk.inj h).2).2.symm)
          simp [this], mul_zero]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ENNReal.toReal_mul]
  let emb : BitString G.randLen × BitString wLen ↪
      Option (BitString G.randLen) × BitString yLen × BitString wLen :=
    ⟨fun p => (some p.1, G.evalInst p.1, p.2), fun p₁ p₂ h =>
      Prod.ext (Option.some.inj (Prod.mk.inj h).1) (Prod.mk.inj (Prod.mk.inj h).2).2⟩
  have hsupp_sub : ∀ z, z ∈ G.jointOptPMF.support → z ∈ Finset.univ.map emb := by
    intro z hz
    obtain ⟨⟨r, y, w⟩, hryw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    rw [TwoBlockGen.jointPMF_eq] at hryw
    obtain ⟨r', _, hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hryw
    obtain ⟨w', _, hEq⟩ := (PMF.mem_support_map_iff _ _ _).mp hw
    cases hEq
    exact Finset.mem_map.mpr ⟨(r, w), Finset.mem_univ _, rfl⟩
  have hstep2 :
      (∑ z : Option (BitString G.randLen) × BitString yLen × BitString wLen,
        if z ∈ G.jointOptPMF.support then (simJointPMF YW S.evalOptPMF z).toReal else 0) ≤
      ∑ r : BitString G.randLen,
        (P.instDist (G.evalInst r)).toReal * (S.evalOptPMF (G.evalInst r) (some r)).toReal := by
    calc (∑ z, if z ∈ G.jointOptPMF.support then
            (simJointPMF YW S.evalOptPMF z).toReal else 0)
        ≤ ∑ z ∈ Finset.univ.map emb, (simJointPMF YW S.evalOptPMF z).toReal := by
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (fun z hz => hsupp_sub z (Finset.mem_filter.mp hz).2)
            (fun _ _ _ => ENNReal.toReal_nonneg)
      _ = ∑ r : BitString G.randLen, ∑ w : BitString wLen,
            (YW (G.evalInst r, w)).toReal * (S.evalOptPMF (G.evalInst r) (some r)).toReal := by
          rw [Finset.sum_map, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun w _ => hsim_apply r _ w
      _ = ∑ r : BitString G.randLen,
            (P.instDist (G.evalInst r)).toReal * (S.evalOptPMF (G.evalInst r) (some r)).toReal := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.sum_mul]
          congr 1
          change (∑ w : BitString wLen, (YW (G.evalInst r, w)).toReal) =
            ((YW.map Prod.fst) (G.evalInst r)).toReal
          rw [map_fst_apply, tsum_fintype,
            ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _]
  have hbridge :
      (∑ r : BitString G.randLen,
        (P.instDist (G.evalInst r)).toReal * (S.evalOptPMF (G.evalInst r) (some r)).toReal) =
      ∑ z : Option (BitString G.randLen) × BitString yLen,
        (G.randInstOptPMF z).toReal *
          (if sampleKLDiv G.randInstOptPMF (simInstPMF P.instDist S.evalOptPMF) z = ⊤ then (0 : ℝ)
           else (2 : ℝ) ^ (-(sampleKLDiv G.randInstOptPMF
             (simInstPMF P.instDist S.evalOptPMF) z).toReal)) := by
    let emb2 : BitString G.randLen ↪ Option (BitString G.randLen) × BitString yLen :=
      ⟨fun r => (some r, G.evalInst r), fun r₁ r₂ h => Option.some.inj (Prod.mk.inj h).1⟩
    have hsupp2 : ∀ z, z ∈ G.randInstOptPMF.support ↔ z ∈ Finset.univ.map emb2 := by
      intro z
      simp only [TwoBlockGen.randInstOptPMF, TwoBlockGen.randInstPMF_eq, PMF.map_comp,
        PMF.mem_support_map_iff, PMF.mem_support_uniformOfFintype, true_and, Finset.mem_map,
        Finset.mem_univ, emb2]
      exact ⟨fun ⟨r, hr⟩ => ⟨r, hr⟩, fun ⟨r, hr⟩ => ⟨r, hr⟩⟩
    symm
    calc ∑ z, (G.randInstOptPMF z).toReal *
          (if sampleKLDiv G.randInstOptPMF (simInstPMF P.instDist S.evalOptPMF) z = ⊤ then (0 : ℝ)
           else (2 : ℝ) ^ (-(sampleKLDiv G.randInstOptPMF
             (simInstPMF P.instDist S.evalOptPMF) z).toReal))
        = ∑ z, if z ∈ G.randInstOptPMF.support then
            (simInstPMF P.instDist S.evalOptPMF z).toReal else 0 := by
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hz : z ∈ G.randInstOptPMF.support
          · simp only [hz, ↓reduceIte]
            rw [rpow_neg_sampleKLDiv_eq_div hz]
            have hp_ne : (G.randInstOptPMF z).toReal ≠ 0 := by
              ennreal_to_real using (PMF.mem_support_iff _ _).mp hz
            exact mul_div_cancel₀ _ hp_ne
          · simp [(PMF.apply_eq_zero_iff _ _).mpr hz, hz]
      _ = ∑ z ∈ Finset.univ.map emb2, (simInstPMF P.instDist S.evalOptPMF z).toReal := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext z; simp [hsupp2]
      _ = ∑ r : BitString G.randLen,
            (P.instDist (G.evalInst r)).toReal * (S.evalOptPMF (G.evalInst r) (some r)).toReal := by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun r _ => ?_
          change (simInstPMF P.instDist S.evalOptPMF (some r, G.evalInst r)).toReal = _
          unfold simInstPMF
          rw [PMF.bind_apply, tsum_fintype]
          have hterm (y : BitString yLen) :
              P.instDist y * ((S.evalOptPMF y).map fun o => (o, y)) (some r, G.evalInst r) =
                if y = G.evalInst r then
                  P.instDist (G.evalInst r) * S.evalOptPMF (G.evalInst r) (some r)
                else 0 := by
            by_cases hy : y = G.evalInst r
            · subst hy
              simp only [↓reduceIte]
              rw [Cslib.Probability.PMF.map_apply_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
            · simp only [hy, ↓reduceIte]
              have h0 : ((S.evalOptPMF y).map fun o => (o, y)) (some r, G.evalInst r) = 0 := by
                rw [PMF.map_apply, tsum_fintype]
                exact Finset.sum_eq_zero fun o _ => by simp [Ne.symm hy]
              rw [h0, mul_zero]
          simp_rw [hterm]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ENNReal.toReal_mul]
  exact hstep2.trans (hbridge.le.trans (solveProb_ge_sum_rpow_neg_sampleKLDiv P G hG S))

/-- Witness-hardness expected-KL reduction (Appendix A, `sections/appendix.tex:31-54`). -/
theorem lemma_witness_kl_hard_expected {yLen wLen : ℕ}
    (rel : BitString yLen → BitString wLen → Prop)
    (YW : PMF (BitString yLen × BitString wLen)) (hYW : ∀ p ∈ YW.support, rel p.1 p.2)
    (G : TwoBlockGen yLen wLen) (hG : G.SupportedOn rel)
    (S : RandOptCircuit yLen G.randLen) {Δ : ℝ}
    (hkl : klDivBits G.jointOptPMF (simJointPMF YW S.evalOptPMF) ≤ (Δ : EReal)) :
    (2 : ℝ) ^ (-Δ) ≤
      (SearchProblem.mk rel (YW.map Prod.fst) fun y hy => by
        obtain ⟨⟨y', w⟩, hp, rfl⟩ := (PMF.mem_support_map_iff Prod.fst YW y).mp hy
        exact ⟨w, hYW (y', w) hp⟩).solveProb (G.witCircuit.compOpt S).evalPMF :=
  rpow_neg_le_of_klDivBits_le hkl
    (solveProb_ge_sum_rpow_neg_witness_sampleKLDiv rel YW hYW G hG S)

/-- Witness-hardness $\delta$-min-KL reduction (Appendix A, `sections/appendix.tex:31-54`). -/
theorem lemma_witness_kl_hard_min {yLen wLen : ℕ}
    (rel : BitString yLen → BitString wLen → Prop)
    (YW : PMF (BitString yLen × BitString wLen)) (hYW : ∀ p ∈ YW.support, rel p.1 p.2)
    (G : TwoBlockGen yLen wLen) (hG : G.SupportedOn rel)
    (S : RandOptCircuit yLen G.randLen) {δ Δ : ℝ}
    (hkl : minKLDiv δ G.jointOptPMF (simJointPMF YW S.evalOptPMF) ≤ (Δ : EReal)) :
    δ * (2 : ℝ) ^ (-Δ) ≤
      (SearchProblem.mk rel (YW.map Prod.fst) fun y hy => by
        obtain ⟨⟨y', w⟩, hp, rfl⟩ := (PMF.mem_support_map_iff Prod.fst YW y).mp hy
        exact ⟨w, hYW (y', w) hp⟩).solveProb (G.witCircuit.compOpt S).evalPMF :=
  mul_rpow_neg_le_of_minKLDiv_le hkl
    (solveProb_ge_sum_rpow_neg_witness_sampleKLDiv rel YW hYW G hG S)

/-- **Theorem 3.8** (`thm:witness-kl-hard`, `sections/search.tex:261-269`,
`sections/appendix.tex:22-54`): if $(\Pi, Y)$ is $(t, \varepsilon)$-hard ($\varepsilon > 0$) and
$(Y, W)$ is supported on $\Pi$, then for $2 t' \le t$ and every $\delta \in (0, 1]$, $(\Pi, Y, W)$
has witness hardness $(t', \log_2(1/\varepsilon))$ in relative entropy and
$(t', \log_2(1/\varepsilon) - \log_2(1/\delta))$ in $\delta$-min relative entropy. -/
theorem thm_witness_kl_hard_ge {yLen wLen : ℕ}
    (rel : BitString yLen → BitString wLen → Prop)
    (YW : PMF (BitString yLen × BitString wLen)) (hYW : ∀ p ∈ YW.support, rel p.1 p.2)
    {t t' : ℕ} {ε δ : ℝ}
    (hP : (SearchProblem.mk rel (YW.map Prod.fst) fun y hy => by
      obtain ⟨⟨y', w⟩, hp, rfl⟩ := (PMF.mem_support_map_iff Prod.fst YW y).mp hy
      exact ⟨w, hYW (y', w) hp⟩).IsHard t ε)
    (hε : 0 < ε) (hδ : 0 < δ) (ht : 2 * t' ≤ t) :
    HasWitnessKLHardness rel YW t' (Real.logb 2 (1 / ε)) ∧
      HasWitnessMinKLHardness rel YW t' δ (Real.logb 2 (1 / ε) - Real.logb 2 (1 / δ)) := by
  refine ⟨fun G hG hGcost S hScost => ?_, fun G hG hGcost S hScost => ?_⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨Δ, hkl_lt, hΔ_lt⟩ := EReal.exists_between_coe_real hlt
    have hΔ_real : Δ < Real.logb 2 (1 / ε) := EReal.coe_lt_coe_iff.mp hΔ_lt
    have hcost : (G.witCircuit.compOpt S).cost ≤ t :=
      (RandCircuit.cost_compOpt_le G.witCircuit S).trans
        (by have := G.witCircuit_cost_le; omega)
    have h1 := lemma_witness_kl_hard_expected rel YW hYW G hG S hkl_lt.le
    have h2 := hP (G.witCircuit.compOpt S) hcost
    have h3 : ε < (2 : ℝ) ^ (-Δ) := by
      have hpow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (show -Real.logb 2 (1 / ε) < -Δ by linarith)
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
          (one_div_pos.mpr hε), one_div, inv_inv] at hpow
      exact hpow
    linarith
  · by_contra hlt
    push Not at hlt
    have hcost : (G.witCircuit.compOpt S).cost ≤ t :=
      (RandCircuit.cost_compOpt_le G.witCircuit S).trans
        (by have := G.witCircuit_cost_le; omega)
    have h2 := hP (G.witCircuit.compOpt S) hcost
    set B : ℝ := Real.logb 2 (1 / ε) - Real.logb 2 (1 / δ)
    obtain ⟨Δ, hkl_lt, hΔ_lt⟩ := EReal.exists_between_coe_real hlt
    have hΔ_real : Δ < B := EReal.coe_lt_coe_iff.mp hΔ_lt
    have h1 := lemma_witness_kl_hard_min rel YW hYW G hG S hkl_lt.le
    have hB_eq : δ * (2 : ℝ) ^ (-B) = ε := mul_rpow_neg_sub_logb hε hδ
    have h3 : ε < δ * (2 : ℝ) ^ (-Δ) := by
      rw [← hB_eq]
      exact mul_lt_mul_of_pos_left
        (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith)) hδ
    linarith

/-- Strict **Theorem 3.8** (`thm:witness-kl-hard`) under strict $(t, \varepsilon)$-hardness. -/
theorem thm_witness_kl_hard_strict_of_strict {yLen wLen : ℕ}
    (rel : BitString yLen → BitString wLen → Prop)
    (YW : PMF (BitString yLen × BitString wLen)) (hYW : ∀ p ∈ YW.support, rel p.1 p.2)
    {t t' : ℕ} {ε δ : ℝ}
    (hP : (SearchProblem.mk rel (YW.map Prod.fst) fun y hy => by
      obtain ⟨⟨y', w⟩, hp, rfl⟩ := (PMF.mem_support_map_iff Prod.fst YW y).mp hy
      exact ⟨w, hYW (y', w) hp⟩).IsStrictlyHard t ε)
    (hε : 0 < ε) (hδ : 0 < δ) (ht : 2 * t' ≤ t) :
    HasWitnessKLHardnessStrict rel YW t' (Real.logb 2 (1 / ε)) ∧
      HasWitnessMinKLHardnessStrict rel YW t' δ (Real.logb 2 (1 / ε) - Real.logb 2 (1 / δ)) := by
  refine ⟨fun G hG hGcost S hScost => ?_, fun G hG hGcost S hScost => ?_⟩
  · by_contra hle
    push Not at hle
    have hcost : (G.witCircuit.compOpt S).cost ≤ t :=
      (RandCircuit.cost_compOpt_le G.witCircuit S).trans
        (by have := G.witCircuit_cost_le; omega)
    have h1 := lemma_witness_kl_hard_expected rel YW hYW G hG S hle
    have h2 := hP (G.witCircuit.compOpt S) hcost
    have hpow : (2 : ℝ) ^ (-Real.logb 2 (1 / ε)) = ε := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (one_div_pos.mpr hε),
        one_div, inv_inv]
    linarith
  · by_contra hle
    push Not at hle
    have hcost : (G.witCircuit.compOpt S).cost ≤ t :=
      (RandCircuit.cost_compOpt_le G.witCircuit S).trans
        (by have := G.witCircuit_cost_le; omega)
    have h1 := lemma_witness_kl_hard_min rel YW hYW G hG S hle
    have h2 := hP (G.witCircuit.compOpt S) hcost
    have hpow : δ * (2 : ℝ) ^ (-(Real.logb 2 (1 / ε) - Real.logb 2 (1 / δ))) = ε :=
      mul_rpow_neg_sub_logb hε hδ
    linarith

end Papers.arxiv_1902_11202

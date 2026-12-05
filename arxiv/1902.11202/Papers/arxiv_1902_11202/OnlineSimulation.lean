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

public import Papers.arxiv_1902_11202.ComputationalModel
public import Papers.arxiv_1902_11202.InformationTheory
public import Papers.arxiv_1902_11202.SearchHardness
import Cslib.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Section 4.1 (Part 1): Multi-Block Chain Rules, Online Simulators, and Theorem 4.3

This module formalizes multi-block chain rules for sample/expected entropy and relative entropy,
online simulators (Definition 4.1, `sections/ie.tex:18-30`), next-block hardness in relative
entropy (Definition 4.2, `def:nb-hire`), Theorem 4.3 (`thm:hire-nb-hire`, `sections/ie.tex:86-99`)
with its witness-block repair, and a non-vacuous counterexample to the literal statement omitting
the witness block.

## Main definitions

* `Papers.arxiv_1902_11202.DepPrefix`, `Papers.arxiv_1902_11202.depTake`,
  `Papers.arxiv_1902_11202.blockStepPMF`: multi-block prefix projections.
* `Papers.arxiv_1902_11202.onlineSimPrefixPMF`, `Papers.arxiv_1902_11202.OnlineSimulator`:
  online simulators for online $m$-block generators (Definition 4.1).
* `Papers.arxiv_1902_11202.HasNextBlockKLHardnessLiteral`,
  `Papers.arxiv_1902_11202.HasNextBlockKLHardness`,
  `Papers.arxiv_1902_11202.HasNextBlockKLHardnessStrict`,
  `Papers.arxiv_1902_11202.HasNextBlockMinKLHardnessStrict`: literal and witness-repaired
  next-block hardness in relative entropy (Definition 4.2).

## Main results

* `Papers.arxiv_1902_11202.sampleKLDiv_multiblock_chain_rule`,
  `Papers.arxiv_1902_11202.klDivBits_multiblock_chain_rule`,
  `Papers.arxiv_1902_11202.surprisal_multiblock_chain_rule`,
  `Papers.arxiv_1902_11202.entropy_multiblock_chain_rule`: $m$-block chain rules.
* `Papers.arxiv_1902_11202.thm_hire_nb_hire`: Theorem 4.3 (`thm:hire-nb-hire`).
* `Papers.arxiv_1902_11202.thm_hire_nb_hire_literal_counterexample`: non-vacuous counterexample
  showing why the witness block is needed in Definition 4.2 / Theorem 4.3.
-/

public section

namespace Papers.arxiv_1902_11202

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

/-! ### Generic multi-block prefix projections and chain rules -/

section MultiBlockChain

variable {m : ℕ} {α : Fin m → Type*}

/-- Prefix tuple of the first `k ≤ m` coordinates of a dependent family `α : Fin m → Type*`. -/
abbrev DepPrefix (α : Fin m → Type*) (k : ℕ) (hk : k ≤ m) :=
  (j : Fin k) → α ⟨j.1, lt_of_lt_of_le j.2 hk⟩

/-- Restrict a full tuple `x : ∀ i, α i` to its first `k ≤ m` coordinates. -/
@[expose] def depTake {k : ℕ} (hk : k ≤ m) (x : ∀ i : Fin m, α i) : DepPrefix α k hk :=
  fun j => x ⟨j.1, lt_of_lt_of_le j.2 hk⟩

theorem depTake_apply {k : ℕ} (hk : k ≤ m) (x : ∀ i : Fin m, α i) (j : Fin k) :
    depTake hk x j = x ⟨j.1, lt_of_lt_of_le j.2 hk⟩ := rfl

/-- Joint distribution of `(x_{<i}, x_i)` extracted from `P : PMF (∀ i, α i)`. -/
@[expose] noncomputable def blockStepPMF (P : PMF (∀ i : Fin m, α i)) (i : Fin m) :
    PMF (DepPrefix α i.1 (Nat.le_of_succ_le i.2) × α i) :=
  P.map fun x => (depTake (Nat.le_of_succ_le i.2) x, x i)

theorem blockStepPMF_eq (P : PMF (∀ i : Fin m, α i)) (i : Fin m) :
    blockStepPMF P i = P.map fun x => (depTake (Nat.le_of_succ_le i.2) x, x i) := rfl

/-- Equivalence splitting `DepPrefix α (k + 1) hk` into `(DepPrefix α k _, α ⟨k, hk⟩)`. -/
@[expose] def depPrefixSuccEquiv {k : ℕ} (hk : k + 1 ≤ m) :
    DepPrefix α (k + 1) hk ≃ DepPrefix α k (Nat.le_of_succ_le hk) × α ⟨k, hk⟩ where
  toFun p := (fun j => p j.castSucc, p (Fin.last k))
  invFun q j := Fin.lastCases q.2 (fun j' => q.1 j') j
  left_inv p := by
    funext j
    induction j using Fin.lastCases with
    | last => simp
    | cast j' => simp
  right_inv q := by
    apply Prod.ext
    · funext j; simp
    · simp

@[simp] theorem depPrefixSuccEquiv_symm_last {k : ℕ} (hk : k + 1 ≤ m)
    (q : DepPrefix α k (Nat.le_of_succ_le hk) × α ⟨k, hk⟩) :
    (depPrefixSuccEquiv hk).symm q (Fin.last k) = q.2 := by
  simp [depPrefixSuccEquiv]

@[simp] theorem depPrefixSuccEquiv_symm_castSucc {k : ℕ} (hk : k + 1 ≤ m)
    (q : DepPrefix α k (Nat.le_of_succ_le hk) × α ⟨k, hk⟩) (j : Fin k) :
    (depPrefixSuccEquiv hk).symm q j.castSucc = q.1 j := by
  simp [depPrefixSuccEquiv]

private def depTakeFullEquiv (α : Fin m → Type*) : (∀ i : Fin m, α i) ≃ DepPrefix α m le_rfl where
  toFun := depTake le_rfl
  invFun y i := y i
  left_inv _ := rfl
  right_inv _ := rfl

/-- `sampleKLDiv` is invariant under pushforward along an equivalence. -/
theorem sampleKLDiv_map_equiv {β γ : Type*} (e : β ≃ γ) (p q : PMF β) (x : β) :
    sampleKLDiv (p.map e) (q.map e) (e x) = sampleKLDiv p q x := by
  exact sampleKLDiv_congr
    (by rw [map_equiv_apply p e (e x), e.symm_apply_apply])
    (by rw [map_equiv_apply q e (e x), e.symm_apply_apply])

/-- `klDivBits` is invariant under pushforward along an equivalence. -/
theorem klDivBits_map_equiv {β γ : Type*} [Finite β] [Finite γ] (e : β ≃ γ) (p q : PMF β) :
    klDivBits (p.map e) (q.map e) = klDivBits p q := by
  refine le_antisymm (klDivBits_map_le p q e) ?_
  have h := klDivBits_map_le (p.map e) (q.map e) e.symm
  have hp : (p.map e).map e.symm = p := by
    rw [PMF.map_comp]
    have hc : (e.symm ∘ e) = id := funext e.symm_apply_apply
    rw [hc, PMF.map_id]
  have hq : (q.map e).map e.symm = q := by
    rw [PMF.map_comp]
    have hc : (e.symm ∘ e) = id := funext e.symm_apply_apply
    rw [hc, PMF.map_id]
  rwa [hp, hq] at h

/-- Prefix-level sample KL chain rule: for `k ≤ m` and `x ∈ P.support`,
$\mathrm{KL}^*_{x_{<k}}(P_{<k} \| Q_{<k}) =
\sum_{i < k} \mathrm{KL}^*_{x_{<i}, x_i}(X_i \mid X_{<i} \| Y_i \mid Y_{<i})$. -/
theorem sampleKLDiv_prefix_chain_rule (P Q : PMF (∀ i : Fin m, α i)) :
    ∀ (k : ℕ) (hk : k ≤ m) {x : ∀ i : Fin m, α i}, x ∈ P.support →
      sampleKLDiv (P.map (depTake hk)) (Q.map (depTake hk)) (depTake hk x) =
        ∑ j : Fin k,
          condSampleKLDiv (blockStepPMF P ⟨j.1, lt_of_lt_of_le j.2 hk⟩)
            (blockStepPMF Q ⟨j.1, lt_of_lt_of_le j.2 hk⟩)
            (depTake (Nat.le_of_succ_le (lt_of_lt_of_le j.2 hk)) x)
            (x ⟨j.1, lt_of_lt_of_le j.2 hk⟩)
  | 0, _, x, _ => by
    have hconst : (depTake (α := α) (Nat.zero_le m)) =
        fun _ => depTake (Nat.zero_le m) x := by
      funext _ j; exact j.elim0
    have hP : P.map (depTake (Nat.zero_le m)) = PMF.pure (depTake (Nat.zero_le m) x) := by
      rw [hconst]; exact PMF.map_const P _
    have hQ : Q.map (depTake (Nat.zero_le m)) = PMF.pure (depTake (Nat.zero_le m) x) := by
      rw [hconst]; exact PMF.map_const Q _
    rw [hP, hQ, sampleKLDiv_self]
    simp
  | k + 1, hk, x, hx => by
    have hk0 : k ≤ m := Nat.le_of_succ_le hk
    let e := depPrefixSuccEquiv (α := α) hk
    have hPe : (P.map (depTake hk)).map e = blockStepPMF P ⟨k, hk⟩ := by
      rw [PMF.map_comp]; rfl
    have hQe : (Q.map (depTake hk)).map e = blockStepPMF Q ⟨k, hk⟩ := by
      rw [PMF.map_comp]; rfl
    have hfstP : (blockStepPMF P ⟨k, hk⟩).map Prod.fst = P.map (depTake hk0) := by
      rw [blockStepPMF, PMF.map_comp]; rfl
    have hfstQ : (blockStepPMF Q ⟨k, hk⟩).map Prod.fst = Q.map (depTake hk0) := by
      rw [blockStepPMF, PMF.map_comp]; rfl
    have hmem : (depTake hk0 x, x ⟨k, hk⟩) ∈ (blockStepPMF P ⟨k, hk⟩).support :=
      (PMF.mem_support_map_iff _ P _).mpr ⟨x, hx, rfl⟩
    have hstep := sampleKLDiv_chain_rule (blockStepPMF P ⟨k, hk⟩) (blockStepPMF Q ⟨k, hk⟩) hmem
    rw [hfstP, hfstQ] at hstep
    rw [← sampleKLDiv_map_equiv e, hPe, hQe]
    change sampleKLDiv (blockStepPMF P ⟨k, hk⟩) (blockStepPMF Q ⟨k, hk⟩)
      (depTake hk0 x, x ⟨k, hk⟩) = _
    rw [hstep, sampleKLDiv_prefix_chain_rule P Q k hk0 hx, Fin.sum_univ_castSucc, add_comm]
    rfl

/-- **Multi-block chain rule for sample relative entropy**: for any $P, Q$ on
$\prod_{i=1}^m \alpha_i$ and $x \in \mathrm{Supp}(P)$,
$\mathrm{KL}^*_x(P \| Q) =
\sum_{i=1}^m \mathrm{KL}^*_{x_{<i}, x_i}(X_i \mid X_{<i} \| Y_i \mid Y_{<i})$. -/
theorem sampleKLDiv_multiblock_chain_rule (P Q : PMF (∀ i : Fin m, α i))
    {x : ∀ i : Fin m, α i} (hx : x ∈ P.support) :
    sampleKLDiv P Q x =
      ∑ i : Fin m,
        condSampleKLDiv (blockStepPMF P i) (blockStepPMF Q i)
          (depTake (Nat.le_of_succ_le i.2) x) (x i) := by
  rw [← sampleKLDiv_map_equiv (depTakeFullEquiv α)]
  exact sampleKLDiv_prefix_chain_rule P Q m le_rfl hx

/-- **Multi-block chain rule for expected relative entropy** (Proposition 2.6 iterated):
$\mathrm{KL}(P \| Q) = \sum_{i=1}^m \mathrm{KL}(X_i \mid X_{<i} \| Y_i \mid Y_{<i})$. -/
theorem klDivBits_multiblock_chain_rule [∀ i, Finite (α i)]
    (P Q : PMF (∀ i : Fin m, α i)) :
    klDivBits P Q = ∑ i : Fin m, condKLDivBits (blockStepPMF P i) (blockStepPMF Q i) := by
  have hpref : ∀ (k : ℕ) (hk : k ≤ m),
      klDivBits (P.map (depTake hk)) (Q.map (depTake hk)) =
        ∑ j : Fin k,
          condKLDivBits (blockStepPMF P ⟨j.1, lt_of_lt_of_le j.2 hk⟩)
            (blockStepPMF Q ⟨j.1, lt_of_lt_of_le j.2 hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hc : (depTake (α := α) (Nat.zero_le m)) = fun _ j => j.elim0 := by
        funext _ j; exact j.elim0
      have hP : P.map (depTake (Nat.zero_le m)) = PMF.pure (fun j => j.elim0) := by
        rw [hc]; exact PMF.map_const P _
      have hQ : Q.map (depTake (Nat.zero_le m)) = PMF.pure (fun j => j.elim0) := by
        rw [hc]; exact PMF.map_const Q _
      rw [hP, hQ, klDivBits_self]
      simp
    | succ k ih =>
      intro hk
      have hk0 : k ≤ m := Nat.le_of_succ_le hk
      let e := depPrefixSuccEquiv (α := α) hk
      have hPe : (P.map (depTake hk)).map e = blockStepPMF P ⟨k, hk⟩ := by
        rw [PMF.map_comp]; rfl
      have hQe : (Q.map (depTake hk)).map e = blockStepPMF Q ⟨k, hk⟩ := by
        rw [PMF.map_comp]; rfl
      have hfstP : (blockStepPMF P ⟨k, hk⟩).map Prod.fst = P.map (depTake hk0) := by
        rw [blockStepPMF, PMF.map_comp]; rfl
      have hfstQ : (blockStepPMF Q ⟨k, hk⟩).map Prod.fst = Q.map (depTake hk0) := by
        rw [blockStepPMF, PMF.map_comp]; rfl
      rw [← klDivBits_map_equiv e, hPe, hQe, klDivBits_chain_rule, hfstP, hfstQ, ih hk0,
        Fin.sum_univ_castSucc, add_comm]
      rfl
  rw [← klDivBits_map_equiv (depTakeFullEquiv α)]
  exact hpref m le_rfl

/-- Multi-block chain rule for sample entropy (surprisal): for $x \in \mathrm{Supp}(P)$,
$\mathrm{H}^*_x(P) = \sum_{i=1}^m \mathrm{H}^*_{x_i, x_{<i}}(X_i \mid X_{<i})$. -/
theorem surprisal_multiblock_chain_rule (P : PMF (∀ i : Fin m, α i))
    {x : ∀ i : Fin m, α i} (hx : x ∈ P.support) :
    surprisal P x =
      ∑ i : Fin m,
        surprisal (conditionalSnd (blockStepPMF P i)
          (depTake (Nat.le_of_succ_le i.2) x)) (x i) := by
  have hpref : ∀ (k : ℕ) (hk : k ≤ m),
      surprisal (P.map (depTake hk)) (depTake hk x) =
        ∑ j : Fin k,
          let idx : Fin m := ⟨j.1, lt_of_lt_of_le j.2 hk⟩
          surprisal (conditionalSnd (blockStepPMF P idx)
            (depTake (Nat.le_of_succ_le idx.2) x)) (x idx) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hc : (depTake (α := α) (Nat.zero_le m)) = fun _ => depTake (Nat.zero_le m) x := by
        funext _ j; exact j.elim0
      have hP : P.map (depTake (Nat.zero_le m)) = PMF.pure (depTake (Nat.zero_le m) x) := by
        rw [hc]; exact PMF.map_const P _
      simp [hP, surprisal]
    | succ k ih =>
      intro hk
      have hk0 : k ≤ m := Nat.le_of_succ_le hk
      let e := depPrefixSuccEquiv (α := α) hk
      have hPe : (P.map (depTake hk)).map e = blockStepPMF P ⟨k, hk⟩ := by
        rw [PMF.map_comp]; rfl
      have hfstP : (blockStepPMF P ⟨k, hk⟩).map Prod.fst = P.map (depTake hk0) := by
        rw [blockStepPMF, PMF.map_comp]; rfl
      have hmem : (depTake hk0 x, x ⟨k, hk⟩) ∈ (blockStepPMF P ⟨k, hk⟩).support :=
        (PMF.mem_support_map_iff _ P _).mpr ⟨x, hx, rfl⟩
      have hsurp_eq : surprisal (P.map (depTake hk)) (depTake hk x) =
          surprisal (blockStepPMF P ⟨k, hk⟩) (depTake hk0 x, x ⟨k, hk⟩) := by
        unfold surprisal
        have h := map_equiv_apply (P.map (depTake hk)) e (e (depTake hk x))
        rw [hPe, e.symm_apply_apply] at h
        rw [← h]
        rfl
      rw [hsurp_eq, sampleEntropy_chain_rule (blockStepPMF P ⟨k, hk⟩) hmem, Fin.sum_univ_castSucc,
        add_comm, hfstP, ih hk0]
      rfl
  have h0 : surprisal P x = surprisal (P.map (depTake le_rfl)) (depTake le_rfl x) := by
    unfold surprisal
    have h := map_equiv_apply P (depTakeFullEquiv α) (depTakeFullEquiv α x)
    rw [(depTakeFullEquiv α).symm_apply_apply] at h
    exact congrArg (fun v => -Real.logb 2 v.toReal) h.symm
  rw [h0]
  exact hpref m le_rfl

/-- Multi-block chain rule for Shannon entropy:
$\mathrm{H}(X_1, \dots, X_m) = \sum_{i=1}^m \mathrm{H}(X_i \mid X_{<i})$. -/
theorem entropy_multiblock_chain_rule [∀ i, Finite (α i)]
    (P : PMF (∀ i : Fin m, α i)) :
    entropy P = ∑ i : Fin m, conditionalEntropy (blockStepPMF P i) := by
  classical
  have _ : ∀ i, Fintype (α i) := fun i => Fintype.ofFinite (α i)
  have hpref : ∀ (k : ℕ) (hk : k ≤ m),
      entropy (P.map (depTake hk)) =
        ∑ j : Fin k, conditionalEntropy (blockStepPMF P ⟨j.1, lt_of_lt_of_le j.2 hk⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hc : (depTake (α := α) (Nat.zero_le m)) = fun _ j => j.elim0 := by
        funext _ j; exact j.elim0
      have hP : P.map (depTake (Nat.zero_le m)) = PMF.pure (fun j => j.elim0) := by
        rw [hc]; exact PMF.map_const P _
      rw [hP, entropy_eq_sum_surprisal]
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      refine Finset.sum_eq_zero fun z _ => ?_
      have hz : z = fun j => j.elim0 := funext fun j => j.elim0
      subst hz
      simp [surprisal]
    | succ k ih =>
      intro hk
      have hk0 : k ≤ m := Nat.le_of_succ_le hk
      let e := depPrefixSuccEquiv (α := α) hk
      have hPe : (P.map (depTake hk)).map e = blockStepPMF P ⟨k, hk⟩ := by
        rw [PMF.map_comp]; rfl
      have hfstP : (blockStepPMF P ⟨k, hk⟩).map Prod.fst = P.map (depTake hk0) := by
        rw [blockStepPMF, PMF.map_comp]; rfl
      have hent_eq : entropy (P.map (depTake hk)) = entropy (blockStepPMF P ⟨k, hk⟩) := by
        rw [← hPe, entropy_eq_sum_surprisal, entropy_eq_sum_surprisal]
        refine Fintype.sum_equiv e _ _ fun z => ?_
        have h := map_equiv_apply (P.map (depTake hk)) e (e z)
        rw [e.symm_apply_apply] at h
        simp only [surprisal, h]
      rw [hent_eq, entropy_chain_rule, hfstP, ih hk0, Fin.sum_univ_castSucc, add_comm]
      rfl
  have hent_eq : entropy P = entropy (P.map (depTake le_rfl)) := by
    rw [entropy_eq_sum_surprisal, entropy_eq_sum_surprisal]
    refine Fintype.sum_equiv (depTakeFullEquiv α) _ _ fun z => ?_
    have h := map_equiv_apply P (depTakeFullEquiv α) (depTakeFullEquiv α z)
    rw [(depTakeFullEquiv α).symm_apply_apply] at h
    unfold surprisal
    change (P z).toReal * -Real.logb 2 (P z).toReal =
      ((P.map (depTakeFullEquiv α)) (depTakeFullEquiv α z)).toReal *
        -Real.logb 2 ((P.map (depTakeFullEquiv α)) (depTakeFullEquiv α z)).toReal
    rw [h]
  rw [hent_eq]
  exact hpref m le_rfl

end MultiBlockChain

/-! ### Online simulators (Definition 4.1, `sections/ie.tex:18-30`) -/

/-- Inductively defined prefix distribution of an online simulator kernel family `stepKernel`
producing `Option (PrefixTuple G.randLen k hk)` from a `k`-block target prefix. -/
@[expose] noncomputable def onlineSimPrefixPMF {m : ℕ} {ℓ : Fin m → ℕ} (G : OnlineBlockGen m ℓ)
    (stepKernel : (i : Fin m) → PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2) →
      BitString (ℓ i) → PMF (Option (BitString (G.randLen i)))) :
    (k : ℕ) → (hk : k ≤ m) → PrefixTuple ℓ k hk → PMF (Option (PrefixTuple G.randLen k hk))
  | 0, _, _ => PMF.pure (some fun j => j.elim0)
  | k + 1, hk, yPref =>
    (onlineSimPrefixPMF G stepKernel k (Nat.le_of_succ_le hk) (prefixInit hk yPref)).bind
      fun oPref =>
        match oPref with
        | none => PMF.pure none
        | some rPrev =>
          (stepKernel ⟨k, hk⟩ rPrev (prefixLast hk yPref)).map fun oRi =>
            oRi.map (prefixSnoc hk rPrev)

theorem onlineSimPrefixPMF_zero {m : ℕ} {ℓ : Fin m → ℕ} (G : OnlineBlockGen m ℓ)
    (stepKernel : (i : Fin m) → PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2) →
      BitString (ℓ i) → PMF (Option (BitString (G.randLen i))))
    (yPref : PrefixTuple ℓ 0 (Nat.zero_le m)) :
    onlineSimPrefixPMF G stepKernel 0 (Nat.zero_le m) yPref =
      PMF.pure (some fun j => j.elim0) := rfl

theorem onlineSimPrefixPMF_succ {m : ℕ} {ℓ : Fin m → ℕ} (G : OnlineBlockGen m ℓ)
    (stepKernel : (i : Fin m) → PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2) →
      BitString (ℓ i) → PMF (Option (BitString (G.randLen i))))
    {k : ℕ} (hk : k + 1 ≤ m) (yPref : PrefixTuple ℓ (k + 1) hk) :
    onlineSimPrefixPMF G stepKernel (k + 1) hk yPref =
      (onlineSimPrefixPMF G stepKernel k (Nat.le_of_succ_le hk) (prefixInit hk yPref)).bind
        fun oPref =>
          match oPref with
          | none => PMF.pure none
          | some rPrev =>
            (stepKernel ⟨k, hk⟩ rPrev (prefixLast hk yPref)).map fun oRi =>
              oRi.map (prefixSnoc hk rPrev) := rfl

/-- Block-by-block `Option`-tuple prefix distribution of an online simulator kernel family on a
fixed target tuple `y : BlockTuple ℓ`. -/
@[expose] noncomputable def onlineSimOptLoop {m : ℕ} {ℓ : Fin m → ℕ} (G : OnlineBlockGen m ℓ)
    (stepKernel : (i : Fin m) → PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2) →
      BitString (ℓ i) → PMF (Option (BitString (G.randLen i))))
    (y : BlockTuple ℓ) :
    (k : ℕ) → (hk : k ≤ m) →
      PMF ((j : Fin k) → Option (BitString (G.randLen ⟨j.1, lt_of_lt_of_le j.2 hk⟩)))
  | 0, _ => PMF.pure fun j => j.elim0
  | k + 1, hk =>
    (onlineSimOptLoop G stepKernel y k (Nat.le_of_succ_le hk)).bind fun pref =>
      let oPrev : Option (PrefixTuple G.randLen k (Nat.le_of_succ_le hk)) :=
        if h : ∀ j : Fin k, (pref j).isSome then
          some fun j => (pref j).get (h j)
        else none
      let nextPMF : PMF (Option (BitString (G.randLen ⟨k, hk⟩))) :=
        match oPrev with
        | none => PMF.pure none
        | some rPrev => stepKernel ⟨k, hk⟩ rPrev (y ⟨k, hk⟩)
      nextPMF.map fun oCur j =>
        Fin.lastCases oCur (fun j' => pref j') j

theorem onlineSimOptLoop_succ {m : ℕ} {ℓ : Fin m → ℕ} (G : OnlineBlockGen m ℓ)
    (stepKernel : (i : Fin m) → PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2) →
      BitString (ℓ i) → PMF (Option (BitString (G.randLen i))))
    (y : BlockTuple ℓ) {k : ℕ} (hk : k + 1 ≤ m) :
    onlineSimOptLoop G stepKernel y (k + 1) hk =
      (onlineSimOptLoop G stepKernel y k (Nat.le_of_succ_le hk)).bind fun pref =>
        let oPrev : Option (PrefixTuple G.randLen k (Nat.le_of_succ_le hk)) :=
          if h : ∀ j : Fin k, (pref j).isSome then
            some fun j => (pref j).get (h j)
          else none
        let nextPMF : PMF (Option (BitString (G.randLen ⟨k, hk⟩))) :=
          match oPrev with
          | none => PMF.pure none
          | some rPrev => stepKernel ⟨k, hk⟩ rPrev (y ⟨k, hk⟩)
        nextPMF.map fun oCur j =>
          Fin.lastCases oCur (fun j' => pref j') j := rfl

/-- **Online simulator** for an online $m$-block generator `G` (Definition 4.1,
`sections/ie.tex:18-30`): inductively generates
$\widehat{R}_i \leftarrow \mathsf{S}_i(\widehat{R}_{<i}, Y_i)$ consistent with
$\widetilde{\mathsf{G}}_i$ (whenever $\widehat{R}_i \neq \bot$,
$\widetilde{\mathsf{G}}_i(\widehat{R}_{\le i}) = Y_i$), realized by a failure-capable randomized
circuit `flatCircuit`. -/
structure OnlineSimulator {m : ℕ} {ℓ : Fin m → ℕ} (G : OnlineBlockGen m ℓ) where
  /-- Per-block randomized simulator kernel
  $\mathsf{S}_i(r_{<i}, y_i) \in \{0, 1\}^{s_i} \cup \{\bot\}$. -/
  stepKernel :
    (i : Fin m) → PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2) → BitString (ℓ i) →
      PMF (Option (BitString (G.randLen i)))
  /-- Consistency: any non-$\bot$ output $r_i$ satisfies
  $\widetilde{\mathsf{G}}_i(r_{\le i}) = y_i$. -/
  consistent :
    ∀ (i : Fin m) (rPrev : PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2))
      (yi : BitString (ℓ i)) (ri : BitString (G.randLen i)),
      some ri ∈ (stepKernel i rPrev yi).support → G.evalBlockStep i rPrev ri = yi
  /-- Flattened failure-capable randomized circuit realizing the full $m$-block simulation. -/
  flatCircuit : RandOptCircuit (prefixSum ℓ m le_rfl) (prefixSum G.randLen m le_rfl)
  /-- Circuit realization of the inductively defined $m$-block simulator law. -/
  realizes : ∀ y : BlockTuple ℓ,
    flatCircuit.evalOptPMF (flattenBlockEquiv ℓ y) =
      (onlineSimPrefixPMF G stepKernel m le_rfl ((prefixFullEquiv ℓ).symm y)).map
        (Option.map (flattenPrefixEquiv G.randLen m le_rfl))

namespace OnlineSimulator

variable {m : ℕ} {ℓ : Fin m → ℕ} {G : OnlineBlockGen m ℓ}

/-- Total circuit cost of an online simulator. -/
@[expose] def cost (S : OnlineSimulator G) : ℕ :=
  S.flatCircuit.cost

/-- Inductively defined prefix distribution of $\widehat{R}_{<k}$ on `Option (PrefixTuple ...)`. -/
@[expose] noncomputable def prefixPMF (S : OnlineSimulator G) (k : ℕ) (hk : k ≤ m)
    (yPref : PrefixTuple ℓ k hk) : PMF (Option (PrefixTuple G.randLen k hk)) :=
  onlineSimPrefixPMF G S.stepKernel k hk yPref

theorem prefixPMF_eq (S : OnlineSimulator G) (k : ℕ) (hk : k ≤ m) (yPref : PrefixTuple ℓ k hk) :
    S.prefixPMF k hk yPref = onlineSimPrefixPMF G S.stepKernel k hk yPref := rfl

/-- Full $m$-block simulator distribution returning `Option (BlockTuple G.randLen)`. -/
@[expose] noncomputable def fullPMF (S : OnlineSimulator G) (y : BlockTuple ℓ) :
    PMF (Option (BlockTuple G.randLen)) :=
  (S.prefixPMF m le_rfl ((prefixFullEquiv ℓ).symm y)).map
    (Option.map (prefixFullEquiv G.randLen))

theorem fullPMF_eq (S : OnlineSimulator G) (y : BlockTuple ℓ) :
    S.fullPMF y = (S.prefixPMF m le_rfl ((prefixFullEquiv ℓ).symm y)).map
      (Option.map (prefixFullEquiv G.randLen)) := rfl

/-- Joint block-tuple distribution of $(\widetilde{R}_i, \widetilde{Y}_i)_{i=1}^m$ embedded into
`∀ i, Option (BitString (G.randLen i)) × BitString (ℓ i)`. -/
@[expose] noncomputable def genBlockOptPMF (G : OnlineBlockGen m ℓ) :
    PMF (∀ i : Fin m, Option (BitString (G.randLen i)) × BitString (ℓ i)) :=
  (PMF.uniformOfFintype (BlockTuple G.randLen)).map fun r i => (some (r i), G.eval r i)

theorem genBlockOptPMF_eq (G : OnlineBlockGen m ℓ) :
    OnlineSimulator.genBlockOptPMF G =
      (PMF.uniformOfFintype (BlockTuple G.randLen)).map fun r i => (some (r i), G.eval r i) := rfl

/-- Joint block-tuple distribution of $(\widehat{R}_i, Y_i)_{i=1}^m$ produced by an online
simulator `S` running on `Y`. -/
@[expose] noncomputable def simBlockOptPMF (Y : PMF (BlockTuple ℓ)) (S : OnlineSimulator G) :
    PMF (∀ i : Fin m, Option (BitString (G.randLen i)) × BitString (ℓ i)) :=
  Y.bind fun y =>
    (onlineSimOptLoop G S.stepKernel y m le_rfl).map fun rHat i => (rHat i, y i)

theorem simBlockOptPMF_eq (Y : PMF (BlockTuple ℓ)) (S : OnlineSimulator G) :
    OnlineSimulator.simBlockOptPMF Y S =
      Y.bind fun y =>
        (onlineSimOptLoop G S.stepKernel y m le_rfl).map fun rHat i => (rHat i, y i) := rfl

end OnlineSimulator

/-- Exact prefix probability of `onlineSimOptLoop` at any all-`some` tuple equals
`onlineSimPrefixPMF`. -/
theorem onlineSimOptLoop_apply_some {m : ℕ} {ℓ : Fin m → ℕ} {G : OnlineBlockGen m ℓ}
    (stepKernel : (i : Fin m) → PrefixTuple G.randLen i.1 (Nat.le_of_succ_le i.2) →
      BitString (ℓ i) → PMF (Option (BitString (G.randLen i))))
    (y : BlockTuple ℓ) :
    ∀ (k : ℕ) (hk : k ≤ m) (rPref : PrefixTuple G.randLen k hk),
      onlineSimOptLoop G stepKernel y k hk (fun j => some (rPref j)) =
        onlineSimPrefixPMF G stepKernel k hk (takePrefix k hk y) (some rPref)
  | 0, _, rPref => by
    have h1 : (fun j : Fin 0 => some (rPref j)) = fun j => j.elim0 := funext fun j => j.elim0
    have h2 : rPref = fun j => j.elim0 := funext fun j => j.elim0
    rw [h1, h2]
    simp [onlineSimOptLoop, onlineSimPrefixPMF]
  | k + 1, hk, rPref => by
    classical
    have hk0 : k ≤ m := Nat.le_of_succ_le hk
    rw [onlineSimOptLoop, onlineSimPrefixPMF, PMF.bind_apply, PMF.bind_apply, tsum_fintype,
      tsum_fintype]
    let pref0 : (j : Fin k) → Option (BitString (G.randLen ⟨j.1, lt_of_lt_of_le j.2 hk0⟩)) :=
      fun j => some (prefixInit hk rPref j)
    rw [Finset.sum_eq_single pref0]
    · rw [Finset.sum_eq_single (some (prefixInit hk rPref))]
      · have hih := onlineSimOptLoop_apply_some stepKernel y k hk0 (prefixInit hk rPref)
        have hinit_y : prefixInit hk (takePrefix (k + 1) hk y) = takePrefix k hk0 y := rfl
        rw [hinit_y, ← hih]
        congr 1
        have hall : ∀ j : Fin k, (pref0 j).isSome = true := fun _ => rfl
        split_ifs with h
        · have hget : (fun j : Fin k => (pref0 j).get (h j)) = prefixInit hk rPref := rfl
          have hlast_y : prefixLast hk (takePrefix (k + 1) hk y) = y ⟨k, hk⟩ := rfl
          dsimp only
          rw [hget, hlast_y]
          have hinj1 : Function.Injective
              (fun oCur : Option (BitString (G.randLen ⟨k, hk⟩)) =>
                fun j : Fin (k + 1) =>
                  Fin.lastCases
                    (motive := fun j => Option (BitString (G.randLen ⟨j.1, lt_of_lt_of_le j.2 hk⟩)))
                    oCur (fun j' => pref0 j') j) := fun a b hab => by
            simpa using congrFun hab (Fin.last k)
          have hinj2 : Function.Injective (Option.map (prefixSnoc hk (prefixInit hk rPref))) :=
            Option.map_injective fun _ _ h => by
              simpa [prefixLast_prefixSnoc] using congrArg (prefixLast hk) h
          have heqL : (fun j : Fin (k + 1) => some (rPref j)) =
              (fun j : Fin (k + 1) =>
                Fin.lastCases
                  (motive := fun j => Option (BitString (G.randLen ⟨j.1, lt_of_lt_of_le j.2 hk⟩)))
                  (some (prefixLast hk rPref)) (fun j' => pref0 j') j) := by
            funext j
            induction j using Fin.lastCases with
            | last => simp [prefixLast_apply]
            | cast j' => simp [pref0, prefixInit_apply]
          have heqR : some rPref =
              Option.map (prefixSnoc hk (prefixInit hk rPref)) (some (prefixLast hk rPref)) := by
            congr 1; funext j
            induction j using Fin.lastCases with
            | last => simp [prefixLast_apply]
            | cast j' => simp [prefixInit_apply]
          rw [heqL, Cslib.Probability.PMF.map_apply_of_injective _ hinj1,
            heqR, Cslib.Probability.PMF.map_apply_of_injective _ hinj2]
        · exact absurd hall h
      · intro o _ ho
        cases o with
        | none => simp
        | some rP =>
          have hne : rP ≠ prefixInit hk rPref := fun h => ho (congrArg some h)
          have h0 : ((stepKernel ⟨k, hk⟩ rP (prefixLast hk (takePrefix (k + 1) hk y))).map
              (Option.map (prefixSnoc hk rP))) (some rPref) = 0 := by
            rw [PMF.map_apply, tsum_fintype]
            refine Finset.sum_eq_zero fun oRi _ => ?_
            cases oRi with
            | none => simp
            | some ri =>
              have : some rPref ≠ some (prefixSnoc hk rP ri) := fun h => by
                apply hne; funext j
                simpa [prefixInit_apply] using
                  (congrFun (Option.some.inj h) j.castSucc).symm
              simp [this]
          rw [h0, mul_zero]
      · simp
    · intro pref _ hpref
      have h0 : ∀ q : PMF (Option (BitString (G.randLen ⟨k, hk⟩))),
          (PMF.map (fun oCur j => Fin.lastCases oCur (fun j' => pref j') j) q)
            (fun j => some (rPref j)) = 0 := fun q => by
        rw [PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun oCur _ => ?_
        have : (fun j : Fin (k + 1) => some (rPref j)) ≠
            (fun j : Fin (k + 1) => Fin.lastCases oCur (fun j' => pref j') j) := fun h => by
          apply hpref; funext j'
          simpa [pref0, prefixInit_apply] using (congrFun h j'.castSucc).symm
        simp [this]
      rw [h0 _, mul_zero]
    · simp

/-- Exact point mass of `simBlockOptPMF` at any all-`some` tuple `(some r_i, y_i)`. -/
theorem simBlockOptPMF_apply_some {m : ℕ} {ℓ : Fin m → ℕ} {G : OnlineBlockGen m ℓ}
    (Y : PMF (BlockTuple ℓ)) (S : OnlineSimulator G)
    (r : BlockTuple G.randLen) (y : BlockTuple ℓ) :
    OnlineSimulator.simBlockOptPMF Y S (fun i => (some (r i), y i)) =
      Y y * S.fullPMF y (some r) := by
  classical
  unfold OnlineSimulator.simBlockOptPMF OnlineSimulator.fullPMF OnlineSimulator.prefixPMF
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single y]
  · congr 1
    have hinjL : Function.Injective
        (fun rHat : (i : Fin m) → Option (BitString (G.randLen i)) => fun i => (rHat i, y i)) :=
      fun _ _ h => funext fun i => (Prod.mk.inj (congrFun h i)).1
    have hL := Cslib.Probability.PMF.map_apply_of_injective
      (onlineSimOptLoop G S.stepKernel y m le_rfl) hinjL (fun i => some (r i))
    have hinjR : Function.Injective (Option.map (prefixFullEquiv G.randLen)) :=
      Option.map_injective (prefixFullEquiv G.randLen).injective
    have hR := Cslib.Probability.PMF.map_apply_of_injective
      (onlineSimPrefixPMF G S.stepKernel m le_rfl ((prefixFullEquiv ℓ).symm y)) hinjR
      (some ((prefixFullEquiv G.randLen).symm r))
    have hEqR : Option.map (prefixFullEquiv G.randLen)
        (some ((prefixFullEquiv G.randLen).symm r)) = some r := by simp
    rw [hEqR] at hR
    rw [hL, hR]
    exact onlineSimOptLoop_apply_some S.stepKernel y m le_rfl ((prefixFullEquiv G.randLen).symm r)
  · intro y' _ hy'
    have h0 : (PMF.map (fun (rHat : (i : Fin m) → Option (BitString (G.randLen i))) i =>
        (rHat i, y' i)) (onlineSimOptLoop G S.stepKernel y' m le_rfl))
        (fun i => (some (r i), y i)) = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      refine Finset.sum_eq_zero fun rHat _ => ?_
      have : (fun i => (some (r i), y i)) ≠ fun i => (rHat i, y' i) := fun h => by
        apply hy'; funext i
        exact (Prod.mk.inj (congrFun h i)).2.symm
      simp [this]
    rw [h0, mul_zero]
  · simp

/-- Exact sample-KL equality between the block-tuple view of `OnlineSimulator` and the flattened
simulator distribution `simInstPMF` used in Definition 3.3 (`def:kl-hard`). -/
theorem sampleKLDiv_onlineSim_eq_flat {m : ℕ} {ℓ : Fin m → ℕ} (Y : PMF (BlockTuple ℓ))
    (G : OnlineBlockGen m ℓ) (S : OnlineSimulator G) (r : BlockTuple G.randLen) :
    sampleKLDiv (OnlineSimulator.genBlockOptPMF G) (OnlineSimulator.simBlockOptPMF Y S)
        (fun i => (some (r i), G.eval r i)) =
      sampleKLDiv
        ((PMF.uniformOfFintype (BitString (prefixSum G.randLen m le_rfl))).map fun rFlat =>
          (some rFlat, (G.flatPrefixCircuit m le_rfl).eval interpretation rFlat))
        (simInstPMF (Y.map (flattenBlockEquiv ℓ)) S.flatCircuit.evalOptPMF)
        (some (flattenBlockEquiv G.randLen r), flattenBlockEquiv ℓ (G.eval r)) := by
  classical
  let pL := OnlineSimulator.genBlockOptPMF G
  let qL := OnlineSimulator.simBlockOptPMF Y S
  let pR := (PMF.uniformOfFintype (BitString (prefixSum G.randLen m le_rfl))).map fun rFlat =>
    (some rFlat, (G.flatPrefixCircuit m le_rfl).eval interpretation rFlat)
  let qR := simInstPMF (Y.map (flattenBlockEquiv ℓ)) S.flatCircuit.evalOptPMF
  have hp : pL (fun i => (some (r i), G.eval r i)) =
      pR (some (flattenBlockEquiv G.randLen r), flattenBlockEquiv ℓ (G.eval r)) := by
    have hinj1 : Function.Injective (fun r' : BlockTuple G.randLen =>
        fun i => (some (r' i), G.eval r' i)) := fun _ _ h =>
      funext fun i => Option.some.inj (Prod.mk.inj (congrFun h i)).1
    have hinj2 : Function.Injective (fun rFlat : BitString (prefixSum G.randLen m le_rfl) =>
        (some rFlat, (G.flatPrefixCircuit m le_rfl).eval interpretation rFlat)) := fun _ _ h =>
      Option.some.inj (Prod.mk.inj h).1
    have hL := Cslib.Probability.PMF.map_apply_of_injective
      (PMF.uniformOfFintype (BlockTuple G.randLen)) hinj1 r
    have hR := Cslib.Probability.PMF.map_apply_of_injective
      (PMF.uniformOfFintype (BitString (prefixSum G.randLen m le_rfl))) hinj2
      (flattenBlockEquiv G.randLen r)
    rw [OnlineBlockGen.eval_flatPrefixCircuit] at hR
    change pL (fun i => (some (r i), G.eval r i)) = _
    rw [show pL (fun i => (some (r i), G.eval r i)) =
      PMF.uniformOfFintype (BlockTuple G.randLen) r from hL]
    have hEqR : pR (some (flattenBlockEquiv G.randLen r), flattenBlockEquiv ℓ (G.eval r)) =
        PMF.uniformOfFintype (BitString (prefixSum G.randLen m le_rfl))
          (flattenBlockEquiv G.randLen r) := hR
    rw [hEqR, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
      Fintype.card_congr (flattenBlockEquiv G.randLen)]
  have hq : qL (fun i => (some (r i), G.eval r i)) =
      qR (some (flattenBlockEquiv G.randLen r), flattenBlockEquiv ℓ (G.eval r)) := by
    rw [show qL (fun i => (some (r i), G.eval r i)) =
      Y (G.eval r) * S.fullPMF (G.eval r) (some r) from simBlockOptPMF_apply_some Y S r (G.eval r)]
    dsimp only [qR]
    rw [simInstPMF_eq, PMF.bind_apply, tsum_fintype,
      Finset.sum_eq_single (flattenBlockEquiv ℓ (G.eval r))]
    · rw [Cslib.Probability.PMF.map_apply_of_injective Y (flattenBlockEquiv ℓ).injective (G.eval r),
        Cslib.Probability.PMF.map_apply_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        S.realizes (G.eval r)]
      congr 1
      unfold OnlineSimulator.fullPMF OnlineSimulator.prefixPMF
      have hinj1 : Function.Injective (Option.map (prefixFullEquiv G.randLen)) :=
        Option.map_injective (prefixFullEquiv G.randLen).injective
      have hinj2 : Function.Injective (Option.map (flattenPrefixEquiv G.randLen m le_rfl)) :=
        Option.map_injective (flattenPrefixEquiv G.randLen m le_rfl).injective
      have h1 := Cslib.Probability.PMF.map_apply_of_injective
        (onlineSimPrefixPMF G S.stepKernel m le_rfl ((prefixFullEquiv ℓ).symm (G.eval r)))
        hinj1 (some ((prefixFullEquiv G.randLen).symm r))
      have h2 := Cslib.Probability.PMF.map_apply_of_injective
        (onlineSimPrefixPMF G S.stepKernel m le_rfl ((prefixFullEquiv ℓ).symm (G.eval r)))
        hinj2 (some ((prefixFullEquiv G.randLen).symm r))
      have heq1 : Option.map (prefixFullEquiv G.randLen)
          (some ((prefixFullEquiv G.randLen).symm r)) = some r := by simp
      have heq2 : Option.map (flattenPrefixEquiv G.randLen m le_rfl)
          (some ((prefixFullEquiv G.randLen).symm r)) = some (flattenBlockEquiv G.randLen r) := rfl
      rw [heq1] at h1
      rw [heq2] at h2
      rw [h1, h2]
    · intro yFlat _ hyFlat
      have h0 : (PMF.map (fun o => (o, yFlat)) (S.flatCircuit.evalOptPMF yFlat))
          (some (flattenBlockEquiv G.randLen r), flattenBlockEquiv ℓ (G.eval r)) = 0 := by
        rw [PMF.map_apply, tsum_fintype]
        exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hyFlat]
      rw [h0, mul_zero]
    · simp
  exact sampleKLDiv_congr hp hq

/-! ### Definition 4.2 (`def:nb-hire`) and Theorem 4.3 (`thm:hire-nb-hire`) -/

/-- First `m` block lengths of an `(m + 1)`-block length profile `ℓ : Fin (m + 1) → ℕ`. -/
abbrev initLen {m : ℕ} (ℓ : Fin (m + 1) → ℕ) : Fin m → ℕ :=
  fun j => ℓ j.castSucc

theorem initLen_apply {m : ℕ} (ℓ : Fin (m + 1) → ℕ) (j : Fin m) :
    initLen ℓ j = ℓ j.castSucc := rfl

/-- **Literal Definition 4.2** (`def:nb-hire`, `sections/ie.tex:52-77`, without witness block):
quantifies over all time-$t$ online $m$-block generators `G` and online simulators `S` for `G`. -/
@[expose] def HasNextBlockKLHardnessLiteral {m : ℕ} {ℓ : Fin m → ℕ}
    (Y : PMF (BlockTuple ℓ)) (t : ℕ) (Δ : ℝ) : Prop :=
  ∀ (G : OnlineBlockGen m ℓ), G.cost ≤ t →
    ∀ (S : OnlineSimulator G), S.cost ≤ t →
      (Δ : EReal) <
        ∑ i : Fin m,
          condKLDivBits (blockStepPMF (OnlineSimulator.genBlockOptPMF G) i)
            (blockStepPMF (OnlineSimulator.simBlockOptPMF Y S) i)

/-- **Repaired Definition 4.2** (`def:nb-hire`, with witness block for a search problem `(rel, Y)`):
quantifies over all time-$t$ online $(m + 1)$-block generators `G` whose `(Y, W)` output is
supported on `rel` and all time-$t$ online simulators `S` for `G.init`. -/
@[expose] def HasNextBlockKLHardness {m : ℕ} {ℓ : Fin (m + 1) → ℕ}
    (rel : BitString (prefixSum (initLen ℓ) m le_rfl) → BitString (ℓ (Fin.last m)) → Prop)
    (Y : PMF (BlockTuple (initLen ℓ))) (t : ℕ) (Δ : ℝ) : Prop :=
  ∀ (G : OnlineBlockGen (m + 1) ℓ),
    G.toTwoBlockGen.SupportedOn rel → G.cost ≤ t →
    ∀ (S : OnlineSimulator G.init), S.cost ≤ t →
      (Δ : EReal) ≤
        ∑ i : Fin m,
          condKLDivBits (blockStepPMF (OnlineSimulator.genBlockOptPMF G.init) i)
            (blockStepPMF (OnlineSimulator.simBlockOptPMF Y S) i)

/-- Strict version of repaired Definition 4.2 (`>`). -/
@[expose] def HasNextBlockKLHardnessStrict {m : ℕ} {ℓ : Fin (m + 1) → ℕ}
    (rel : BitString (prefixSum (initLen ℓ) m le_rfl) → BitString (ℓ (Fin.last m)) → Prop)
    (Y : PMF (BlockTuple (initLen ℓ))) (t : ℕ) (Δ : ℝ) : Prop :=
  ∀ (G : OnlineBlockGen (m + 1) ℓ),
    G.toTwoBlockGen.SupportedOn rel → G.cost ≤ t →
    ∀ (S : OnlineSimulator G.init), S.cost ≤ t →
      (Δ : EReal) <
        ∑ i : Fin m,
          condKLDivBits (blockStepPMF (OnlineSimulator.genBlockOptPMF G.init) i)
            (blockStepPMF (OnlineSimulator.simBlockOptPMF Y S) i)

/-- **Repaired Definition 4.2 ($\delta$-min relative entropy)** (`def:nb-hire`, witness block). -/
@[expose] def HasNextBlockMinKLHardnessStrict {m : ℕ} {ℓ : Fin (m + 1) → ℕ}
    (rel : BitString (prefixSum (initLen ℓ) m le_rfl) → BitString (ℓ (Fin.last m)) → Prop)
    (Y : PMF (BlockTuple (initLen ℓ))) (t : ℕ) (δ Δ : ℝ) : Prop :=
  ∀ (G : OnlineBlockGen (m + 1) ℓ),
    G.toTwoBlockGen.SupportedOn rel → G.cost ≤ t →
    ∀ (S : OnlineSimulator G.init), S.cost ≤ t →
      ((PMF.uniformOfFintype (BlockTuple G.init.randLen)).toOuterMeasure
        { r | (∑ i : Fin m,
            condSampleKLDiv (blockStepPMF (OnlineSimulator.genBlockOptPMF G.init) i)
              (blockStepPMF (OnlineSimulator.simBlockOptPMF Y S) i)
              (depTake (Nat.le_of_succ_le i.2) (fun j => (some (r j), G.init.eval r j)))
              (some (r i), G.init.eval r i)) ≤ (Δ : EReal) }).toReal < δ

/-- Helper: `klDivBits` of block-tuple online simulation equals `klDivBits` of flattened
`TwoBlockGen` simulation. -/
private theorem klDivBits_onlineSim_eq_twoBlock {m : ℕ} {ℓ : Fin (m + 1) → ℕ}
    (Y : PMF (BlockTuple (initLen ℓ))) (G : OnlineBlockGen (m + 1) ℓ)
    (S : OnlineSimulator G.init) :
    klDivBits (OnlineSimulator.genBlockOptPMF G.init) (OnlineSimulator.simBlockOptPMF Y S) =
      klDivBits G.toTwoBlockGen.randInstOptPMF
        (simInstPMF (Y.map (flattenBlockEquiv (initLen ℓ))) S.flatCircuit.evalOptPMF) := by
  classical
  let eL : BlockTuple G.init.randLen ≃ BitString G.toTwoBlockGen.randLen :=
    flattenBlockEquiv G.init.randLen
  let pL := OnlineSimulator.genBlockOptPMF G.init
  let qL := OnlineSimulator.simBlockOptPMF Y S
  let pR : PMF (Option (BitString G.toTwoBlockGen.randLen) ×
      BitString (prefixSum (initLen ℓ) m le_rfl)) := G.toTwoBlockGen.randInstOptPMF
  let qR : PMF (Option (BitString G.toTwoBlockGen.randLen) ×
      BitString (prefixSum (initLen ℓ) m le_rfl)) :=
    simInstPMF (Y.map (flattenBlockEquiv (initLen ℓ))) S.flatCircuit.evalOptPMF
  have hpR_eq : pR = (PMF.uniformOfFintype (BitString G.toTwoBlockGen.randLen)).map
      fun rFlat => (some rFlat, G.toTwoBlockGen.evalInst rFlat) := by
    dsimp only [pR]
    rw [TwoBlockGen.randInstOptPMF_eq, TwoBlockGen.randInstPMF_eq, PMF.map_comp]
    rfl
  have hL_eq (r : BlockTuple G.init.randLen) :
      sampleKLDiv pL qL (fun i => (some (r i), G.init.eval r i)) =
        sampleKLDiv pR qR (some (eL r), flattenBlockEquiv (initLen ℓ) (G.init.eval r)) := by
    rw [hpR_eq]
    exact sampleKLDiv_onlineSim_eq_flat Y G.init S r
  have hsupp_iff : pL.support ⊆ qL.support ↔ pR.support ⊆ qR.support := by
    constructor
    · intro hsub z hz
      rw [hpR_eq] at hz
      obtain ⟨rFlat, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      let r := eL.symm rFlat
      have hmemL : (fun i => (some (r i), G.init.eval r i)) ∈ pL.support :=
        (PMF.mem_support_map_iff _ _ _).mpr ⟨r, mem_support_uniformOfFintype r, rfl⟩
      have hne_top : sampleKLDiv pL qL (fun i => (some (r i), G.init.eval r i)) ≠ ⊤ := by
        rw [sampleKLDiv_of_mem_support hmemL (hsub hmemL)]; exact EReal.coe_ne_top _
      have hrFlat : eL r = rFlat := eL.apply_symm_apply rFlat
      have hEqz : (some (eL r), flattenBlockEquiv (initLen ℓ) (G.init.eval r)) =
          (some rFlat, G.toTwoBlockGen.evalInst rFlat) := by
        rw [← OnlineBlockGen.evalInst_toTwoBlockGen]
        exact Prod.ext (congrArg some hrFlat) (congrArg G.toTwoBlockGen.evalInst hrFlat)
      rw [hL_eq r, hEqz] at hne_top
      have hz' : (some rFlat, G.toTwoBlockGen.evalInst rFlat) ∈ pR.support := by
        rw [hpR_eq]
        exact (PMF.mem_support_map_iff _ _ _).mpr ⟨rFlat, mem_support_uniformOfFintype _, rfl⟩
      by_contra hnot
      exact hne_top (sampleKLDiv_of_mem_support_of_not_mem hz' hnot)
    · intro hsub z hz
      obtain ⟨r, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
      have hmemR : (some (eL r), flattenBlockEquiv (initLen ℓ) (G.init.eval r)) ∈ pR.support := by
        rw [← OnlineBlockGen.evalInst_toTwoBlockGen, hpR_eq]
        exact (PMF.mem_support_map_iff _ _ _).mpr ⟨eL r, mem_support_uniformOfFintype _, rfl⟩
      have hne_top : sampleKLDiv pR qR
          (some (eL r), flattenBlockEquiv (initLen ℓ) (G.init.eval r)) ≠ ⊤ := by
        rw [sampleKLDiv_of_mem_support hmemR (hsub hmemR)]; exact EReal.coe_ne_top _
      rw [← hL_eq r] at hne_top
      by_contra hnot
      exact hne_top (sampleKLDiv_of_mem_support_of_not_mem hz hnot)
  change klDivBits pL qL = klDivBits pR qR
  by_cases hsub : pL.support ⊆ qL.support
  · have hsubR : pR.support ⊆ qR.support := hsupp_iff.mp hsub
    rw [klDivBits_eq_sum hsub, klDivBits_eq_sum hsubR]
    congr 1
    let embL : BlockTuple G.init.randLen ↪
        ∀ i : Fin m, Option (BitString (G.init.randLen i)) × BitString (initLen ℓ i) :=
      ⟨fun r i => (some (r i), G.init.eval r i),
        fun _ _ h => funext fun i => Option.some.inj (Prod.mk.inj (congrFun h i)).1⟩
    let embR : BlockTuple G.init.randLen ↪
        Option (BitString G.toTwoBlockGen.randLen) ×
          BitString (prefixSum (initLen ℓ) m le_rfl) :=
      ⟨fun r => (some (eL r), flattenBlockEquiv (initLen ℓ) (G.init.eval r)),
        fun _ _ h => eL.injective (Option.some.inj (Prod.mk.inj h).1)⟩
    have hsumL : (∑ z, (pL z).toReal * Real.logb 2 ((pL z).toReal / (qL z).toReal)) =
        ∑ r : BlockTuple G.init.randLen,
          (Fintype.card (BlockTuple G.init.randLen) : ℝ)⁻¹ *
            (sampleKLDiv pL qL (embL r)).toReal := by
      have hfilt : (∑ z, (pL z).toReal * Real.logb 2 ((pL z).toReal / (qL z).toReal)) =
          ∑ z ∈ Finset.univ.map embL,
            (pL z).toReal * Real.logb 2 ((pL z).toReal / (qL z).toReal) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
        have hnot : z ∉ pL.support := fun hm => by
          obtain ⟨r, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
          exact hz (Finset.mem_map.mpr ⟨r, Finset.mem_univ r, rfl⟩)
        simp [(PMF.apply_eq_zero_iff pL z).mpr hnot]
      rw [hfilt, Finset.sum_map]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hmem : embL r ∈ pL.support :=
        (PMF.mem_support_map_iff _ _ _).mpr ⟨r, mem_support_uniformOfFintype r, rfl⟩
      rw [sampleKLDiv_of_mem_support hmem (hsub hmem), EReal.toReal_coe]
      congr 1
      have hp_eq := Cslib.Probability.PMF.map_apply_of_injective
        (PMF.uniformOfFintype (BlockTuple G.init.randLen)) embL.injective r
      change (pL (embL r)).toReal = _
      rw [show pL (embL r) = PMF.uniformOfFintype (BlockTuple G.init.randLen) r from hp_eq,
        PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hsumR : (∑ z, (pR z).toReal * Real.logb 2 ((pR z).toReal / (qR z).toReal)) =
        ∑ r : BlockTuple G.init.randLen,
          (Fintype.card (BlockTuple G.init.randLen) : ℝ)⁻¹ *
            (sampleKLDiv pR qR (embR r)).toReal := by
      have hfilt : (∑ z, (pR z).toReal * Real.logb 2 ((pR z).toReal / (qR z).toReal)) =
          ∑ z ∈ Finset.univ.map embR,
            (pR z).toReal * Real.logb 2 ((pR z).toReal / (qR z).toReal) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
        have hnot : z ∉ pR.support := fun hm => by
          rw [hpR_eq] at hm
          obtain ⟨rFlat, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
          have hEq : embR (eL.symm rFlat) = (some rFlat, G.toTwoBlockGen.evalInst rFlat) := by
            change (some (eL (eL.symm rFlat)),
              flattenBlockEquiv (initLen ℓ) (G.init.eval (eL.symm rFlat))) = _
            rw [← OnlineBlockGen.evalInst_toTwoBlockGen]
            exact Prod.ext (congrArg some (eL.apply_symm_apply rFlat))
              (congrArg G.toTwoBlockGen.evalInst (eL.apply_symm_apply rFlat))
          exact hz (Finset.mem_map.mpr ⟨eL.symm rFlat, Finset.mem_univ _, hEq⟩)
        simp [(PMF.apply_eq_zero_iff pR z).mpr hnot]
      rw [hfilt, Finset.sum_map]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hmem : embR r ∈ pR.support := by
        change (some (eL r), flattenBlockEquiv (initLen ℓ) (G.init.eval r)) ∈ pR.support
        rw [← OnlineBlockGen.evalInst_toTwoBlockGen, hpR_eq]
        exact (PMF.mem_support_map_iff _ _ _).mpr ⟨eL r, mem_support_uniformOfFintype _, rfl⟩
      rw [sampleKLDiv_of_mem_support hmem (hsubR hmem), EReal.toReal_coe]
      congr 1
      have hinj2 : Function.Injective (fun rFlat : BitString G.toTwoBlockGen.randLen =>
          (some rFlat, G.toTwoBlockGen.evalInst rFlat)) := fun _ _ h =>
        Option.some.inj (Prod.mk.inj h).1
      have hp_eq : pR (embR r) =
          PMF.uniformOfFintype (BitString G.toTwoBlockGen.randLen) (eL r) := by
        change pR (some (eL r), flattenBlockEquiv (initLen ℓ) (G.init.eval r)) = _
        rw [← OnlineBlockGen.evalInst_toTwoBlockGen, hpR_eq]
        exact Cslib.Probability.PMF.map_apply_of_injective
          (PMF.uniformOfFintype (BitString G.toTwoBlockGen.randLen)) hinj2 (eL r)
      rw [hp_eq, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        Fintype.card_congr eL]
    rw [hsumL, hsumR]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [show embL r = fun i => (some (r i), G.init.eval r i) from rfl,
      show embR r = (some (eL r), flattenBlockEquiv (initLen ℓ) (G.init.eval r)) from rfl, hL_eq r]
  · have hsubR : ¬ pR.support ⊆ qR.support := fun h => hsub (hsupp_iff.mpr h)
    have htopL : klDivBits pL qL = ⊤ :=
      Classical.not_not.mp fun h => hsub (klDivBits_ne_top_iff.mp h)
    have htopR : klDivBits pR qR = ⊤ :=
      Classical.not_not.mp fun h => hsubR (klDivBits_ne_top_iff.mp h)
    rw [htopL, htopR]

/-- **Theorem 4.3** (`thm:hire-nb-hire`, `sections/ie.tex:86-99`, witness-repaired):
hardness $(t, \Delta)$ in relative entropy (resp. $\delta$-min relative entropy) of a search
problem $(\Pi, Y)$ implies next-block hardness $(t, \Delta)$ in relative entropy (resp.
$\delta$-min relative entropy) for $(Y_1, \dots, Y_m)$ with witness block. -/
theorem thm_hire_nb_hire {m : ℕ} {ℓ : Fin (m + 1) → ℕ}
    (rel : BitString (prefixSum (initLen ℓ) m le_rfl) → BitString (ℓ (Fin.last m)) → Prop)
    (Y : PMF (BlockTuple (initLen ℓ)))
    (hsupp : ∀ y ∈ (Y.map (flattenBlockEquiv (initLen ℓ))).support, ∃ w, rel y w)
    {t : ℕ} {δ Δ : ℝ} :
    let P : SearchProblem (prefixSum (initLen ℓ) m le_rfl) (ℓ (Fin.last m)) :=
      ⟨rel, Y.map (flattenBlockEquiv (initLen ℓ)), hsupp⟩
    (HasKLHardness P t Δ → HasNextBlockKLHardness rel Y t Δ) ∧
    (HasKLHardnessStrict P t Δ → HasNextBlockKLHardnessStrict rel Y t Δ) ∧
    (HasMinKLHardnessStrict P t δ Δ → HasNextBlockMinKLHardnessStrict rel Y t δ Δ) := by
  intro P
  refine ⟨fun hKL G hGsupp hGcost S hScost => ?_,
    fun hKL G hGsupp hGcost S hScost => ?_,
    fun hMin G hGsupp hGcost S hScost => ?_⟩
  · rw [← klDivBits_multiblock_chain_rule, klDivBits_onlineSim_eq_twoBlock]
    exact hKL G.toTwoBlockGen hGsupp (G.cost_toTwoBlockGen_le.trans hGcost) S.flatCircuit hScost
  · rw [← klDivBits_multiblock_chain_rule, klDivBits_onlineSim_eq_twoBlock]
    exact hKL G.toTwoBlockGen hGsupp (G.cost_toTwoBlockGen_le.trans hGcost) S.flatCircuit hScost
  · classical
    have hlt := hMin G.toTwoBlockGen hGsupp (G.cost_toTwoBlockGen_le.trans hGcost) S.flatCircuit
      hScost
    rw [lt_minKLDiv_iff] at hlt
    let eL : BlockTuple G.init.randLen ≃ BitString G.toTwoBlockGen.randLen :=
      flattenBlockEquiv G.init.randLen
    have heq_prob :
        ((PMF.uniformOfFintype (BlockTuple G.init.randLen)).toOuterMeasure
          { r | (∑ i : Fin m,
              condSampleKLDiv (blockStepPMF (OnlineSimulator.genBlockOptPMF G.init) i)
                (blockStepPMF (OnlineSimulator.simBlockOptPMF Y S) i)
                (depTake (Nat.le_of_succ_le i.2) (fun j => (some (r j), G.init.eval r j)))
                (some (r i), G.init.eval r i)) ≤ (Δ : EReal) }).toReal =
        (G.toTwoBlockGen.randInstOptPMF.toOuterMeasure
          { z | sampleKLDiv G.toTwoBlockGen.randInstOptPMF
            (simInstPMF P.instDist S.flatCircuit.evalOptPMF) z ≤ (Δ : EReal) }).toReal := by
      rw [toOuterMeasure_toReal_eq_sum_ite, toOuterMeasure_toReal_eq_sum_ite]
      let embR : BlockTuple G.init.randLen ↪
          Option (BitString G.toTwoBlockGen.randLen) ×
            BitString (prefixSum (initLen ℓ) m le_rfl) :=
        ⟨fun r => (some (eL r), flattenBlockEquiv (initLen ℓ) (G.init.eval r)),
          fun _ _ h => eL.injective (Option.some.inj (Prod.mk.inj h).1)⟩
      symm
      calc ∑ z, (G.toTwoBlockGen.randInstOptPMF z).toReal *
            (if sampleKLDiv G.toTwoBlockGen.randInstOptPMF
                (simInstPMF P.instDist S.flatCircuit.evalOptPMF) z ≤ (Δ : EReal) then (1 : ℝ)
             else 0)
          = ∑ z ∈ Finset.univ.map embR, (G.toTwoBlockGen.randInstOptPMF z).toReal *
              (if sampleKLDiv G.toTwoBlockGen.randInstOptPMF
                  (simInstPMF P.instDist S.flatCircuit.evalOptPMF) z ≤ (Δ : EReal) then (1 : ℝ)
               else 0) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
            have hnot : z ∉ G.toTwoBlockGen.randInstOptPMF.support := fun hm => by
              have hEqR : G.toTwoBlockGen.randInstOptPMF =
                  (PMF.uniformOfFintype (BitString G.toTwoBlockGen.randLen)).map
                    fun rFlat => (some rFlat, G.toTwoBlockGen.evalInst rFlat) := by
                rw [TwoBlockGen.randInstOptPMF_eq, TwoBlockGen.randInstPMF_eq, PMF.map_comp]; rfl
              rw [hEqR] at hm
              obtain ⟨rFlat, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
              have hEq : embR (eL.symm rFlat) = (some rFlat, G.toTwoBlockGen.evalInst rFlat) := by
                change (some (eL (eL.symm rFlat)),
                  flattenBlockEquiv (initLen ℓ) (G.init.eval (eL.symm rFlat))) = _
                rw [← OnlineBlockGen.evalInst_toTwoBlockGen]
                exact Prod.ext (congrArg some (eL.apply_symm_apply rFlat))
                  (congrArg G.toTwoBlockGen.evalInst (eL.apply_symm_apply rFlat))
              exact hz (Finset.mem_map.mpr ⟨eL.symm rFlat, Finset.mem_univ _, hEq⟩)
            simp [(PMF.apply_eq_zero_iff _ z).mpr hnot]
        _ = ∑ r : BlockTuple G.init.randLen,
              ((PMF.uniformOfFintype (BlockTuple G.init.randLen)) r).toReal *
                (if (∑ i : Fin m,
                    condSampleKLDiv (blockStepPMF (OnlineSimulator.genBlockOptPMF G.init) i)
                      (blockStepPMF (OnlineSimulator.simBlockOptPMF Y S) i)
                      (depTake (Nat.le_of_succ_le i.2) (fun j => (some (r j), G.init.eval r j)))
                      (some (r i), G.init.eval r i)) ≤ (Δ : EReal) then (1 : ℝ) else 0) := by
            rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun r _ => ?_
            have hmemL : (fun i => (some (r i), G.init.eval r i)) ∈
                (OnlineSimulator.genBlockOptPMF G.init).support :=
              (PMF.mem_support_map_iff _ _ _).mpr ⟨r, mem_support_uniformOfFintype r, rfl⟩
            have hchain := sampleKLDiv_multiblock_chain_rule
              (OnlineSimulator.genBlockOptPMF G.init) (OnlineSimulator.simBlockOptPMF Y S) hmemL
            have hflat := sampleKLDiv_onlineSim_eq_flat Y G.init S r
            have hEqR : G.toTwoBlockGen.randInstOptPMF =
                (PMF.uniformOfFintype (BitString G.toTwoBlockGen.randLen)).map
                  fun rFlat => (some rFlat, G.toTwoBlockGen.evalInst rFlat) := by
              rw [TwoBlockGen.randInstOptPMF_eq, TwoBlockGen.randInstPMF_eq, PMF.map_comp]; rfl
            have hskl : sampleKLDiv G.toTwoBlockGen.randInstOptPMF
                (simInstPMF P.instDist S.flatCircuit.evalOptPMF) (embR r) =
                ∑ i : Fin m,
                  condSampleKLDiv (blockStepPMF (OnlineSimulator.genBlockOptPMF G.init) i)
                    (blockStepPMF (OnlineSimulator.simBlockOptPMF Y S) i)
                    (depTake (Nat.le_of_succ_le i.2) (fun j => (some (r j), G.init.eval r j)))
                    (some (r i), G.init.eval r i) := by
              rw [← hchain, hEqR]
              exact hflat.symm
            have hmass : (G.toTwoBlockGen.randInstOptPMF (embR r)).toReal =
                ((PMF.uniformOfFintype (BlockTuple G.init.randLen)) r).toReal := by
              have hinj2 : Function.Injective (fun rFlat : BitString G.toTwoBlockGen.randLen =>
                  (some rFlat, G.toTwoBlockGen.evalInst rFlat)) := fun _ _ h =>
                Option.some.inj (Prod.mk.inj h).1
              have hp_eq : G.toTwoBlockGen.randInstOptPMF (embR r) =
                  PMF.uniformOfFintype (BitString G.toTwoBlockGen.randLen) (eL r) := by
                change G.toTwoBlockGen.randInstOptPMF
                  (some (eL r), flattenBlockEquiv (initLen ℓ) (G.init.eval r)) = _
                rw [← OnlineBlockGen.evalInst_toTwoBlockGen, hEqR]
                exact Cslib.Probability.PMF.map_apply_of_injective
                  (PMF.uniformOfFintype (BitString G.toTwoBlockGen.randLen)) hinj2 (eL r)
              rw [hp_eq, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
                Fintype.card_congr eL]
            rw [hskl, hmass]
    rwa [heq_prob]

/-- **Non-vacuous counterexample to literal Theorem 4.3 (`thm:hire-nb-hire`) without witness
block**: on $Y \sim U(\{0, 1\}^2)$ ($m = 1$, $\ell_0 = 2$) with relation
$\Pi(y, w) \iff w_0 = \mathsf{true}$ and cost bound $t = 6$, there exists a cost-$\le 6$
two-block generator supported on $\Pi$ (so `HasKLHardnessStrict` is non-vacuous),
`HasKLHardnessStrict P 6 (1 / 2)` holds (because any two-block generator supported on $\Pi$ of cost
$\le 6$ has `randLen ≤ 1`), yet literal `HasNextBlockKLHardnessLiteral Y 6 (1 / 2)` fails via
the 0-gate identity online generator and 1-gate identity simulator. -/
theorem thm_hire_nb_hire_literal_counterexample :
    let ℓ : Fin 1 → ℕ := fun _ => 2
    let Y : PMF (BlockTuple ℓ) := PMF.uniformOfFintype (BlockTuple ℓ)
    let rel : BitString 2 → BitString 1 → Prop := fun _ w => w 0 = true
    let P : SearchProblem 2 1 := ⟨rel, Y.map (flattenBlockEquiv ℓ),
      fun _ _ => ⟨fun _ => true, rfl⟩⟩
    (∃ G : TwoBlockGen 2 1, G.SupportedOn P.rel ∧ G.cost ≤ 6) ∧
      HasKLHardnessStrict P 6 (1 / 2) ∧
      ¬ HasNextBlockKLHardnessLiteral Y 6 (1 / 2) := by
  classical
  intro ℓ Y rel P
  obtain ⟨c0, hc0, hsz0⟩ := (Synthesis.const (n := 0) false).exists_circuit
  obtain ⟨c1, hc1, hsz1⟩ := (Synthesis.const (n := 0) true).exists_circuit
  have hNonVac : ∃ G : TwoBlockGen 2 1, G.SupportedOn P.rel ∧ G.cost ≤ 6 := by
    let c00 : Circuit Boolean.signature 0 2 := c0.comapOutputs (fun _ => 0)
    have hc00_sz : c00.size = c0.size := rfl
    refine ⟨TwoBlockGen.ofPair c00 c1, ?_, ?_⟩
    · intro (r : BitString 0) w hw
      rw [TwoBlockGen.evalWitPMF_ofPair, PMF.mem_support_pure_iff] at hw
      subst hw
      simpa [P, rel] using congrFun (hc1 r) 0
    · rw [TwoBlockGen.cost_ofPair, hc00_sz]
      omega
  refine ⟨hNonVac, ?_, ?_⟩
  · intro G hGsupp hGcost S _
    have hrand_le : G.randLen ≤ 1 := by
      by_contra hge
      push Not at hge
      have hsz_wit : G.witCircuit.circuit.size = 0 := by
        rw [TwoBlockGen.cost_eq, RandCircuit.cost_eq] at hGcost; omega
      have hzero_out : ∀ (x : BitString (G.randLen + G.witCircuit.randLen)),
          (∀ i, x i = false) → G.witCircuit.circuit.eval interpretation x 0 = false := by
        intro x hx
        change G.witCircuit.circuit.program.trace interpretation x
          (G.witCircuit.circuit.outputs 0) = false
        cases hw : G.witCircuit.circuit.outputs 0 with
        | input i => exact hx i
        | gate g =>
          exfalso
          have hg := g.isLt
          omega
      have hmem : (G.witCircuit.circuit.eval interpretation (fun _ => false)) ∈
          (G.evalWitPMF (fun _ => false)).support := by
        rw [TwoBlockGen.evalWitPMF_eq, RandCircuit.evalPMF_eq]
        exact (PMF.mem_support_map_iff _ _ _).mpr ⟨fun _ => false, mem_support_uniformOfFintype _,
          by congr 1; funext i; induction i using Fin.addCases <;> simp⟩
      have hrel := hGsupp (fun _ => false) _ hmem
      have hfalse := hzero_out (fun _ => false) (fun _ => rfl)
      change G.witCircuit.circuit.eval interpretation (fun _ => false) 0 = true at hrel
      rw [hfalse] at hrel
      exact Bool.false_ne_true hrel
    have hcard_le : Fintype.card (BitString G.randLen) ≤ 2 := by
      change Fintype.card (Fin G.randLen → Bool) ≤ 2
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact Nat.pow_le_pow_right (by norm_num) hrand_le
    have hE : (∑ z : Option (BitString G.randLen) × BitString 2,
        (G.randInstOptPMF z).toReal *
          (if sampleKLDiv G.randInstOptPMF (simInstPMF P.instDist S.evalOptPMF) z = ⊤ then (0 : ℝ)
           else (2 : ℝ) ^ (-(sampleKLDiv G.randInstOptPMF
             (simInstPMF P.instDist S.evalOptPMF) z).toReal))) ≤ (1 / 2 : ℝ) := by
      let emb : BitString G.randLen ↪ Option (BitString G.randLen) × BitString 2 :=
        ⟨fun r => (some r, G.evalInst r), fun _ _ h => Option.some.inj (Prod.mk.inj h).1⟩
      have hP_unif : P.instDist = PMF.uniformOfFintype (BitString 2) :=
        uniformOfFintype_map_equiv (flattenBlockEquiv ℓ)
      have hstep1 :
          (∑ z, (G.randInstOptPMF z).toReal *
            (if sampleKLDiv G.randInstOptPMF (simInstPMF P.instDist S.evalOptPMF) z = ⊤
             then (0 : ℝ)
             else (2 : ℝ) ^ (-(sampleKLDiv G.randInstOptPMF
               (simInstPMF P.instDist S.evalOptPMF) z).toReal))) =
          ∑ r : BitString G.randLen,
            (simInstPMF P.instDist S.evalOptPMF (some r, G.evalInst r)).toReal := by
        have h1 : ∀ z, (G.randInstOptPMF z).toReal *
            (if sampleKLDiv G.randInstOptPMF (simInstPMF P.instDist S.evalOptPMF) z = ⊤
             then (0 : ℝ)
             else (2 : ℝ) ^ (-(sampleKLDiv G.randInstOptPMF
               (simInstPMF P.instDist S.evalOptPMF) z).toReal)) =
            if z ∈ G.randInstOptPMF.support then
              (simInstPMF P.instDist S.evalOptPMF z).toReal else 0 := by
          intro z
          by_cases hz : z ∈ G.randInstOptPMF.support
          · simp only [hz, ↓reduceIte]
            rw [rpow_neg_sampleKLDiv_eq_div hz]
            have hp_ne : (G.randInstOptPMF z).toReal ≠ 0 := by
              ennreal_to_real using (PMF.mem_support_iff _ _).mp hz
            exact mul_div_cancel₀ _ hp_ne
          · simp [(PMF.apply_eq_zero_iff _ _).mpr hz, hz]
        simp_rw [h1, ← Finset.sum_filter]
        have hset : Finset.univ.filter (· ∈ G.randInstOptPMF.support) = Finset.univ.map emb := by
          ext z
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb,
            TwoBlockGen.randInstOptPMF_eq, TwoBlockGen.randInstPMF_eq, PMF.map_comp,
            PMF.mem_support_map_iff, PMF.mem_support_uniformOfFintype]
          exact ⟨fun ⟨r, hr⟩ => ⟨r, hr⟩, fun ⟨r, hr⟩ => ⟨r, hr⟩⟩
        rw [hset, Finset.sum_map]
        rfl
      rw [hstep1]
      calc ∑ r : BitString G.randLen,
            (simInstPMF P.instDist S.evalOptPMF (some r, G.evalInst r)).toReal
          ≤ ∑ _r : BitString G.randLen, (1 / 4 : ℝ) := by
            refine Finset.sum_le_sum fun r _ => ?_
            have hmass : (simInstPMF P.instDist S.evalOptPMF (some r, G.evalInst r)).toReal =
                (P.instDist (G.evalInst r)).toReal *
                  (S.evalOptPMF (G.evalInst r) (some r)).toReal := by
              rw [simInstPMF_eq, PMF.bind_apply, tsum_fintype, Finset.sum_eq_single (G.evalInst r)]
              · rw [Cslib.Probability.PMF.map_apply_of_injective _
                  (fun _ _ h => (Prod.mk.inj h).1), ENNReal.toReal_mul]
              · intro y _ hy
                have h0 : ((S.evalOptPMF y).map fun o => (o, y)) (some r, G.evalInst r) = 0 := by
                  rw [PMF.map_apply, tsum_fintype]
                  exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hy]
                rw [h0, mul_zero]
              · simp
            rw [hmass, hP_unif, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
              ENNReal.toReal_natCast]
            have hcard4 : (Fintype.card (BitString 2) : ℝ) = 4 := by
              change (Fintype.card (Fin 2 → Bool) : ℝ) = 4; simp
            rw [hcard4]
            have hle1 := toReal_apply_le_one (S.evalOptPMF (G.evalInst r)) (some r)
            linarith
        _ = (Fintype.card (BitString G.randLen) : ℝ) * (1 / 4 : ℝ) := by simp [Finset.sum_const]
        _ ≤ (2 : ℝ) * (1 / 4 : ℝ) := by
            have h2 : (Fintype.card (BitString G.randLen) : ℝ) ≤ 2 := by exact_mod_cast hcard_le
            linarith
        _ = 1 / 2 := by norm_num
    by_contra hle
    push Not at hle
    have hne_top : klDivBits G.randInstOptPMF (simInstPMF P.instDist S.evalOptPMF) ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) hle
    have hsub := klDivBits_ne_top_iff.mp hne_top
    rw [klDivBits_eq_sum hsub, EReal.coe_le_coe_iff] at hle
    have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => (2 : ℝ) ^ (-x)) := by
      have heq : (fun x : ℝ => (2 : ℝ) ^ (-x)) = fun x => Real.exp ((-Real.log 2) * x) := by
        funext x; rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]; ring_nf
      rw [heq]
      exact ⟨convex_univ, fun x _ y _ a b ha hb hab => by
        simpa only [smul_eq_mul, mul_add, mul_left_comm] using
          convexOn_exp.2 (Set.mem_univ ((-Real.log 2) * x))
            (Set.mem_univ ((-Real.log 2) * y)) ha hb hab⟩
    have hj := hconv.map_sum_le (t := Finset.univ)
      (w := fun z => (G.randInstOptPMF z).toReal)
      (p := fun z => (sampleKLDiv G.randInstOptPMF (simInstPMF P.instDist S.evalOptPMF) z).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (sum_toReal _) (fun _ _ => Set.mem_univ _)
    have hsum_eq : (∑ z, (G.randInstOptPMF z).toReal *
        (sampleKLDiv G.randInstOptPMF (simInstPMF P.instDist S.evalOptPMF) z).toReal) =
        ∑ z, (G.randInstOptPMF z).toReal * Real.logb 2
          ((G.randInstOptPMF z).toReal / (simInstPMF P.instDist S.evalOptPMF z).toReal) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : z ∈ G.randInstOptPMF.support
      · rw [sampleKLDiv_of_mem_support hz (hsub hz), EReal.toReal_coe]
      · simp [(PMF.apply_eq_zero_iff _ _).mpr hz]
    have hrhs_eq : (∑ z, (G.randInstOptPMF z).toReal *
        (2 : ℝ) ^ (-(sampleKLDiv G.randInstOptPMF
          (simInstPMF P.instDist S.evalOptPMF) z).toReal)) =
        ∑ z, (G.randInstOptPMF z).toReal *
          (if sampleKLDiv G.randInstOptPMF (simInstPMF P.instDist S.evalOptPMF) z = ⊤ then 0
           else (2 : ℝ) ^ (-(sampleKLDiv G.randInstOptPMF
             (simInstPMF P.instDist S.evalOptPMF) z).toReal)) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : z ∈ G.randInstOptPMF.support
      · rw [sampleKLDiv_of_mem_support hz (hsub hz)]; simp [EReal.coe_ne_top]
      · simp [(PMF.apply_eq_zero_iff _ _).mpr hz]
    have hpow : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 :=
      calc (2 : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ (2 : ℝ) ^ (-(∑ z, (G.randInstOptPMF z).toReal *
              (sampleKLDiv G.randInstOptPMF (simInstPMF P.instDist S.evalOptPMF) z).toReal)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ ≤ _ := by simpa only [smul_eq_mul] using hj
        _ = _ := hrhs_eq
        _ ≤ 1 / 2 := hE
    have hgt : (1 / 2 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have h := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
        (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
      simpa [Real.rpow_neg_one] using h
    linarith
  · intro hlit
    let G_on : OnlineBlockGen 1 ℓ :=
      { randLen := fun _ => 2
        blockCircuit := fun i =>
          (Circuit.id Boolean.signature 2).mapInputs
            (Fin.cast (by have hi : i = 0 := Subsingleton.elim i 0; subst hi; rfl)) }
    have hcId_sz : (Circuit.id Boolean.signature 2).size = 0 := rfl
    have hGcost : G_on.cost ≤ 6 := by
      rw [OnlineBlockGen.cost_eq]
      simp [G_on, ℓ, Circuit.mapInputs_size]
    obtain ⟨cTrue, hcTrue, hszTrue⟩ := (Synthesis.const (n := 2) true).exists_circuit
    let cS : Circuit Boolean.signature 2 (1 + 2) :=
      cTrue.append (Circuit.id Boolean.signature 2)
    let S_flat : RandOptCircuit 2 2 := RandCircuit.ofCircuit cS
    have hGev : ∀ r : BlockTuple G_on.randLen, G_on.eval r = r := fun r => by
      funext i b
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      rw [OnlineBlockGen.eval_apply, OnlineBlockGen.evalBlock_eq]
      simp only [G_on, Circuit.eval_mapInputs]
      change (Circuit.wiring Boolean.signature id).eval interpretation
        (fun j => flattenPrefixEquiv (fun _ : Fin 1 => 2) 1 le_rfl (takePrefix 1 le_rfl r)
          (Fin.cast _ j)) b = r 0 b
      rw [Circuit.eval_wiring, Function.comp_id, flattenPrefixEquiv_succ_apply]
      have harg : (Fin.cast (show 2 = prefixSum (fun _ : Fin 1 => 2) 0 (Nat.zero_le 1) + 2 from rfl)
          b) = Fin.natAdd (prefixSum (fun _ : Fin 1 => 2) 0 (Nat.zero_le 1)) b :=
        Fin.ext (by simp [prefixSum_zero])
      change Fin.append _ _ (Fin.cast _ b) = _
      rw [harg, Fin.append_right]
      rfl
    let S_on : OnlineSimulator G_on :=
      { stepKernel := fun _ _ yi => PMF.pure (some yi)
        consistent := fun i rPrev yi ri h => by
          rw [PMF.mem_support_pure_iff] at h
          have hri : ri = yi := Option.some.inj h
          subst ri
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi
          funext b
          rw [OnlineBlockGen.evalBlockStep_eq, OnlineBlockGen.evalBlock_eq]
          simp only [G_on, Circuit.eval_mapInputs]
          change (Circuit.wiring Boolean.signature id).eval interpretation
            (fun j => flattenPrefixEquiv (fun _ : Fin 1 => 2) 1 le_rfl
              (prefixSnoc le_rfl rPrev yi) (Fin.cast _ j)) b = yi b
          rw [Circuit.eval_wiring, Function.comp_id, flattenPrefixEquiv_succ_apply]
          have hlast : prefixLast le_rfl (prefixSnoc le_rfl rPrev yi) = yi :=
            prefixLast_prefixSnoc le_rfl rPrev yi
          have harg : (Fin.cast (show 2 = prefixSum (fun _ : Fin 1 => 2) 0 (Nat.zero_le 1) + 2
              from rfl) b) = Fin.natAdd (prefixSum (fun _ : Fin 1 => 2) 0 (Nat.zero_le 1)) b :=
            Fin.ext (by simp [prefixSum_zero])
          change Fin.append _ _ (Fin.cast _ b) = _
          rw [harg, Fin.append_right, hlast]
        flatCircuit := S_flat
        realizes := fun y => by
          let x : BitString 2 := flattenBlockEquiv ℓ y
          have hOf : (RandCircuit.ofCircuit cS).evalPMF x =
              PMF.pure (cS.eval interpretation x) :=
            RandCircuit.evalPMF_ofCircuit cS x
          change PMF.map decodeOpt ((RandCircuit.ofCircuit cS).evalPMF x) = _
          rw [hOf, PMF.pure_map]
          have hdec : decodeOpt (cS.eval interpretation x) = some x := by
            dsimp only [cS]
            rw [Circuit.eval_append]
            have hTrue0 : cTrue.eval interpretation x 0 = true := by
              simpa using congrFun (hcTrue x) 0
            exact decodeOpt_append_true _ hTrue0 _
          rw [hdec]
          simp only [onlineSimPrefixPMF, PMF.pure_bind, PMF.pure_map, Option.map_some]
          rfl }
    have hScost : S_on.cost ≤ 6 := by
      change S_flat.cost ≤ 6
      simp only [S_flat, cS, RandCircuit.cost_ofCircuit, Circuit.size_append, hcId_sz]
      omega
    have hkl := hlit G_on hGcost S_on hScost
    rw [← klDivBits_multiblock_chain_rule] at hkl
    have hsame : OnlineSimulator.simBlockOptPMF Y S_on = OnlineSimulator.genBlockOptPMF G_on := by
      have hSloop : ∀ y : BlockTuple ℓ,
          onlineSimOptLoop G_on S_on.stepKernel y 1 le_rfl = PMF.pure (fun i => some (y i)) := by
        intro y
        rw [onlineSimOptLoop, onlineSimOptLoop, PMF.pure_bind]
        split_ifs with hall
        · dsimp only [S_on]
          rw [PMF.pure_map]
          congr 1; funext i
          have hi : i = Fin.last 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
          subst hi
          exact Fin.lastCases_last
        · exfalso
          exact hall fun j => j.elim0
      have hEq : OnlineSimulator.simBlockOptPMF Y S_on =
          (PMF.uniformOfFintype (BlockTuple G_on.randLen)).map fun y i => (some (y i), y i) := by
        unfold OnlineSimulator.simBlockOptPMF
        simp only [hSloop, PMF.pure_map, Y]
        exact PMF.bind_pure_comp _ _
      rw [hEq, OnlineSimulator.genBlockOptPMF]
      congr 1; funext r i
      rw [hGev r]
    rw [hsame, klDivBits_self] at hkl
    have hkl' : ((1 / 2 : ℝ) : EReal) < ((0 : ℝ) : EReal) := hkl
    rw [EReal.coe_lt_coe_iff] at hkl'
    norm_num at hkl'

end Papers.arxiv_1902_11202

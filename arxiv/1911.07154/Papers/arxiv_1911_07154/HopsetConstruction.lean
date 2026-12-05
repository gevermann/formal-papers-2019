module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasamin Nazari, "Sparse Hopsets in
   Congested Clique", arXiv:1911.07154, https://arxiv.org/abs/1911.07154. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_07154.HopsetProtocols

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Congested Clique Sparse Hopset Construction (Algorithm 1, `thm:main`, `cor:mssp`)

This module composes the Congested Clique sub-protocols of `HopsetProtocols.lean` into Algorithm 1
and proves Theorem `thm:main` (`main.tex:86-88, 249-296`) and Corollary `cor:mssp`
(`main.tex:92-94, 297`) from Yasamin Nazari, *Sparse Hopsets in Congested Clique*
(`arXiv:1911.07154`).
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_1911_07154

universe u

/-! ### Sub-Protocol 6: Full Multi-Scale Algorithm 1 Protocol and `sparseHopsetPMF` -/

/-- Per-scale failure exponent `c_s = c + Nat.clog n (2 * (Rmax + 1))` ensuring
`2 * (Rmax + 1) * n^{-c_s} ≤ n^{-c}` for all `n ≥ 2` and `Wmax ≥ 1` (with `c_s = c + 1` whenever
`2 * (Rmax + 1) ≤ n`, e.g. for all polynomial weights). -/
@[expose]
noncomputable def alg1ScaleFailExp (n : ℕ) (Wmax : ℝ) (c : ℕ) : ℕ :=
  c + Nat.clog n (2 * (alg1ScaleCount n Wmax + 1))

/-- Exact per-scale LDD radius cap `M` used at every scale of Algorithm 1. -/
@[expose]
noncomputable def alg1LddM (n k : ℕ) (Wmax ε : ℝ) : ℕ :=
  let ℓ := 2 * alg1HopBound n k Wmax ε + 1
  Nat.ceil (((4 * ℓ + 1 : ℕ) : ℝ) * (Real.log (n : ℝ) + 3))

/-- Exact per-scale LDD repetition count `T` used at every scale of Algorithm 1. -/
@[expose]
noncomputable def alg1LddT (n : ℕ) (Wmax : ℝ) (c : ℕ) : ℕ :=
  Nat.ceil (4 * ((alg1ScaleFailExp n Wmax c + 1 : ℕ) : ℝ) * Real.log (n : ℝ))

/-- Exact per-scale MSSP batch factor `C_mssp = msspBatchFactor n c_s + 3 * T`. -/
@[expose]
noncomputable def alg1MsspC (n : ℕ) (Wmax : ℝ) (c : ℕ) : ℕ :=
  msspBatchFactor n (alg1ScaleFailExp n Wmax c : ℝ) + 3 * alg1LddT n Wmax c

/-- Exact per-scale MSSP hopbound `h_mssp = msspHopBound n (16 * n * Wmax) (ε' / 4)`. -/
@[expose]
noncomputable def alg1MsspH (n : ℕ) (Wmax ε : ℝ) : ℕ :=
  msspHopBound n (alg1AugWmax n Wmax) (alg1EpsPrime n Wmax ε / 4)

/-- Exact round complexity of one scale of Algorithm 1 (`scaleStepProto`). -/
@[expose]
noncomputable def alg1ScaleRounds (n k : ℕ) (Wmax ε : ℝ) (c : ℕ) : ℕ :=
  let β := alg1HopBound n k Wmax ε
  let M := alg1LddM n k Wmax ε
  let T := alg1LddT n Wmax c
  let C := alg1MsspC n Wmax c
  let h := alg1MsspH n Wmax ε
  T * M + T + T * 2726 + ((3 * T) * (32 + 13 * (2 * β + 1)) + 1) + (msspRounds n C h + 1)

/-- Exact total round complexity `(alg1ScaleCount n Wmax + 1) * alg1ScaleRounds n k Wmax ε c` of
Algorithm 1 (`sparseHopsetCliqueProto`). -/
@[expose]
noncomputable def sparseHopsetRounds (n k : ℕ) (Wmax ε : ℝ) (c : ℕ) : ℕ :=
  (alg1ScaleCount n Wmax + 1) * alg1ScaleRounds n k Wmax ε c

/-- Local state passed between consecutive scales of Algorithm 1:
`(scale index κ, current augmented row A_κ u, cumulative hopset row H_cum u,
  per-scale random tape)`. -/
abbrev Alg1State (V : Type u) (S M T : ℕ) :=
  ℕ × (V → ℝ≥0∞) × (V → ℝ≥0∞) × (Fin S → (Fin T → Fin (M + 1)) × Bool)

/-- Single-scale Congested Clique protocol for Algorithm 1 (`main.tex:253-265`): runs
`cliqueMultiRunLDD`, `broadcastOutProto`, `smallClusterAllRunsProto`, `scaleStarProto`, and
`scaleBigCliqueProto`, then merges the scale-`κ` hopset row into both `A` and `H_cum`. -/
noncomputable def alg1ScaleStepProto (V : Type u) [Fintype V] [LinearOrder V]
    (hn2 : 2 ≤ Fintype.card V) (k : ℕ) (Wmax ε : ℝ) (c : ℕ) (hc : 1 ≤ c) :=
  let n := Fintype.card V
  have hn1 : 1 ≤ n := by omega
  let S := alg1ScaleCount n Wmax + 1
  let β := alg1HopBound n k Wmax ε
  let ε' := alg1EpsPrime n Wmax ε
  let M := alg1LddM n k Wmax ε
  let T := alg1LddT n Wmax c
  let C := alg1MsspC n Wmax c
  have hC : 1 ≤ C := by
    have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
    have hcs1 : 1 ≤ alg1ScaleFailExp n Wmax c := by unfold alg1ScaleFailExp; omega
    have hT1 : 1 ≤ T := by
      have hgt : (0 : ℝ) < 4 * ((alg1ScaleFailExp n Wmax c + 1 : ℕ) : ℝ) * Real.log (n : ℝ) := by
        positivity
      exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hgt).ne'
    dsimp only [C, alg1MsspC]; omega
  let h := alg1MsspH n Wmax ε
  let Wcap := alg1AugWmax n Wmax
  let ηFn : ℕ → ℝ := fun κ ↦ (2 * alg1CoverRadius n Wmax ε κ) / ((2 * β + 1 : ℕ) : ℝ)
  let stage1 := carryClique
    (fun (_ : V) (st : Alg1State V S M T) ↦
      let r_κ : Fin T → Fin (M + 1) :=
        if hkS : st.1 < S then (st.2.2.2 ⟨st.1, hkS⟩).1 else fun _ ↦ ⟨0, Nat.zero_lt_succ M⟩
      (st.1, st.2.1, r_κ))
    (cliqueMultiRunLDD V ηFn M T)
    (fun _ st out_u ↦ (st, out_u))
  let stage2 := carryClique
    (fun (_ : V) (st : Alg1State V S M T × (Fin T → V)) ↦ st.2)
    (broadcastOutProto V T)
    (fun _ st out ↦ (st.1, out))
  let stage3 := carryClique
    (fun (_ : V) (st : Alg1State V S M T × (V → Fin T → V)) ↦ (st.1.2.1, st.2))
    (smallClusterAllRunsProto V hn1 T k (ε' / 4) Wcap)
    (fun _ st Hsm ↦ (st.1, st.2, Hsm))
  let stage4 := carryClique
    (fun (_ : V) (st : Alg1State V S M T × (V → Fin T → V) × (V → ℝ≥0∞)) ↦ (st.1.2.1, st.2.1))
    (scaleStarProto V hn1 T (2 * β + 1) Wcap)
    (fun _ st Hst ↦ (st.1, st.2.1, st.2.2, Hst))
  let stage5 := carryClique
    (fun (_ : V) (st : Alg1State V S M T × (V → Fin T → V) × (V → ℝ≥0∞) × (V → ℝ≥0∞)) ↦
      let o_κ : Bool := if hkS : st.1.1 < S then (st.1.2.2.2 ⟨st.1.1, hkS⟩).2 else false
      (st.1.2.1, st.2.1, o_κ))
    (scaleBigCliqueProto V hn1 T C hC h Wcap)
    (fun _ st Hcl ↦
      let Hrow : V → ℝ≥0∞ := fun v ↦ min (st.2.2.1 v) (min (st.2.2.2 v) (Hcl v))
      (st.1.1 + 1, fun v ↦ min (st.1.2.1 v) (Hrow v),
        fun v ↦ min (st.1.2.2.1 v) (Hrow v), st.1.2.2.2))
  seqClique stage1 (T * M) <|
    seqClique stage2 T <|
      seqClique stage3 (T * 2726) <|
        seqClique stage4 ((3 * T) * (32 + 13 * (2 * β + 1)) + 1) <|
          stage5

/-- **Algorithm 1 Congested Clique Protocol (`main.tex:249-266`)**:
Each node `u` inputs ONLY its local adjacency row `adjWeight G w u` and its local random tape
`Fin (Rmax + 1) → (Fin T → Fin (M + 1)) × Bool`. After `sparseHopsetRounds n k Wmax ε c` rounds,
every node `u` outputs its local hopset adjacency row `H_cum u : V → ℝ≥0∞`. -/
noncomputable def sparseHopsetCliqueProto (V : Type u) [Fintype V] [LinearOrder V]
    (hn2 : 2 ≤ Fintype.card V) (k : ℕ) (Wmax ε : ℝ) (c : ℕ) (hc : 1 ≤ c) :=
  let n := Fintype.card V
  let S := alg1ScaleCount n Wmax + 1
  let M := alg1LddM n k Wmax ε
  let T := alg1LddT n Wmax c
  let Rsc := alg1ScaleRounds n k Wmax ε c
  let initWrap := localClique (V := V)
    (fun (u : V) (inp : (V → ℝ≥0∞) × (Fin S → (Fin T → Fin (M + 1)) × Bool)) ↦
      (0, inp.1, botAdj V u, inp.2))
  let body := repeatClique (alg1ScaleStepProto V hn2 k Wmax ε c hc) Rsc
  let outWrap := localClique (V := V)
    (fun (_ : V) (st : Alg1State V S M T) ↦ st.2.2.1)
  seqClique initWrap 0 (seqClique body (S * Rsc) outWrap)

/-- Independent per-scale random distribution over `(Fin T → V → Fin (M + 1)) × (V → Bool)` across
all `alg1ScaleCount n Wmax + 1` scales of Algorithm 1. -/
noncomputable def sparseHopsetPMF (V : Type u) [Fintype V] (hn2 : 2 ≤ Fintype.card V)
    (k : ℕ) (Wmax ε : ℝ) (c : ℕ) (hc : 1 ≤ c) :
    PMF (Fin (alg1ScaleCount (Fintype.card V) Wmax + 1) →
      (Fin (alg1LddT (Fintype.card V) Wmax c) → V → Fin (alg1LddM (Fintype.card V) k Wmax ε + 1)) ×
      (V → Bool)) :=
  let n := Fintype.card V
  let ℓ := 2 * alg1HopBound n k Wmax ε + 1
  let α : ℝ := 1 / ((4 * ℓ + 1 : ℕ) : ℝ)
  have hα : 0 < α := by positivity
  let M := alg1LddM n k Wmax ε
  let T := alg1LddT n Wmax c
  have hcs : (1 : ℝ) ≤ (alg1ScaleFailExp n Wmax c : ℝ) := by
    unfold alg1ScaleFailExp; exact_mod_cast (show 1 ≤ c + _ by omega)
  seqPMF (prodPMF (multiRunMPXPMF V α hα M T) (msspHittingPMF V hn2 _ hcs))
    (alg1ScaleCount n Wmax + 1)

/-! ### Theorem `thm:main` (`main.tex:86-88, 249-296`) -/

private theorem pmf_toOuterMeasure_toReal_add_compl {α : Type*} (p : PMF α) (S : Set α) :
    (p.toOuterMeasure S).toReal + (p.toOuterMeasure Sᶜ).toReal = 1 := by
  have h := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal p S
  have h1 : p.toOuterMeasure S ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans (le_self_add) h.le)
  have h2 : p.toOuterMeasure Sᶜ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans (le_add_self) h.le)
  rw [← ENNReal.toReal_add h1 h2, h, ENNReal.toReal_one]

private noncomputable def alg1EvalPrefix {α Ω : Type*} (init : α) (step : ℕ → α → Ω → α) :
    ∀ (s : ℕ), (Fin s → Ω) → α
  | 0, _ => init
  | s + 1, ω => step s (alg1EvalPrefix init step s (Fin.init ω)) (ω (Fin.last s))

private def alg1GoodPrefix {α Ω : Type*} (init : α) (step : ℕ → α → Ω → α)
    (StateGood : ℕ → α → Prop) : ∀ (s : ℕ), (Fin s → Ω) → Prop
  | 0, ω => StateGood 0 (alg1EvalPrefix init step 0 ω)
  | s + 1, ω => alg1GoodPrefix init step StateGood s (Fin.init ω) ∧
      StateGood (s + 1) (alg1EvalPrefix init step (s + 1) ω)

private theorem alg1GoodPrefix_prefix {α Ω : Type*} (init : α) (step : ℕ → α → Ω → α)
    (StateGood : ℕ → α → Prop) :
    ∀ {S : ℕ} {ω : Fin S → Ω}, alg1GoodPrefix init step StateGood S ω →
      ∀ (m : ℕ) (hm : m ≤ S),
        alg1GoodPrefix init step StateGood m (fun i ↦ ω ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)
  | 0, ω, h, 0, _ => h
  | S + 1, ω, h, m, hm => by
    by_cases hmS : m ≤ S
    · exact alg1GoodPrefix_prefix init step StateGood h.1 m hmS
    · have hm_eq : m = S + 1 := by omega
      subst hm_eq
      exact h

/-- **Theorem `thm:main` (`main.tex:86-88, 249-296`)**:
On any weighted undirected graph `G = (V, E, w)` (`n = |V| ≥ 2`) with edge weights in `[1, Wmax]`
(`1 ≤ Wmax`), any stretch parameter `0 < ε ≤ 1`, integer trade-off parameter `k ≥ 2`, and failure
exponent `c ≥ 1`, running `sparseHopsetCliqueProto` with local random tapes drawn from
`sparseHopsetPMF` terminates in `sparseHopsetRounds n k Wmax ε c` Congested Clique rounds and with
probability at least `1 - n⁻ᶜ` produces a hopset `(H, wH)` (locally represented as rows `H_cum u`)
satisfying:
1. `IsHopset G w H wH (alg1HopBound n k Wmax ε) ε` (with
   `alg1HopBound = O((log n · log(n · Wmax) / ε) · (log k · log(n · Wmax) / ε)^{log₂(k+1) - 1})`);
2. `edgeCount H ≤ (Rmax + 1) · (7 · T · n^{1 + 1/(2k)} + T · n + 9 · T² · n) = Õ(n^{1 + 1/(2k)})`
   (with the exact `T`-fold cover-overlap factor; see `small_cluster_overlap_counterexample`);
3. `IsUnitLowerBounded H wH` and `∀ u v, graphDist G w u v ≤ graphDist H wH u v`. -/
theorem congested_clique_sparse_hopset {V : Type u} [Fintype V] [LinearOrder V]
    (hn2 : 2 ≤ Fintype.card V) (G : SimpleGraph V) (w : Sym2 V → ℝ) {Wmax : ℝ}
    (hu : IsUnitLowerBounded G w) (hW : 1 ≤ Wmax)
    (hWmax : ∀ ⦃a b : V⦄, G.Adj a b → w s(a, b) ≤ Wmax)
    {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {c : ℕ} (hc : 1 ≤ c) :
    let n := Fintype.card V
    let Rmax := alg1ScaleCount n Wmax
    let T := alg1LddT n Wmax c
    let β := alg1HopBound n k Wmax ε
    let P := sparseHopsetCliqueProto V hn2 k Wmax ε c hc
    let μ := sparseHopsetPMF V hn2 k Wmax ε c hc
    (μ.toOuterMeasure
      { ω |
        let H_cum := P.runClique
          (fun v ↦ (adjWeight G w v, fun s ↦ (fun i ↦ (ω s).1 i v, (ω s).2 v)))
          (sparseHopsetRounds n k Wmax ε c)
        let H := graphOfAdj H_cum
        let wH := weightOfAdj H_cum
        IsHopset G w H wH β ε ∧
        IsUnitLowerBounded H wH ∧
        (edgeCount H : ℝ) ≤ ((Rmax + 1 : ℕ) : ℝ) *
          (7 * (T : ℝ) * (n : ℝ) ^ (1 + 1 / (2 * (k : ℝ))) +
            (T : ℝ) * (n : ℝ) + 9 * (T : ℝ) ^ 2 * (n : ℝ)) }).toReal ≥
      1 - (n : ℝ)⁻¹ ^ c := by
  classical
  intro n Rmax T β P μ
  have hn1 : 1 ≤ n := by omega
  let S := Rmax + 1
  let M := alg1LddM n k Wmax ε
  let ε' := alg1EpsPrime n Wmax ε
  let Wcap := alg1AugWmax n Wmax
  let C_mssp := alg1MsspC n Wmax c
  let h_mssp := alg1MsspH n Wmax ε
  let Rsc := alg1ScaleRounds n k Wmax ε c
  let c_s := alg1ScaleFailExp n Wmax c
  have hcs1 : 1 ≤ c_s := by unfold c_s alg1ScaleFailExp; omega
  have hcsR : (1 : ℝ) ≤ (c_s : ℝ) := by exact_mod_cast hcs1
  have hε'0 : 0 < ε' := alg1EpsPrime_pos n Wmax hε0
  have hε'half : ε' ≤ 1 / 2 := alg1EpsPrime_le_half n Wmax hε1
  have hε'4_0 : 0 < ε' / 4 := by linarith
  have hε'4_1 : ε' / 4 ≤ 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
  have hT_pos : 1 ≤ T := by
    have hgt : (0 : ℝ) < 4 * ((c_s + 1 : ℕ) : ℝ) * Real.log (n : ℝ) := by positivity
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hgt).ne'
  have hC_pos : 1 ≤ C_mssp := by
    dsimp only [C_mssp, alg1MsspC]; omega
  have hRsc_pos : 1 ≤ Rsc := by
    dsimp only [Rsc, alg1ScaleRounds]; omega
  -- Define pure functional single-scale transition matching `alg1ScaleStepProto`!
  let Ω := (Fin T → V → Fin (M + 1)) × (V → Bool)
  let ηFn : ℕ → ℝ := fun κ ↦ (2 * alg1CoverRadius n Wmax ε κ) / ((2 * β + 1 : ℕ) : ℝ)
  let stepGraph : ℕ → (V → V → ℝ≥0∞) × (V → V → ℝ≥0∞) → Ω →
      (V → V → ℝ≥0∞) × (V → V → ℝ≥0∞) := fun κ cur ω_κ ↦
    let A := cur.1
    let Hc := cur.2
    let out := (multiRunLDD (roundedIntWeight (weightOfAdj A) (ηFn κ)) M T).run
      (graphOfAdj A) (fun v i ↦ ω_κ.1 i v) (T * M)
    let est := (msspCliqueProto V hn1 C_mssp hC_pos h_mssp).runClique
      (fun v ↦ (A v, ω_κ.2 v, decide (v ∈ bigCentersOf out)))
      (msspRounds n C_mssp h_mssp)
    let H_κ := scaleHopsetAdj A out est k (2 * β + 1) (ε' / 4) Wcap
    (minAdj A H_κ, minAdj Hc H_κ)
  -- Recursive execution of the first `s` scales on prefix `ω : Fin s → Ω`.
  let evalPrefix : ∀ (s : ℕ), (Fin s → Ω) → (V → V → ℝ≥0∞) × (V → V → ℝ≥0∞) :=
    alg1EvalPrefix (adjWeight G w, botAdj V) stepGraph
  -- Exact recursive invariant on prefix `ω : Fin s → Ω` (retaining `Good` on all shorter
  -- prefixes!).
  let StateGood : ℕ → (V → V → ℝ≥0∞) × (V → V → ℝ≥0∞) → Prop := fun s res ↦
    let A := res.1
    let Hc := res.2
    Alg1ScaleInv G w k Wmax ε s A ∧
    (∀ u v, Hc u v = Hc v u) ∧
    (∀ u, Hc u u = 0) ∧
    (A = minAdj (adjWeight G w) Hc) ∧
    IsUnitLowerBounded (graphOfAdj Hc) (weightOfAdj Hc) ∧
    (∀ u v, graphDist G w u v ≤ graphDist (graphOfAdj Hc) (weightOfAdj Hc) u v) ∧
    (edgeCount (graphOfAdj Hc) : ℝ) ≤ (s : ℝ) *
      (7 * (T : ℝ) * (n : ℝ) ^ (1 + 1 / (2 * (k : ℝ))) +
        (T : ℝ) * (n : ℝ) + 9 * (T : ℝ) ^ 2 * (n : ℝ))
  let Good : ∀ (s : ℕ), (Fin s → Ω) → Prop :=
    alg1GoodPrefix (adjWeight G w, botAdj V) stepGraph StateGood
  have hGood_state : ∀ (s : ℕ) (ω : Fin s → Ω), Good s ω → StateGood s (evalPrefix s ω) := by
    intro s; cases s with
    | zero => intro ω h; exact h
    | succ s => intro ω h; exact h.2
  -- Base case `s = 0`: holds deterministically!
  have hGood0 : Good 0 Fin.elim0 := by
    have hbot_sym : ∀ u v : V, botAdj V u v = botAdj V v u := botAdj_symm V
    have hbot_diag : ∀ u : V, botAdj V u u = 0 := botAdj_self V
    have hbot_empty : graphOfAdj (botAdj V) = ⊥ := graphOfAdj_botAdj V
    have hmin_bot : adjWeight G w = minAdj (adjWeight G w) (botAdj V) :=
      (minAdj_botAdj_right (adjWeight_self G w)).symm
    dsimp only [Good, alg1GoodPrefix, StateGood, evalPrefix, alg1EvalPrefix]
    refine ⟨alg1ScaleInv_zero hn2 hu hW hWmax k ε, hbot_sym, hbot_diag, hmin_bot,
      fun a b h ↦ by rw [hbot_empty] at h; exact h.elim,
      fun u v ↦ ?_, ?_⟩
    · rw [hbot_empty]
      by_cases huv : u = v
      · subst huv; simp
      · have hnotr : ¬ (⊥ : SimpleGraph V).Reachable u v := by
          rintro ⟨p⟩; cases p with | nil => exact huv rfl | cons h _ => exact h.elim
        rw [graphDist_eq_top_of_not_reachable hnotr]
        exact le_top
    · rw [hbot_empty, edgeCount_eq, SimpleGraph.edgeSet_bot, Set.ncard_empty]
      simp
  -- Single-step adaptive failure bound: given `s < S` and `Good s prev`, scale `s` fails with
  -- probability at most `2 * n^{-c_s}`!
  let ℓ := 2 * β + 1
  let α : ℝ := 1 / ((4 * ℓ + 1 : ℕ) : ℝ)
  have hα : 0 < α := by positivity
  let qScale : PMF Ω := prodPMF (multiRunMPXPMF V α hα M T) (msspHittingPMF V hn2 _ hcsR)
  have hGood_step : ∀ (s : ℕ), s < S → ∀ (prev : Fin s → Ω), Good s prev →
      qScale.toOuterMeasure { cur | ¬ Good (s + 1) (Fin.snoc prev cur) } ≤
        ENNReal.ofReal (2 * (n : ℝ)⁻¹ ^ c_s) := by
    intro s hsS prev hprev
    have hs_le_R : s ≤ Rmax := by dsimp only [S] at hsS; omega
    rcases hGood_state s prev hprev with ⟨hinv, hHsym, hHdiag, hAmin, huHc, hHdist, hHsize⟩
    let A := (evalPrefix s prev).1
    let Hc := (evalPrefix s prev).2
    let Gκ := graphOfAdj A
    let wκ := weightOfAdj A
    rcases hinv with ⟨hAsym, hAdiag, hGleA, hwAle, huA, hAmax, hGdist_le, hstretchκ⟩
    have hinv_full : Alg1ScaleInv G w k Wmax ε s A :=
      ⟨hAsym, hAdiag, hGleA, hwAle, huA, hAmax, hGdist_le, hstretchκ⟩
    have hwκ_pos : ∀ ⦃a b : V⦄, Gκ.Adj a b → 0 < wκ s(a, b) := fun _ _ h ↦ by linarith [huA h]
    let W_s := alg1CoverRadius n Wmax ε s
    have hW_s_pos : 0 < W_s := alg1CoverRadius_pos hn2 Wmax hε0 s
    obtain ⟨_, _, hDcov_ub, hcov_prob⟩ := congest_limited_pairwise_cover
      (G := Gκ) (w := wκ) hwκ_pos hn2 (ℓ := ℓ) (by dsimp only [ℓ]; omega) hW_s_pos hcs1
    let Dcov : ℝ := 2 * ηFn s * (M : ℝ)
    have hDcov0 : 0 ≤ Dcov := by dsimp only [Dcov, ηFn]; positivity
    have hDcov_le : Dcov ≤ ε' * (2 : ℝ) ^ s / 16 := by
      have h1 : Dcov ≤ 24 * W_s * (Real.log (n : ℝ) + 3) := hDcov_ub
      have hlog_pos' : 0 < Real.log (n : ℝ) + 3 := by linarith
      have h2 : 24 * W_s * (Real.log (n : ℝ) + 3) = ε' * (2 : ℝ) ^ s / 16 := by
        dsimp only [W_s, ε']; rw [alg1CoverRadius_eq]; field_simp [hlog_pos'.ne']; ring
      linarith
    let BadCov : Set (Fin T → V → Fin (M + 1)) :=
      { rs | ¬ IsLimitedPairwiseCover Gκ wκ ℓ W_s Dcov T
        (clustersOfMultiCenters ((multiRunLDD (roundedIntWeight wκ (ηFn s)) M T).run
          Gκ (fun v i ↦ rs i v) (T * M))) }
    have hBadCov_le : (multiRunMPXPMF V α hα M T).toOuterMeasure BadCov ≤
        ENNReal.ofReal ((n : ℝ)⁻¹ ^ c_s) := by
      have hcompl := pmf_toOuterMeasure_toReal_add_compl
        (multiRunMPXPMF V α hα M T) BadCov
      have hsub : { rs |
          let 𝒞 := clustersOfMultiCenters ((multiRunLDD (roundedIntWeight wκ (ηFn s)) M T).run
            Gκ (fun v i ↦ rs i v) (T * M))
          IsLimitedPairwiseCover Gκ wκ ℓ (2 * W_s) Dcov T 𝒞 ∧
          IsScalePairwiseCover Gκ wκ ℓ W_s (2 * W_s) Dcov T 𝒞 ∧
          IsLimitedPairwiseCover Gκ wκ ℓ W_s Dcov T 𝒞 } ⊆ BadCovᶜ :=
        fun rs hrs hbad ↦ hbad hrs.2.2
      have hge : 1 - (n : ℝ)⁻¹ ^ c_s ≤
          ((multiRunMPXPMF V α hα M T).toOuterMeasure BadCovᶜ).toReal :=
        hcov_prob.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub)
      have htoR : ((multiRunMPXPMF V α hα M T).toOuterMeasure BadCov).toReal ≤ (n : ℝ)⁻¹ ^ c_s :=
        by linarith
      have hne_top : (multiRunMPXPMF V α hα M T).toOuterMeasure BadCov ≠ ⊤ :=
        Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
      rw [← ENNReal.ofReal_toReal hne_top]
      exact ENNReal.ofReal_le_ofReal htoR
    have h2_eq : ENNReal.ofReal (2 * (n : ℝ)⁻¹ ^ c_s) =
        ENNReal.ofReal ((n : ℝ)⁻¹ ^ c_s) + ENNReal.ofReal ((n : ℝ)⁻¹ ^ c_s) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    rw [h2_eq]
    refine (prodPMF_bad_le (multiRunMPXPMF V α hα M T) (msspHittingPMF V hn2 _ hcsR)
        BadCov { cur | ¬ Good (s + 1) (Fin.snoc prev cur) }
        (ENNReal.ofReal ((n : ℝ)⁻¹ ^ c_s)) fun rs hrs ↦ ?_).trans
      (add_le_add hBadCov_le le_rfl)
    have hcov_rs : IsLimitedPairwiseCover Gκ wκ ℓ W_s Dcov T
        (clustersOfMultiCenters ((multiRunLDD (roundedIntWeight wκ (ηFn s)) M T).run
          Gκ (fun v i ↦ rs i v) (T * M))) := by
      by_contra hnb; exact hrs hnb
    let out := (multiRunLDD (roundedIntWeight wκ (ηFn s)) M T).run Gκ (fun v i ↦ rs i v) (T * M)
    have hWcap_ge1 : 1 ≤ Wcap := by
      dsimp only [Wcap]
      rw [alg1AugWmax_eq]
      have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      nlinarith
    have hB_card : (bigCentersOf out).card ≤ (3 * T) * Nat.sqrt n := card_bigCentersOf_le hn1 out
    have hmssp := congested_clique_mssp hn2 Gκ wκ huA hWcap_ge1 hAmax hε'4_0 hε'4_1 hcsR
      (C_S := 3 * T) (by omega) (bigCentersOf out) hB_card
    have hA_adj : adjWeight Gκ wκ = A := adjWeight_graphOfAdj hAsym hAdiag
    have hsub_mssp : { o : V → Bool | ¬ Good (s + 1) (Fin.snoc prev (rs, o)) } ⊆
        { o : V → Bool | ¬ ∀ u : V, ∀ z ∈ bigCentersOf out,
          let est := (msspCliqueProto V hn1 C_mssp hC_pos h_mssp).runClique
            (fun v ↦ (adjWeight Gκ wκ v, o v, decide (v ∈ bigCentersOf out)))
            (msspRounds n C_mssp h_mssp) u z
          graphDist Gκ wκ u z ≤ est ∧
            est ≤ ENNReal.ofReal (1 + ε' / 4) * graphDist Gκ wκ u z } := by
      intro o hnot hest
      apply hnot
      have hest' : ∀ u : V, ∀ z ∈ bigCentersOf out,
          let est := (msspCliqueProto V hn1 C_mssp hC_pos h_mssp).runClique
            (fun v ↦ (A v, o v, decide (v ∈ bigCentersOf out)))
            (msspRounds n C_mssp h_mssp) u z
          graphDist Gκ wκ u z ≤ est ∧
            est ≤ ENNReal.ofReal (1 + ε' / 4) * graphDist Gκ wκ u z := by
        simpa only [hA_adj] using hest
      let est_fn := (msspCliqueProto V hn1 C_mssp hC_pos h_mssp).runClique
        (fun v ↦ (A v, o v, decide (v ∈ bigCentersOf out)))
        (msspRounds n C_mssp h_mssp)
      obtain ⟨hinv_next, hHκ_dist, huHκ, hHκ_size⟩ :=
        scale_step_invariant hn2 hu hW hk hε0 hε1 hs_le_R hinv_full hDcov0 hDcov_le hcov_rs hest'
      have heval : evalPrefix (s + 1) (Fin.snoc prev (rs, o)) =
          stepGraph s (A, Hc) (rs, o) := by
        dsimp only [evalPrefix, alg1EvalPrefix, A, Hc]
        rw [Fin.init_snoc, Fin.snoc_last]
      let H_κ := scaleHopsetAdj A out est_fn k ℓ (ε' / 4) Wcap
      have hHκ_sym : ∀ u v, H_κ u v = H_κ v u := scaleHopsetAdj_symm A out est_fn k ℓ (ε' / 4) Wcap
      have hHκ_diag : ∀ u, H_κ u u = 0 := scaleHopsetAdj_diag A out est_fn k ℓ (ε' / 4) Wcap
      have hHc_next_sym : ∀ u v, minAdj Hc H_κ u v = minAdj Hc H_κ v u :=
        minAdj_symm hHsym hHκ_sym
      have hHc_next_diag : ∀ u, minAdj Hc H_κ u u = 0 := minAdj_diag hHdiag hHκ_diag
      have hmin_assoc : minAdj A H_κ = minAdj (adjWeight G w) (minAdj Hc H_κ) := by
        dsimp only [A]; rw [hAmin, minAdj_assoc]
      have hGhc_eq : graphOfAdj (minAdj Hc H_κ) = graphOfAdj Hc ⊔ graphOfAdj H_κ :=
        graphOfAdj_minAdj hHsym hHκ_sym
      have hwhc_eq : ∀ ⦃a b : V⦄, (graphOfAdj Hc ⊔ graphOfAdj H_κ).Adj a b →
          weightOfAdj (minAdj Hc H_κ) s(a, b) =
            unionWeight (graphOfAdj Hc) (graphOfAdj H_κ) (weightOfAdj Hc) (weightOfAdj H_κ)
              s(a, b) :=
        weightOfAdj_minAdj_eq_unionWeight hHsym hHκ_sym
      have huHc_next : IsUnitLowerBounded (graphOfAdj (minAdj Hc H_κ))
          (weightOfAdj (minAdj Hc H_κ)) := by
        intro a b hadj
        rw [hGhc_eq] at hadj; rw [hwhc_eq hadj]
        rcases unionWeight_cases _ _ _ _ hadj with ⟨h1, hEq⟩ | ⟨h2, hEq⟩
        · rw [hEq]; exact huHc h1
        · rw [hEq]; exact huHκ h2
      have hHdist_next : ∀ u v, graphDist G w u v ≤
          graphDist (graphOfAdj (minAdj Hc H_κ)) (weightOfAdj (minAdj Hc H_κ)) u v := by
        intro u v
        rw [hGhc_eq, graphDist_eq_of_adj_eq hwhc_eq]
        have hw0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b) := fun _ _ h ↦ by linarith [hu h]
        by_cases hr : (graphOfAdj Hc ⊔ graphOfAdj H_κ).Reachable u v
        · obtain ⟨p, -, hp⟩ := exists_isPath_eq_graphDist
            (unionWeight_nonneg (fun _ _ h ↦ by linarith [huHc h])
              (fun _ _ h ↦ by linarith [huHκ h])) hr
          rw [← hp]
          have hwalk : ∀ {a b : V} (q : (graphOfAdj Hc ⊔ graphOfAdj H_κ).Walk a b),
              graphDist G w a b ≤ ENNReal.ofReal (SimpleGraph.walkLength
                (unionWeight (graphOfAdj Hc) (graphOfAdj H_κ) (weightOfAdj Hc)
                  (weightOfAdj H_κ)) q) := by
            intro a b q
            induction q with
            | nil => simp
            | cons hadj r ih =>
              rename_i x y z
              rw [SimpleGraph.walkLength_cons, ENNReal.ofReal_add
                (unionWeight_nonneg (fun _ _ h ↦ by linarith [huHc h])
                  (fun _ _ h ↦ by linarith [huHκ h]) hadj)
                (SimpleGraph.walkLength_nonneg _ (unionWeight_nonneg
                  (fun _ _ h ↦ by linarith [huHc h])
                  (fun _ _ h ↦ by linarith [huHκ h])) r)]
              have hedge : graphDist G w x y ≤ ENNReal.ofReal
                  (unionWeight (graphOfAdj Hc) (graphOfAdj H_κ) (weightOfAdj Hc)
                    (weightOfAdj H_κ) s(x, y)) := by
                rcases unionWeight_cases _ _ _ _ hadj with ⟨h1', hEq⟩ | ⟨h2', hEq⟩
                · rw [hEq]; exact (hHdist x y).trans (graphDist_adj_le h1')
                · rw [hEq]; exact (hHκ_dist x y).trans (graphDist_adj_le h2')
              exact (graphDist_triangle hw0 x y z).trans (add_le_add hedge ih)
          exact hwalk p
        · rw [graphDist_eq_top_of_not_reachable hr]; exact le_top
      have hHsize_next : (edgeCount (graphOfAdj (minAdj Hc H_κ)) : ℝ) ≤
          ((s + 1 : ℕ) : ℝ) *
            (7 * (T : ℝ) * (n : ℝ) ^ (1 + 1 / (2 * (k : ℝ))) +
              (T : ℝ) * (n : ℝ) + 9 * (T : ℝ) ^ 2 * (n : ℝ)) := by
        have hnat : edgeCount (graphOfAdj (minAdj Hc H_κ)) ≤
            edgeCount (graphOfAdj Hc) + edgeCount (graphOfAdj H_κ) := by
          rw [hGhc_eq]; exact edgeCount_sup_le _ _
        have hcast : (edgeCount (graphOfAdj (minAdj Hc H_κ)) : ℝ) ≤
            (edgeCount (graphOfAdj Hc) : ℝ) + (edgeCount (graphOfAdj H_κ) : ℝ) := by
          exact_mod_cast hnat
        push_cast; linarith
      refine ⟨by rw [Fin.init_snoc]; exact hprev, ?_⟩
      change StateGood (s + 1) (evalPrefix (s + 1) (Fin.snoc prev (rs, o)))
      rw [heval]
      exact ⟨hinv_next, hHc_next_sym, hHc_next_diag, hmin_assoc,
        huHc_next, hHdist_next, hHsize_next⟩
    have hne_top : (msspHittingPMF V hn2 _ hcsR).toOuterMeasure
        { o : V → Bool | ¬ Good (s + 1) (Fin.snoc prev (rs, o)) } ≠ ⊤ :=
      Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
    change (msspHittingPMF V hn2 _ hcsR).toOuterMeasure
        { o : V → Bool | ¬ Good (s + 1) (Fin.snoc prev (rs, o)) } ≤ _
    rw [← ENNReal.ofReal_toReal hne_top]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ hsub_mssp).trans hmssp
    have hpow_eq : (n : ℝ) ^ (-(c_s : ℝ)) = (n : ℝ)⁻¹ ^ c_s := by
      rw [Real.rpow_neg hn_pos.le, Real.rpow_natCast, inv_pow]
    linarith
  -- Total failure probability across all `S = Rmax + 1` scales is `≤ n⁻ᶜ`!
  have hBad_total : (μ.toOuterMeasure { ω | ¬ Good S ω }).toReal ≤ (n : ℝ)⁻¹ ^ c := by
    have hle := seqPMF_adaptive_union_bound qScale Good (ENNReal.ofReal (2 * (n : ℝ)⁻¹ ^ c_s)) S
      hGood0 hGood_step S le_rfl
    have hprod : (S : ℝ≥0∞) * ENNReal.ofReal (2 * (n : ℝ)⁻¹ ^ c_s) =
        ENNReal.ofReal ((2 * S : ℕ) * (n : ℝ)⁻¹ ^ c_s) := by
      rw [← ENNReal.ofReal_natCast S, ← ENNReal.ofReal_mul (Nat.cast_nonneg S)]
      congr 1; push_cast; ring
    have hclog_le : (2 * S : ℕ) ≤ n ^ Nat.clog n (2 * S) :=
      Nat.le_pow_clog (b := n) (by omega) (2 * S)
    have hreal_le : ((2 * S : ℕ) : ℝ) * (n : ℝ)⁻¹ ^ c_s ≤ (n : ℝ)⁻¹ ^ c := by
      have hcast : ((2 * S : ℕ) : ℝ) ≤ (n : ℝ) ^ Nat.clog n (2 * S) := by exact_mod_cast hclog_le
      have hsplit : (n : ℝ)⁻¹ ^ c_s = (n : ℝ)⁻¹ ^ Nat.clog n (2 * S) * (n : ℝ)⁻¹ ^ c := by
        dsimp only [c_s, alg1ScaleFailExp, S]; rw [add_comm, pow_add]
      rw [hsplit]
      calc ((2 * S : ℕ) : ℝ) * ((n : ℝ)⁻¹ ^ Nat.clog n (2 * S) * (n : ℝ)⁻¹ ^ c)
          ≤ (n : ℝ) ^ Nat.clog n (2 * S) * ((n : ℝ)⁻¹ ^ Nat.clog n (2 * S) * (n : ℝ)⁻¹ ^ c) :=
            mul_le_mul_of_nonneg_right hcast (by positivity)
        _ = ((n : ℝ) * (n : ℝ)⁻¹) ^ Nat.clog n (2 * S) * (n : ℝ)⁻¹ ^ c := by
            rw [← mul_assoc, ← mul_pow]
        _ = (n : ℝ)⁻¹ ^ c := by rw [mul_inv_cancel₀ hn_pos.ne', one_pow, one_mul]
    have h1 : μ.toOuterMeasure { ω | ¬ Good S ω } ≤ ENNReal.ofReal ((n : ℝ)⁻¹ ^ c) := by
      exact hle.trans (hprod ▸ ENNReal.ofReal_le_ofReal hreal_le)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans
      (by rw [ENNReal.toReal_ofReal (by positivity)])
  -- Show that every `ω` satisfying `Good S ω` makes `P.runClique` match `evalPrefix S ω` and
  -- yield a valid `(β, ε)`-hopset satisfying all claimed bounds!
  have hGood_imp : { ω | ¬ Good S ω }ᶜ ⊆
      { ω |
        let H_cum := P.runClique
          (fun v ↦ (adjWeight G w v, fun s ↦ (fun i ↦ (ω s).1 i v, (ω s).2 v)))
          (sparseHopsetRounds n k Wmax ε c)
        let H := graphOfAdj H_cum
        let wH := weightOfAdj H_cum
        IsHopset G w H wH β ε ∧
        IsUnitLowerBounded H wH ∧
        (edgeCount H : ℝ) ≤ ((Rmax + 1 : ℕ) : ℝ) *
          (7 * (T : ℝ) * (n : ℝ) ^ (1 + 1 / (2 * (k : ℝ))) +
            (T : ℝ) * (n : ℝ) + 9 * (T : ℝ) ^ 2 * (n : ℝ)) } := by
    intro ω hnotbad
    have hgoodS : Good S ω := by by_contra hn; exact hnotbad hn
    -- Prefix restriction helper: `prefixOf m hm ω : Fin m → Ω`.
    let pref : ∀ (m : ℕ), m ≤ S → Fin m → Ω := fun m hm i ↦ ω ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
    have hpref_good : ∀ (m : ℕ) (hm : m ≤ S), Good m (pref m hm) :=
      fun m hm ↦ alg1GoodPrefix_prefix (adjWeight G w, botAdj V) stepGraph StateGood hgoodS m hm
    -- Prove exact equality between `alg1ScaleStepProto` and `stepGraph` at every scale `m < S`!
    let randOf : V → Fin S → (Fin T → Fin (M + 1)) × Bool :=
      fun v s ↦ (fun i ↦ (ω s).1 i v, (ω s).2 v)
    have hproto_iter : ∀ (m : ℕ) (hm : m ≤ S) (u : V),
        ((fun f ↦ (alg1ScaleStepProto V hn2 k Wmax ε c hc).runClique f Rsc)^[m]
          (fun v ↦ (0, adjWeight G w v, botAdj V v, randOf v))) u =
        (m, (evalPrefix m (pref m hm)).1 u, (evalPrefix m (pref m hm)).2 u, randOf u) := by
      intro m
      induction m with
      | zero =>
        intro _ u
        rw [Function.iterate_zero_apply]; rfl
      | succ m ih =>
        intro hm u
        have hm_lt : m < S := by omega
        rw [Function.iterate_succ_apply']
        have hprev_fn : ((fun f ↦ (alg1ScaleStepProto V hn2 k Wmax ε c hc).runClique f Rsc)^[m]
            (fun v ↦ (0, adjWeight G w v, botAdj V v, randOf v))) =
            fun v ↦ (m, (evalPrefix m (pref m (by omega))).1 v,
              (evalPrefix m (pref m (by omega))).2 v, randOf v) :=
          funext (ih (by omega))
        rw [hprev_fn]
        let A_m := (evalPrefix m (pref m (by omega))).1
        let Hc_m := (evalPrefix m (pref m (by omega))).2
        have hst_m := hGood_state m (pref m (by omega)) (hpref_good m (by omega))
        rcases hst_m.1 with ⟨hAsym, hAdiag, _, _, huA, _, _, _⟩
        have hwA_pos : ∀ ⦃a b : V⦄, (graphOfAdj A_m).Adj a b → 0 < weightOfAdj A_m s(a, b) :=
          fun _ _ h ↦ by linarith [huA h]
        have hRsc_eq : Rsc = T * M + (T + (T * 2726 +
            (((3 * T) * (32 + 13 * (2 * β + 1)) + 1) + (msspRounds n C_mssp h_mssp + 1)))) := by
          dsimp only [Rsc, alg1ScaleRounds, M, T, β, C_mssp, h_mssp]; omega
        unfold alg1ScaleStepProto
        rw [hRsc_eq, seqClique_run, seqClique_run, seqClique_run, seqClique_run]
        -- Stage 1: `cliqueMultiRunLDD`
        let proj1 : V → Alg1State V S M T → ℕ × (V → ℝ≥0∞) × (Fin T → Fin (M + 1)) :=
          fun _ st ↦ (st.1, st.2.1,
            if hkS : st.1 < S then (st.2.2.2 ⟨st.1, hkS⟩).1 else fun _ ↦ ⟨0, Nat.zero_lt_succ M⟩)
        have hs1 : (carryClique proj1 (cliqueMultiRunLDD V ηFn M T)
            (fun _ st out_u ↦ (st, out_u))).runClique
              (fun x ↦ (m, A_m x, Hc_m x, randOf x)) (T * M) =
            fun v ↦ ((m, A_m v, Hc_m v, randOf v),
              (multiRunLDD (roundedIntWeight (weightOfAdj A_m) (ηFn m)) M T).run (graphOfAdj A_m)
                (fun x i ↦ (ω ⟨m, hm_lt⟩).1 i x) (T * M) v) := by
          funext v
          rw [carryClique_run]
          have harg : (fun x : V ↦ proj1 x (m, A_m x, Hc_m x, randOf x)) =
              fun x ↦ (m, A_m x, fun i ↦ (ω ⟨m, hm_lt⟩).1 i x) := by
            funext x; dsimp only [proj1]; simp only [hm_lt, ↓reduceDIte, randOf]
          rw [harg, cliqueMultiRunLDD_run_eq ηFn M T m hAsym (ω ⟨m, hm_lt⟩).1 v]
        rw [show (carryClique proj1 (cliqueMultiRunLDD V ηFn M T)
            (fun _ st out_u ↦ (st, out_u))).runClique
              (fun x ↦ (m, A_m x, Hc_m x, randOf x)) (T * M) = _ from hs1]
        let out_m := (multiRunLDD (roundedIntWeight (weightOfAdj A_m) (ηFn m)) M T).run
          (graphOfAdj A_m) (fun x i ↦ (ω ⟨m, hm_lt⟩).1 i x) (T * M)
        -- Stage 2: `broadcastOutProto`
        have hs2 : (carryClique (fun (_ : V) (st : Alg1State V S M T × (Fin T → V)) ↦ st.2)
            (broadcastOutProto V T) (fun _ st out ↦ (st.1, out))).runClique
              (fun x ↦ ((m, A_m x, Hc_m x, randOf x), out_m x)) T =
            fun v ↦ ((m, A_m v, Hc_m v, randOf v), out_m) := by
          funext v; rw [carryClique_run, broadcastOutProto_run]
        rw [hs2]
        -- Stage 3: `smallClusterAllRunsProto`
        have hs3 : (carryClique
            (fun (_ : V) (st : Alg1State V S M T × (V → Fin T → V)) ↦ (st.1.2.1, st.2))
            (smallClusterAllRunsProto V hn1 T k (ε' / 4) Wcap)
            (fun _ st Hsm ↦ (st.1, st.2, Hsm))).runClique
              (fun x ↦ ((m, A_m x, Hc_m x, randOf x), out_m)) (T * 2726) =
            fun v ↦ ((m, A_m v, Hc_m v, randOf v), out_m,
              scaleSmallAdj A_m out_m k (ε' / 4) Wcap v) := by
          funext v
          rw [carryClique_run, smallClusterAllRunsProto_run hn1 T hk hε'4_0 hε'4_1 hwA_pos]
        rw [hs3]
        -- Stage 4: `scaleStarProto`
        have hs4 : (carryClique
            (fun (_ : V) (st : Alg1State V S M T × (V → Fin T → V) × (V → ℝ≥0∞)) ↦
              (st.1.2.1, st.2.1))
            (scaleStarProto V hn1 T (2 * β + 1) Wcap)
            (fun _ st Hst ↦ (st.1, st.2.1, st.2.2, Hst))).runClique
              (fun x ↦ ((m, A_m x, Hc_m x, randOf x), out_m,
                scaleSmallAdj A_m out_m k (ε' / 4) Wcap x))
              ((3 * T) * (32 + 13 * (2 * β + 1)) + 1) =
            fun v ↦ ((m, A_m v, Hc_m v, randOf v), out_m,
              scaleSmallAdj A_m out_m k (ε' / 4) Wcap v,
              scaleStarAdj A_m out_m (2 * β + 1) Wcap v) := by
          funext v; rw [carryClique_run, scaleStarProto_run hn1 T (2 * β + 1) Wcap hAsym hAdiag]
        rw [hs4]
        -- Stage 5: `scaleBigCliqueProto` + local merge
        rw [carryClique_run]
        have harg5 : (fun x : V ↦ (A_m x, out_m,
            if hkS : m < S then (randOf x ⟨m, hkS⟩).2 else false)) =
            fun x ↦ (A_m x, out_m, (ω ⟨m, hm_lt⟩).2 x) := by
          funext x; simp only [hm_lt, ↓reduceDIte, randOf]
        rw [harg5, scaleBigCliqueProto_run]
        have hinit_eq : Fin.init (pref (m + 1) hm) = pref m (by omega) := by funext i; rfl
        have hlast_eq : pref (m + 1) hm (Fin.last m) = ω ⟨m, hm_lt⟩ := rfl
        dsimp only [evalPrefix, alg1EvalPrefix]
        rw [hinit_eq, hlast_eq]
        rfl
    -- Conclude `P.runClique ... = (evalPrefix S ω).2`!
    have hrun_eq : P.runClique (fun v ↦ (adjWeight G w v, randOf v))
        (sparseHopsetRounds n k Wmax ε c) = (evalPrefix S ω).2 := by
      funext u
      unfold P sparseHopsetCliqueProto sparseHopsetRounds
      trans ((seqClique
          (localClique (V := V) (fun (v : V)
            (inp : (V → ℝ≥0∞) × (Fin S → (Fin T → Fin (M + 1)) × Bool)) ↦
              (0, inp.1, botAdj V v, inp.2))) 0
          (seqClique (repeatClique (alg1ScaleStepProto V hn2 k Wmax ε c hc) Rsc) (S * Rsc)
            (localClique (V := V) (fun (_ : V) (st : Alg1State V S M T) ↦ st.2.2.1)))).runClique
          (fun v ↦ (adjWeight G w v, randOf v)) (0 + (S * Rsc + 0)) u)
      · congr 1; dsimp only [S, Rsc, Rmax]; omega
      rw [seqClique_run, seqClique_run]
      simp only [localClique_run]
      have hinit_eq : (localClique (V := V) (fun (v : V)
          (inp : (V → ℝ≥0∞) × (Fin S → (Fin T → Fin (M + 1)) × Bool)) ↦
            (0, inp.1, botAdj V v, inp.2))).runClique
          (fun v ↦ (adjWeight G w v, randOf v)) 0 =
          fun v ↦ (0, adjWeight G w v, botAdj V v, randOf v) :=
        funext fun v ↦ localClique_run _ _ v
      rw [hinit_eq, repeatClique_run _ hRsc_pos, hproto_iter S le_rfl u]
    -- Extract final invariants from `hGood_state S ω hgoodS` and prove `IsHopset G w H wH β ε`!
    rcases hGood_state S ω hgoodS with ⟨hinvS, hHsym, hHdiag, hAmin, huH, hHdist, hHsize⟩
    rcases hinvS with ⟨hAsym, _, _, _, _, _, _, hstretchS⟩
    let H_cum := (evalPrefix S ω).2
    let A_S := (evalPrefix S ω).1
    let H := graphOfAdj H_cum
    let wH := weightOfAdj H_cum
    have hw0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b) := fun _ _ h ↦ by linarith [hu h]
    have hwH0 : ∀ ⦃a b : V⦄, H.Adj a b → 0 ≤ wH s(a, b) := fun _ _ h ↦ by linarith [huH h]
    have hG_A : graphOfAdj A_S = G ⊔ H := by
      dsimp only [A_S, H, H_cum]
      rw [hAmin, graphOfAdj_minAdj (adjWeight_comm G w) hHsym, graphOfAdj_adjWeight]
    have hw_adjG : ∀ ⦃a b : V⦄, G.Adj a b → weightOfAdj (adjWeight G w) s(a, b) = w s(a, b) := by
      intro a b hab
      rw [weightOfAdj_mk, adjWeight_comm G w b a, min_self, adjWeight_of_adj hab,
        ENNReal.toReal_ofReal (hw0 hab)]
    have hw_A : ∀ ⦃a b : V⦄, (G ⊔ H).Adj a b →
        weightOfAdj A_S s(a, b) = unionWeight G H w wH s(a, b) := by
      intro a b hab
      have hab' : (graphOfAdj (adjWeight G w) ⊔ H).Adj a b := by
        rw [graphOfAdj_adjWeight]; exact hab
      dsimp only [A_S, H, wH, H_cum] at hab' ⊢
      rw [hAmin, weightOfAdj_minAdj_eq_unionWeight (adjWeight_comm G w) hHsym hab']
      by_cases hG : G.Adj a b
      · by_cases hH : H.Adj a b
        · rw [unionWeight_of_adj_both _ _ _ _ (by rw [graphOfAdj_adjWeight]; exact hG) hH,
            unionWeight_of_adj_both G H w wH hG hH, hw_adjG hG]
        · rw [unionWeight_of_adj_left_only _ _ _ _ (by rw [graphOfAdj_adjWeight]; exact hG) hH,
            unionWeight_of_adj_left_only G H w wH hG hH, hw_adjG hG]
      · rcases hab with hG' | hH
        · exact absurd hG' hG
        · rw [unionWeight_of_adj_right_only _ _ _ _ (by rw [graphOfAdj_adjWeight]; exact hG) hH,
            unionWeight_of_adj_right_only G H w wH hG hH]
    have hisHopset : IsHopset G w H wH β ε := by
      refine ⟨fun _ _ h ↦ by linarith [huH h], fun u v ↦ ⟨?_, ?_⟩⟩
      · calc graphDist G w u v
            ≤ graphDist (G ⊔ H) (unionWeight G H w wH) u v :=
              graphDist_le_union_of_ge hw0 hwH0
                (fun a b h ↦ (hHdist a b).trans (graphDist_adj_le h)) u v
          _ ≤ hopDist (G ⊔ H) (unionWeight G H w wH) β u v :=
              graphDist_le_hopDist (G ⊔ H) (unionWeight G H w wH) β u v
      · by_cases hr : G.Reachable u v
        · obtain ⟨p, hp_path, hp_eq⟩ := exists_isPath_eq_graphDist hw0 hr
          have hp_len : p.length ≤ n := (hp_path.length_lt).le
          have hp_wt : SimpleGraph.walkLength w p ≤ (n : ℝ) * Wmax := by
            have hwl : ∀ {a b : V} (q : G.Walk a b),
                SimpleGraph.walkLength w q ≤ (q.length : ℝ) * Wmax := by
              intro a b q
              induction q with
              | nil => simp
              | cons hadj r ih =>
                rw [SimpleGraph.walkLength_cons, SimpleGraph.Walk.length_cons]
                push_cast; linarith [hWmax hadj]
            have h1 := hwl p
            have h2 : (p.length : ℝ) * Wmax ≤ (n : ℝ) * Wmax :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hp_len) (by linarith)
            exact h1.trans h2
          have hd_le_2S : graphDist G w u v ≤ ENNReal.ofReal ((2 : ℝ) ^ S) := by
            rw [← hp_eq]
            refine ENNReal.ofReal_le_ofReal (hp_wt.trans ?_)
            have h1 : (n : ℝ) * Wmax ≤ (Nat.ceil ((n : ℝ) * Wmax) : ℝ) := Nat.le_ceil _
            have h2 : (Nat.ceil ((n : ℝ) * Wmax) : ℝ) ≤ (2 : ℝ) ^ Rmax := by
              have hnat := Nat.le_pow_clog (b := 2) (by omega) (Nat.ceil ((n : ℝ) * Wmax))
              exact_mod_cast hnat
            have h3 : (2 : ℝ) ^ Rmax ≤ (2 : ℝ) ^ S :=
              pow_le_pow_right₀ (by norm_num) (by dsimp only [S]; omega)
            exact h1.trans (h2.trans h3)
          have hst := hstretchS u v hd_le_2S
          rw [hG_A, hopDist_eq_of_adj_eq hw_A] at hst
          exact hst.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
            (alg1_compound_stretch n Wmax hε0 hε1)) _)
        · rw [graphDist_eq_top_of_not_reachable hr, ENNReal.mul_top]
          · exact le_top
          · exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    change IsHopset G w _ _ β ε ∧ IsUnitLowerBounded _ _ ∧ _
    dsimp only [randOf] at hrun_eq
    rw [hrun_eq]
    exact ⟨hisHopset, huH, hHsize⟩
  have hcompl := pmf_toOuterMeasure_toReal_add_compl μ { ω | ¬ Good S ω }
  have hmono := Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hGood_imp
  linarith

/-! ### Corollary `cor:mssp` (`main.tex:92-94, 297`) -/

/-- **Deterministic Query Step of Corollary `cor:mssp`**:
Given ANY `(β, ε)`-hopset `(H, wH)` stored alongside `(G, w)` (i.e., each node `u` holds its local
adjacency row `adjWeight (G ⊔ H) (unionWeight G H w wH) u`), for any batch factor `C_S` and any
source set `S : Finset V` with `|S| ≤ C_S * ⌊√n⌋`, running `multiBatchMinPlus` for
`C_S * (32 + 13 * β)` deterministic Congested Clique rounds (`O(β)` for `|S| = O(√n)`) yields
`(1 + ε)`-approximate shortest-path distances from every source `s ∈ S` to every vertex `u : V`. -/
theorem mssp_query_from_hopset {V : Type u} [Fintype V] [LinearOrder V]
    (hn1 : 1 ≤ Fintype.card V) {G H : SimpleGraph V} {w wH : Sym2 V → ℝ}
    (hw : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b))
    {β : ℕ} {ε : ℝ} (hhop : IsHopset G w H wH β ε)
    {C_S : ℕ} (S : Finset V) (hS : S.card ≤ C_S * Nat.sqrt (Fintype.card V)) :
    ∀ (u : V), ∀ s ∈ S,
      ∃ (b : Fin C_S) (i : Fin (Nat.sqrt (Fintype.card V))),
        rankSubsetIdx C_S S s = some (b, i) ∧
        let est := (multiBatchMinPlus V hn1 MinPlusAlg.ennreal C_S β).runClique
          (fun y ↦ (adjWeight (G ⊔ H) (unionWeight G H w wH) y,
            fun b' i' ↦ if rankSubsetIdx C_S S y = some (b', i') then (0 : ℝ≥0∞) else ⊤))
          (C_S * (32 + 13 * β)) u b i
        graphDist G w u s ≤ est ∧ est ≤ ENNReal.ofReal (1 + ε) * graphDist G w u s := by
  intro u s hs
  obtain ⟨⟨b, i⟩, hbi⟩ := rankSubsetIdx_some_of_card_le C_S S hS hs
  refine ⟨b, i, hbi, ?_⟩
  have hwU0 : ∀ ⦃a b : V⦄, (G ⊔ H).Adj a b → 0 ≤ unionWeight G H w wH s(a, b) :=
    unionWeight_nonneg hw (fun _ _ h ↦ (hhop.1 h).le)
  have heq : (multiBatchMinPlus V hn1 MinPlusAlg.ennreal C_S β).runClique
      (fun y ↦ (adjWeight (G ⊔ H) (unionWeight G H w wH) y,
        fun b' i' ↦ if rankSubsetIdx C_S S y = some (b', i') then (0 : ℝ≥0∞) else ⊤))
      (C_S * (32 + 13 * β)) u b i =
      hopDist (G ⊔ H) (unionWeight G H w wH) β u s := by
    rw [multiBatchMinPlus_correct hn1 MinPlusAlg.ennreal C_S β]
    have hiter : ∀ h y,
        ((minPlusStep MinPlusAlg.ennreal (adjWeight (G ⊔ H) (unionWeight G H w wH)))^[h]
          (fun v' ↦ if rankSubsetIdx C_S S v' = some (b, i) then (0 : ℝ≥0∞) else ⊤)) y =
        hopDist (G ⊔ H) (unionWeight G H w wH) h y s := by
      intro h
      induction h with
      | zero =>
        intro y
        rw [Function.iterate_zero_apply, hopDist_zero]
        by_cases hys : y = s
        · subst hys; simp [hbi]
        · have hne : rankSubsetIdx C_S S y ≠ some (b, i) :=
            fun hy ↦ hys (rankSubsetIdx_inj C_S S hy hbi)
          simp [hys, hne]
      | succ h ih =>
        intro y
        rw [Function.iterate_succ_apply', minPlusStep_ennreal hn1, hopDist_succ hwU0]
        refine iInf_congr fun x ↦ ?_
        rw [ih x]
    exact hiter β u
  rw [heq]
  exact hhop.2 u s

/-- **Corollary `cor:mssp` (`main.tex:92-94, 297`)**:
After running the randomized preprocessing protocol `sparseHopsetCliqueProto` (Theorem `thm:main`),
with probability at least `1 - n⁻ᶜ` the resulting sparse hopset `(H, wH)` has size
`≤ (Rmax + 1) · (7 · T · n^{1 + 1/(2k)} + T · n + 9 · T² · n) = Õ(n^{1 + 1/(2k)})` and supports
arbitrary `(1 + ε)`-approximate multi-source shortest-path queries from ANY source set `S` of size
`|S| ≤ C_S · ⌊√n⌋` in `C_S · (32 + 13 · β)` (`= O(β)` for `|S| = O(√n)`) deterministic Congested
Clique rounds via `multiBatchMinPlus`. -/
theorem congested_clique_mssp_data_structure {V : Type u} [Fintype V] [LinearOrder V]
    (hn2 : 2 ≤ Fintype.card V) (G : SimpleGraph V) (w : Sym2 V → ℝ) {Wmax : ℝ}
    (hu : IsUnitLowerBounded G w) (hW : 1 ≤ Wmax)
    (hWmax : ∀ ⦃a b : V⦄, G.Adj a b → w s(a, b) ≤ Wmax)
    {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {c : ℕ} (hc : 1 ≤ c) :
    let n := Fintype.card V
    let hn1 : 1 ≤ n := by omega
    let Rmax := alg1ScaleCount n Wmax
    let T := alg1LddT n Wmax c
    let β := alg1HopBound n k Wmax ε
    let P := sparseHopsetCliqueProto V hn2 k Wmax ε c hc
    let μ := sparseHopsetPMF V hn2 k Wmax ε c hc
    (μ.toOuterMeasure
      { ω |
        let H_cum := P.runClique
          (fun v ↦ (adjWeight G w v, fun s ↦ (fun i ↦ (ω s).1 i v, (ω s).2 v)))
          (sparseHopsetRounds n k Wmax ε c)
        let H := graphOfAdj H_cum
        let wH := weightOfAdj H_cum
        (edgeCount H : ℝ) ≤ ((Rmax + 1 : ℕ) : ℝ) *
          (7 * (T : ℝ) * (n : ℝ) ^ (1 + 1 / (2 * (k : ℝ))) +
            (T : ℝ) * (n : ℝ) + 9 * (T : ℝ) ^ 2 * (n : ℝ)) ∧
        ∀ (C_S : ℕ) (S : Finset V), S.card ≤ C_S * Nat.sqrt n →
          ∀ (u : V), ∀ s ∈ S,
            ∃ (b : Fin C_S) (i : Fin (Nat.sqrt n)),
              rankSubsetIdx C_S S s = some (b, i) ∧
              let est := (multiBatchMinPlus V hn1 MinPlusAlg.ennreal C_S β).runClique
                (fun y ↦ (adjWeight (G ⊔ H) (unionWeight G H w wH) y,
                  fun b' i' ↦ if rankSubsetIdx C_S S y = some (b', i') then (0 : ℝ≥0∞) else ⊤))
                (C_S * (32 + 13 * β)) u b i
              graphDist G w u s ≤ est ∧ est ≤ ENNReal.ofReal (1 + ε) * graphDist G w u s }).toReal ≥
      1 - (n : ℝ)⁻¹ ^ c := by
  intro n hn1 Rmax T β P μ
  have hw0 : ∀ ⦃a b : V⦄, G.Adj a b → 0 ≤ w s(a, b) := fun _ _ h ↦ by linarith [hu h]
  have hmain := congested_clique_sparse_hopset hn2 G w hu hW hWmax hk hε0 hε1 hc
  refine hmain.trans (Cslib.Probability.PMF.toOuterMeasure_toReal_mono _ fun ω hω ↦ ?_)
  rcases hω with ⟨hhop, _, hsize⟩
  exact ⟨hsize, fun C_S S hS ↦ mssp_query_from_hopset hn1 hw0 hhop S hS⟩

end Papers.arxiv_1911_07154

end

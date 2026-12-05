module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zahed Shahmoradi, Taewoo Lee, "Quantile
   Inverse Optimization: Improving Stability in Inverse Linear Programming", arXiv:1908.02376
   (v2), https://arxiv.org/abs/1908.02376, DOI: https://doi.org/10.1287/opre.2021.2143. Original
   paper copyright (c) 2019-2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1908_02376.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 2 (`Dbar-Alg-Exact`), Exactness Counterexamples, and Repaired Exactness

Formalizes Algorithm 2 (`alg:Dbar-alg_Exact`) and Proposition 8 (`prop:exactness2`) from Zahed
Shahmoradi and Taewoo Lee, *Quantile Inverse Optimization: Improving Stability in Inverse Linear
Programming* (`arXiv:1908.02376v2`, `DOI:10.1287/opre.2021.2143`):

1. **Algorithm 2 formalization (`alg:Dbar-alg_Exact`, L1077–1112)**: level sets `alg2LevelSet`
   (`V_z`), no-good cuts `IsAlg2CutSatisfying`, sequential weights `alg2Theta` / `alg2Weights`,
   literal iteration predicate `IsAlg2Step`, repaired iteration predicate `IsAlg2StrictStep`
   (enforcing `w^k_i = 0 → v_i = 0` for `k ≥ 2`), and finite traces `Alg2Run` / `Alg2StrictRun`.
2. **Iteration-bound counterexample (`prop_exactness2_n_vs_m_counterexample`)**: on a regular
   `Fin 5 × Fin 3` square pyramid, `MQIO` attains `z^* = 4 > 3 = n`, so the paper's upper sum
   limit `n` in `∑_{z=z^*}^n |V_z|` evaluates to `0 < 1 ≤ r` (repaired to `Fintype.card m`).
3. **Repaired exactness (`prop_exactness2_repaired`)**: under `IsAlg2StrictStep`, `0 < θ`, valid
   Big-$M$ constants, `M1 ≤ M`, and `u^* 0 = 1`, every maximal `Alg2StrictRun` reaches
   `z^{Alg} = z^*` (and `v^{Alg} = v^*` when optimal `v^*` is unique) within
   `∑ z ∈ Finset.Icc z^* (Fintype.card m), (alg2LevelSet ... z).card` iterations.
   (The `Fin 6 × Fin 3` zero-weight tie-breaking counterexample
   `prop_exactness2_tiebreak_counterexample` is formalized in
   `Papers.arxiv_1908_02376.Alg2TieBreakCounterexample`.)

## Main declarations

- `Papers.arxiv_1908_02376.alg2LevelSet`, `Papers.arxiv_1908_02376.IsAlg2CutSatisfying`,
  `Papers.arxiv_1908_02376.alg2SeedSupport`, `Papers.arxiv_1908_02376.alg2Theta`,
  `Papers.arxiv_1908_02376.alg2Weights`, `Papers.arxiv_1908_02376.IsAlg2Step`,
  `Papers.arxiv_1908_02376.IsAlg2StrictStep`, `Papers.arxiv_1908_02376.Alg2Run`,
  `Papers.arxiv_1908_02376.Alg2StrictRun`.
- `Papers.arxiv_1908_02376.prop_exactness2_repaired`.
- `Papers.arxiv_1908_02376.prop_exactness2_n_vs_m_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:1908.02376v2`):
  - Proposition 8 (`prop:exactness2`, L1066–1068, L1840–1857)
  - Algorithm 2 (`alg:Dbar-alg_Exact`, L1077–1112)

## Formalization notes

Two discrepancies in Proposition 8 (`main.tex:1067, 1841–1856`) are documented in `README.md`:
(1) the upper sum limit `n` (dimension of `x`) can be exceeded by `z^* ≤ m`
(`prop_exactness2_n_vs_m_counterexample`); (2) literal Algorithm 2 allows `v^k_i = 1`
when `w^k_i = 0` for `k ≥ 2`, refuting exactness (`prop_exactness2_tiebreak_counterexample`).
Repaired in `prop_exactness2_repaired` using `Fintype.card m`, `0 < θ`, `M1 ≤ M`,
`IsAlg2StrictStep`, and uniqueness of `v^*` for `v^{Alg} = v^*`.
-/

public section

namespace Papers.arxiv_1908_02376

open scoped Matrix
open LinearProgramming

/-! ### Internal helpers -/

section Helpers

private noncomputable def binSupp {m : Type*} [Fintype m] (v : m → ℝ) : Finset m :=
  @Finset.filter m (fun i ↦ v i = 1) (Classical.decPred _) Finset.univ

private lemma mem_binSupp_iff {m : Type*} [Fintype m] {v : m → ℝ} {i : m} :
    i ∈ binSupp v ↔ v i = 1 := by
  rw [binSupp]
  exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).trans
    (and_iff_right (Finset.mem_univ i))

private lemma sum_binary_eq_card_binSupp {m : Type*} [Fintype m]
    (v : m → ℝ) (hv : ∀ i, Optimization.IsBinary (v i)) :
    ∑ i : m, v i = ((binSupp v).card : ℝ) := by
  classical
  have hEq : ∀ i : m, v i = if i ∈ binSupp v then 1 else 0 := fun i ↦ by
    rcases (Optimization.isBinary_iff _).mp (hv i) with h0 | h1
    · simp [h0, mem_binSupp_iff]
    · simp [h1, mem_binSupp_iff]
  rw [Finset.sum_congr rfl fun i _ ↦ hEq i]
  simp

private lemma eq_of_binary_binSupp_eq {m : Type*} [Fintype m] {v₁ v₂ : m → ℝ}
    (hv₁ : ∀ i, Optimization.IsBinary (v₁ i)) (hv₂ : ∀ i, Optimization.IsBinary (v₂ i))
    (hsupp : binSupp v₁ = binSupp v₂) : v₁ = v₂ := by
  ext i
  have hmem : v₁ i = 1 ↔ v₂ i = 1 := by
    simpa [mem_binSupp_iff] using congrArg (i ∈ ·) hsupp
  rcases (Optimization.isBinary_iff _).mp (hv₁ i) with h0 | h1
  · have hne : v₂ i ≠ 1 := fun h ↦ by linarith [hmem.mpr h]
    rw [h0, (hv₂ i).eq_zero_of_ne_one hne]
  · rw [h1, (hmem.mp h1).symm]

private lemma norm_toLp_top_eq {n : Type*} [Fintype n] [Nonempty n] (v : n → ℝ) {r : ℝ}
    (h1 : ∀ j, |v j| ≤ r) (j0 : n) (h2 : |v j0| = r) : ‖WithLp.toLp ⊤ v‖ = r := by
  rw [PiLp.norm_eq_ciSup]
  refine le_antisymm (ciSup_le fun j ↦ by simpa [Real.norm_eq_abs] using h1 j) ?_
  have hle := le_ciSup (f := fun j ↦ ‖(WithLp.toLp ⊤ v).ofLp j‖)
    (Set.Finite.bddAbove (Set.finite_range _)) j0
  simpa [Real.norm_eq_abs, h2] using hle

end Helpers

/-! ### Algorithm 2 (`alg:Dbar-alg_Exact`) definitions and traces -/

section Alg2Defs

/-- Level set `V_z` of `xhat^0`-feasible reduced-MIP `v`-vectors with `∑ i, v i = z`
(`prop:exactness2`, L1067). -/
noncomputable def alg2LevelSet {m n : Type*} [Fintype m] [Fintype n]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (x0 : n → ℝ) (τ M : ℝ) (z : ℕ) :
    Finset (m → ℝ) :=
  let binVecs : Finset (m → ℝ) :=
    @Finset.image (Finset m) (m → ℝ) (Classical.decEq _)
      (fun I i ↦ @ite ℝ (i ∈ I) (Classical.propDecidable _) 1 0) Finset.univ
  @Finset.filter (m → ℝ)
    (fun v ↦ (∃ eps : n → ℝ, IsReducedMipFeasible l A b x0 τ M v eps) ∧
      ∑ i : m, v i = (z : ℝ))
    (Classical.decPred _) binVecs

lemma alg2LevelSet_def {m n : Type*} [Fintype m] [Fintype n]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (x0 : n → ℝ) (τ M : ℝ) (z : ℕ) :
    alg2LevelSet l A b x0 τ M z =
      @Finset.filter (m → ℝ)
        (fun v ↦ (∃ eps : n → ℝ, IsReducedMipFeasible l A b x0 τ M v eps) ∧
          ∑ i : m, v i = (z : ℝ))
        (Classical.decPred _)
        (@Finset.image (Finset m) (m → ℝ) (Classical.decEq _)
          (fun I i ↦ @ite ℝ (i ∈ I) (Classical.propDecidable _) 1 0) Finset.univ) := by rfl

@[simp]
lemma mem_alg2LevelSet_iff {m n : Type*} [Fintype m] [Fintype n]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {x0 : n → ℝ} {τ M : ℝ} {z : ℕ} {v : m → ℝ} :
    v ∈ alg2LevelSet l A b x0 τ M z ↔
      (∃ eps : n → ℝ, IsReducedMipFeasible l A b x0 τ M v eps) ∧ ∑ i : m, v i = (z : ℝ) := by
  classical
  rw [alg2LevelSet_def]
  rw [@Finset.mem_filter _ _ (Classical.decPred _) _ _]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  obtain ⟨eps, hfeas⟩ := h.1
  have hv := (isReducedMipFeasible_iff.mp hfeas).1
  rw [@Finset.mem_image _ _ (Classical.decEq _) _ _ _]
  refine ⟨binSupp v, Finset.mem_univ _, funext fun i ↦ ?_⟩
  rcases (Optimization.isBinary_iff _).mp (hv i) with h0 | h1
  · have hi : i ∉ binSupp v := fun hm ↦ by linarith [mem_binSupp_iff.mp hm]
    simp [h0, hi]
  · have hi : i ∈ binSupp v := mem_binSupp_iff.mpr h1
    simp [h1, hi]

/-- No-good cut predicate `∑_{i ∈ G} v_i ≤ |G| - 1` for all `G ∈ cuts`
(`alg:Dbar-alg_Exact`, Line 5). -/
def IsAlg2CutSatisfying {m : Type*} (cuts : List (Finset m)) (v : m → ℝ) : Prop :=
  ∀ G ∈ cuts, ∑ i ∈ G, v i ≤ (G.card : ℝ) - 1

lemma isAlg2CutSatisfying_def {m : Type*} (cuts : List (Finset m)) (v : m → ℝ) :
    IsAlg2CutSatisfying cuts v = (∀ G ∈ cuts, ∑ i ∈ G, v i ≤ (G.card : ℝ) - 1) := by rfl

@[simp]
lemma isAlg2CutSatisfying_iff {m : Type*} {cuts : List (Finset m)} {v : m → ℝ} :
    IsAlg2CutSatisfying cuts v ↔ ∀ G ∈ cuts, ∑ i ∈ G, v i ≤ (G.card : ℝ) - 1 := by rfl

/-- Seed support `G_{r+1} = {i | Dbar 0 i = 1}` generated from row `0` (`alg:Dbar-alg_Exact`,
Line 11). -/
noncomputable def alg2SeedSupport {K : ℕ} {m : Type*} [Fintype m]
    (Dbar : Matrix (Fin K) m ℝ) (hK : 0 < K) : Finset m :=
  @Finset.filter m (fun i ↦ Dbar ⟨0, hK⟩ i = 1) (Classical.decPred _) Finset.univ

lemma alg2SeedSupport_def {K : ℕ} {m : Type*} [Fintype m]
    (Dbar : Matrix (Fin K) m ℝ) (hK : 0 < K) :
    alg2SeedSupport Dbar hK =
      @Finset.filter m (fun i ↦ Dbar ⟨0, hK⟩ i = 1) (Classical.decPred _) Finset.univ := by rfl

@[simp]
lemma mem_alg2SeedSupport_iff {K : ℕ} {m : Type*} [Fintype m]
    {Dbar : Matrix (Fin K) m ℝ} {hK : 0 < K} {i : m} :
    i ∈ alg2SeedSupport Dbar hK ↔ Dbar ⟨0, hK⟩ i = 1 := by
  rw [alg2SeedSupport_def]
  exact (@Finset.mem_filter _ _ (Classical.decPred _) _ _).trans
    (and_iff_right (Finset.mem_univ i))

/-- Cumulative row sums `ϑ^k_i = ∑_{ℓ < k} Dbar ℓ i` used to update weights `w^k` for `k ≥ 1`
(`alg:Dbar-alg_Exact`, Line 7). -/
noncomputable def alg2Theta {K : ℕ} {m : Type*} (Dbar : Matrix (Fin K) m ℝ) (k : Fin K) :
    m → ℝ :=
  fun i ↦ ∑ ℓ ∈ @Finset.filter (Fin K) (fun ℓ ↦ ℓ.1 < k.1)
    (Classical.decPred _) Finset.univ, Dbar ℓ i

lemma alg2Theta_def {K : ℕ} {m : Type*} (Dbar : Matrix (Fin K) m ℝ) (k : Fin K) :
    alg2Theta Dbar k = fun i ↦ ∑ ℓ ∈ @Finset.filter (Fin K) (fun ℓ ↦ ℓ.1 < k.1)
      (Classical.decPred _) Finset.univ, Dbar ℓ i := by rfl

/-- Sequential weight vector `w^k` (`alg:Dbar-alg_Exact`, Lines 3 and 8): constant `1` at `k = 0`
and normalized `alg2Theta Dbar k` for `k.1 ≠ 0` (guarded at `‖ϑ‖_2 = 0`). -/
noncomputable def alg2Weights {K : ℕ} {m : Type*} [Fintype m]
    (Dbar : Matrix (Fin K) m ℝ) (k : Fin K) : m → ℝ :=
  if k.1 = 0 then fun _ ↦ 1 else
    let ϑ := alg2Theta Dbar k
    if ‖WithLp.toLp 2 ϑ‖ = 0 then (0 : m → ℝ) else (‖WithLp.toLp 2 ϑ‖)⁻¹ • ϑ

lemma alg2Weights_def {K : ℕ} {m : Type*} [Fintype m]
    (Dbar : Matrix (Fin K) m ℝ) (k : Fin K) :
    alg2Weights Dbar k = if k.1 = 0 then fun _ ↦ 1 else
      let ϑ := alg2Theta Dbar k
      if ‖WithLp.toLp 2 ϑ‖ = 0 then (0 : m → ℝ) else (‖WithLp.toLp 2 ϑ‖)⁻¹ • ϑ := by rfl

/-- List of cuts `[G_2, ..., G_{s+1}]` active at the start of iteration `s` (0-indexed). -/
noncomputable def alg2Cuts {len K : ℕ} (hK : 0 < K) {m : Type*} [Fintype m]
    (dbar : Fin len → Matrix (Fin K) m ℝ) (s : ℕ) : List (Finset m) :=
  List.ofFn fun t : Fin (min s len) ↦
    alg2SeedSupport (dbar ⟨t.1, lt_of_lt_of_le t.2 (Nat.min_le_right s len)⟩) hK

lemma alg2Cuts_def {len K : ℕ} (hK : 0 < K) {m : Type*} [Fintype m]
    (dbar : Fin len → Matrix (Fin K) m ℝ) (s : ℕ) :
    alg2Cuts hK dbar s = List.ofFn fun t : Fin (min s len) ↦
      alg2SeedSupport (dbar ⟨t.1, lt_of_lt_of_le t.2 (Nat.min_le_right s len)⟩) hK := by rfl

lemma mem_alg2Cuts_iff {len K : ℕ} {hK : 0 < K} {m : Type*} [Fintype m]
    {dbar : Fin len → Matrix (Fin K) m ℝ} {s : ℕ} {G : Finset m} :
    G ∈ alg2Cuts hK dbar s ↔ ∃ t : Fin len, t.1 < s ∧ G = alg2SeedSupport (dbar t) hK := by
  rw [alg2Cuts_def, List.mem_ofFn]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨⟨t.1, lt_of_lt_of_le t.2 (Nat.min_le_right s len)⟩,
      lt_of_lt_of_le t.2 (Nat.min_le_left s len), rfl⟩
  · rintro ⟨t, hts, rfl⟩
    exact ⟨⟨t.1, lt_min hts t.isLt⟩, rfl⟩

/-- Running best `(z^{Alg}, v^{Alg})` after iteration `s` (`alg:Dbar-alg_Exact`, Lines 12–14). -/
noncomputable def alg2StepState {len : ℕ} {m : Type*} [Fintype m]
    (len_pos : 0 < len) (barV : Fin len → m → ℝ) : ℕ → ℕ × (m → ℝ)
  | 0 => let v0 := barV ⟨0, len_pos⟩
    ((@Finset.filter m (fun i ↦ v0 i = 1) (Classical.decPred _) Finset.univ).card, v0)
  | s + 1 =>
    let prev := alg2StepState len_pos barV s
    if hs : s + 1 < len then
      let vs := barV ⟨s + 1, hs⟩
      let cs := (@Finset.filter m (fun i ↦ vs i = 1) (Classical.decPred _) Finset.univ).card
      if prev.1 < cs then (cs, vs) else prev
    else prev

lemma alg2StepState_zero {len : ℕ} {m : Type*} [Fintype m]
    (len_pos : 0 < len) (barV : Fin len → m → ℝ) :
    alg2StepState len_pos barV 0 =
      ((@Finset.filter m (fun i ↦ barV ⟨0, len_pos⟩ i = 1)
        (Classical.decPred _) Finset.univ).card, barV ⟨0, len_pos⟩) := by rfl

lemma alg2StepState_succ {len : ℕ} {m : Type*} [Fintype m]
    (len_pos : 0 < len) (barV : Fin len → m → ℝ) (s : ℕ) :
    alg2StepState len_pos barV (s + 1) =
      let prev := alg2StepState len_pos barV s
      if hs : s + 1 < len then
        let vs := barV ⟨s + 1, hs⟩
        let cs := (@Finset.filter m (fun i ↦ vs i = 1) (Classical.decPred _) Finset.univ).card
        if prev.1 < cs then (cs, vs) else prev
      else prev := by rfl

/-- Literal Algorithm 2 iteration (`alg:Dbar-alg_Exact`, Lines 4–10): each row `Dbar k` solves
the weighted cut-constrained reduced MIP (allowing arbitrary tie-breaking where `w^k_i = 0`),
and `(barV, barU)` solves `Clique(Dbar, θ)`. -/
def IsAlg2Step {K : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : Fin K → n → ℝ)
    (τ M θ : ℝ) (cuts : List (Finset m)) (Dbar : Matrix (Fin K) m ℝ)
    (barV : m → ℝ) (barU : Fin K → ℝ) : Prop :=
  (∀ k : Fin K,
    (∃ eps : n → ℝ, IsReducedMipFeasible l A b (xhat k) τ M (Dbar k) eps) ∧
    IsAlg2CutSatisfying cuts (Dbar k) ∧
    ∀ v : m → ℝ, (∃ eps : n → ℝ, IsReducedMipFeasible l A b (xhat k) τ M v eps) →
      IsAlg2CutSatisfying cuts v →
      alg2Weights Dbar k ⬝ᵥ v ≤ alg2Weights Dbar k ⬝ᵥ Dbar k) ∧
  IsBicliqueOptimal Dbar θ barV barU

lemma isAlg2Step_def {K : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : Fin K → n → ℝ)
    (τ M θ : ℝ) (cuts : List (Finset m)) (Dbar : Matrix (Fin K) m ℝ)
    (barV : m → ℝ) (barU : Fin K → ℝ) :
    IsAlg2Step l A b xhat τ M θ cuts Dbar barV barU =
      ((∀ k : Fin K,
        (∃ eps : n → ℝ, IsReducedMipFeasible l A b (xhat k) τ M (Dbar k) eps) ∧
        IsAlg2CutSatisfying cuts (Dbar k) ∧
        ∀ v : m → ℝ, (∃ eps : n → ℝ, IsReducedMipFeasible l A b (xhat k) τ M v eps) →
          IsAlg2CutSatisfying cuts v →
          alg2Weights Dbar k ⬝ᵥ v ≤ alg2Weights Dbar k ⬝ᵥ Dbar k) ∧
      IsBicliqueOptimal Dbar θ barV barU) := by rfl

lemma isAlg2Step_iff {K : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : Fin K → n → ℝ}
    {τ M θ : ℝ} {cuts : List (Finset m)} {Dbar : Matrix (Fin K) m ℝ}
    {barV : m → ℝ} {barU : Fin K → ℝ} :
    IsAlg2Step l A b xhat τ M θ cuts Dbar barV barU ↔
      (∀ k : Fin K,
        (∃ eps : n → ℝ, IsReducedMipFeasible l A b (xhat k) τ M (Dbar k) eps) ∧
        IsAlg2CutSatisfying cuts (Dbar k) ∧
        ∀ v : m → ℝ, (∃ eps : n → ℝ, IsReducedMipFeasible l A b (xhat k) τ M v eps) →
          IsAlg2CutSatisfying cuts v →
          alg2Weights Dbar k ⬝ᵥ v ≤ alg2Weights Dbar k ⬝ᵥ Dbar k) ∧
      IsBicliqueOptimal Dbar θ barV barU := by rfl

/-- Repaired Algorithm 2 iteration: satisfies `IsAlg2Step` and additionally enforces `v^k_i = 0`
whenever `w^k_i = 0` for `k ≥ 2` (`k.1 ≠ 0` in 0-indexed `Fin K`). -/
def IsAlg2StrictStep {K : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : Fin K → n → ℝ)
    (τ M θ : ℝ) (cuts : List (Finset m)) (Dbar : Matrix (Fin K) m ℝ)
    (barV : m → ℝ) (barU : Fin K → ℝ) : Prop :=
  IsAlg2Step l A b xhat τ M θ cuts Dbar barV barU ∧
    ∀ k : Fin K, k.1 ≠ 0 → ∀ i : m, alg2Weights Dbar k i = 0 → Dbar k i = 0

lemma isAlg2StrictStep_def {K : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : Fin K → n → ℝ)
    (τ M θ : ℝ) (cuts : List (Finset m)) (Dbar : Matrix (Fin K) m ℝ)
    (barV : m → ℝ) (barU : Fin K → ℝ) :
    IsAlg2StrictStep l A b xhat τ M θ cuts Dbar barV barU =
      (IsAlg2Step l A b xhat τ M θ cuts Dbar barV barU ∧
        ∀ k : Fin K, k.1 ≠ 0 → ∀ i : m, alg2Weights Dbar k i = 0 → Dbar k i = 0) := by rfl

lemma isAlg2StrictStep_iff {K : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : Fin K → n → ℝ}
    {τ M θ : ℝ} {cuts : List (Finset m)} {Dbar : Matrix (Fin K) m ℝ}
    {barV : m → ℝ} {barU : Fin K → ℝ} :
    IsAlg2StrictStep l A b xhat τ M θ cuts Dbar barV barU ↔
      IsAlg2Step l A b xhat τ M θ cuts Dbar barV barU ∧
        ∀ k : Fin K, k.1 ≠ 0 → ∀ i : m, alg2Weights Dbar k i = 0 → Dbar k i = 0 := by rfl

/-- Finite execution trace of literal Algorithm 2 (`alg:Dbar-alg_Exact`). -/
structure Alg2Run {K : ℕ} [NeZero K] {m n : Type*} [Fintype m] [Fintype n]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : Fin K → n → ℝ)
    (τ M θ : ℝ) where
  /-- Number of iterations executed in the trace. -/
  len : ℕ
  len_pos : 0 < len
  /-- Matrix `Dbar^(s)` of binary row vectors generated at iteration `s`. -/
  dbar : Fin len → Matrix (Fin K) m ℝ
  /-- Selected active-constraint vector `barV^(s)` from `Clique(Dbar^(s), θ)`. -/
  barV : Fin len → m → ℝ
  /-- Selected covered-point indicator `barU^(s)` from `Clique(Dbar^(s), θ)`. -/
  barU : Fin len → Fin K → ℝ
  step_ok : ∀ s : Fin len,
    IsAlg2Step l A b xhat τ M θ
      (alg2Cuts (Nat.pos_of_ne_zero (NeZero.ne K)) dbar s.1)
      (dbar s) (barV s) (barU s)
  while_ok : ∀ s : Fin len, ∀ _ : s.1 + 1 < len,
    (alg2StepState len_pos barV s.1).1 ≤
      (alg2SeedSupport (dbar s) (Nat.pos_of_ne_zero (NeZero.ne K))).card

/-- Finite execution trace of repaired Algorithm 2 (`IsAlg2StrictStep`). -/
structure Alg2StrictRun {K : ℕ} [NeZero K] {m n : Type*} [Fintype m] [Fintype n]
    (l : ENNReal) (A : Matrix m n ℝ) (b : m → ℝ) (xhat : Fin K → n → ℝ)
    (τ M θ : ℝ) extends Alg2Run l A b xhat τ M θ where
  strict_ok : ∀ s : Fin len,
    IsAlg2StrictStep l A b xhat τ M θ
      (alg2Cuts (Nat.pos_of_ne_zero (NeZero.ne K)) dbar s.1)
      (dbar s) (barV s) (barU s)

/-- Running incumbent objective `z^{Alg}` at the end of iteration `s`. -/
noncomputable def Alg2Run.zAfter {K : ℕ} [NeZero K] {m n : Type*} [Fintype m] [Fintype n]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : Fin K → n → ℝ}
    {τ M θ : ℝ} (run : Alg2Run l A b xhat τ M θ) (s : Fin run.len) : ℕ :=
  (alg2StepState run.len_pos run.barV s.1).1

/-- Running incumbent vector `v^{Alg}` at the end of iteration `s`. -/
noncomputable def Alg2Run.vAfter {K : ℕ} [NeZero K] {m n : Type*} [Fintype m] [Fintype n]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : Fin K → n → ℝ}
    {τ M θ : ℝ} (run : Alg2Run l A b xhat τ M θ) (s : Fin run.len) : m → ℝ :=
  (alg2StepState run.len_pos run.barV s.1).2

/-- Final incumbent objective `z^{Alg}` returned by `run`. -/
noncomputable def Alg2Run.zAlg {K : ℕ} [NeZero K] {m n : Type*} [Fintype m] [Fintype n]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : Fin K → n → ℝ}
    {τ M θ : ℝ} (run : Alg2Run l A b xhat τ M θ) : ℕ :=
  (alg2StepState run.len_pos run.barV (run.len - 1)).1

/-- Final incumbent vector `v^{Alg}` returned by `run`. -/
noncomputable def Alg2Run.vAlg {K : ℕ} [NeZero K] {m n : Type*} [Fintype m] [Fintype n]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : Fin K → n → ℝ}
    {τ M θ : ℝ} (run : Alg2Run l A b xhat τ M θ) : m → ℝ :=
  (alg2StepState run.len_pos run.barV (run.len - 1)).2

/-- Maximality / termination of `run`: after the final iteration, either `|G_{r+1}| < z^{Alg}`
or the cut-constrained subproblem at `xhat 0` is infeasible. -/
def Alg2Run.IsMaximal {K : ℕ} [NeZero K] {m n : Type*} [Fintype m] [Fintype n]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : Fin K → n → ℝ}
    {τ M θ : ℝ} (run : Alg2Run l A b xhat τ M θ) : Prop :=
  let sLast : Fin run.len := ⟨run.len - 1, Nat.sub_lt run.len_pos Nat.one_pos⟩
  (alg2SeedSupport (run.dbar sLast) (Nat.pos_of_ne_zero (NeZero.ne K))).card < run.zAlg ∨
    ¬ ∃ v : m → ℝ, (∃ eps : n → ℝ, IsReducedMipFeasible l A b (xhat 0) τ M v eps) ∧
      IsAlg2CutSatisfying
        (alg2Cuts (Nat.pos_of_ne_zero (NeZero.ne K)) run.dbar run.len) v

lemma alg2Run_isMaximal_def {K : ℕ} [NeZero K] {m n : Type*} [Fintype m] [Fintype n]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : Fin K → n → ℝ}
    {τ M θ : ℝ} (run : Alg2Run l A b xhat τ M θ) :
    run.IsMaximal =
      ((alg2SeedSupport (run.dbar ⟨run.len - 1, Nat.sub_lt run.len_pos Nat.one_pos⟩)
          (Nat.pos_of_ne_zero (NeZero.ne K))).card < run.zAlg ∨
        ¬ ∃ v : m → ℝ, (∃ eps : n → ℝ, IsReducedMipFeasible l A b (xhat 0) τ M v eps) ∧
          IsAlg2CutSatisfying
            (alg2Cuts (Nat.pos_of_ne_zero (NeZero.ne K)) run.dbar run.len) v) := by rfl

end Alg2Defs

lemma alg2Run_zAfter_def {K : ℕ} [NeZero K] {m n : Type*} [Fintype m] [Fintype n]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : Fin K → n → ℝ}
    {τ M θ : ℝ} (run : Alg2Run l A b xhat τ M θ) (s : Fin run.len) :
    run.zAfter s = (alg2StepState run.len_pos run.barV s.1).1 := by rfl

lemma alg2Run_vAfter_def {K : ℕ} [NeZero K] {m n : Type*} [Fintype m] [Fintype n]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : Fin K → n → ℝ}
    {τ M θ : ℝ} (run : Alg2Run l A b xhat τ M θ) (s : Fin run.len) :
    run.vAfter s = (alg2StepState run.len_pos run.barV s.1).2 := by rfl

lemma alg2Run_zAlg_def {K : ℕ} [NeZero K] {m n : Type*} [Fintype m] [Fintype n]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : Fin K → n → ℝ}
    {τ M θ : ℝ} (run : Alg2Run l A b xhat τ M θ) :
    run.zAlg = (alg2StepState run.len_pos run.barV (run.len - 1)).1 := by rfl

lemma alg2Run_vAlg_def {K : ℕ} [NeZero K] {m n : Type*} [Fintype m] [Fintype n]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : Fin K → n → ℝ}
    {τ M θ : ℝ} (run : Alg2Run l A b xhat τ M θ) :
    run.vAlg = (alg2StepState run.len_pos run.barV (run.len - 1)).2 := by rfl

/-! ### Repaired Proposition 8 (`prop:exactness2`) -/

section RepairedExactness

private lemma alg2StepState_succ_fst_le {len : ℕ} {m : Type*} [Fintype m]
    (len_pos : 0 < len) (barV : Fin len → m → ℝ) (s : ℕ) :
    (alg2StepState len_pos barV s).1 ≤ (alg2StepState len_pos barV (s + 1)).1 := by
  rw [alg2StepState_succ]; dsimp only
  split_ifs with hs hlt
  · exact hlt.le
  all_goals exact le_rfl

private lemma alg2StepState_fst_mono {len : ℕ} {m : Type*} [Fintype m]
    (len_pos : 0 < len) (barV : Fin len → m → ℝ) {t s : ℕ} (hts : t ≤ s) :
    (alg2StepState len_pos barV t).1 ≤ (alg2StepState len_pos barV s).1 := by
  induction s with
  | zero => rw [Nat.le_zero.mp hts]
  | succ s ih =>
    rcases Nat.eq_or_lt_of_le hts with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (alg2StepState_succ_fst_le len_pos barV s)

private lemma card_binSupp_le_alg2StepState_fst {len : ℕ} {m : Type*} [Fintype m]
    (len_pos : 0 < len) (barV : Fin len → m → ℝ) (s : Fin len) :
    (binSupp (barV s)).card ≤ (alg2StepState len_pos barV s.1).1 := by
  rcases Nat.eq_zero_or_pos s.1 with hs0 | hspos
  · have hEq : s = ⟨0, len_pos⟩ := Fin.ext hs0
    rw [hEq, alg2StepState_zero]; rfl
  · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hspos.ne'
    have hlt : t + 1 < len := by omega
    have hEq : s = ⟨t + 1, hlt⟩ := Fin.ext ht
    rw [hEq, alg2StepState_succ]; dsimp only
    simp only [hlt, ↓reduceDIte]
    split_ifs with hlt2
    · rfl
    · exact Nat.not_lt.mp hlt2

private lemma exists_le_alg2StepState_eq {len : ℕ} {m : Type*} [Fintype m]
    (len_pos : 0 < len) (barV : Fin len → m → ℝ) (s : ℕ) :
    ∃ t : Fin len, t.1 ≤ s ∧
      alg2StepState len_pos barV s = ((binSupp (barV t)).card, barV t) := by
  induction s with
  | zero => exact ⟨⟨0, len_pos⟩, le_rfl, alg2StepState_zero len_pos barV⟩
  | succ s ih =>
    rw [alg2StepState_succ]; dsimp only
    split_ifs with hs hlt
    · exact ⟨⟨s + 1, hs⟩, le_rfl, rfl⟩
    · obtain ⟨t, hts, hEq⟩ := ih; exact ⟨t, hts.trans (Nat.le_succ s), hEq⟩
    · obtain ⟨t, hts, hEq⟩ := ih; exact ⟨t, hts.trans (Nat.le_succ s), hEq⟩

private lemma alg2Weights_nonneg {K : ℕ} {m : Type*} [Fintype m]
    {Dbar : Matrix (Fin K) m ℝ} (hD : ∀ ℓ i, 0 ≤ Dbar ℓ i) (k : Fin K) (i : m) :
    0 ≤ alg2Weights Dbar k i := by
  rw [alg2Weights_def]; dsimp only
  split_ifs with hk hnorm
  · norm_num
  · norm_num
  · refine mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) ?_
    rw [alg2Theta_def]
    exact Finset.sum_nonneg fun ℓ _ ↦ hD ℓ i

private lemma alg2Weights_eq_zero_iff {K : ℕ} {m : Type*} [Fintype m]
    {Dbar : Matrix (Fin K) m ℝ} (hD : ∀ ℓ i, 0 ≤ Dbar ℓ i)
    {k : Fin K} (hk : k.1 ≠ 0) (i : m) :
    alg2Weights Dbar k i = 0 ↔ ∀ ℓ : Fin K, ℓ.1 < k.1 → Dbar ℓ i = 0 := by
  rw [alg2Weights_def]; dsimp only
  simp only [hk, ↓reduceIte]
  have hsum_iff : alg2Theta Dbar k i = 0 ↔ ∀ ℓ : Fin K, ℓ.1 < k.1 → Dbar ℓ i = 0 := by
    rw [alg2Theta_def]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun ℓ _ ↦ hD ℓ i]
    constructor
    · intro h ℓ hlt
      exact h ℓ ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ _, hlt⟩)
    · intro h ℓ hmem
      exact h ℓ ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hmem).2
  split_ifs with hnorm
  · have hθ0 : alg2Theta Dbar k = 0 := by
      ext j
      simpa using congrArg (fun z : PiLp 2 (fun _ : m ↦ ℝ) ↦ z.ofLp j) (norm_eq_zero.mp hnorm)
    refine ⟨fun _ ↦ hsum_iff.mp (congrFun hθ0 i), fun _ ↦ rfl⟩
  · have hpos : (0 : ℝ) < (‖WithLp.toLp 2 (alg2Theta Dbar k)‖)⁻¹ :=
      inv_pos.mpr (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnorm))
    change (‖WithLp.toLp 2 (alg2Theta Dbar k)‖)⁻¹ * alg2Theta Dbar k i = 0 ↔ _
    rw [mul_eq_zero, or_iff_right hpos.ne', hsum_iff]

private lemma isIOMipFeasible_of_alg2Biclique {K : ℕ} [NeZero K] {m n : Type*}
    [Fintype n] {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ}
    {xhat : Fin K → n → ℝ} {τ M1 M2 M θ : ℝ} {Dbar : Matrix (Fin K) m ℝ}
    {barV : m → ℝ} {barU : Fin K → ℝ}
    (hθ : 0 < θ) (hM1 : IsValidBigM1 A b M1) (hM2 : IsValidBigM2 l A b xhat τ M2)
    (hred : ∀ k : Fin K, ∃ eps : n → ℝ, IsReducedMipFeasible l A b (xhat k) τ M (Dbar k) eps)
    (hclq : IsBicliqueFeasible Dbar θ barV barU) :
    ∃ eps' : Fin K → n → ℝ, IsIOMipFeasible l A b xhat τ θ M1 M2 barV barU eps' := by
  classical
  obtain ⟨hv, hu, hZero, hcard⟩ := isBicliqueFeasible_iff.mp hclq
  have hKpos : (0 : ℝ) < (Fintype.card (Fin K) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hex_k0 : ∃ k0 : Fin K, barU k0 = 1 := by
    by_contra hnone; push Not at hnone
    have hsum0 : ∑ k : Fin K, barU k = 0 :=
      Finset.sum_eq_zero fun k _ ↦ (hu k).eq_zero_of_ne_one (hnone k)
    linarith [mul_pos hθ hKpos]
  obtain ⟨k0, hk0⟩ := hex_k0
  let epsOf : Fin K → n → ℝ := fun k ↦ (hred k).choose
  let xstar : n → ℝ := xhat k0 - epsOf k0
  have hxstar : xstar ∈ freeIneqFeasibleSet A b :=
    fun i ↦ ((isReducedMipFeasible_iff.mp (hred k0).choose_spec).2.1 i).1
  let eps' : Fin K → n → ℝ := fun k ↦ if barU k = 1 then epsOf k else xhat k - xstar
  refine ⟨eps', isIOMipFeasible_iff.mpr ⟨hv, hu, fun i k ↦ ?_, fun k ↦ ?_, hcard⟩⟩
  · by_cases hk : barU k = 1
    · have hxk : xhat k - eps' k = xhat k - epsOf k := by simp [eps', hk]
      have hfeas_k := isReducedMipFeasible_iff.mp (hred k).choose_spec
      refine ⟨hxk ▸ (hfeas_k.2.1 i).1, ?_⟩
      rcases (Optimization.isBinary_iff _).mp (hv i) with h0 | h1
      · rw [hxk, h0, sub_zero, mul_one]
        linarith [(isValidBigM1_iff.mp hM1).2 _ (fun j ↦ (hfeas_k.2.1 j).1) i]
      · have hD1 : Dbar k i = 1 := (hfeas_k.1 i).eq_one_of_ne_zero fun hD0 ↦ by
          linarith [hZero k i hD0, hk, h1]
        have hle := (hfeas_k.2.1 i).2
        rw [hD1, sub_self, mul_zero, add_zero] at hle
        rw [hxk, h1, sub_self, mul_zero, add_zero]; exact hle
    · have hxk : xhat k - eps' k = xstar := by simp [eps', hk]
      rw [hxk]
      refine ⟨hxstar.le_mulVec i, ?_⟩
      rcases (Optimization.isBinary_iff _).mp (hv i) with h0 | h1
      · rw [h0, sub_zero, mul_one]
        linarith [(isValidBigM1_iff.mp hM1).2 xstar hxstar i]
      · have hD1 : Dbar k0 i = 1 :=
          ((isReducedMipFeasible_iff.mp (hred k0).choose_spec).1 i).eq_one_of_ne_zero fun hD0 ↦ by
            linarith [hZero k0 i hD0, hk0, h1]
        have hle := ((isReducedMipFeasible_iff.mp (hred k0).choose_spec).2.1 i).2
        rw [hD1, sub_self, mul_zero, add_zero] at hle
        rw [h1, sub_self, mul_zero, add_zero]; exact hle
  · by_cases hk : barU k = 1
    · simp only [eps', hk, ↓reduceIte, sub_self, mul_zero, add_zero]
      exact (isReducedMipFeasible_iff.mp (hred k).choose_spec).2.2
    · have h0 : barU k = 0 := (hu k).eq_zero_of_ne_one hk
      have heps_eq : eps' k = xhat k - xstar := by simp [eps', hk]
      rw [heps_eq, h0, sub_zero, mul_one]
      exact (isValidBigM2_iff.mp hM2).2 xstar hxstar k

private lemma isReducedMipFeasible_of_mqio {m n kIdx : Type*} [Fintype n] [Fintype kIdx]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : kIdx → n → ℝ}
    {τ θ M1 M2 M : ℝ} {v : m → ℝ} {u : kIdx → ℝ} {eps : kIdx → n → ℝ}
    (hM : M1 ≤ M) (hfeas : IsIOMipFeasible l A b xhat τ θ M1 M2 v u eps)
    {k : kIdx} (huk : u k = 1) :
    IsReducedMipFeasible l A b (xhat k) τ M v (eps k) := by
  obtain ⟨hv, -, hAb, heps, -⟩ := isIOMipFeasible_iff.mp hfeas
  refine isReducedMipFeasible_iff.mpr ⟨hv, fun i ↦ ⟨(hAb i k).1, ?_⟩, ?_⟩
  · have hle := (hAb i k).2
    rcases (Optimization.isBinary_iff _).mp (hv i) with h0 | h1
    · rw [h0, sub_zero, mul_one] at hle ⊢; linarith
    · rw [h1, sub_self, mul_zero, add_zero] at hle ⊢; exact hle
  · have hle := heps k; rwa [huk, sub_self, mul_zero, add_zero] at hle

private lemma alg2Run_seed_injective {K : ℕ} [NeZero K] {m n : Type*} [Fintype m] [Fintype n]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : Fin K → n → ℝ}
    {τ M θ : ℝ} (run : Alg2Run l A b xhat τ M θ) :
    Function.Injective fun s : Fin run.len ↦
      run.dbar s ⟨0, Nat.pos_of_ne_zero (NeZero.ne K)⟩ := by
  let hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  suffices hlt : ∀ {s₁ s₂ : Fin run.len}, s₁.1 < s₂.1 →
      run.dbar s₁ ⟨0, hK⟩ ≠ run.dbar s₂ ⟨0, hK⟩ by
    intro s₁ s₂ hEq
    rcases lt_trichotomy s₁.1 s₂.1 with h | h | h
    · exact False.elim (hlt h hEq)
    · exact Fin.ext h
    · exact False.elim (hlt h hEq.symm)
  intro s₁ s₂ hs12 hEq
  let G := alg2SeedSupport (run.dbar s₁) hK
  have hGmem : G ∈ alg2Cuts hK run.dbar s₂.1 :=
    mem_alg2Cuts_iff.mpr ⟨s₁, hs12, rfl⟩
  have hcut := (isAlg2Step_iff.mp (run.step_ok s₂)).1 ⟨0, hK⟩ |>.2.1 G hGmem
  have hsum : ∑ i ∈ G, run.dbar s₂ ⟨0, hK⟩ i = (G.card : ℝ) := by
    calc
      ∑ i ∈ G, run.dbar s₂ ⟨0, hK⟩ i = ∑ i ∈ G, (1 : ℝ) :=
        Finset.sum_congr rfl fun i hi ↦ by rw [← hEq]; exact mem_alg2SeedSupport_iff.mp hi
      _ = (G.card : ℝ) := by simp
  linarith

private lemma alg2Run_vStar_cuts_of_ne {K : ℕ} [NeZero K] {m n : Type*}
    [Fintype m] [Fintype n] {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ}
    {xhat : Fin K → n → ℝ} {τ M θ : ℝ} (run : Alg2Run l A b xhat τ M θ)
    {vStar : m → ℝ} {eps0 : n → ℝ}
    (hvStar_feas : IsReducedMipFeasible l A b (xhat 0) τ M vStar eps0) :
    ∀ s ≤ run.len,
      (∀ t : Fin run.len, t.1 < s →
        run.dbar t ⟨0, Nat.pos_of_ne_zero (NeZero.ne K)⟩ ≠ vStar) →
      IsAlg2CutSatisfying (alg2Cuts (Nat.pos_of_ne_zero (NeZero.ne K)) run.dbar s) vStar ∧
        ∀ t : Fin run.len, t.1 < s →
          (binSupp vStar).card ≤
            (alg2SeedSupport (run.dbar t) (Nat.pos_of_ne_zero (NeZero.ne K))).card := by
  let hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  classical
  have hvBin : ∀ i, Optimization.IsBinary (vStar i) := (isReducedMipFeasible_iff.mp hvStar_feas).1
  intro s
  induction s with
  | zero =>
    intro _ _
    exact ⟨isAlg2CutSatisfying_iff.mpr fun G hG ↦ by
      obtain ⟨t, ht0, -⟩ := mem_alg2Cuts_iff.mp hG; exact False.elim (Nat.not_lt_zero _ ht0),
      fun t ht0 ↦ False.elim (Nat.not_lt_zero _ ht0)⟩
  | succ s ih =>
    intro hs hne
    have hsLe : s ≤ run.len := (Nat.le_succ s).trans hs
    obtain ⟨ihCut, ihCard⟩ := ih hsLe fun t hts ↦ hne t (hts.trans (Nat.lt_succ_self s))
    let ts : Fin run.len := ⟨s, hs⟩
    have hstep := (isAlg2Step_iff.mp (run.step_ok ts)).1 ⟨0, hK⟩
    have hx0Eq : xhat ⟨0, hK⟩ = xhat 0 := congrArg xhat (Fin.ext rfl)
    have hmax := hstep.2.2 vStar ⟨eps0, hx0Eq ▸ hvStar_feas⟩ ihCut
    have hw0 : alg2Weights (run.dbar ts) ⟨0, hK⟩ = fun _ ↦ 1 := by
      rw [alg2Weights_def]; simp
    rw [hw0] at hmax
    have hD0Bin : ∀ i, Optimization.IsBinary (run.dbar ts ⟨0, hK⟩ i) :=
      (isReducedMipFeasible_iff.mp hstep.1.choose_spec).1
    have hsumStar : (fun _ : m ↦ (1 : ℝ)) ⬝ᵥ vStar = ((binSupp vStar).card : ℝ) := by
      simpa [dotProduct] using sum_binary_eq_card_binSupp vStar hvBin
    have hsumTs : (fun _ : m ↦ (1 : ℝ)) ⬝ᵥ run.dbar ts ⟨0, hK⟩ =
        ((alg2SeedSupport (run.dbar ts) hK).card : ℝ) := by
      simpa [dotProduct, alg2SeedSupport_def, binSupp] using
        sum_binary_eq_card_binSupp (run.dbar ts ⟨0, hK⟩) hD0Bin
    have hcardLe : (binSupp vStar).card ≤ (alg2SeedSupport (run.dbar ts) hK).card := by
      rw [hsumStar, hsumTs] at hmax; exact Nat.cast_le.mp hmax
    refine ⟨isAlg2CutSatisfying_iff.mpr fun G hG ↦ ?_, fun t ht ↦ ?_⟩
    · obtain ⟨t, hts, rfl⟩ := mem_alg2Cuts_iff.mp hG
      rcases Nat.lt_succ_iff_lt_or_eq.mp hts with hlt | heq
      · exact ihCut _ (mem_alg2Cuts_iff.mpr ⟨t, hlt, rfl⟩)
      · have htEq : t = ts := Fin.ext heq
        subst htEq
        have hnotSub : ¬ (alg2SeedSupport (run.dbar ts) hK ⊆ binSupp vStar) := fun hsub ↦ by
          have hEqSupp : alg2SeedSupport (run.dbar ts) hK = binSupp vStar :=
            Finset.eq_of_subset_of_card_le hsub hcardLe
          exact hne ts (Nat.lt_succ_self s)
            (eq_of_binary_binSupp_eq hD0Bin hvBin hEqSupp)
        obtain ⟨i0, hi0G, hi0Not⟩ := Finset.not_subset.mp hnotSub
        have hi0Zero : vStar i0 = 0 :=
          (hvBin i0).eq_zero_of_ne_one (fun h1 ↦ hi0Not (mem_binSupp_iff.mpr h1))
        have hsumSplit : ∑ i ∈ alg2SeedSupport (run.dbar ts) hK, vStar i ≤
            ∑ i ∈ (alg2SeedSupport (run.dbar ts) hK).erase i0, (1 : ℝ) := by
          rw [← Finset.add_sum_erase _ _ hi0G, hi0Zero, zero_add]
          exact Finset.sum_le_sum fun i _ ↦ (hvBin i).le_one
        have hcardPos : 1 ≤ (alg2SeedSupport (run.dbar ts) hK).card :=
          Finset.card_pos.mpr ⟨i0, hi0G⟩
        rw [Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.card_erase_of_mem hi0G] at hsumSplit
        have hcast : (((alg2SeedSupport (run.dbar ts) hK).card - 1 : ℕ) : ℝ) =
            ((alg2SeedSupport (run.dbar ts) hK).card : ℝ) - 1 := by
          rw [Nat.cast_sub hcardPos, Nat.cast_one]
        linarith
    · rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | heq
      · exact ihCard t hlt
      · have htEq : t = ts := Fin.ext heq
        rw [htEq]; exact hcardLe

private lemma alg2StrictStep_reaches_zStar {K : ℕ} [NeZero K] {m n : Type*}
    [Fintype m] [Fintype n] {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ}
    {xhat : Fin K → n → ℝ} {τ M1 M2 M θ : ℝ} {vStar : m → ℝ} {uStar : Fin K → ℝ}
    {epsStar : Fin K → n → ℝ} {cuts : List (Finset m)} {Dbar : Matrix (Fin K) m ℝ}
    {barV : m → ℝ} {barU : Fin K → ℝ}
    (hM : M1 ≤ M) (hfeas : IsIOMipFeasible l A b xhat τ θ M1 M2 vStar uStar epsStar)
    (hstep : IsAlg2StrictStep l A b xhat τ M θ cuts Dbar barV barU)
    (hcutStar : IsAlg2CutSatisfying cuts vStar)
    (hD0 : Dbar ⟨0, Nat.pos_of_ne_zero (NeZero.ne K)⟩ = vStar) :
    (binSupp vStar).card ≤ (binSupp barV).card := by
  let hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  obtain ⟨hvStar, huStar, -, -, hcardStar⟩ := isIOMipFeasible_iff.mp hfeas
  obtain ⟨hAlg, hStrict⟩ := isAlg2StrictStep_iff.mp hstep
  obtain ⟨hRows, hClq⟩ := isAlg2Step_iff.mp hAlg
  have hDnonneg : ∀ ℓ i, 0 ≤ Dbar ℓ i := fun ℓ i ↦
    ((isReducedMipFeasible_iff.mp (hRows ℓ).1.choose_spec).1 i).nonneg
  have hZeroOutAux : ∀ nk : ℕ, ∀ k : Fin K, k.1 = nk →
      ∀ i ∉ binSupp vStar, Dbar k i = 0 := by
    intro nk
    induction nk using Nat.strong_induction_on with
    | ind nk ih =>
      intro k hkn i hi
      rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
      · have hkEq : k = ⟨0, hK⟩ := Fin.ext hk0
        rw [hkEq, hD0]
        exact (hvStar i).eq_zero_of_ne_one fun h1 ↦ hi (mem_binSupp_iff.mpr h1)
      · refine hStrict k hkpos.ne' i ((alg2Weights_eq_zero_iff hDnonneg hkpos.ne' i).mpr ?_)
        intro ℓ hℓ
        exact ih ℓ.1 (hkn ▸ hℓ) ℓ rfl i hi
  have hZeroOut : ∀ k : Fin K, ∀ i ∉ binSupp vStar, Dbar k i = 0 :=
    fun k ↦ hZeroOutAux k.1 k rfl
  have hOneIn : ∀ k : Fin K, uStar k = 1 → ∀ i ∈ binSupp vStar, Dbar k i = 1 := by
    intro k huk i hi
    have hredStar := isReducedMipFeasible_of_mqio hM hfeas huk
    have hoptk := (hRows k).2.2 vStar ⟨epsStar k, hredStar⟩ hcutStar
    have hDkBin : ∀ j, Optimization.IsBinary (Dbar k j) :=
      (isReducedMipFeasible_iff.mp (hRows k).1.choose_spec).1
    rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
    · have hkEq : k = ⟨0, hK⟩ := Fin.ext hk0
      rw [hkEq, hD0]; exact mem_binSupp_iff.mp hi
    · have hw_pos : ∀ j ∈ binSupp vStar, 0 < alg2Weights Dbar k j := fun j hj ↦ by
        refine lt_of_le_of_ne (alg2Weights_nonneg hDnonneg k j) fun h0 ↦ ?_
        have h00 := (alg2Weights_eq_zero_iff hDnonneg hkpos.ne' j).mp h0.symm ⟨0, hK⟩ hkpos
        rw [hD0] at h00
        linarith [mem_binSupp_iff.mp hj]
      by_contra hne1
      have h0i : Dbar k i = 0 := (hDkBin i).eq_zero_of_ne_one hne1
      have hlt : alg2Weights Dbar k ⬝ᵥ Dbar k < alg2Weights Dbar k ⬝ᵥ vStar := by
        refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
        · by_cases hj : j ∈ binSupp vStar
          · have hvj1 : vStar j = 1 := mem_binSupp_iff.mp hj
            rw [hvj1, mul_one]
            exact mul_le_of_le_one_right (alg2Weights_nonneg hDnonneg k j) (hDkBin j).le_one
          · have hvj0 : vStar j = 0 :=
              (hvStar j).eq_zero_of_ne_one fun h1 ↦ hj (mem_binSupp_iff.mpr h1)
            rw [hZeroOut k j hj, hvj0]
        · rw [h0i, mem_binSupp_iff.mp hi, mul_zero, mul_one]
          exact hw_pos i hi
      linarith
  have hclqFeas : IsBicliqueFeasible Dbar θ vStar uStar :=
    isBicliqueFeasible_iff.mpr ⟨hvStar, huStar, fun k i hDki0 ↦ by
      by_cases huk : uStar k = 1
      · by_cases hvi : vStar i = 1
        · have h1 := hOneIn k huk i (mem_binSupp_iff.mpr hvi); linarith
        · linarith [(hvStar i).eq_zero_of_ne_one hvi]
      · linarith [(huStar k).eq_zero_of_ne_one huk, (hvStar i).le_one], hcardStar⟩
  have hsumLe := (isBicliqueOptimal_iff.mp hClq).2 vStar uStar hclqFeas
  have hbarVBin : ∀ i, Optimization.IsBinary (barV i) :=
    (isBicliqueFeasible_iff.mp (isBicliqueOptimal_iff.mp hClq).1).1
  rw [sum_binary_eq_card_binSupp vStar hvStar, sum_binary_eq_card_binSupp barV hbarVBin] at hsumLe
  exact Nat.cast_le.mp hsumLe

/-- **Repaired Proposition 8 (`prop:exactness2`)**: when `IsAlg2StrictStep` enforces
`w^k_i = 0 → v_i = 0` for `k ≥ 2`, under `0 < θ`, valid Big-$M$ constants `M₁, M₂`, `M₁ ≤ M`,
and an optimal `MQIO` solution `(vStar, uStar, epsStar)` with `uStar 0 = 1`, every maximal
`Alg2StrictRun` visits an iteration `s` with
`s.1 + 1 ≤ ∑ z ∈ Finset.Icc zStar (Fintype.card m), (alg2LevelSet l A b (xhat 0) τ M z).card`
achieving `zAfter s = zStar` and `zAlg = zStar` (and `vAfter s = vStar`, `vAlg = vStar` when
`vStar` is the unique optimal `v`-vector). -/
theorem prop_exactness2_repaired {K : ℕ} [NeZero K] {m n : Type*} [Fintype m] [Fintype n]
    {l : ENNReal} {A : Matrix m n ℝ} {b : m → ℝ} {xhat : Fin K → n → ℝ}
    {τ M1 M2 M θ : ℝ} {vStar : m → ℝ} {uStar : Fin K → ℝ} {epsStar : Fin K → n → ℝ}
    (hθ : 0 < θ) (hM1 : IsValidBigM1 A b M1) (hM2 : IsValidBigM2 l A b xhat τ M2)
    (hM : M1 ≤ M) (hopt : IsMQIOOptimal l A b xhat τ θ M1 M2 vStar uStar epsStar)
    (hu0 : uStar 0 = 1) (run : Alg2StrictRun l A b xhat τ M θ) (hmax : run.toAlg2Run.IsMaximal) :
    let zStar : ℕ := (@Finset.filter m (fun i ↦ vStar i = 1)
      (Classical.decPred _) Finset.univ).card
    ∃ s : Fin run.len,
      s.1 + 1 ≤ ∑ z ∈ Finset.Icc zStar (Fintype.card m),
        (alg2LevelSet l A b (xhat 0) τ M z).card ∧
      run.toAlg2Run.zAfter s = zStar ∧
      run.toAlg2Run.zAlg = zStar ∧
      ((∀ v' u' eps', IsIOMipFeasible l A b xhat τ θ M1 M2 v' u' eps' →
        ∑ i : m, v' i = ∑ i : m, vStar i → v' = vStar) →
        run.toAlg2Run.vAfter s = vStar ∧ run.toAlg2Run.vAlg = vStar) := by
  classical
  let hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  let r := run.toAlg2Run
  obtain ⟨hfeas, hmqioMax⟩ := isMQIOOptimal_iff.mp hopt
  have hvStarBin : ∀ i, Optimization.IsBinary (vStar i) := (isIOMipFeasible_iff.mp hfeas).1
  have hred0 : IsReducedMipFeasible l A b (xhat 0) τ M vStar (epsStar 0) :=
    isReducedMipFeasible_of_mqio hM hfeas hu0
  let zStar : ℕ := (binSupp vStar).card
  have hzAlg_le_all : ∀ s : Fin run.len, (binSupp (run.barV s)).card ≤ zStar := fun s ↦ by
    have hstep := isAlg2Step_iff.mp (r.step_ok s)
    obtain ⟨eps', hmip'⟩ := isIOMipFeasible_of_alg2Biclique hθ hM1 hM2
      (fun k ↦ (hstep.1 k).1) (isBicliqueOptimal_iff.mp hstep.2).1
    have hsumLe := hmqioMax (run.barV s) (run.barU s) eps' hmip'
    have hbarVBin : ∀ i, Optimization.IsBinary (run.barV s i) :=
      (isBicliqueFeasible_iff.mp (isBicliqueOptimal_iff.mp hstep.2).1).1
    rw [sum_binary_eq_card_binSupp (run.barV s) hbarVBin,
      sum_binary_eq_card_binSupp vStar hvStarBin] at hsumLe
    exact Nat.cast_le.mp hsumLe
  have hzAlg_le : r.zAlg ≤ zStar := by
    obtain ⟨t, -, hEq⟩ := exists_le_alg2StepState_eq r.len_pos r.barV (r.len - 1)
    rw [alg2Run_zAlg_def, hEq]
    exact hzAlg_le_all t
  have hexSeed : ∃ s : Fin run.len, r.dbar s ⟨0, hK⟩ = vStar := by
    by_contra hnone
    have hne : ∀ t : Fin run.len, t.1 < r.len → r.dbar t ⟨0, hK⟩ ≠ vStar :=
      fun t _ hEq ↦ hnone ⟨t, hEq⟩
    obtain ⟨hCutLen, hCardLen⟩ := alg2Run_vStar_cuts_of_ne r hred0 r.len le_rfl hne
    rcases alg2Run_isMaximal_def r ▸ hmax with hlt | hnofeas
    · let sLast : Fin run.len := ⟨r.len - 1, Nat.sub_lt r.len_pos Nat.one_pos⟩
      have hge := hCardLen sLast sLast.isLt
      have : zStar < zStar := lt_of_le_of_lt hge (lt_of_lt_of_le hlt hzAlg_le)
      exact lt_irrefl zStar this
    · exact hnofeas ⟨vStar, ⟨epsStar 0, hred0⟩, hCutLen⟩
  let hits : Finset (Fin run.len) := Finset.univ.filter fun s ↦ r.dbar s ⟨0, hK⟩ = vStar
  have hneHits : hits.Nonempty :=
    let ⟨s, hs⟩ := hexSeed; ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩⟩
  let s0 : Fin run.len := hits.min' hneHits
  have hs0_eq : r.dbar s0 ⟨0, hK⟩ = vStar :=
    (Finset.mem_filter.mp (Finset.min'_mem hits hneHits)).2
  have hs0_min : ∀ t : Fin run.len, t.1 < s0.1 → r.dbar t ⟨0, hK⟩ ≠ vStar := fun t hlt hEq ↦
    not_lt_of_ge (Finset.min'_le hits t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEq⟩)) hlt
  obtain ⟨hCut_s0, hCard_s0⟩ := alg2Run_vStar_cuts_of_ne r hred0 s0.1 s0.isLt.le hs0_min
  have hbarV_s0_ge : zStar ≤ (binSupp (r.barV s0)).card :=
    alg2StrictStep_reaches_zStar hM hfeas (run.strict_ok s0) hCut_s0 hs0_eq
  have hbarV_s0_eq : (binSupp (r.barV s0)).card = zStar :=
    le_antisymm (hzAlg_le_all s0) hbarV_s0_ge
  have hzAfter_s0 : r.zAfter s0 = zStar := by
    rw [alg2Run_zAfter_def]
    refine le_antisymm ?_ ?_
    · obtain ⟨t, -, hEq⟩ := exists_le_alg2StepState_eq r.len_pos r.barV s0.1
      rw [hEq]; exact hzAlg_le_all t
    · rw [← hbarV_s0_eq]; exact card_binSupp_le_alg2StepState_fst r.len_pos r.barV s0
  have hzAlg_eq : r.zAlg = zStar := by
    refine le_antisymm hzAlg_le ?_
    rw [alg2Run_zAlg_def, ← hzAfter_s0, alg2Run_zAfter_def]
    exact alg2StepState_fst_mono r.len_pos r.barV (Nat.le_sub_one_of_lt s0.isLt)
  let B : Finset ℕ := Finset.Icc zStar (Fintype.card m)
  let U : Finset (m → ℝ) := B.biUnion fun z ↦ alg2LevelSet l A b (xhat 0) τ M z
  let f : Fin (s0.1 + 1) → m → ℝ := fun t ↦
    r.dbar ⟨t.1, lt_of_lt_of_le t.2 s0.isLt⟩ ⟨0, hK⟩
  have hf_inj : Set.InjOn f (Finset.univ : Finset (Fin (s0.1 + 1))) := by
    intro a _ b _ hEq
    have hfin := alg2Run_seed_injective r hEq
    exact Fin.ext (Fin.mk.inj hfin)
  have hf_mem : ∀ t ∈ (Finset.univ : Finset (Fin (s0.1 + 1))), f t ∈ U := fun t _ ↦ by
    let ts : Fin run.len := ⟨t.1, lt_of_lt_of_le t.2 s0.isLt⟩
    have hx0Eq : xhat ⟨0, hK⟩ = xhat 0 := congrArg xhat (Fin.ext rfl)
    have hred_ts : ∃ eps, IsReducedMipFeasible l A b (xhat 0) τ M (f t) eps := by
      simpa [f, ts, hx0Eq] using (isAlg2Step_iff.mp (r.step_ok ts)).1 ⟨0, hK⟩ |>.1
    have hfBin : ∀ i, Optimization.IsBinary (f t i) :=
      (isReducedMipFeasible_iff.mp hred_ts.choose_spec).1
    let zt := (binSupp (f t)).card
    have hzt_sum : ∑ i : m, f t i = (zt : ℝ) := sum_binary_eq_card_binSupp (f t) hfBin
    have hzt_le : zt ≤ Fintype.card m := Finset.card_le_univ _
    have hzt_ge : zStar ≤ zt := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp t.isLt with hlt | heq
      · dsimp only [zStar]
        simpa [zt, f, ts, alg2SeedSupport_def, binSupp] using hCard_s0 ts hlt
      · have hEqS0 : ts = s0 := Fin.ext heq
        have hftStar : f t = vStar := by change r.dbar ts ⟨0, hK⟩ = vStar; rw [hEqS0, hs0_eq]
        simp [zt, zStar, hftStar]
    exact Finset.mem_biUnion.mpr ⟨zt, Finset.mem_Icc.mpr ⟨hzt_ge, hzt_le⟩,
      mem_alg2LevelSet_iff.mpr ⟨hred_ts, hzt_sum⟩⟩
  have hcardBound : s0.1 + 1 ≤ ∑ z ∈ B, (alg2LevelSet l A b (xhat 0) τ M z).card := by
    calc
      s0.1 + 1 = (Finset.univ : Finset (Fin (s0.1 + 1))).card := by simp
      _ ≤ U.card := Finset.card_le_card_of_injOn f hf_mem hf_inj
      _ ≤ ∑ z ∈ B, (alg2LevelSet l A b (xhat 0) τ M z).card := Finset.card_biUnion_le
  refine ⟨s0, hcardBound, hzAfter_s0, hzAlg_eq, fun huniq ↦ ?_⟩
  have huniqAt : ∀ s : Fin run.len, r.zAfter s = zStar → r.vAfter s = vStar := fun s hzs ↦ by
    obtain ⟨t, -, hEq⟩ := exists_le_alg2StepState_eq r.len_pos r.barV s.1
    have htCard : (binSupp (r.barV t)).card = zStar := by
      simpa [alg2Run_zAfter_def, hEq] using hzs
    have hstep := isAlg2Step_iff.mp (r.step_ok t)
    obtain ⟨eps', hmip'⟩ := isIOMipFeasible_of_alg2Biclique hθ hM1 hM2
      (fun k ↦ (hstep.1 k).1) (isBicliqueOptimal_iff.mp hstep.2).1
    have hbarVBin : ∀ i, Optimization.IsBinary (r.barV t i) :=
      (isBicliqueFeasible_iff.mp (isBicliqueOptimal_iff.mp hstep.2).1).1
    have hsumEq : ∑ i : m, r.barV t i = ∑ i : m, vStar i := by
      rw [sum_binary_eq_card_binSupp (r.barV t) hbarVBin,
        sum_binary_eq_card_binSupp vStar hvStarBin, htCard]
    have hvEq := huniq (r.barV t) (r.barU t) eps' hmip' hsumEq
    rw [alg2Run_vAfter_def, hEq]; exact hvEq
  let sLast : Fin run.len := ⟨r.len - 1, Nat.sub_lt r.len_pos Nat.one_pos⟩
  exact ⟨huniqAt s0 hzAfter_s0,
    by simpa [alg2Run_vAlg_def, alg2Run_vAfter_def] using huniqAt sLast hzAlg_eq⟩

end RepairedExactness

/-! ### `Fin 3` (`Fin 5 × Fin 3` square pyramid) `n`-vs-`m` counterexample -/

section Fin3Counterexample

private def pyrA : Matrix (Fin 5) (Fin 3) ℝ :=
  Matrix.of ![ ![-1, 0, 1], ![1, 0, 1], ![0, -1, 1], ![0, 1, 1], ![0, 0, -1] ]

private def pyrb : Fin 5 → ℝ := ![0, 0, 0, 0, -1]

private lemma pyrA_mulVec_apply (x : Fin 3 → ℝ) (i : Fin 5) :
    (pyrA *ᵥ x) i = match i with
      | 0 => -x 0 + x 2 | 1 => x 0 + x 2 | 2 => -x 1 + x 2
      | 3 => x 1 + x 2 | 4 => -x 2 := by
  fin_cases i <;> simp [pyrA, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

private lemma pyrA_feasible_iff {x : Fin 3 → ℝ} :
    IsFreeIneqPrimalFeasible pyrA pyrb x ↔
      x 0 ≤ x 2 ∧ -x 0 ≤ x 2 ∧ x 1 ≤ x 2 ∧ -x 1 ≤ x 2 ∧ x 2 ≤ 1 := by
  rw [isFreeIneqPrimalFeasible_iff]
  refine ⟨fun h ↦ ?_, fun ⟨h0, h1, h2, h3, h4⟩ i ↦ ?_⟩
  · have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
    norm_num [pyrA_mulVec_apply, pyrb] at h0 h1 h2 h3 h4
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · fin_cases i <;> norm_num [pyrA_mulVec_apply, pyrb] <;> linarith

private lemma pyrA_isRegular : IsRegularForwardLP ⊤ pyrA pyrb := by
  rw [isRegularForwardLP_iff]
  refine ⟨?_, ?_, isNonredundantConstraints_iff.mpr fun i ↦ ?_,
    isNormalizedRows_iff.mpr fun i ↦ ?_⟩
  · rw [Metric.isBounded_iff_subset_closedBall (c := (0 : Fin 3 → ℝ))]
    refine ⟨1, fun x hx ↦ ?_⟩
    obtain ⟨h0, h1, h2, h3, h4⟩ := pyrA_feasible_iff.mp hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro j; fin_cases j <;> simp [Real.norm_eq_abs, abs_le] <;> constructor <;> linarith
  · refine ⟨![0, 0, 0.5], mem_interior.mpr ⟨Metric.ball ![0, 0, 0.5] 0.1, fun x hx ↦ ?_,
      Metric.isOpen_ball, Metric.mem_ball_self (by norm_num)⟩⟩
    rw [Metric.mem_ball, dist_pi_lt_iff (by norm_num)] at hx
    have h0 := abs_lt.mp (by simpa [Real.dist_eq] using hx 0)
    have h1 := abs_lt.mp (by simpa [Real.dist_eq] using hx 1)
    have h2 := abs_lt.mp (by simpa [Real.dist_eq] using hx 2)
    exact pyrA_feasible_iff.mpr ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · let ws : Fin 5 → Fin 3 → ℝ :=
      ![ ![0.5, 0, 0.2], ![-0.5, 0, 0.2], ![0, 0.5, 0.2], ![0, -0.5, 0.2], ![0, 0, 2] ]
    refine ⟨ws i, fun j hj ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;>
        first | exact False.elim (hj rfl) | norm_num [ws, pyrA_mulVec_apply, pyrb]
    · fin_cases i <;> norm_num [ws, pyrA_mulVec_apply, pyrb]
  · let idx : Fin 5 → Fin 3 := ![0, 0, 1, 1, 2]
    exact norm_toLp_top_eq _ (fun j ↦ by fin_cases i <;> fin_cases j <;> norm_num [pyrA])
      (idx i) (by fin_cases i <;> norm_num [idx, pyrA])

private lemma pyrA_row4_zero_of_reducedMip {v : Fin 5 → ℝ} {eps : Fin 3 → ℝ}
    (hred : IsReducedMipFeasible ⊤ pyrA pyrb 0 0.5 2 v eps) : v 4 = 0 := by
  obtain ⟨hv, hAb, heps⟩ := isReducedMipFeasible_iff.mp hred
  have h2 : |eps 2| ≤ 0.5 := by
    have ha := (PiLp.norm_apply_le (WithLp.toLp ⊤ eps) 2).trans heps
    simpa [Real.norm_eq_abs] using ha
  have h2le : -0.5 ≤ eps 2 := (abs_le.mp h2).1
  have hle := (hAb 4).2
  norm_num [pyrA_mulVec_apply, pyrb] at hle
  rcases (Optimization.isBinary_iff _).mp (hv 4) with h0 | h1
  · exact h0
  · linarith

/-- Counterexample refuting the upper sum limit `n` in `prop:exactness2` (`main.tex:1067`): on the
regular `Fin 5 × Fin 3` square pyramid, `MQIO` attains `z^* = 4 > 3 = Fintype.card (Fin 3)`, so
`∑ z ∈ Finset.Icc z^* n, (alg2LevelSet ... z).card = 0 < run.len` for any `Alg2Run` (and a
maximal `Alg2StrictRun` exists achieving `z^{Alg} = 4` in `2` iterations). -/
theorem prop_exactness2_n_vs_m_counterexample :
    ∃ (A : Matrix (Fin 5) (Fin 3) ℝ) (b : Fin 5 → ℝ) (xhat : Fin 1 → Fin 3 → ℝ)
      (τ θ M1 M2 M : ℝ) (vStar : Fin 5 → ℝ) (uStar : Fin 1 → ℝ) (epsStar : Fin 1 → Fin 3 → ℝ)
      (run : Alg2StrictRun ⊤ A b xhat τ M θ),
      0 ≤ τ ∧ 0 < θ ∧ θ ≤ 1 ∧ IsRegularForwardLP ⊤ A b ∧ IsValidBigM1 A b M1 ∧
      IsValidBigM2 ⊤ A b xhat τ M2 ∧ M1 ≤ M ∧
      IsMQIOOptimal ⊤ A b xhat τ θ M1 M2 vStar uStar epsStar ∧ uStar 0 = 1 ∧
      Fintype.card (Fin 3) < (Finset.univ.filter fun i ↦ vStar i = 1).card ∧
      (∑ z ∈ Finset.Icc (Finset.univ.filter fun i ↦ vStar i = 1).card (Fintype.card (Fin 3)),
        (alg2LevelSet ⊤ A b (xhat 0) τ M z).card) = 0 ∧
      run.toAlg2Run.IsMaximal ∧ run.toAlg2Run.zAlg = 4 ∧
      ∀ rAny : Alg2Run ⊤ A b xhat τ M θ,
        (∑ z ∈ Finset.Icc (Finset.univ.filter fun i ↦ vStar i = 1).card (Fintype.card (Fin 3)),
          (alg2LevelSet ⊤ A b (xhat 0) τ M z).card) < rAny.len := by
  let xhat : Fin 1 → Fin 3 → ℝ := 0
  let vStar : Fin 5 → ℝ := ![1, 1, 1, 1, 0]
  let uStar : Fin 1 → ℝ := ![1]
  have hM1 : IsValidBigM1 pyrA pyrb 2 :=
    isValidBigM1_iff.mpr ⟨by norm_num, fun x hx i ↦ by
      obtain ⟨h0, h1, h2, h3, h4⟩ := pyrA_feasible_iff.mp hx
      fin_cases i <;> norm_num [pyrA_mulVec_apply, pyrb] <;> linarith⟩
  have hM2 : IsValidBigM2 ⊤ pyrA pyrb xhat 0.5 1 :=
    isValidBigM2_iff.mpr ⟨by norm_num, fun x hx k ↦ by
      obtain ⟨h0, h1, h2, h3, h4⟩ := pyrA_feasible_iff.mp hx
      rw [PiLp.norm_eq_ciSup]; refine ciSup_le fun j ↦ ?_; fin_cases k
      fin_cases j <;> simp [xhat, Real.norm_eq_abs, abs_le] <;> constructor <;> linarith⟩
  have hvStarBin : ∀ i, Optimization.IsBinary (vStar i) := fun i ↦ by
    fin_cases i <;> simp [vStar, Optimization.isBinary_iff]
  have hvStar_red : IsReducedMipFeasible ⊤ pyrA pyrb 0 0.5 2 vStar 0 :=
    isReducedMipFeasible_iff.mpr ⟨hvStarBin, fun i ↦ by
      fin_cases i <;> norm_num [pyrA_mulVec_apply, pyrb, vStar],
      by rw [PiLp.norm_eq_ciSup]; simp; norm_num⟩
  have hopt : IsMQIOOptimal ⊤ pyrA pyrb xhat 0.5 1 2 1 vStar uStar 0 := by
    refine isMQIOOptimal_iff.mpr ⟨isIOMipFeasible_iff.mpr ⟨hvStarBin,
      fun k ↦ by fin_cases k; simp [uStar, Optimization.isBinary_iff],
      fun i k ↦ by fin_cases k; fin_cases i <;> norm_num [pyrA_mulVec_apply, pyrb, xhat, vStar],
      fun k ↦ by fin_cases k; rw [PiLp.norm_eq_ciSup]; simp [uStar]; norm_num,
      by simp [uStar]⟩, ?_⟩
    intro v' u' eps' hfeas'
    have hu'0 : u' 0 = 1 := by
      have hcard := (isIOMipFeasible_iff.mp hfeas').2.2.2.2
      have hbin := (isIOMipFeasible_iff.mp hfeas').2.1 0
      simp only [Fintype.card_fin, Nat.cast_one, mul_one, Fin.sum_univ_one] at hcard
      exact hbin.eq_one_of_ne_zero fun h0 ↦ by linarith
    have hv'4 : v' 4 = 0 := pyrA_row4_zero_of_reducedMip
      (isReducedMipFeasible_of_mqio (by norm_num : (2 : ℝ) ≤ 2) hfeas' hu'0)
    have hv'Bin := (isIOMipFeasible_iff.mp hfeas').1
    norm_num [Fin.sum_univ_five, vStar, hv'4]
    linarith [(hv'Bin 0).le_one, (hv'Bin 1).le_one, (hv'Bin 2).le_one, (hv'Bin 3).le_one]
  let v1 : Fin 5 → ℝ := ![1, 1, 1, 0, 0]
  have hv1Bin : ∀ i, Optimization.IsBinary (v1 i) := fun i ↦ by
    fin_cases i <;> simp [v1, Optimization.isBinary_iff]
  have hv1_red : IsReducedMipFeasible ⊤ pyrA pyrb 0 0.5 2 v1 0 :=
    isReducedMipFeasible_iff.mpr ⟨hv1Bin, fun i ↦ by
      fin_cases i <;> norm_num [pyrA_mulVec_apply, pyrb, v1],
      by rw [PiLp.norm_eq_ciSup]; simp; norm_num⟩
  let dbar : Fin 2 → Matrix (Fin 1) (Fin 5) ℝ := ![Matrix.of ![vStar], Matrix.of ![v1]]
  let barV : Fin 2 → Fin 5 → ℝ := ![vStar, v1]
  let barU : Fin 2 → Fin 1 → ℝ := ![ ![1], ![1] ]
  have hclq_helper : ∀ (row : Fin 5 → ℝ), (∀ i, Optimization.IsBinary (row i)) →
      IsBicliqueOptimal (Matrix.of ![row]) 1 row ![1] := fun row hrow ↦
    isBicliqueOptimal_iff.mpr ⟨isBicliqueFeasible_iff.mpr ⟨hrow,
      (fun k ↦ by fin_cases k; exact (Optimization.isBinary_iff _).mpr (Or.inr rfl)),
      (fun k i h0 ↦ by
        have hk0 : k = 0 := Subsingleton.elim k 0
        subst hk0
        have hr0 : row i = 0 := by simpa using h0
        simp [hr0]),
      by simp⟩,
      fun v' u' h' ↦ by
        obtain ⟨hv', hu', hZero', hcard'⟩ := isBicliqueFeasible_iff.mp h'
        have hu0 : u' 0 = 1 := by
          simp only [Fintype.card_fin, Nat.cast_one, mul_one, Fin.sum_univ_one] at hcard'
          exact (hu' 0).eq_one_of_ne_zero fun h0 ↦ by linarith
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rcases (Optimization.isBinary_iff _).mp (hrow i) with h0 | h1
        · have hle := hZero' 0 i (by simp [h0]); linarith [hu0]
        · rw [h1]; exact (hv' i).le_one⟩
  have hstrict : ∀ s : Fin 2, IsAlg2StrictStep ⊤ pyrA pyrb xhat 0.5 2 1
      (alg2Cuts (by norm_num) dbar s.1) (dbar s) (barV s) (barU s) := fun s ↦ by
    refine isAlg2StrictStep_iff.mpr ⟨isAlg2Step_iff.mpr ⟨fun k ↦ ?_, ?_⟩,
      fun k hk ↦ by fin_cases k; simp at hk⟩
    · have hk0 : k = 0 := Subsingleton.elim k 0
      subst hk0
      rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl
      · refine ⟨⟨0, hvStar_red⟩, isAlg2CutSatisfying_iff.mpr fun G hG ↦ by
          obtain ⟨t, ht, -⟩ := mem_alg2Cuts_iff.mp hG; exact False.elim (Nat.not_lt_zero _ ht),
          fun v ⟨eps, hred⟩ _ ↦ ?_⟩
        have hw : alg2Weights (dbar 0) 0 = fun _ ↦ 1 := by rw [alg2Weights_def]; simp
        have hvBin := (isReducedMipFeasible_iff.mp hred).1
        have hv4 := pyrA_row4_zero_of_reducedMip hred
        rw [hw]; simp only [dotProduct, one_mul, Fin.sum_univ_five, dbar, Matrix.of_apply,
          Matrix.cons_val_zero, vStar, hv4, add_zero]
        norm_num [Matrix.cons_val_one, Matrix.cons_val]
        linarith [(hvBin 0).le_one, (hvBin 1).le_one, (hvBin 2).le_one, (hvBin 3).le_one]
      · have hcut1 : IsAlg2CutSatisfying (alg2Cuts (by norm_num) dbar 1) v1 := by
          rw [isAlg2CutSatisfying_iff]; intro G hG
          obtain ⟨t, ht, rfl⟩ := mem_alg2Cuts_iff.mp hG
          have ht0 : t = 0 := Fin.ext (Nat.lt_one_iff.mp ht)
          subst ht0
          have hsupp : alg2SeedSupport (dbar 0) (by norm_num) =
              ({0, 1, 2, 3} : Finset (Fin 5)) := by
            ext i; fin_cases i <;> simp [dbar, vStar]
          rw [hsupp]; norm_num [v1]
        refine ⟨⟨0, hv1_red⟩, hcut1, fun v ⟨eps, hred⟩ hcut ↦ ?_⟩
        have hw : alg2Weights (dbar 1) 0 = fun _ ↦ 1 := by rw [alg2Weights_def]; simp
        have hv4 := pyrA_row4_zero_of_reducedMip hred
        have hG0mem : alg2SeedSupport (dbar 0) (by norm_num) ∈ alg2Cuts (by norm_num) dbar 1 :=
          mem_alg2Cuts_iff.mpr ⟨0, by norm_num, rfl⟩
        have hG0cut := hcut _ hG0mem
        have hsupp : alg2SeedSupport (dbar 0) (by norm_num) =
            ({0, 1, 2, 3} : Finset (Fin 5)) := by
          ext i; fin_cases i <;> simp [dbar, vStar]
        rw [hsupp] at hG0cut
        have hcard4 : ({0, 1, 2, 3} : Finset (Fin 5)).card = 4 := by decide
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
          not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, hcard4] at hG0cut
        rw [hw]; simp only [dotProduct, one_mul, Fin.sum_univ_five, dbar, Matrix.of_apply,
          Matrix.cons_val_one, Matrix.cons_val_zero, v1, hv4, add_zero]
        norm_num [Matrix.cons_val] at hG0cut ⊢
        linarith
    · rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl
      · simpa [dbar, barV, barU] using hclq_helper vStar hvStarBin
      · simpa [dbar, barV, barU] using hclq_helper v1 hv1Bin
  let run : Alg2StrictRun ⊤ pyrA pyrb xhat 0.5 2 1 :=
    { len := 2, len_pos := by norm_num, dbar := dbar, barV := barV, barU := barU
      step_ok := fun s ↦ (hstrict s).1
      while_ok := fun s hs ↦ by
        have hs0 : s = 0 := Fin.ext (by omega)
        subst hs0
        have hfilt : (@Finset.filter (Fin 5) (fun i ↦ barV 0 i = 1)
            (Classical.decPred _) Finset.univ) = ({0, 1, 2, 3} : Finset (Fin 5)) := by
          ext i; fin_cases i <;> simp [barV, vStar]
        have hst : (alg2StepState (by norm_num : 0 < 2) barV 0).1 = 4 := by
          rw [alg2StepState_zero]
          change (@Finset.filter (Fin 5) (fun i ↦ barV 0 i = 1)
            (Classical.decPred _) Finset.univ).card = 4
          rw [hfilt]; decide
        have hsupp : (alg2SeedSupport (dbar 0) (by norm_num)).card = 4 := by
          have : alg2SeedSupport (dbar 0) (by norm_num) = ({0, 1, 2, 3} : Finset (Fin 5)) := by
            ext i; fin_cases i <;> simp [dbar, vStar]
          rw [this]; decide
        change (alg2StepState (by norm_num : 0 < 2) barV 0).1 ≤
          (alg2SeedSupport (dbar 0) (by norm_num)).card
        rw [hst, hsupp]
      strict_ok := hstrict }
  have hzAlg4 : run.toAlg2Run.zAlg = 4 := by
    have hc0 : (@Finset.filter (Fin 5) (fun i ↦ barV ⟨0, run.len_pos⟩ i = 1)
        (Classical.decPred _) Finset.univ).card = 4 := by
      have : @Finset.filter (Fin 5) (fun i ↦ barV 0 i = 1)
          (Classical.decPred _) Finset.univ = ({0, 1, 2, 3} : Finset (Fin 5)) := by
        ext i; fin_cases i <;> simp [barV, vStar]
      change (@Finset.filter (Fin 5) (fun i ↦ barV 0 i = 1)
        (Classical.decPred _) Finset.univ).card = 4
      rw [this]; decide
    have hc1 : ∀ h : 0 + 1 < 2, (@Finset.filter (Fin 5) (fun i ↦ barV ⟨0 + 1, h⟩ i = 1)
        (Classical.decPred _) Finset.univ).card = 3 := fun h ↦ by
      have : @Finset.filter (Fin 5) (fun i ↦ barV 1 i = 1)
          (Classical.decPred _) Finset.univ = ({0, 1, 2} : Finset (Fin 5)) := by
        ext i; fin_cases i <;> simp [barV, v1]
      change (@Finset.filter (Fin 5) (fun i ↦ barV 1 i = 1)
        (Classical.decPred _) Finset.univ).card = 3
      rw [this]; decide
    have hst0 : (alg2StepState run.len_pos barV 0).1 = 4 := by
      rw [alg2StepState_zero]; exact hc0
    rw [alg2Run_zAlg_def, show (2 - 1 : ℕ) = 1 from rfl, alg2StepState_succ]
    dsimp only [run]
    split_ifs with hlt hcmp
    · rw [hst0, hc1 hlt] at hcmp; omega
    · exact hst0
    · exact absurd (by norm_num : 0 + 1 < 2) hlt
  have hmax : run.toAlg2Run.IsMaximal := by
    rw [alg2Run_isMaximal_def]; left
    rw [hzAlg4]
    have hsupp1 : (alg2SeedSupport (dbar 1) (by norm_num)).card = 3 := by
      have : alg2SeedSupport (dbar 1) (by norm_num) = ({0, 1, 2} : Finset (Fin 5)) := by
        ext i; fin_cases i <;> simp [dbar, v1]
      rw [this]; decide
    change (alg2SeedSupport (dbar 1) (by norm_num)).card < 4
    rw [hsupp1]; norm_num
  have hvCard : (Finset.univ.filter fun i ↦ vStar i = 1).card = 4 := by
    have : (Finset.univ.filter fun i ↦ vStar i = 1) = ({0, 1, 2, 3} : Finset (Fin 5)) := by
      ext i; fin_cases i <;> simp [vStar]
    rw [this]; decide
  have hIccEmpty : Finset.Icc (Finset.univ.filter fun i ↦ vStar i = 1).card
      (Fintype.card (Fin 3)) = ∅ := by
    rw [hvCard, Fintype.card_fin]; decide
  refine ⟨pyrA, pyrb, xhat, 0.5, 1, 2, 1, 2, vStar, uStar, 0, run, by norm_num, by norm_num,
    le_rfl, pyrA_isRegular, hM1, hM2, le_rfl, hopt, by simp [uStar],
    by rw [hvCard, Fintype.card_fin]; norm_num, by rw [hIccEmpty]; simp, hmax, hzAlg4,
    fun rAny ↦ ?_⟩
  rw [hIccEmpty, Finset.sum_empty]
  exact rAny.len_pos

end Fin3Counterexample

end Papers.arxiv_1908_02376

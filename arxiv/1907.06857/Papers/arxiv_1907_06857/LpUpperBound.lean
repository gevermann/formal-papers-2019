module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnold Filtser, Lee-Ad Gottlieb, Robert
   Krauthgamer, "Labelings vs. Embeddings: On Distributed Representations of Distances",
   arXiv:1907.06857, https://arxiv.org/abs/1907.06857. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_06857.Defs
import Papers.arxiv_1907_06857.LpSnowflake
import Papers.arxiv_1907_06857.TerminalJL
import CslibFrontier.Probability.JohnsonLindenstrauss
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3 (Upper Bounds): Distance Labelings for $\ell_p$ Spaces ($p \in [1, 2]$)

This file formalizes **Theorem 3.1** (`thm:L2toLinftyPriorUB`) of Filtser, Gottlieb, and
Krauthgamer (arXiv:1907.06857):

1. Every $n$-point subset of $\ell_p^d$ ($p \in [1, 2]$) admits a $(1 + \varepsilon)$-distortion
   word-based distance labeling with worst-case label size $O(\varepsilon^{-2} \log(n + 2))$,
   obtained by composing the exact $\ell_p \hookrightarrow L_2^2$ snowflake embedding
   (`LpSnowflake.exists_euclidean_sq_dist_eq_lp_dist`) with the Johnson–Lindenstrauss lemma
   (`Cslib.Probability.exists_linearMap_forall_norm_sq_mem_Icc`).
2. Given any priority ordering $\pi$, every $n$-point subset of $\ell_p^d$ ($p \in [1, 2]$) admits
   a $(1 + \varepsilon)$-distortion word-based distance labeling with prioritized label size
   $O(\varepsilon^{-2} \log(j + 2))$, obtained by applying Narayanan–Nelson terminal
   Johnson–Lindenstrauss (`TerminalJL.exists_terminal_jl`) to doubly-exponential terminal prefixes
   $S_r = \{x_j : j \le 2^{2^r}\}$.

Both schemes use explicit, oblivious decoders (`lpSqDistDecode` and `lpPriorityDecode`) that depend
only on the two input labels and not on $n$, $d$, $p$, $\varepsilon$, or the point set.
-/

namespace Papers.arxiv_1907_06857

public section

/-! ### Oblivious decoders for $\ell_p$ ($p \in [1, 2]$) distance labelings -/

/-- Squared Euclidean distance between two real-word vectors represented as `List ℝ`. -/
def lpSqDistDecode : List ℝ → List ℝ → ℝ
  | a :: as, b :: bs => (a - b) ^ 2 + lpSqDistDecode as bs
  | _, _ => 0

/-- Decode a stream of length-prefixed blocks `[m, x_0, ..., x_{m-1}]` with bounded recursion fuel.
-/
noncomputable def parseBlocksAux : ℕ → List ℝ → List (List ℝ)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, lenR :: rest =>
      let m := Nat.floor lenR
      rest.take m :: parseBlocksAux fuel (rest.drop m)

/-- Decode a concatenated sequence of length-prefixed coordinate blocks from a `List ℝ` label. -/
noncomputable def parseBlocks (l : List ℝ) : List (List ℝ) :=
  parseBlocksAux l.length l

/-- Given two non-empty block lists, compute the squared Euclidean distance at the last block index
present in both lists (i.e., index `min (bs₁.length - 1) (bs₂.length - 1)`). -/
def lastCommonSqDist : List (List ℝ) → List (List ℝ) → ℝ
  | [], _ => 0
  | _, [] => 0
  | [v], w :: _ => lpSqDistDecode v w
  | v :: _, [w] => lpSqDistDecode v w
  | _ :: v₂ :: vs, _ :: w₂ :: ws => lastCommonSqDist (v₂ :: vs) (w₂ :: ws)

/-- Oblivious decoder for prioritized $\ell_p$ ($p \in [1, 2]$) distance labelings: parses
length-prefixed coordinate blocks from both labels and returns the squared Euclidean distance of
the last common block. -/
noncomputable def lpPriorityDecode (l₁ l₂ : List ℝ) : ℝ :=
  lastCommonSqDist (parseBlocks l₁) (parseBlocks l₂)

private lemma lpSqDistDecode_ofFn {m : ℕ} (u v : Fin m → ℝ) :
    lpSqDistDecode (List.ofFn u) (List.ofFn v) = ∑ i : Fin m, (u i - v i) ^ 2 := by
  induction m with
  | zero => simp [lpSqDistDecode]
  | succ m ih =>
      rw [List.ofFn_succ, List.ofFn_succ, lpSqDistDecode, ih, Fin.sum_univ_succ]

private lemma lpSqDistDecode_euclidean {m : ℕ} (u v : EuclideanSpace ℝ (Fin m)) :
    lpSqDistDecode (List.ofFn fun i : Fin m ↦ u i) (List.ofFn fun i : Fin m ↦ v i) =
      ‖u - v‖ ^ 2 := by
  rw [lpSqDistDecode_ofFn, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

/-- Concatenate a list of coordinate blocks with their lengths prepended. -/
private def encodeBlocks : List (List ℝ) → List ℝ
  | [] => []
  | v :: vs => (v.length : ℝ) :: (v ++ encodeBlocks vs)

private lemma encodeBlocks_length (bs : List (List ℝ)) :
    (encodeBlocks bs).length = (bs.map fun v ↦ v.length + 1).sum := by
  induction bs with
  | nil => simp [encodeBlocks]
  | cons v vs ih =>
      simp only [encodeBlocks, List.length_cons, List.length_append, List.map_cons, List.sum_cons,
        ih]
      omega

private lemma parseBlocksAux_encodeBlocks (bs : List (List ℝ)) {fuel : ℕ}
    (hfuel : (encodeBlocks bs).length ≤ fuel) :
    parseBlocksAux fuel (encodeBlocks bs) = bs := by
  induction bs generalizing fuel with
  | nil =>
      cases fuel <;> simp [encodeBlocks, parseBlocksAux]
  | cons v vs ih =>
      cases fuel with
      | zero =>
          simp [encodeBlocks] at hfuel
      | succ fuel' =>
          simp only [encodeBlocks, List.length_cons, List.length_append] at hfuel
          simp only [encodeBlocks, parseBlocksAux, Nat.floor_natCast, List.take_left,
            List.drop_left]
          congr 1
          exact ih (by omega)

private lemma parseBlocks_encodeBlocks (bs : List (List ℝ)) :
    parseBlocks (encodeBlocks bs) = bs :=
  parseBlocksAux_encodeBlocks bs le_rfl

private lemma lastCommonSqDist_ofFn {a b : ℕ} (f : Fin (a + 1) → List ℝ)
    (g : Fin (b + 1) → List ℝ) :
    lastCommonSqDist (List.ofFn f) (List.ofFn g) =
      lpSqDistDecode (f ⟨min a b, by omega⟩) (g ⟨min a b, by omega⟩) := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero =>
          simp [List.ofFn_succ, lastCommonSqDist]
      | succ b' =>
          simp [List.ofFn_succ, lastCommonSqDist]
  | succ a' ih =>
      cases b with
      | zero =>
          simp [List.ofFn_succ, lastCommonSqDist]
      | succ b' =>
          rw [List.ofFn_succ (f := f), List.ofFn_succ (f := g),
            List.ofFn_succ (f := fun i : Fin (a' + 1) ↦ f i.succ),
            List.ofFn_succ (f := fun i : Fin (b' + 1) ↦ g i.succ), lastCommonSqDist]
          rw [← List.ofFn_succ (f := fun i : Fin (a' + 1) ↦ f i.succ),
            ← List.ofFn_succ (f := fun i : Fin (b' + 1) ↦ g i.succ)]
          rw [ih (fun i ↦ f i.succ) (fun i ↦ g i.succ)]
          have hmin : min (a' + 1) (b' + 1) = min a' b' + 1 := by omega
          congr 1 <;> congr 1 <;> exact Fin.ext (by simp [hmin])

/-! ### Helper: converting `LpSpace p d` (`1 ≤ p ≤ 2`) to `LpSpace (ENNReal.ofReal p.toReal) d` -/

private lemma exists_euclidean_sq_dist_eq_lp_dist_ennreal {p : ENNReal} [Fact (1 ≤ p)]
    (hp2 : p ≤ 2) {d n : ℕ} (x : Fin n → LpSpace p d) :
    ∃ φ : Fin n → EuclideanSpace ℝ (Fin n), ∀ i j : Fin n,
      ‖φ i - φ j‖ ^ 2 = dist (x i) (x j) := by
  have hp_ne_top : p ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hp2
  have hp1_real : (1 : ℝ) ≤ p.toReal := by
    have h1 : (1 : ENNReal) ≤ p := Fact.out
    have := ENNReal.toReal_mono hp_ne_top h1
    simpa using this
  have hp2_real : p.toReal ≤ 2 := by
    have := ENNReal.toReal_mono (by norm_num : (2 : ENNReal) ≠ ⊤) hp2
    simpa using this
  have hofReal : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp_ne_top
  generalize hq : p.toReal = q at hp1_real hp2_real hofReal
  subst hofReal
  exact exists_euclidean_sq_dist_eq_lp_dist hp1_real hp2_real x

/-! ### Part 1: Non-prioritized $(1 + \varepsilon)$ labeling of size $O(\varepsilon^{-2} \log n)$ -/

/-- **Theorem 3.1 (Non-prioritized part, `thm:L2toLinftyPriorUB`)**: for every `ε ∈ (0, 1]`,
every `p ∈ [1, 2]`, and every finite point set `S` of `n` points in `ℓ_p^d`, there exists a
`(1 + ε)`-distortion word-based distance labeling using the oblivious decoder `lpSqDistDecode`
with worst-case label size at most `⌈216 * ε⁻¹ ^ 2 * Real.log (n + 2)⌉₊` words. -/
theorem thm_lp_labeling_ub {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {p : ENNReal} [Fact (1 ≤ p)] (hp2 : p ≤ 2)
    {d : ℕ} (S : Finset (LpSpace p d)) :
    ∃ L : WordLabeling ↥S,
      L.decode = lpSqDistDecode ∧
      L.HasDistortion (1 + ε) ∧
      L.HasMaxSize ⌈216 * ε⁻¹ ^ 2 * Real.log ((S.card : ℝ) + 2)⌉₊ := by
  let n : ℕ := S.card
  have hcard : Fintype.card ↥S = n := Fintype.card_coe S
  let π : Fin n ≃ ↥S := (Fintype.equivFinOfCardEq hcard).symm
  -- Embed `S` into squared-`ℓ_2^n` via `LpSnowflake`.
  obtain ⟨φ, hφ⟩ := exists_euclidean_sq_dist_eq_lp_dist_ennreal hp2 (fun i : Fin n ↦ (π i).1)
  -- Apply Johnson–Lindenstrauss with accuracy `δ = ε / 3`.
  let δ : ℝ := ε / 3
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by dsimp only [δ]; linarith
  let k : ℕ := ⌈216 * ε⁻¹ ^ 2 * Real.log ((n : ℝ) + 2)⌉₊
  have hk_ge : 24 / δ ^ 2 * Real.log (n : ℝ) ≤ (k : ℝ) := by
    have hcoeff : 24 / δ ^ 2 = 216 * ε⁻¹ ^ 2 := by
      dsimp only [δ]; field_simp [hε0.ne']; ring
    rw [hcoeff]
    have hlog_le : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 2) := by
      rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
      · rw [hn0]; simp only [Nat.cast_zero, Real.log_zero, zero_add]
        exact Real.log_nonneg (by norm_num)
      · exact Real.log_le_log (by positivity) (by linarith)
    calc 216 * ε⁻¹ ^ 2 * Real.log (n : ℝ)
        ≤ 216 * ε⁻¹ ^ 2 * Real.log ((n : ℝ) + 2) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ ≤ (k : ℝ) := Nat.le_ceil _
  obtain ⟨f, hf⟩ := Cslib.Probability.exists_linearMap_forall_norm_sq_mem_Icc φ hδ0 hδ1 hk_ge
  have h1mδ : 0 < 1 - δ := by dsimp only [δ]; linarith
  let s : ℝ := (√(1 - δ))⁻¹
  let g : ↥S → EuclideanSpace ℝ (Fin k) := fun u ↦ s • f (φ (π.symm u))
  refine ⟨⟨lpSqDistDecode, fun u ↦ List.ofFn fun i : Fin k ↦ g u i⟩, rfl, ?_, ?_⟩
  · rw [WordLabeling.hasDistortion_iff]
    intro u v
    dsimp only
    rw [lpSqDistDecode_euclidean]
    have hsub : g u - g v = s • (f (φ (π.symm u)) - f (φ (π.symm v))) := by
      dsimp only [g]; rw [smul_sub]
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ s), mul_pow]
    have hs_sq : s ^ 2 = (1 - δ)⁻¹ := by
      dsimp only [s]; rw [inv_pow, Real.sq_sqrt h1mδ.le]
    rw [hs_sq]
    have hpair := hf (π.symm u) (π.symm v)
    rw [Set.mem_Icc] at hpair
    have hdist_eq : ‖φ (π.symm u) - φ (π.symm v)‖ ^ 2 = dist u v := by
      have h1 := hφ (π.symm u) (π.symm v)
      rw [Subtype.dist_eq]
      simpa only [Equiv.apply_symm_apply] using h1
    rw [hdist_eq] at hpair
    constructor
    · calc dist u v
          = (1 - δ)⁻¹ * ((1 - δ) * dist u v) := by field_simp [h1mδ.ne']
        _ ≤ (1 - δ)⁻¹ * ‖f (φ (π.symm u)) - f (φ (π.symm v))‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hpair.1 (by positivity)
    · have hratio : (1 - δ)⁻¹ * (1 + δ) ≤ 1 + ε := by
        rw [← div_eq_inv_mul, div_le_iff₀ h1mδ]
        dsimp only [δ]; nlinarith
      calc (1 - δ)⁻¹ * ‖f (φ (π.symm u)) - f (φ (π.symm v))‖ ^ 2
          ≤ (1 - δ)⁻¹ * ((1 + δ) * dist u v) :=
            mul_le_mul_of_nonneg_left hpair.2 (by positivity)
        _ = ((1 - δ)⁻¹ * (1 + δ)) * dist u v := by ring
        _ ≤ (1 + ε) * dist u v := mul_le_mul_of_nonneg_right hratio dist_nonneg
  · rw [WordLabeling.hasMaxSize_iff]
    intro u
    simp [k, n]

/-- **Theorem 3.1 (Non-prioritized part for all `ε > 0`)**: extending `thm_lp_labeling_ub` to
arbitrary `ε > 0` by clamping accuracy at `min ε 1`. -/
theorem thm_lp_labeling_ub_all_eps {ε : ℝ} (hε0 : 0 < ε)
    {p : ENNReal} [Fact (1 ≤ p)] (hp2 : p ≤ 2)
    {d : ℕ} (S : Finset (LpSpace p d)) :
    ∃ L : WordLabeling ↥S,
      L.decode = lpSqDistDecode ∧
      L.HasDistortion (1 + ε) ∧
      L.HasMaxSize ⌈216 * (min ε 1)⁻¹ ^ 2 * Real.log ((S.card : ℝ) + 2)⌉₊ := by
  let ε' : ℝ := min ε 1
  have hε'0 : 0 < ε' := lt_min hε0 zero_lt_one
  have hε'1 : ε' ≤ 1 := min_le_right ε 1
  obtain ⟨L, hdec, hdist, hsize⟩ := thm_lp_labeling_ub hε'0 hε'1 hp2 S
  refine ⟨L, hdec, ?_, hsize⟩
  rw [WordLabeling.hasDistortion_iff] at hdist ⊢
  intro u v
  refine ⟨(hdist u v).1, (hdist u v).2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith [min_le_left ε 1]) dist_nonneg

/-! ### Part 2: Prioritized $(1 + \varepsilon)$ labeling of size $O(\varepsilon^{-2} \log j)$ -/

/-- Level index `r(j) = ⌈log₂(⌈log₂ j⌉)⌉` for 1-based priority rank `j`. -/
private def levelOfRank (j : ℕ) : ℕ :=
  Nat.clog 2 (Nat.clog 2 j)

private lemma levelOfRank_mono : Monotone levelOfRank := fun _ _ h ↦
  Nat.clog_mono_right 2 (Nat.clog_mono_right 2 h)

private lemma le_two_pow_two_pow_levelOfRank (j : ℕ) :
    j ≤ 2 ^ (2 ^ levelOfRank j) := by
  have h1 : j ≤ 2 ^ Nat.clog 2 j := Nat.le_pow_clog (by norm_num) j
  have h2 : Nat.clog 2 j ≤ 2 ^ levelOfRank j := Nat.le_pow_clog (by norm_num) (Nat.clog 2 j)
  exact h1.trans (Nat.pow_le_pow_right (by norm_num) h2)

private lemma two_pow_levelOfRank_le_log (j : ℕ) :
    (2 ^ levelOfRank j : ℝ) ≤ 8 * Real.log ((j : ℝ) + 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h; linarith
  have hlog_ge : Real.log 2 ≤ Real.log ((j : ℝ) + 2) :=
    Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  by_cases hj : levelOfRank j = 0
  · rw [hj, pow_zero]
    linarith
  · have hr_pos : 0 < levelOfRank j := Nat.pos_of_ne_zero hj
    have hlt1 : 2 ^ (levelOfRank j - 1) < Nat.clog 2 j :=
      (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (Nat.sub_lt hr_pos zero_lt_one)
    have hclog_pos : 0 < Nat.clog 2 j := lt_of_le_of_lt (Nat.zero_le _) hlt1
    have hlt2 : 2 ^ (Nat.clog 2 j - 1) < j :=
      (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (Nat.sub_lt hclog_pos zero_lt_one)
    have hpow_real : ((2 : ℝ) ^ (Nat.clog 2 j - 1)) < (j : ℝ) + 2 := by
      have h1 : ((2 ^ (Nat.clog 2 j - 1) : ℕ) : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hlt2
      push_cast at h1; linarith
    have hlog_step : ((Nat.clog 2 j - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log ((j : ℝ) + 2) := by
      have h1 := Real.log_le_log (by positivity) hpow_real.le
      rwa [Real.log_pow] at h1
    have hclog_le : (Nat.clog 2 j : ℝ) ≤ Real.log ((j : ℝ) + 2) / Real.log 2 + 1 := by
      have hsub : ((Nat.clog 2 j - 1 : ℕ) : ℝ) = (Nat.clog 2 j : ℝ) - 1 := by
        rw [Nat.cast_sub hclog_pos, Nat.cast_one]
      rw [hsub] at hlog_step
      have hdiv := (le_div_iff₀ hlog2_pos).mpr hlog_step
      linarith
    have htwo_eq : (2 ^ levelOfRank j : ℝ) = 2 * ((2 ^ (levelOfRank j - 1) : ℕ) : ℝ) := by
      have : 2 ^ levelOfRank j = 2 * 2 ^ (levelOfRank j - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hr_pos, pow_succ']
      exact_mod_cast this
    have hlt1_real : ((2 ^ (levelOfRank j - 1) : ℕ) : ℝ) ≤ (Nat.clog 2 j : ℝ) :=
      Nat.cast_le.mpr hlt1.le
    have hinv : Real.log ((j : ℝ) + 2) / Real.log 2 ≤ 2 * Real.log ((j : ℝ) + 2) := by
      rw [div_le_iff₀ hlog2_pos]
      nlinarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j] : (1 : ℝ) ≤ (j : ℝ) + 2)]
    linarith

/-- **Theorem 3.1 (Prioritized part, `thm:L2toLinftyPriorUB`)**: there exists a universal constant
`C > 0` (explicitly `C = 16 * 10 ^ 8`) such that for every `ε ∈ (0, 1]`, every `p ∈ [1, 2]`,
every finite point set `S` in `ℓ_p^d`, and every priority ordering `π : Fin S.card ≃ ↥S`, there
exists a `(1 + ε)`-distortion word-based distance labeling with oblivious decoder
`lpPriorityDecode` and prioritized label size `⌈C * ε⁻¹ ^ 2 * Real.log (j + 2)⌉₊`. -/
theorem thm_lp_priority_labeling_ub {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {p : ENNReal} [Fact (1 ≤ p)] (hp2 : p ≤ 2)
    {d : ℕ} (S : Finset (LpSpace p d)) (π : Fin S.card ≃ ↥S) :
    ∃ L : WordLabeling ↥S,
      L.decode = lpPriorityDecode ∧
      L.HasDistortion (1 + ε) ∧
      L.HasPrioritizedSize π
        (fun j ↦ ⌈(16 * 10 ^ 8 : ℝ) * ε⁻¹ ^ 2 * Real.log ((j : ℝ) + 2)⌉₊) := by
  let n : ℕ := S.card
  -- Step 1: Embed `π 0, ..., π (n - 1)` into squared-`ℓ_2^n`.
  obtain ⟨φ, hφ⟩ := exists_euclidean_sq_dist_eq_lp_dist_ennreal hp2 (fun k : Fin n ↦ (π k).1)
  -- Step 2: Choose Terminal JL accuracy `η = ε / 6 ∈ (0, 1/6]`.
  let η : ℝ := ε / 6
  have hη0 : 0 < η := by positivity
  have hη1 : η < 1 := by dsimp only [η]; linarith
  have h1mη : 0 < 1 - η := by linarith
  -- Step 3: For each level `r : ℕ`, define terminal prefix `S_r = {k : Fin n | k.val + 1 ≤
  -- 2^(2^r)}`
  -- and apply Narayanan–Nelson Terminal JL to `φ` restricted to `S_r`.
  let prefFin (r : ℕ) : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ k.val + 1 ≤ 2 ^ (2 ^ r)
  have hpref_card : ∀ r : ℕ, (prefFin r).card ≤ 2 ^ (2 ^ r) := by
    intro r
    have hinj : ∀ a ∈ prefFin r, ∀ b ∈ prefFin r, a.val = b.val → a = b :=
      fun _ _ _ _ h ↦ Fin.ext h
    have hmap : (prefFin r).card = ((prefFin r).image Fin.val).card :=
      (Finset.card_image_of_injOn hinj).symm
    rw [hmap]
    have hsub : (prefFin r).image Fin.val ⊆ Finset.range (2 ^ (2 ^ r)) := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      rw [Finset.mem_filter] at hk
      rw [Finset.mem_range]
      omega
    exact (Finset.card_le_card hsub).trans (by simp)
  have hlevel_exists : ∀ r : ℕ,
      ∃ (m : ℕ),
        m ≤ ⌈(262144 / η ^ 2) * (Real.log (4 * ((prefFin r).card : ℝ) ^ 2 + 4) + 4)⌉₊ + 2 ∧
        ∃ f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
          ∀ (k : Fin n), k ∈ prefFin r → ∀ (y : EuclideanSpace ℝ (Fin n)),
            (1 - η) * ‖φ k - y‖ ≤ ‖f (φ k) - f y‖ ∧
            ‖f (φ k) - f y‖ ≤ (1 + η) * ‖φ k - y‖ := by
    intro r
    let eR : Fin (prefFin r).card ≃ ↥(prefFin r) :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe (prefFin r))).symm
    obtain ⟨m, hm_le, f, hf⟩ := exists_terminal_jl hη0 hη1 (fun i ↦ φ (eR i).1)
    refine ⟨m, hm_le, f, fun k hk y ↦ ?_⟩
    have h := hf (eR.symm ⟨k, hk⟩) y
    simpa only [Equiv.apply_symm_apply] using h
  choose mLevel hmLevel fLevel hfLevel using hlevel_exists
  -- Step 4: Scale each `fLevel r` by `(1 - η)⁻¹` so squared norms are non-contractive with
  -- distortion `((1 + η) / (1 - η)) ^ 2 ≤ 1 + ε`.
  let scale : ℝ := (1 - η)⁻¹
  let blockOf (r : ℕ) (k : Fin n) : List ℝ :=
    List.ofFn fun i : Fin (mLevel r) ↦ scale * fLevel r (φ k) i
  let labelOf (k : Fin n) : List ℝ :=
    encodeBlocks (List.ofFn fun r : Fin (levelOfRank (k.val + 1) + 1) ↦ blockOf r.val k)
  let L : WordLabeling ↥S := ⟨lpPriorityDecode, fun u ↦ labelOf (π.symm u)⟩
  refine ⟨L, rfl, ?_, ?_⟩
  · -- Verify `(1 + ε)` distortion on every pair `u, v : ↥S`.
    rw [WordLabeling.hasDistortion_iff]
    intro u v
    set k₁ : Fin n := π.symm u
    set k₂ : Fin n := π.symm v
    have hdist_eq : ‖φ k₁ - φ k₂‖ ^ 2 = dist u v := by
      have h1 := hφ k₁ k₂
      rw [Subtype.dist_eq]
      simpa only [k₁, k₂, Equiv.apply_symm_apply] using h1
    dsimp only [L, lpPriorityDecode, labelOf]
    rw [parseBlocks_encodeBlocks, parseBlocks_encodeBlocks, lastCommonSqDist_ofFn]
    set r : ℕ := min (levelOfRank (k₁.val + 1)) (levelOfRank (k₂.val + 1))
    have hdec_eq :
        lpSqDistDecode (blockOf r k₁) (blockOf r k₂) =
          scale ^ 2 * ‖fLevel r (φ k₁) - fLevel r (φ k₂)‖ ^ 2 := by
      dsimp only [blockOf]
      have hvec :
          (fun i : Fin (mLevel r) ↦ scale * fLevel r (φ k₁) i) =
          (fun i : Fin (mLevel r) ↦ (scale • fLevel r (φ k₁)) i) := rfl
      have hvec2 :
          (fun i : Fin (mLevel r) ↦ scale * fLevel r (φ k₂) i) =
          (fun i : Fin (mLevel r) ↦ (scale • fLevel r (φ k₂)) i) := rfl
      rw [hvec, hvec2, lpSqDistDecode_euclidean, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ scale), mul_pow]
    rw [hdec_eq]
    -- At least one of `k₁, k₂` belongs to `prefFin r`.
    have hterm_pair :
        (1 - η) * ‖φ k₁ - φ k₂‖ ≤ ‖fLevel r (φ k₁) - fLevel r (φ k₂)‖ ∧
        ‖fLevel r (φ k₁) - fLevel r (φ k₂)‖ ≤ (1 + η) * ‖φ k₁ - φ k₂‖ := by
      rcases le_total (levelOfRank (k₁.val + 1)) (levelOfRank (k₂.val + 1)) with hle | hle
      · have hr : r = levelOfRank (k₁.val + 1) := min_eq_left hle
        have hk₁ : k₁ ∈ prefFin r := by
          rw [hr, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, le_two_pow_two_pow_levelOfRank (k₁.val + 1)⟩
        exact hfLevel r k₁ hk₁ (φ k₂)
      · have hr : r = levelOfRank (k₂.val + 1) := min_eq_right hle
        have hk₂ : k₂ ∈ prefFin r := by
          rw [hr, Finset.mem_filter]
          exact ⟨Finset.mem_univ _, le_two_pow_two_pow_levelOfRank (k₂.val + 1)⟩
        have h := hfLevel r k₂ hk₂ (φ k₁)
        rw [norm_sub_rev (φ k₂) (φ k₁), norm_sub_rev (fLevel r (φ k₂)) (fLevel r (φ k₁))] at h
        exact h
    constructor
    · have hsq_lb : ((1 - η) * ‖φ k₁ - φ k₂‖) ^ 2 ≤ ‖fLevel r (φ k₁) - fLevel r (φ k₂)‖ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg h1mη.le (norm_nonneg _)) hterm_pair.1 2
      rw [← hdist_eq]
      calc ‖φ k₁ - φ k₂‖ ^ 2
          = scale ^ 2 * ((1 - η) * ‖φ k₁ - φ k₂‖) ^ 2 := by
            dsimp only [scale]; field_simp [h1mη.ne']
        _ ≤ scale ^ 2 * ‖fLevel r (φ k₁) - fLevel r (φ k₂)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_lb (sq_nonneg scale)
    · have hsq_ub : ‖fLevel r (φ k₁) - fLevel r (φ k₂)‖ ^ 2 ≤ ((1 + η) * ‖φ k₁ - φ k₂‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hterm_pair.2 2
      have hratio : scale ^ 2 * (1 + η) ^ 2 ≤ 1 + ε := by
        dsimp only [scale]
        rw [inv_pow, ← div_eq_inv_mul, div_le_iff₀ (sq_pos_of_pos h1mη)]
        dsimp only [η]
        nlinarith [sq_nonneg ε]
      rw [← hdist_eq]
      calc scale ^ 2 * ‖fLevel r (φ k₁) - fLevel r (φ k₂)‖ ^ 2
          ≤ scale ^ 2 * ((1 + η) * ‖φ k₁ - φ k₂‖) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_ub (sq_nonneg scale)
        _ = (scale ^ 2 * (1 + η) ^ 2) * ‖φ k₁ - φ k₂‖ ^ 2 := by ring
        _ ≤ (1 + ε) * ‖φ k₁ - φ k₂‖ ^ 2 := mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
  · -- Verify prioritized label size `O(ε⁻² log(j + 2))`.
    rw [WordLabeling.hasPrioritizedSize_iff]
    intro k
    dsimp only [L, labelOf]
    rw [Equiv.symm_apply_apply, encodeBlocks_length]
    set R : ℕ := levelOfRank (k.val + 1)
    have hsum_len :
        ((List.ofFn fun r : Fin (R + 1) ↦ blockOf r.val k).map fun v ↦ v.length + 1).sum =
          ∑ r ∈ Finset.range (R + 1), (mLevel r + 1) := by
      rw [List.map_ofFn, List.sum_ofFn]
      simp only [Function.comp_apply, blockOf, List.length_ofFn]
      exact Fin.sum_univ_eq_sum_range (fun r ↦ mLevel r + 1) (R + 1)
    rw [hsum_len]
    -- Bound each level's block size `mLevel r + 1 ≤ (10 ^ 8 * ε⁻¹ ^ 2) * 2 ^ r`.
    have hlevel_bound : ∀ r : ℕ, ((mLevel r + 1 : ℕ) : ℝ) ≤
      (10 ^ 8 : ℝ) * ε⁻¹ ^ 2 * (2 ^ r : ℝ) := by
      intro r
      have hlog_card : Real.log (4 * ((prefFin r).card : ℝ) ^ 2 + 4) + 4 ≤ 10 * (2 ^ r : ℝ) := by
        have h1 : ((prefFin r).card : ℝ) ≤ (2 : ℝ) ^ (2 ^ r) := by
          exact_mod_cast hpref_card r
        have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (2 ^ r) := by
          exact_mod_cast Nat.one_le_pow (2 ^ r) 2 (by norm_num)
        have harg : 4 * ((prefFin r).card : ℝ) ^ 2 + 4 ≤ 8 * ((2 : ℝ) ^ (2 ^ r)) ^ 2 := by
          have hsq : ((prefFin r).card : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (2 ^ r)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
          nlinarith
        have hlog_le := Real.log_le_log (by positivity) harg
        have hlog_rhs :
            Real.log (8 * ((2 : ℝ) ^ (2 ^ r)) ^ 2) =
              ((2 * (2 ^ r : ℝ) + 3) * Real.log 2) := by
          have h8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
          rw [Real.log_mul (by positivity) (by positivity), h8, Real.log_pow, Real.log_pow,
            Real.log_pow]
          push_cast; ring
        rw [hlog_rhs] at hlog_le
        have hlog2_le : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
          linarith
        have h2r_ge : (1 : ℝ) ≤ (2 ^ r : ℝ) := by
          exact_mod_cast Nat.one_le_pow r 2 (by norm_num)
        nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      have hceil_le : ((mLevel r : ℕ) : ℝ) ≤
          (262144 / η ^ 2) * (Real.log (4 * ((prefFin r).card : ℝ) ^ 2 + 4) + 4) + 3 := by
        have hm := Nat.cast_le (α := ℝ).mpr (hmLevel r)
        push_cast at hm
        have hcl : (⌈(262144 / η ^ 2) *
            (Real.log (4 * ((prefFin r).card : ℝ) ^ 2 + 4) + 4)⌉₊ : ℝ) ≤
            (262144 / η ^ 2) *
            (Real.log (4 * ((prefFin r).card : ℝ) ^ 2 + 4) + 4) + 1 :=
          (Nat.ceil_lt_add_one (by
            have hlog_nn : 0 ≤ Real.log (4 * ((prefFin r).card : ℝ) ^ 2 + 4) :=
              Real.log_nonneg (by nlinarith)
            positivity)).le
        linarith
      have hcoeff : 262144 / η ^ 2 = 9437184 * ε⁻¹ ^ 2 := by
        dsimp only [η]; field_simp [hε0.ne']; ring
      have heps_inv_ge : (1 : ℝ) ≤ ε⁻¹ ^ 2 := by
        have h1 : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
        nlinarith
      have h2r_ge : (1 : ℝ) ≤ (2 ^ r : ℝ) := by
        exact_mod_cast Nat.one_le_pow r 2 (by norm_num)
      have hterm1 : (262144 / η ^ 2) * (Real.log (4 * ((prefFin r).card : ℝ) ^ 2 + 4) + 4) ≤
          94371840 * ε⁻¹ ^ 2 * (2 ^ r : ℝ) := by
        rw [hcoeff]
        nlinarith [sq_nonneg ε⁻¹]
      push_cast
      nlinarith
    -- Sum the geometric series over `r = 0, ..., R`.
    have hgeom : (∑ r ∈ Finset.range (R + 1), (2 ^ r : ℝ)) ≤ 2 * (2 ^ R : ℝ) := by
      have hnat : ∑ r ∈ Finset.range (R + 1), 2 ^ r < 2 ^ (R + 1) := by
        induction R with
        | zero => norm_num
        | succ R' ih =>
            rw [Finset.sum_range_succ]
            have : 2 ^ (R' + 2) = 2 ^ (R' + 1) + 2 ^ (R' + 1) := by ring
            omega
      have hcast : ((∑ r ∈ Finset.range (R + 1), 2 ^ r : ℕ) : ℝ) ≤ (2 ^ (R + 1) : ℝ) := by
        exact_mod_cast hnat.le
      simpa [pow_succ'] using hcast
    have htotal_real : ((∑ r ∈ Finset.range (R + 1), (mLevel r + 1) : ℕ) : ℝ) ≤
        (16 * 10 ^ 8 : ℝ) * ε⁻¹ ^ 2 * Real.log (((k.val + 1 : ℕ) : ℝ) + 2) := by
      calc ((∑ r ∈ Finset.range (R + 1), (mLevel r + 1) : ℕ) : ℝ)
          = ∑ r ∈ Finset.range (R + 1), ((mLevel r + 1 : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ ∑ r ∈ Finset.range (R + 1), (10 ^ 8 : ℝ) * ε⁻¹ ^ 2 * (2 ^ r : ℝ) :=
            Finset.sum_le_sum fun r _ ↦ hlevel_bound r
        _ = (10 ^ 8 : ℝ) * ε⁻¹ ^ 2 * ∑ r ∈ Finset.range (R + 1), (2 ^ r : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ (10 ^ 8 : ℝ) * ε⁻¹ ^ 2 * (2 * (2 ^ R : ℝ)) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ ≤ (10 ^ 8 : ℝ) * ε⁻¹ ^ 2 * (2 * (8 * Real.log (((k.val + 1 : ℕ) : ℝ) + 2))) := by
            have h2R := two_pow_levelOfRank_le_log (k.val + 1)
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (16 * 10 ^ 8 : ℝ) * ε⁻¹ ^ 2 * Real.log (((k.val + 1 : ℕ) : ℝ) + 2) := by ring
    exact Nat.le_ceil _ |> fun hceil ↦ by
      exact_mod_cast htotal_real.trans hceil

/-- **Theorem 3.1 (Prioritized part for all `ε > 0`)**: extending `thm_lp_priority_labeling_ub` to
arbitrary `ε > 0` by clamping accuracy at `min ε 1`. -/
theorem thm_lp_priority_labeling_ub_all_eps {ε : ℝ} (hε0 : 0 < ε)
    {p : ENNReal} [Fact (1 ≤ p)] (hp2 : p ≤ 2)
    {d : ℕ} (S : Finset (LpSpace p d)) (π : Fin S.card ≃ ↥S) :
    ∃ L : WordLabeling ↥S,
      L.decode = lpPriorityDecode ∧
      L.HasDistortion (1 + ε) ∧
      L.HasPrioritizedSize π
        (fun j ↦ ⌈(16 * 10 ^ 8 : ℝ) * (min ε 1)⁻¹ ^ 2 * Real.log ((j : ℝ) + 2)⌉₊) := by
  let ε' : ℝ := min ε 1
  have hε'0 : 0 < ε' := lt_min hε0 zero_lt_one
  have hε'1 : ε' ≤ 1 := min_le_right ε 1
  obtain ⟨L, hdec, hdist, hsize⟩ := thm_lp_priority_labeling_ub hε'0 hε'1 hp2 S π
  refine ⟨L, hdec, ?_, hsize⟩
  rw [WordLabeling.hasDistortion_iff] at hdist ⊢
  intro u v
  refine ⟨(hdist u v).1, (hdist u v).2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith [min_le_left ε 1]) dist_nonneg

end

end Papers.arxiv_1907_06857

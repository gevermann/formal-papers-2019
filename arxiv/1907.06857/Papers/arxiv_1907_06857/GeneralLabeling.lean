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
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Graphs: Prioritized Labelings and $\ell_\infty$-Embeddings

Formalizes Section 2 of `arXiv:1907.06857`:

## Main results

* `Papers.arxiv_1907_06857.thm_general_graph_priority_labeling_ub`,
  `Papers.arxiv_1907_06857.thm_general_graph_priority_labeling_exact_lb`,
  `Papers.arxiv_1907_06857.thm_general_graph_priority_labeling_distortion_lt_three_lb`:
  Theorem 2.1, establishing an exact prioritized
  labeling of size `j` words together with matching $\Omega(j)$ word ($\Omega(j \log n)$ bit)
  exact and $\tilde{\Omega}(j)$ word ($\Omega(j)$ bit) distortion `$t < 3$` lower bounds.
* `Papers.arxiv_1907_06857.clm_general_no_priority`:
  Claim 2.3, proving $\Omega(n)$ separating coordinates
  between the two apex vertices `l` and `r` of the augmented bipartite graph `G'`.
* `Papers.arxiv_1907_06857.thm_general_graph_priority_embedding`:
  Theorem 2.2, showing no prioritized dimension
  function `α : ℕ → ℕ` exists for distortion `$t < 3/2$` embeddings into $\ell_\infty$.
* `Papers.arxiv_1907_06857.thm_general_graph_priority_distortion_embedding`:
  Theorem 2.4, constructing prioritized
  $\ell_\infty$-embeddings with prioritized dimension `β (χ_β j)` and prioritized contractive
  distortion `2 * χ_β j`.
* `Papers.arxiv_1907_06857.cor_general_graph_priority_distortion_embedding_log`,
  `Papers.arxiv_1907_06857.cor_general_graph_priority_distortion_embedding_loglog`:
  Corollary 2.5.
-/

public section

namespace Papers.arxiv_1907_06857

/-! ### Section 2.1: Theorem 2.1 (Prioritized Distance Labeling for General Metrics) -/

section Theorem21

/-- Universal oblivious decoder for the exact prioritized labeling of Theorem 2.1: given two
word-labels `l₁, l₂`, compares their lengths (which equal the 1-indexed priority indices) and
reads the stored distance from the longer label. -/
def generalExactDecode (l₁ l₂ : List ℝ) : ℝ :=
  if l₁.length = l₂.length then 0
  else if l₁.length < l₂.length then l₂.getD l₁.length 0
  else l₁.getD l₂.length 0

/-- Exact prioritized label of vertex `π k`: stores the index `(k.val + 1 : ℝ)` followed by the
distances `dist (π 0) (π k), ..., dist (π (k - 1)) (π k)`, totaling `k.val + 1` words. -/
def generalExactLabel {X : Type*} [PseudoMetricSpace X] {n : ℕ} (π : Fin n ≃ X) (k : Fin n) :
    List ℝ :=
  ((k.val + 1 : ℕ) : ℝ) ::
    List.ofFn (fun i : Fin k.val ↦ dist (π ⟨i.val, lt_trans i.isLt k.isLt⟩) (π k))

private lemma generalExactLabel_length {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (π : Fin n ≃ X) (k : Fin n) : (generalExactLabel π k).length = k.val + 1 := by
  simp [generalExactLabel]

private lemma generalExactLabel_getD_of_lt {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (π : Fin n ≃ X) {k m : Fin n} (hkm : k < m) :
    (generalExactLabel π m).getD (k.val + 1) 0 = dist (π k) (π m) := by
  have hk : k.val < m.val := hkm
  simp only [generalExactLabel, List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
    List.getElem?_ofFn, hk, ↓reduceDIte, Option.getD_some]

/-- **Theorem 2.1 (Upper Bound, `thm:GeneralGraphPriorirtyLabeling`)**: every `n`-point metric
space `(X, d)` with priority ordering `π` admits an exact word-based distance labeling (with
universal oblivious decoder `generalExactDecode`) whose prioritized label size is `j` words. -/
theorem thm_general_graph_priority_labeling_ub {X : Type*} [MetricSpace X] {n : ℕ}
    (π : Fin n ≃ X) :
    ∃ L : WordLabeling X,
      L.decode = generalExactDecode ∧ L.IsExact ∧ L.HasPrioritizedSize π id := by
  refine ⟨⟨generalExactDecode, fun x ↦ generalExactLabel π (π.symm x)⟩, rfl, ?_, ?_⟩
  · rw [WordLabeling.isExact_iff]
    intro x y
    set k := π.symm x
    set m := π.symm y
    have hx : π k = x := π.apply_symm_apply x
    have hy : π m = y := π.apply_symm_apply y
    dsimp only [generalExactDecode]
    rw [generalExactLabel_length, generalExactLabel_length]
    rcases lt_trichotomy k m with hlt | heq | hgt
    · have hne : ¬ (k.val + 1 = m.val + 1) := by omega
      have hlt' : k.val + 1 < m.val + 1 := Nat.succ_lt_succ hlt
      change (if k.val + 1 = m.val + 1 then 0 else if k.val + 1 < m.val + 1 then
        (generalExactLabel π m).getD (k.val + 1) 0 else
        (generalExactLabel π k).getD (m.val + 1) 0) = dist x y
      simp only [hne, hlt', ↓reduceIte, generalExactLabel_getD_of_lt π hlt, hx, hy]
    · have hxy : x = y := by rw [← hx, ← hy, heq]
      subst hxy
      simp
    · have hne : ¬ (k.val + 1 = m.val + 1) := by omega
      have hnotlt : ¬ (k.val + 1 < m.val + 1) := by omega
      change (if k.val + 1 = m.val + 1 then 0 else if k.val + 1 < m.val + 1 then
        (generalExactLabel π m).getD (k.val + 1) 0 else
        (generalExactLabel π k).getD (m.val + 1) 0) = dist x y
      simp only [hne, hnotlt, ↓reduceIte, generalExactLabel_getD_of_lt π hgt, hx, hy, dist_comm]
  · rw [WordLabeling.hasPrioritizedSize_iff]
    intro k
    simp only [Equiv.symm_apply_apply, id_eq]
    exact (generalExactLabel_length π k).le

/-- Index set of unordered pairs `i < j` in `Fin n`. -/
abbrev UpperPair (n : ℕ) : Type := { p : Fin n × Fin n // p.1 < p.2 }

/-- A weight assignment in `{n + 1, ..., 2n}` to each unordered pair of vertices in `Fin n`,
parameterized by `Fin n`-valued offsets `w p`. -/
abbrev CompleteWeightCode (n : ℕ) : Type := UpperPair n → Fin n

/-- Distance function on `Fin n` induced by edge weights `n + 1 + w(i, j)` in `{n + 1, ..., 2n}`.
Every such weight assignment satisfies the triangle inequality directly (so it equals the
shortest-path metric of the weighted complete graph). -/
def completeWeightDist {n : ℕ} (w : CompleteWeightCode n) (i j : Fin n) : ℝ :=
  if h : i = j then 0
  else if hlt : i < j then ((n + 1 + (w ⟨(i, j), hlt⟩).val : ℕ) : ℝ)
  else ((n + 1 + (w ⟨(j, i), lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h)⟩).val : ℕ) : ℝ)

/-- Genuine `MetricSpace` structure on `Fin n` with distances in `{n + 1, ..., 2n}` given by
`completeWeightDist w`. -/
@[instance_reducible]
def completeWeightMetricSpace {n : ℕ} (w : CompleteWeightCode n) : MetricSpace (Fin n) where
  dist := completeWeightDist w
  dist_self i := by simp [completeWeightDist]
  dist_comm i j := by
    unfold completeWeightDist
    by_cases hij : i = j
    · subst hij; simp
    · by_cases hlt : i < j
      · have hji : j ≠ i := Ne.symm hij
        have hnot : ¬ (j < i) := not_lt.mpr hlt.le
        simp [hij, hji, hlt, hnot]
      · have hji : j ≠ i := Ne.symm hij
        have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) hji
        simp [hij, hji, hlt, hgt]
  dist_triangle i j k := by
    by_cases hik : i = k
    · subst hik
      have h0 : completeWeightDist w i i = 0 := by simp [completeWeightDist]
      have h1 : 0 ≤ completeWeightDist w i j := by
        unfold completeWeightDist; split_ifs <;> positivity
      have h2 : 0 ≤ completeWeightDist w j i := by
        unfold completeWeightDist; split_ifs <;> positivity
      linarith
    · by_cases hij : i = j
      · subst hij; simp [completeWeightDist]
      · by_cases hjk : j = k
        · subst hjk; simp [completeWeightDist]
        · have hub : completeWeightDist w i k ≤ 2 * (n : ℝ) := by
            unfold completeWeightDist
            simp only [hik, ↓reduceDIte]
            split_ifs with hlt
            · have hlt' := (w ⟨(i, k), hlt⟩).isLt
              exact_mod_cast (show n + 1 + (w ⟨(i, k), hlt⟩).val ≤ 2 * n by omega)
            · have hlt' := (w ⟨(k, i), lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hik)⟩).isLt
              exact_mod_cast (show n + 1 +
                (w ⟨(k, i), lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hik)⟩).val ≤ 2 * n by omega)
          have hlb1 : (n : ℝ) + 1 ≤ completeWeightDist w i j := by
            unfold completeWeightDist
            simp only [hij, ↓reduceDIte]
            split_ifs <;> exact_mod_cast Nat.le_add_right (n + 1) _
          have hlb2 : (n : ℝ) + 1 ≤ completeWeightDist w j k := by
            unfold completeWeightDist
            simp only [hjk, ↓reduceDIte]
            split_ifs <;> exact_mod_cast Nat.le_add_right (n + 1) _
          linarith
  eq_of_dist_eq_zero {i j} h := by
    by_contra hij
    unfold completeWeightDist at h
    simp only [hij, ↓reduceDIte] at h
    split_ifs at h with hlt
    · have : (0 : ℝ) < ((n + 1 + (w ⟨(i, j), hlt⟩).val : ℕ) : ℝ) := by positivity
      linarith
    · have : (0 : ℝ) < ((n + 1 +
        (w ⟨(j, i), lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)⟩).val : ℕ) : ℝ) := by positivity
      linarith

/-- Number of strictly ordered pairs in `Fin n` is `n.choose 2`. -/
theorem card_upperPair (n : ℕ) : Fintype.card (UpperPair n) = n.choose 2 := by
  have h1 : Fintype.card (UpperPair n) =
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card := by
    rw [Fintype.card_subtype]
  rw [h1]
  have hbij : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card =
      ((Finset.univ : Finset (Fin n)).powersetCard 2).card := by
    refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, Finset.card_pair hp.ne⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have h1mem : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
      have h2mem : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1mem h2mem
      rcases h1mem with h11 | h12 <;> rcases h2mem with h21 | h22
      · exact absurd (h11.trans h21.symm) hp₁.ne
      · exact Prod.ext h11 h22
      · exfalso; exact not_lt_of_gt hp₁ (h12 ▸ h21 ▸ hp₂)
      · exact absurd (h12.trans h22.symm) hp₁.ne
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), by simp [hlt], rfl⟩
      · exact ⟨(b, a), by simp [hgt], Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_fin]

/-- **Theorem 2.1 (Exact Lower Bound, `thm:GeneralGraphPriorirtyLabeling`)**: for every `n ≥ 2`
and any oblivious bit-string decoder `dec`, if every complete weighted metric on `Fin n` with
weights in `{n + 1, ..., 2n}` admits an exact bit-labeling of prioritized bit-size `β`, then
`n^(n choose 2) ≤ 2^(∑_{j=1}^n (β(j) + 1))` and hence
`((n - 1) / 2) * log₂ n - 1 ≤ max_{1 ≤ j ≤ n} β(j)` (i.e. $\Omega(n \log n)$ bits, or $\Omega(n)$
words of $O(\log n)$ bits). -/
theorem thm_general_graph_priority_labeling_exact_lb {n : ℕ} (hn : 2 ≤ n)
    (dec : List Bool → List Bool → ℝ) (β : ℕ → ℕ)
    (hscheme : ∀ w : CompleteWeightCode n,
      let _ := completeWeightMetricSpace w
      ∃ lab : Fin n → List Bool,
        BitLabeling.IsExact ⟨dec, lab⟩ ∧
        BitLabeling.HasPrioritizedSize ⟨dec, lab⟩ (Equiv.refl (Fin n)) β) :
    n ^ (n.choose 2) ≤ 2 ^ (∑ k : Fin n, (β (k.val + 1) + 1)) ∧
    ((n : ℝ) - 1) / 2 * Real.logb 2 n - 1 ≤
      ((Finset.univ.sup fun k : Fin n ↦ β (k.val + 1) : ℕ) : ℝ) := by
  classical
  choose lab hexact hprior using hscheme
  have hinj : Function.Injective lab := by
    intro w₁ w₂ heq
    funext ⟨⟨i, j⟩, hlt⟩
    have h1 := (@BitLabeling.isExact_iff _
      (completeWeightMetricSpace w₁).toPseudoMetricSpace _).mp (hexact w₁) i j
    have h2 := (@BitLabeling.isExact_iff _
      (completeWeightMetricSpace w₂).toPseudoMetricSpace _).mp (hexact w₂) i j
    dsimp only at h1 h2
    rw [heq] at h1
    have hdist : completeWeightDist w₁ i j = completeWeightDist w₂ i j := h1.symm.trans h2
    unfold completeWeightDist at hdist
    simp only [hlt.ne, hlt, ↓reduceDIte] at hdist
    have hval : (w₁ ⟨(i, j), hlt⟩).val = (w₂ ⟨(i, j), hlt⟩).val := by
      have hnat : n + 1 + (w₁ ⟨(i, j), hlt⟩).val = n + 1 + (w₂ ⟨(i, j), hlt⟩).val := by
        exact_mod_cast hdist
      omega
    exact Fin.ext hval
  have hcard : Fintype.card (CompleteWeightCode n) = n ^ (n.choose 2) := by
    rw [Fintype.card_fun, Fintype.card_fin, card_upperPair]
  have hbound := card_le_two_pow_sum_bit_lengths lab (fun k : Fin n ↦ β (k.val + 1)) hinj
    (fun w k ↦ (BitLabeling.hasPrioritizedSize_iff.mp (hprior w)) k)
  rw [hcard] at hbound
  refine ⟨hbound, ?_⟩
  have hpos : (0 : ℝ) < ((n ^ (n.choose 2) : ℕ) : ℝ) := by positivity
  have hle_real : ((n ^ (n.choose 2) : ℕ) : ℝ) ≤
      ((2 ^ (∑ k : Fin n, (β (k.val + 1) + 1)) : ℕ) : ℝ) := by
    exact_mod_cast hbound
  have hlog : Real.logb 2 ((n ^ (n.choose 2) : ℕ) : ℝ) ≤
      Real.logb 2 ((2 ^ (∑ k : Fin n, (β (k.val + 1) + 1)) : ℕ) : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) hpos hle_real
  rw [Nat.cast_pow, Real.logb_pow, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
    Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  set M := Finset.univ.sup fun k : Fin n ↦ β (k.val + 1)
  have hsum_le : (∑ k : Fin n, (β (k.val + 1) + 1)) ≤ n * (M + 1) := by
    calc ∑ k : Fin n, (β (k.val + 1) + 1)
        ≤ ∑ _k : Fin n, (M + 1) :=
          Finset.sum_le_sum fun k _ ↦ Nat.add_le_add_right
            (Finset.le_sup (f := fun j : Fin n ↦ β (j.val + 1)) (Finset.mem_univ k)) 1
      _ = n * (M + 1) := by simp
  have hchoose : ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right]
    have h2 : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
    rw [Nat.cast_div h2 (by norm_num), Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]
    simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsum_real : ((∑ k : Fin n, (β (k.val + 1) + 1) : ℕ) : ℝ) ≤ (n : ℝ) * ((M : ℝ) + 1) := by
    exact_mod_cast hsum_le
  have hmul : (n : ℝ) * (((n : ℝ) - 1) / 2 * Real.logb 2 n) ≤ (n : ℝ) * ((M : ℝ) + 1) := by
    calc (n : ℝ) * (((n : ℝ) - 1) / 2 * Real.logb 2 n)
        = (n.choose 2 : ℝ) * Real.logb 2 n := by rw [hchoose]; ring
      _ ≤ ((∑ k : Fin n, (β (k.val + 1) + 1) : ℕ) : ℝ) := hlog
      _ ≤ (n : ℝ) * ((M : ℝ) + 1) := hsum_real
  have hdiv : ((n : ℝ) - 1) / 2 * Real.logb 2 n ≤ (M : ℝ) + 1 :=
    le_of_mul_le_mul_left hmul hn_pos
  linarith

/-- Vertex type for an augmented bipartite graph on `L = Fin m`, `R = Fin m`, and two apex
vertices `l₀ = Sum.inr (Sum.inr false)` and `r₀ = Sum.inr (Sum.inr true)`. -/
abbrev BipAugVert (m : ℕ) : Type := Fin m ⊕ Fin m ⊕ Bool

/-- Bipartite adjacency matrix on `Fin m × Fin m`. -/
abbrev BipMatrix (m : ℕ) : Type := Fin m → Fin m → Bool

/-- Connected unweighted bipartite graph `G_E` on `2m + 2` vertices with:
* `L u ~ R v` iff `E u v = true`,
* `l₀ ~ R v` for all `v`, `r₀ ~ L u` for all `u`, and `l₀ ~ r₀`.
Every edge `(L u, R v)` has shortest-path distance `1`, and every non-edge has distance `3`. -/
def bipartiteAugGraph {m : ℕ} (E : BipMatrix m) : SimpleGraph (BipAugVert m) where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inr (Sum.inl v) => E u v = true
    | Sum.inr (Sum.inl v), Sum.inl u => E u v = true
    | Sum.inl _, Sum.inr (Sum.inr true) => True
    | Sum.inr (Sum.inr true), Sum.inl _ => True
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr false) => True
    | Sum.inr (Sum.inr false), Sum.inr (Sum.inl _) => True
    | Sum.inr (Sum.inr b₁), Sum.inr (Sum.inr b₂) => b₁ ≠ b₂
    | _, _ => False
  symm := ⟨fun x y h ↦ by
    rcases x with u | v | (_ | _) <;> rcases y with u' | v' | (_ | _) <;> simp_all⟩
  loopless := ⟨fun x ↦ by
    rcases x with u | v | (_ | _) <;> simp⟩

/-- Left/right bipartition coloring of `BipAugVert m` (`false` for `L ∪ {l₀}`, `true` for
`R ∪ {r₀}`). -/
def bipAugSide {m : ℕ} : BipAugVert m → Bool
  | Sum.inl _ => false
  | Sum.inr (Sum.inl _) => true
  | Sum.inr (Sum.inr false) => false
  | Sum.inr (Sum.inr true) => true

@[simp] theorem bipAugSide_inl {m : ℕ} (u : Fin m) :
    bipAugSide (Sum.inl u) = false := by rfl

@[simp] theorem bipAugSide_inr_inl {m : ℕ} (v : Fin m) :
    bipAugSide (Sum.inr (Sum.inl v)) = true := by rfl

@[simp] theorem bipAugSide_inr_inr_false {m : ℕ} :
    bipAugSide (m := m) (Sum.inr (Sum.inr false)) = false := by rfl

@[simp] theorem bipAugSide_inr_inr_true {m : ℕ} :
    bipAugSide (m := m) (Sum.inr (Sum.inr true)) = true := by rfl

private lemma bipAugSide_ne_of_adj {m : ℕ} {E : BipMatrix m} {x y : BipAugVert m}
    (h : (bipartiteAugGraph E).Adj x y) : bipAugSide x ≠ bipAugSide y := by
  rcases x with u | v | b₁ <;> rcases y with u' | v' | b₂
  · exact False.elim h
  · simp [bipAugSide]
  · cases b₂ <;> simp_all [bipartiteAugGraph, bipAugSide]
  · simp [bipAugSide]
  · exact False.elim h
  · cases b₂ <;> simp_all [bipartiteAugGraph, bipAugSide]
  · cases b₁ <;> simp_all [bipartiteAugGraph, bipAugSide]
  · cases b₁ <;> simp_all [bipartiteAugGraph, bipAugSide]
  · cases b₁ <;> cases b₂ <;> simp_all [bipartiteAugGraph, bipAugSide]

private lemma bipAug_walk_parity {m : ℕ} {E : BipMatrix m} {x y : BipAugVert m}
    (p : (bipartiteAugGraph E).Walk x y) :
    (bipAugSide x = bipAugSide y ↔ Even p.length) := by
  induction p with
  | nil => simp
  | @cons u v w hadj q ih =>
    have hne := bipAugSide_ne_of_adj hadj
    simp only [SimpleGraph.Walk.length_cons]
    cases hb1 : bipAugSide u <;> cases hb2 : bipAugSide v <;> cases hb3 : bipAugSide w <;>
      simp_all [Nat.even_add_one]

/-- Every augmented bipartite graph `bipartiteAugGraph E` is connected. -/
theorem bipartiteAugGraph_connected {m : ℕ} (E : BipMatrix m) :
    (bipartiteAugGraph E).Connected := by
  refine SimpleGraph.Connected.mk ?_
  intro x y
  have hto_r0 : ∀ z : BipAugVert m, (bipartiteAugGraph E).Reachable z (Sum.inr (Sum.inr true)) := by
    intro z
    rcases z with u | v | b
    · exact SimpleGraph.Adj.reachable (by simp [bipartiteAugGraph])
    · have h1 : (bipartiteAugGraph E).Adj (Sum.inr (Sum.inl v)) (Sum.inr (Sum.inr false)) := by
        simp [bipartiteAugGraph]
      have h2 : (bipartiteAugGraph E).Adj (Sum.inr (Sum.inr false)) (Sum.inr (Sum.inr true)) := by
        simp [bipartiteAugGraph]
      exact h1.reachable.trans h2.reachable
    · cases b
      · exact SimpleGraph.Adj.reachable (by simp [bipartiteAugGraph])
      · exact SimpleGraph.Reachable.refl _
  exact (hto_r0 x).trans (hto_r0 y).symm

/-- Shortest-path distance in `bipartiteAugGraph E` between `L u` and `R v` is `1` if `E u v`
and `3` if `E u v = false`. -/
theorem bipartiteAugGraph_dist_LR {m : ℕ} (E : BipMatrix m) (u v : Fin m) :
    (bipartiteAugGraph E).dist (Sum.inl u) (Sum.inr (Sum.inl v)) =
      if E u v = true then 1 else 3 := by
  split_ifs with hE
  · have hadj : (bipartiteAugGraph E).Adj (Sum.inl u) (Sum.inr (Sum.inl v)) := hE
    exact SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  · apply le_antisymm
    · have h1 : (bipartiteAugGraph E).Adj (Sum.inl u) (Sum.inr (Sum.inr true)) := by
        simp [bipartiteAugGraph]
      have h2 : (bipartiteAugGraph E).Adj (Sum.inr (Sum.inr true)) (Sum.inr (Sum.inr false)) := by
        simp [bipartiteAugGraph]
      have h3 : (bipartiteAugGraph E).Adj (Sum.inr (Sum.inr false)) (Sum.inr (Sum.inl v)) := by
        simp [bipartiteAugGraph]
      let hw : (bipartiteAugGraph E).Walk (Sum.inl u) (Sum.inr (Sum.inl v)) :=
        SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 (SimpleGraph.Walk.cons h3 .nil))
      exact SimpleGraph.dist_le hw
    · obtain ⟨p, hp⟩ :=
        (bipartiteAugGraph_connected E (Sum.inl u) (Sum.inr (Sum.inl v))).exists_walk_length_eq_dist
      rw [← hp]
      have hodd : ¬ Even p.length := by
        rw [← bipAug_walk_parity p]
        simp [bipAugSide]
      have hne1 : p.length ≠ 1 := by
        intro h1
        have hadj := SimpleGraph.Walk.adj_of_length_eq_one h1
        exact hE hadj
      obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hodd
      omega

/-- Shortest-path `MetricSpace` on a connected finite `SimpleGraph`. -/
@[instance_reducible]
noncomputable def simpleGraphMetricSpace {V : Type*} (G : SimpleGraph V) (hconn : G.Connected) :
    MetricSpace V where
  dist u v := (G.dist u v : ℝ)
  dist_self u := by simp
  dist_comm u v := by rw [SimpleGraph.dist_comm]
  dist_triangle u v w := by
    exact_mod_cast hconn.dist_triangle (u := u) (v := v) (w := w)
  eq_of_dist_eq_zero {u v} h := by
    have h0 : G.dist u v = 0 := by exact_mod_cast h
    exact (hconn.dist_eq_zero_iff).mp h0

@[simp] theorem simpleGraphMetricSpace_dist {V : Type*} (G : SimpleGraph V) (hconn : G.Connected)
    (u v : V) :
    @dist V (simpleGraphMetricSpace G hconn).toDist u v = (G.dist u v : ℝ) := by
  rfl

/-- **Theorem 2.1 (Distortion `$t < 3$` Lower Bound, `thm:GeneralGraphPriorirtyLabeling`)**:
for any `1 ≤ t < 3`, `m ≥ 1`, and oblivious bit-string decoder `dec`, if every connected
unweighted graph `bipartiteAugGraph E` (`2m + 2` vertices) admits a distortion-`t` bit-labeling
of prioritized bit-size `β`, then `m² ≤ ∑_{j=1}^{2m+2} (β(j) + 1)` and hence
`m² / (2m + 2) - 1 ≤ max_{1 ≤ j ≤ 2m+2} β(j)` ($\Omega(n)$ bits, i.e., $\tilde{\Omega}(n)$ words).
-/
theorem thm_general_graph_priority_labeling_distortion_lt_three_lb {m : ℕ} (hm : 1 ≤ m)
    {t : ℝ} (ht : t < 3) (dec : List Bool → List Bool → ℝ) (β : ℕ → ℕ)
    (π : Fin (2 * m + 2) ≃ BipAugVert m)
    (hscheme : ∀ E : BipMatrix m,
      let _ := simpleGraphMetricSpace (bipartiteAugGraph E) (bipartiteAugGraph_connected E)
      ∃ lab : BipAugVert m → List Bool,
        BitLabeling.HasDistortion ⟨dec, lab⟩ t ∧
        BitLabeling.HasPrioritizedSize ⟨dec, lab⟩ π β) :
    m ^ 2 ≤ ∑ k : Fin (2 * m + 2), (β (k.val + 1) + 1) ∧
    (m : ℝ) ^ 2 / (2 * (m : ℝ) + 2) - 1 ≤
      ((Finset.univ.sup fun k : Fin (2 * m + 2) ↦ β (k.val + 1) : ℕ) : ℝ) := by
  classical
  choose lab hdist hprior using hscheme
  have hinj : Function.Injective (fun (E : BipMatrix m) (k : Fin (2 * m + 2)) ↦ lab E (π k)) := by
    intro E₁ E₂ heq
    have hlab : lab E₁ = lab E₂ := by
      funext x
      have := congrFun heq (π.symm x)
      simpa using this
    funext u v
    by_contra hne
    have hcase : (E₁ u v = true ∧ E₂ u v = false) ∨ (E₁ u v = false ∧ E₂ u v = true) := by
      cases h1 : E₁ u v <;> cases h2 : E₂ u v <;> simp_all
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hub := ((@BitLabeling.hasDistortion_iff _
        (simpleGraphMetricSpace (bipartiteAugGraph E₁)
          (bipartiteAugGraph_connected E₁)).toPseudoMetricSpace _ _).mp
        (hdist E₁) (Sum.inl u) (Sum.inr (Sum.inl v))).2
      have hlb := ((@BitLabeling.hasDistortion_iff _
        (simpleGraphMetricSpace (bipartiteAugGraph E₂)
          (bipartiteAugGraph_connected E₂)).toPseudoMetricSpace _ _).mp
        (hdist E₂) (Sum.inl u) (Sum.inr (Sum.inl v))).1
      change dec (lab E₁ (Sum.inl u)) (lab E₁ (Sum.inr (Sum.inl v))) ≤
        t * ((bipartiteAugGraph E₁).dist (Sum.inl u) (Sum.inr (Sum.inl v)) : ℝ) at hub
      change ((bipartiteAugGraph E₂).dist (Sum.inl u) (Sum.inr (Sum.inl v)) : ℝ) ≤
        dec (lab E₂ (Sum.inl u)) (lab E₂ (Sum.inr (Sum.inl v))) at hlb
      rw [bipartiteAugGraph_dist_LR, hlab] at hub
      rw [bipartiteAugGraph_dist_LR] at hlb
      simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, Nat.cast_one, mul_one] at hub hlb
      norm_num at hlb
      linarith
    · have hub := ((@BitLabeling.hasDistortion_iff _
        (simpleGraphMetricSpace (bipartiteAugGraph E₂)
          (bipartiteAugGraph_connected E₂)).toPseudoMetricSpace _ _).mp
        (hdist E₂) (Sum.inl u) (Sum.inr (Sum.inl v))).2
      have hlb := ((@BitLabeling.hasDistortion_iff _
        (simpleGraphMetricSpace (bipartiteAugGraph E₁)
          (bipartiteAugGraph_connected E₁)).toPseudoMetricSpace _ _).mp
        (hdist E₁) (Sum.inl u) (Sum.inr (Sum.inl v))).1
      change dec (lab E₂ (Sum.inl u)) (lab E₂ (Sum.inr (Sum.inl v))) ≤
        t * ((bipartiteAugGraph E₂).dist (Sum.inl u) (Sum.inr (Sum.inl v)) : ℝ) at hub
      change ((bipartiteAugGraph E₁).dist (Sum.inl u) (Sum.inr (Sum.inl v)) : ℝ) ≤
        dec (lab E₁ (Sum.inl u)) (lab E₁ (Sum.inr (Sum.inl v))) at hlb
      rw [bipartiteAugGraph_dist_LR] at hub
      rw [bipartiteAugGraph_dist_LR, hlab] at hlb
      simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, Nat.cast_one, mul_one] at hub hlb
      norm_num at hlb
      linarith
  have hcard : Fintype.card (BipMatrix m) = 2 ^ (m ^ 2) := by
    simp [BipMatrix, Fintype.card_fin, pow_two, pow_mul]
  have hbound := card_le_two_pow_sum_bit_lengths
    (fun (E : BipMatrix m) (k : Fin (2 * m + 2)) ↦ lab E (π k))
    (fun k : Fin (2 * m + 2) ↦ β (k.val + 1)) hinj
    (fun E k ↦ (BitLabeling.hasPrioritizedSize_iff.mp (hprior E)) k)
  rw [hcard] at hbound
  have hsum : m ^ 2 ≤ ∑ k : Fin (2 * m + 2), (β (k.val + 1) + 1) :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hbound
  refine ⟨hsum, ?_⟩
  set M := Finset.univ.sup fun k : Fin (2 * m + 2) ↦ β (k.val + 1)
  have hsum_le : ∑ k : Fin (2 * m + 2), (β (k.val + 1) + 1) ≤ (2 * m + 2) * (M + 1) := by
    calc ∑ k : Fin (2 * m + 2), (β (k.val + 1) + 1)
        ≤ ∑ _k : Fin (2 * m + 2), (M + 1) :=
          Finset.sum_le_sum fun k _ ↦ Nat.add_le_add_right
            (Finset.le_sup (f := fun j : Fin (2 * m + 2) ↦ β (j.val + 1)) (Finset.mem_univ k)) 1
      _ = (2 * m + 2) * (M + 1) := by simp
  have hle_real : (m : ℝ) ^ 2 ≤ (2 * (m : ℝ) + 2) * ((M : ℝ) + 1) := by
    exact_mod_cast hsum.trans hsum_le
  have hpos : (0 : ℝ) < 2 * (m : ℝ) + 2 := by positivity
  have hdiv : (m : ℝ) ^ 2 / (2 * (m : ℝ) + 2) ≤ (M : ℝ) + 1 := (div_le_iff₀ hpos).mpr (by linarith)
  linarith

end Theorem21

/-! ### Section 2.2: Theorem 2.2 and Claim 2.3 (No Prioritized Dimension for Distortion `< 3/2`) -/


end Papers.arxiv_1907_06857

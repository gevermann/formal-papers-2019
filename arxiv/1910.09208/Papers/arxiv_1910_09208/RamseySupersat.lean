module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
József Balogh, Wojciech Samotij, "An efficient container lemma", arXiv:1910.09208 (v2),
https://arxiv.org/abs/1910.09208. Original paper copyright (c) 2019 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ramsey Numbers, Folkman Numbers, Induced Ramsey Numbers, and Ramsey Supersaturation

This module formalizes the Ramsey-theoretic definitions from Section 1.3 and the supersaturated
Ramsey lemma from Section 8 of Balogh and Samotij's "An efficient container lemma"
(`arXiv:1910.09208v2`):

1. **Multicolor clique Ramsey numbers `R(n; k)`**: `ramseyNumber n k` defined via
   `SimpleGraph.multicolorCliqueRamsey`, with threshold equivalence, positivity, trivial lower
   bound `n ≤ R(n; k)`, Erdős's exponential lower bound `2 ^ (n / 2) ≤ R(n; k)` (`2 ≤ k`,
   `2 ≤ n`), and the multinomial power upper bound `R(n; k) ≤ k ^ (k * n)` (`2 ≤ k`, `1 ≤ n`).
2. **Folkman graphs and numbers `F(n; k)`**: `IsFolkmanGraph` and `folkmanNumber`, with
   small-parameter upper bounds `F(1; k) ≤ 1`, `F(2; k) ≤ 2`, and `F(n; 1) ≤ n`.
3. **Induced-Ramsey graphs and numbers `R_ind(H; k)`**: `IsInducedRamsey` and
   `inducedRamseyNumber`, with small-parameter bounds `R_ind(H; 1) ≤ |V(H)|` and
   `R_ind(H; k) ≤ 2` whenever `|V(H)| ≤ 2` and `1 ≤ k`.
4. **Supersaturated Ramsey lemma**: `lemma_supersaturation_ramsey`, showing by double counting over
   `R(n; k)`-vertex subsets that any `(k + 1)`-edge-coloring of `K_N` (`N ≥ R(n; k)`) has either at
   least `(1/2) * (N / R)^2` edges of the extra color `k + 1` or at least `(1/2) * (N / R)^n`
   monochromatic copies of `K_n` in the first `k` colors.

## Main declarations

- `Papers.arxiv_1910_09208.ramseyNumber`: the `k`-color Ramsey number `R(n; k)` of `K_n`.
- `Papers.arxiv_1910_09208.ramseyNumber_le_iff`,
  `Papers.arxiv_1910_09208.ramseyNumber_le_pow`,
  `Papers.arxiv_1910_09208.ramseyNumber_pos`,
  `Papers.arxiv_1910_09208.le_ramseyNumber`,
  `Papers.arxiv_1910_09208.two_pow_div_two_le_ramseyNumber`: core threshold, lower, and
  upper bounds for `ramseyNumber`.
- `Papers.arxiv_1910_09208.IsFolkmanGraph`,
  `Papers.arxiv_1910_09208.folkmanNumber`: Folkman graph predicate and `k`-color Folkman
  number `F(n; k)`.
- `Papers.arxiv_1910_09208.folkmanNumber_le_of_exists`,
  `Papers.arxiv_1910_09208.folkmanNumber_one_left`,
  `Papers.arxiv_1910_09208.folkmanNumber_two_left`,
  `Papers.arxiv_1910_09208.folkmanNumber_one_right`: existence and small-parameter bounds
  for `folkmanNumber`.
- `Papers.arxiv_1910_09208.IsInducedRamsey`,
  `Papers.arxiv_1910_09208.inducedRamseyNumber`: induced-Ramsey arrow predicate and
  `k`-color induced Ramsey number `R_ind(H; k)`.
- `Papers.arxiv_1910_09208.inducedRamseyNumber_le_of_exists`,
  `Papers.arxiv_1910_09208.inducedRamseyNumber_one_right`,
  `Papers.arxiv_1910_09208.inducedRamseyNumber_le_two_of_card_le_two`: existence and
  small-parameter bounds for `inducedRamseyNumber`.
- `Papers.arxiv_1910_09208.lemma_supersaturation_ramsey`: supersaturated Ramsey theorem for
  `(k + 1)`-edge-colorings of `K_N`.

## Source correspondence

Corresponds to `balogh2020.tex`
(`arXiv:1910.09208v2`):
- Section 1.3: `ramseyNumber`, `ramseyNumber_def`, `ramseyNumber_le_iff`,
  `isEdgeRamsey_top_ramseyNumber`, `ramseyNumber_one_left`, `ramseyNumber_one_right`,
  `ramseyNumber_le_pow`, `ramseyNumber_pos`, `le_ramseyNumber`,
  `two_pow_div_two_le_ramseyNumber`, `IsFolkmanGraph`, `isFolkmanGraph_def`, `isFolkmanGraph_iff`,
  `folkmanNumber`, `folkmanNumber_def`, `folkmanNumber_le_of_exists`, `folkmanNumber_one_left`,
  `folkmanNumber_two_left`, `folkmanNumber_one_right`, `IsInducedRamsey`, `isInducedRamsey_def`,
  `isInducedRamsey_iff`, `inducedRamseyNumber`, `inducedRamseyNumber_def`,
  `inducedRamseyNumber_le_of_exists`, `inducedRamseyNumber_one_right`,
  `inducedRamseyNumber_le_two_of_card_le_two`.
- Lemma 8.1: `lemma_supersaturation_ramsey`.

## Formalization notes

- In Section 1.3, the remark `R(n; k) ≤ (kn)! / (n!)^k ≤ k^(kn)` is stated
  for positive integers `n, k`, but for `k = 1` and `n ≥ 2` one has `R(n; 1) = n > 1 = 1^(1 * n)`
  (and `(1 * n)! / (n!)^1 = 1 < n`). In `ramseyNumber_le_pow` we therefore require `2 ≤ k`
  (with `ramseyNumber_one_right` recording the exact `k = 1` value `R(n; 1) = n`).
-/

public section

open scoped Nat

namespace Papers.arxiv_1910_09208

/-! ### 1. Multicolor Clique Ramsey Numbers `R(n; k)` -/

section RamseyNumber

/-- The `k`-color Ramsey number `R(n; k)` of the complete graph `K_n`, defined as the symmetric
multicolor clique Ramsey number `SimpleGraph.multicolorCliqueRamsey (fun _ : Fin k ↦ n)`. -/
noncomputable def ramseyNumber (n k : ℕ) : ℕ :=
  SimpleGraph.multicolorCliqueRamsey (fun _ : Fin k ↦ n)

/-- Definitional unfolding of `ramseyNumber` into `SimpleGraph.multicolorCliqueRamsey`. -/
lemma ramseyNumber_def (n k : ℕ) :
    ramseyNumber n k = SimpleGraph.multicolorCliqueRamsey (fun _ : Fin k ↦ n) := by rfl

/-- Threshold characterization of `ramseyNumber n k`: `ramseyNumber n k ≤ N` if and only if
`K_N` is `k`-color edge-Ramsey for `K_n`. -/
@[simp, grind =]
theorem ramseyNumber_le_iff {n k N : ℕ} :
    ramseyNumber n k ≤ N ↔
      (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey (fun _ : Fin k ↦ (⊤ : SimpleGraph (Fin n))) := by
  rw [ramseyNumber_def, SimpleGraph.multicolorCliqueRamsey_le_iff]

/-- Attainment of `ramseyNumber n k` on `⊤ : SimpleGraph (Fin (ramseyNumber n k))`. -/
theorem isEdgeRamsey_top_ramseyNumber (n k : ℕ) :
    (⊤ : SimpleGraph (Fin (ramseyNumber n k))).IsEdgeRamsey
      (fun _ : Fin k ↦ (⊤ : SimpleGraph (Fin n))) :=
  ramseyNumber_le_iff.mp le_rfl

/-- Exact boundary value: `ramseyNumber 1 k = 1` for every `k ≥ 1`. -/
theorem ramseyNumber_one_left {k : ℕ} (hk : 1 ≤ k) : ramseyNumber 1 k = 1 := by
  rw [ramseyNumber_def]
  exact SimpleGraph.multicolorCliqueRamsey_eq_one_of_exists_eq_one (fun _ ↦ le_rfl)
    ⟨⟨0, hk⟩, rfl⟩

/-- Exact boundary value: `ramseyNumber n 1 = n`. -/
theorem ramseyNumber_one_right (n : ℕ) : ramseyNumber n 1 = n := by
  rw [ramseyNumber_def]
  exact SimpleGraph.multicolorCliqueRamsey_unique (fun _ : Fin 1 ↦ n)

/-- For every `k ≥ 1` and `n : ℕ`, `n ≤ ramseyNumber n k`. -/
theorem le_ramseyNumber {n k : ℕ} (hk : 1 ≤ k) : n ≤ ramseyNumber n k := by
  let c : (⊤ : SimpleGraph (Fin (ramseyNumber n k))).EdgeLabeling (Fin k) := fun _ ↦ ⟨0, hk⟩
  obtain ⟨_, ⟨f⟩⟩ :=
    SimpleGraph.isEdgeRamsey_iff.mp (isEdgeRamsey_top_ramseyNumber n k) c
  have hcard := Fintype.card_le_of_injective f f.injective
  simpa only [Fintype.card_fin] using hcard

/-- Positivity of `ramseyNumber n k`: for `1 ≤ n` and `1 ≤ k`, `0 < ramseyNumber n k`. -/
theorem ramseyNumber_pos {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) : 0 < ramseyNumber n k :=
  lt_of_lt_of_le hn (le_ramseyNumber hk)

private lemma multinomial_le_card_pow {α : Type*} [Fintype α] (f : α → ℕ) :
    Nat.multinomial Finset.univ f ≤ (Fintype.card α) ^ (∑ i : α, f i) := by
  classical
  have hmem : f ∈ Finset.piAntidiag (Finset.univ : Finset α) (∑ i : α, f i) :=
    Finset.mem_piAntidiag.mpr ⟨rfl, fun a _ ↦ Finset.mem_univ a⟩
  have hsum :
      (∑ _i : α, (1 : ℕ)) ^ (∑ i : α, f i) =
        ∑ g ∈ Finset.piAntidiag (Finset.univ : Finset α) (∑ i : α, f i),
          Nat.multinomial Finset.univ g * ∏ _i : α, (1 : ℕ) ^ g _i :=
    Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset α) (fun _ ↦ (1 : ℕ)) (∑ i : α, f i)
  calc Nat.multinomial Finset.univ f
      = Nat.multinomial Finset.univ f * ∏ _i : α, (1 : ℕ) ^ f _i := by simp
    _ ≤ ∑ g ∈ Finset.piAntidiag (Finset.univ : Finset α) (∑ i : α, f i),
          Nat.multinomial Finset.univ g * ∏ _i : α, (1 : ℕ) ^ g _i :=
        Finset.single_le_sum
          (f := fun g ↦ Nat.multinomial Finset.univ g * ∏ _i : α, (1 : ℕ) ^ g _i)
          (fun _ _ ↦ Nat.zero_le _) hmem
    _ = (∑ _i : α, (1 : ℕ)) ^ (∑ i : α, f i) := hsum.symm
    _ = (Fintype.card α) ^ (∑ i : α, f i) := by simp

/-- Multinomial power upper bound: for `2 ≤ k` and `1 ≤ n`, `ramseyNumber n k ≤ k ^ (k * n)`. -/
theorem ramseyNumber_le_pow {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    ramseyNumber n k ≤ k ^ (k * n) := by
  have : Nontrivial (Fin k) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  calc ramseyNumber n k
      = SimpleGraph.multicolorCliqueRamsey (fun _ : Fin k ↦ n) := ramseyNumber_def n k
    _ ≤ Nat.multinomial Finset.univ (fun _ : Fin k ↦ n - 1) :=
        SimpleGraph.multicolorCliqueRamsey_le_multinomial (fun _ ↦ hn)
    _ ≤ (Fintype.card (Fin k)) ^ (∑ _i : Fin k, (n - 1)) :=
        multinomial_le_card_pow (fun _ : Fin k ↦ n - 1)
    _ = k ^ (k * (n - 1)) := by simp
    _ ≤ k ^ (k * n) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left k (Nat.sub_le n 1))

/-- Erdős's exponential lower bound for multicolor clique Ramsey numbers: for `2 ≤ k` and
`2 ≤ n`, `2 ^ (n / 2) ≤ ramseyNumber n k`. -/
theorem two_pow_div_two_le_ramseyNumber {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    2 ^ (n / 2) ≤ ramseyNumber n k := by
  refine le_trans (SimpleGraph.two_pow_div_two_le_cliqueRamsey hn) ?_
  rw [SimpleGraph.cliqueRamsey_le_iff, SimpleGraph.isEdgeRamsey₂_iff]
  intro C
  let ι : Fin 2 → Fin k := Fin.castLE hk
  have hι : Function.Injective ι := Fin.castLE_injective hk
  obtain ⟨i, hi⟩ :=
    SimpleGraph.isEdgeRamsey_iff.mp (isEdgeRamsey_top_ramseyNumber n k) (C.compRight ι)
  by_cases hi0 : i = ι 0
  · subst hi0
    rw [C.labelGraph_compRight_of_injective hι 0] at hi
    exact Or.inl hi
  · by_cases hi1 : i = ι 1
    · subst hi1
      rw [C.labelGraph_compRight_of_injective hι 1] at hi
      exact Or.inr hi
    · exfalso
      have hbot : (C.compRight ι).labelGraph i = ⊥ := by
        ext x y
        simp only [SimpleGraph.EdgeLabeling.labelGraph_adj,
          SimpleGraph.EdgeLabeling.compRight_apply, SimpleGraph.bot_adj, iff_false, not_exists]
        intro hadj hC
        have hval : C ⟨s(x, y), hadj⟩ = 0 ∨ C ⟨s(x, y), hadj⟩ = 1 := by omega
        rcases hval with h0 | h1
        · rw [h0] at hC; exact hi0 hC.symm
        · rw [h1] at hC; exact hi1 hC.symm
      rw [hbot] at hi
      obtain ⟨f⟩ := hi
      have h01 : (⊤ : SimpleGraph (Fin n)).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
        simp [Fin.ext_iff]
      exact (SimpleGraph.bot_adj _ _).mp (f.toHom.map_adj h01)

end RamseyNumber

/-! ### 2. Folkman Graphs and Folkman Numbers `F(n; k)` -/

section Folkman

/-- A graph `G` on `Fin N` is a `(n, k)`-Folkman graph if it contains no `(n + 1)`-clique
(`G.CliqueFree (n + 1)`) and is `k`-color edge-Ramsey for `K_n`. -/
def IsFolkmanGraph {N : ℕ} (G : SimpleGraph (Fin N)) (n k : ℕ) : Prop :=
  G.CliqueFree (n + 1) ∧ G.IsEdgeRamsey (fun _ : Fin k ↦ (⊤ : SimpleGraph (Fin n)))

/-- Definitional unfolding of `IsFolkmanGraph`. -/
lemma isFolkmanGraph_def {N : ℕ} (G : SimpleGraph (Fin N)) (n k : ℕ) :
    IsFolkmanGraph G n k =
      (G.CliqueFree (n + 1) ∧ G.IsEdgeRamsey (fun _ : Fin k ↦ (⊤ : SimpleGraph (Fin n)))) := by
  rfl

/-- Characterization of `IsFolkmanGraph`. -/
@[simp, grind =]
lemma isFolkmanGraph_iff {N : ℕ} {G : SimpleGraph (Fin N)} {n k : ℕ} :
    IsFolkmanGraph G n k ↔
      G.CliqueFree (n + 1) ∧ G.IsEdgeRamsey (fun _ : Fin k ↦ (⊤ : SimpleGraph (Fin n))) := by
  rfl

/-- The `k`-color Folkman number `F(n; k)` for `K_n`, defined as the smallest `N : ℕ` for which
there exists a `K_{n+1}`-free graph `G` on `Fin N` that is `k`-color edge-Ramsey for `K_n`. -/
noncomputable def folkmanNumber (n k : ℕ) : ℕ :=
  sInf {N : ℕ | ∃ G : SimpleGraph (Fin N), IsFolkmanGraph G n k}

/-- Definitional unfolding of `folkmanNumber`. -/
lemma folkmanNumber_def (n k : ℕ) :
    folkmanNumber n k = sInf {N : ℕ | ∃ G : SimpleGraph (Fin N), IsFolkmanGraph G n k} := by
  rfl

/-- Upper-bound witness criterion for `folkmanNumber`: any `(n, k)`-Folkman graph on `Fin N`
witnesses `folkmanNumber n k ≤ N`. -/
theorem folkmanNumber_le_of_exists {N n k : ℕ} (G : SimpleGraph (Fin N))
    (hG : IsFolkmanGraph G n k) : folkmanNumber n k ≤ N :=
  Nat.sInf_le ⟨G, hG⟩

/-- Small-parameter Folkman bound: `folkmanNumber 1 k ≤ 1` for every `k ≥ 1`. -/
theorem folkmanNumber_one_left {k : ℕ} (hk : 1 ≤ k) : folkmanNumber 1 k ≤ 1 := by
  refine folkmanNumber_le_of_exists (⊤ : SimpleGraph (Fin 1)) ⟨?_, ?_⟩
  · intro s hs
    have hle : s.card ≤ 1 := by
      calc s.card ≤ (Finset.univ : Finset (Fin 1)).card :=
            Finset.card_le_card (Finset.subset_univ s)
        _ = 1 := by simp
    have hcard := hs.card_eq
    omega
  · rw [SimpleGraph.isEdgeRamsey_iff]
    intro _
    exact ⟨⟨0, hk⟩, ⟨⟨⟨id, fun {x y} hxy ↦ (hxy (Subsingleton.elim x y)).elim⟩,
      Function.injective_id⟩⟩⟩

/-- Small-parameter Folkman bound: `folkmanNumber 2 k ≤ 2`. -/
theorem folkmanNumber_two_left (k : ℕ) : folkmanNumber 2 k ≤ 2 := by
  refine folkmanNumber_le_of_exists (⊤ : SimpleGraph (Fin 2)) ⟨?_, ?_⟩
  · intro s hs
    have hle : s.card ≤ 2 := by
      calc s.card ≤ (Finset.univ : Finset (Fin 2)).card :=
            Finset.card_le_card (Finset.subset_univ s)
        _ = 2 := by simp
    have hcard := hs.card_eq
    omega
  · rw [SimpleGraph.isEdgeRamsey_iff]
    intro C
    have h01 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    refine ⟨C ⟨s(0, 1), h01⟩, ⟨⟨⟨id, fun {x y} hxy ↦ ?_⟩, Function.injective_id⟩⟩⟩
    rw [SimpleGraph.EdgeLabeling.labelGraph_adj]
    refine ⟨hxy, ?_⟩
    fin_cases x <;> fin_cases y
    · exact (hxy rfl).elim
    · rfl
    · exact congrArg C (Subtype.ext (Sym2.eq_swap))
    · exact (hxy rfl).elim

/-- Small-parameter Folkman bound: `folkmanNumber n 1 ≤ n`. -/
theorem folkmanNumber_one_right (n : ℕ) : folkmanNumber n 1 ≤ n := by
  refine folkmanNumber_le_of_exists (⊤ : SimpleGraph (Fin n)) ⟨?_, ?_⟩
  · intro s hs
    have hle : s.card ≤ n := by
      calc s.card ≤ (Finset.univ : Finset (Fin n)).card :=
            Finset.card_le_card (Finset.subset_univ s)
        _ = n := by simp
    have hcard := hs.card_eq
    omega
  · rw [← ramseyNumber_le_iff, ramseyNumber_one_right]

end Folkman

/-! ### 3. Induced-Ramsey Graphs and Induced Ramsey Numbers `R_ind(H; k)` -/

section InducedRamsey

/-- A simple graph `G` is `k`-color induced-Ramsey for `H` (`G →_ind (H)_k`) if every `k`-coloring
of the edges of `G` contains a monochromatic induced copy of `H` (a graph embedding `φ : H ↪g G`
all of whose edges receive the same color `i : Fin k`). -/
def IsInducedRamsey {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) : Prop :=
  ∀ c : G.EdgeLabeling (Fin k),
    ∃ (i : Fin k) (φ : H ↪g G), ∀ u v (h : H.Adj u v), c.get (φ u) (φ v) (φ.map_rel_iff.mpr h) = i

/-- Definitional unfolding of `IsInducedRamsey`. -/
lemma isInducedRamsey_def {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) :
    IsInducedRamsey G H k =
      (∀ c : G.EdgeLabeling (Fin k),
        ∃ (i : Fin k) (φ : H ↪g G),
          ∀ u v (h : H.Adj u v), c.get (φ u) (φ v) (φ.map_rel_iff.mpr h) = i) := by
  rfl

/-- Characterization of `IsInducedRamsey`. -/
@[simp, grind =]
lemma isInducedRamsey_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} :
    IsInducedRamsey G H k ↔
      ∀ c : G.EdgeLabeling (Fin k),
        ∃ (i : Fin k) (φ : H ↪g G),
          ∀ u v (h : H.Adj u v), c.get (φ u) (φ v) (φ.map_rel_iff.mpr h) = i := by
  rfl

/-- The `k`-color induced Ramsey number `R_ind(H; k)` of a graph `H`, defined as the least
`N : ℕ` for which there exists a graph `G` on `Fin N` satisfying `IsInducedRamsey G H k`. -/
noncomputable def inducedRamseyNumber {W : Type*} (H : SimpleGraph W) (k : ℕ) : ℕ :=
  sInf {N : ℕ | ∃ G : SimpleGraph (Fin N), IsInducedRamsey G H k}

/-- Definitional unfolding of `inducedRamseyNumber`. -/
lemma inducedRamseyNumber_def {W : Type*} (H : SimpleGraph W) (k : ℕ) :
    inducedRamseyNumber H k = sInf {N : ℕ | ∃ G : SimpleGraph (Fin N), IsInducedRamsey G H k} := by
  rfl

/-- Upper-bound witness criterion for `inducedRamseyNumber`: any graph `G` on `Fin N` satisfying
`IsInducedRamsey G H k` witnesses `inducedRamseyNumber H k ≤ N`. -/
theorem inducedRamseyNumber_le_of_exists {W : Type*} {N k : ℕ} {H : SimpleGraph W}
    (G : SimpleGraph (Fin N)) (hG : IsInducedRamsey G H k) :
    inducedRamseyNumber H k ≤ N :=
  Nat.sInf_le ⟨G, hG⟩

/-- Single-color induced Ramsey bound: for any graph `H` on a finite vertex type `W`,
`inducedRamseyNumber H 1 ≤ Fintype.card W`. -/
theorem inducedRamseyNumber_one_right {W : Type*} [Fintype W] (H : SimpleGraph W) :
    inducedRamseyNumber H 1 ≤ Fintype.card W := by
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let G : SimpleGraph (Fin (Fintype.card W)) := H.map e.toEmbedding
  have he : H ≃g G := SimpleGraph.Iso.map e H
  refine inducedRamseyNumber_le_of_exists G ?_
  intro c
  exact ⟨0, he.toEmbedding, fun u v h ↦ Subsingleton.elim _ _⟩

/-- Small-graph induced Ramsey bound: if `Fintype.card W ≤ 2` and `1 ≤ k`, then
`inducedRamseyNumber H k ≤ 2`. -/
theorem inducedRamseyNumber_le_two_of_card_le_two {W : Type*} [Fintype W] {H : SimpleGraph W}
    {k : ℕ} (hW : Fintype.card W ≤ 2) (hk : 1 ≤ k) :
    inducedRamseyNumber H k ≤ 2 := by
  classical
  let ι : W ↪ Fin 2 := (Fintype.equivFin W).toEmbedding.trans (Fin.castLEEmb hW)
  let G : SimpleGraph (Fin 2) := H.map ι
  have hφ : H ↪g G :=
    { toEmbedding := ι
      map_rel_iff' := by
        intro u v
        simp only [G, SimpleGraph.map_adj]
        exact ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ by
            obtain rfl := ι.injective ha; obtain rfl := ι.injective hb; exact hab,
          fun huv ↦ ⟨u, v, huv, rfl, rfl⟩⟩ }
  refine inducedRamseyNumber_le_of_exists G ?_
  intro c
  by_cases h01 : G.Adj 0 1
  · refine ⟨c.get 0 1 h01, hφ, fun u v huv ↦ ?_⟩
    have hadj : G.Adj (hφ u) (hφ v) := hφ.map_rel_iff.mpr huv
    have hne : hφ u ≠ hφ v := G.ne_of_adj hadj
    change c.get (hφ u) (hφ v) hadj = c.get 0 1 h01
    have hu : hφ u = 0 ∨ hφ u = 1 := by omega
    have hv : hφ v = 0 ∨ hφ v = 1 := by omega
    rcases hu with hu0 | hu1 <;> rcases hv with hv0 | hv1
    · exact (hne (hu0.trans hv0.symm)).elim
    · simp only [SimpleGraph.EdgeLabeling.get, hu0, hv1]
    · simp only [SimpleGraph.EdgeLabeling.get, hu1, hv0, Sym2.eq_swap]
    · exact (hne (hu1.trans hv1.symm)).elim
  · refine ⟨⟨0, hk⟩, hφ, fun u v huv ↦ ?_⟩
    exfalso
    have hadj : G.Adj (hφ u) (hφ v) := hφ.map_rel_iff.mpr huv
    have hne : hφ u ≠ hφ v := G.ne_of_adj hadj
    have hu : hφ u = 0 ∨ hφ u = 1 := by omega
    have hv : hφ v = 0 ∨ hφ v = 1 := by omega
    rcases hu with hu0 | hu1 <;> rcases hv with hv0 | hv1
    · exact hne (hu0.trans hv0.symm)
    · rw [hu0, hv1] at hadj; exact h01 hadj
    · rw [hu1, hv0] at hadj; exact h01 hadj.symm
    · exact hne (hu1.trans hv1.symm)

end InducedRamsey

/-! ### 4. Supersaturated Ramsey Lemma -/

section Supersaturation

private lemma choose_ratio_ge_pow {N R l : ℕ} (hl : l ≤ R) (hRN : R ≤ N) :
    ((N : ℝ) / (R : ℝ)) ^ l * (R.choose l : ℝ) ≤ (N.choose l : ℝ) := by
  by_cases hR0 : R = 0
  · subst hR0
    have hl0 : l = 0 := Nat.eq_zero_of_le_zero hl
    subst hl0
    simp
  · have hRpos : (0 : ℝ) < (R : ℝ) := by positivity
    have hfac_pos : (0 : ℝ) < (l ! : ℝ) := by positivity
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hRpos l)]
    have hmul_fac_nat : N ^ l * (R.choose l * l !) ≤ N.choose l * l ! * R ^ l := by
      have hRdesc : R.choose l * l ! = R.descFactorial l :=
        (mul_comm (R.choose l) (l !)).trans (Nat.descFactorial_eq_factorial_mul_choose R l).symm
      have hNdesc : N.choose l * l ! = N.descFactorial l :=
        (mul_comm (N.choose l) (l !)).trans (Nat.descFactorial_eq_factorial_mul_choose N l).symm
      rw [hRdesc, hNdesc, Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
      have hpowN : N ^ l = ∏ _i ∈ Finset.range l, N := by simp
      have hpowR : R ^ l = ∏ _i ∈ Finset.range l, R := by simp
      rw [hpowN, hpowR, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod fun i hi ↦ ?_
      have hiR : i ≤ R := le_trans (Finset.mem_range.mp hi).le hl
      have hiN : i ≤ N := le_trans hiR hRN
      zify [hiR, hiN]
      nlinarith
    have hmul_fac :
        (N : ℝ) ^ l * ((R.choose l : ℝ) * (l ! : ℝ)) ≤
          ((N.choose l : ℝ) * (l ! : ℝ)) * (R : ℝ) ^ l := by
      exact_mod_cast hmul_fac_nat
    nlinarith

private lemma choose_sub_mul_pow_le {N R l : ℕ} (hl : l ≤ R) (hRN : R ≤ N) :
    ((N - l).choose (R - l) : ℝ) * ((N : ℝ) / (R : ℝ)) ^ l ≤ (N.choose R : ℝ) := by
  have hRpos : (0 : ℝ) < (R.choose l : ℝ) := by exact_mod_cast Nat.choose_pos hl
  have hnat : N.choose R * R.choose l = N.choose l * (N - l).choose (R - l) :=
    Nat.choose_mul hl
  have hreal : (N.choose R : ℝ) * (R.choose l : ℝ) =
      (N.choose l : ℝ) * ((N - l).choose (R - l) : ℝ) := by
    exact_mod_cast hnat
  have hratio := choose_ratio_ge_pow hl hRN
  have hstep :
      ((N - l).choose (R - l) : ℝ) * ((N : ℝ) / (R : ℝ)) ^ l * (R.choose l : ℝ) ≤
        (N.choose R : ℝ) * (R.choose l : ℝ) := by
    rw [hreal]
    have hnonneg : (0 : ℝ) ≤ ((N - l).choose (R - l) : ℝ) := by positivity
    calc ((N - l).choose (R - l) : ℝ) * ((N : ℝ) / (R : ℝ)) ^ l * (R.choose l : ℝ)
        = ((N - l).choose (R - l) : ℝ) * (((N : ℝ) / (R : ℝ)) ^ l * (R.choose l : ℝ)) := by ring
      _ ≤ ((N - l).choose (R - l) : ℝ) * (N.choose l : ℝ) :=
          mul_le_mul_of_nonneg_left hratio hnonneg
      _ = (N.choose l : ℝ) * ((N - l).choose (R - l) : ℝ) := mul_comm _ _
  exact le_of_mul_le_mul_right hstep hRpos

private lemma card_powersetCard_superset {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) {R : ℕ} (hSR : S.card ≤ R) :
    ((Finset.univ.powersetCard R).filter (fun U ↦ S ⊆ U)).card =
      (Fintype.card α - S.card).choose (R - S.card) := by
  let complS : Finset α := Finset.univ \ S
  have hcard_compl : complS.card = Fintype.card α - S.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
  rw [← hcard_compl, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun U _ ↦ U \ S) ?_ ?_ ?_
  · intro U hU
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hU
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ U) Finset.Subset.rfl, ?_⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hU.2, hU.1.2]
  · intro U₁ hU₁ U₂ hU₂ heq
    rw [Finset.mem_filter] at hU₁ hU₂
    rw [← Finset.sdiff_union_of_subset hU₁.2, ← Finset.sdiff_union_of_subset hU₂.2, heq]
  · intro T hT
    rw [Finset.mem_powersetCard] at hT
    have hdisj : Disjoint T S := Finset.disjoint_of_subset_left hT.1 Finset.sdiff_disjoint
    refine ⟨T ∪ S, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hdisj, hT.2]
      omega
    · exact Finset.union_sdiff_cancel_right hdisj

/-- **Supersaturated Ramsey theorem.** Suppose `1 ≤ n`, `1 ≤ k`, `R = ramseyNumber n k`, and
`R ≤ N`. Then every `(k + 1)`-edge-coloring `c` of the complete graph `K_N` either assigns the
extra color `Fin.last k` to at least `(1 / 2) * (N / R) ^ 2` edges or contains at least
`(1 / 2) * (N / R) ^ n` monochromatic `n`-cliques in the first `k` colors `i.castSucc`. -/
theorem lemma_supersaturation_ramsey {n k N : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hRN : ramseyNumber n k ≤ N)
    (c : (⊤ : SimpleGraph (Fin N)).EdgeLabeling (Fin (k + 1))) :
    let R := ramseyNumber n k
    let extraEdges : Finset (Sym2 (Fin N)) :=
      (⊤ : SimpleGraph (Fin N)).edgeFinset.filter
        (fun e ↦ ∃ h : e ∈ (⊤ : SimpleGraph (Fin N)).edgeSet, c ⟨e, h⟩ = Fin.last k)
    let monoCliques : Finset (Finset (Fin N)) :=
      ((Finset.univ : Finset (Fin N)).powersetCard n).filter
        (fun S ↦ ∃ i : Fin k, ∀ u ∈ S, ∀ v ∈ S, ∀ h : u ≠ v, c.get u v h = i.castSucc)
    (1 / 2 : ℝ) * ((N : ℝ) / (R : ℝ)) ^ 2 ≤ (extraEdges.card : ℝ) ∨
      (1 / 2 : ℝ) * ((N : ℝ) / (R : ℝ)) ^ n ≤ (monoCliques.card : ℝ) := by
  classical
  dsimp only
  set R := ramseyNumber n k with hR_def
  set extraEdges : Finset (Sym2 (Fin N)) :=
    (⊤ : SimpleGraph (Fin N)).edgeFinset.filter
      (fun e ↦ ∃ h : e ∈ (⊤ : SimpleGraph (Fin N)).edgeSet, c ⟨e, h⟩ = Fin.last k)
  set monoCliques : Finset (Finset (Fin N)) :=
    ((Finset.univ : Finset (Fin N)).powersetCard n).filter
      (fun S ↦ ∃ i : Fin k, ∀ u ∈ S, ∀ v ∈ S, ∀ h : u ≠ v, c.get u v h = i.castSucc)
  by_cases hn1 : n = 1
  · subst hn1
    right
    have hR1 : R = 1 := ramseyNumber_one_left hk
    have hmc : monoCliques = (Finset.univ : Finset (Fin N)).powersetCard 1 := by
      refine Finset.filter_true_of_mem fun S hS ↦ ?_
      rw [Finset.mem_powersetCard] at hS
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hS.2
      exact ⟨⟨0, hk⟩, fun u hu v hv huv ↦
        (huv ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm)).elim⟩
    rw [hmc, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_one_right,
      hR1, Nat.cast_one, div_one, pow_one]
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
    linarith
  · have hn2 : 2 ≤ n := by omega
    have hnR : n ≤ R := le_ramseyNumber hk
    have h2R : 2 ≤ R := le_trans hn2 hnR
    let 𝒰 : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard R
    let badEdge : Finset (Finset (Fin N)) :=
      𝒰.filter (fun U ↦ ∃ e ∈ extraEdges, e.toFinset ⊆ U)
    let badClique : Finset (Finset (Fin N)) :=
      𝒰.filter (fun U ↦ ∃ S ∈ monoCliques, S ⊆ U)
    have hcover : 𝒰 ⊆ badEdge ∪ badClique := by
      intro U hU
      rw [Finset.mem_union]
      by_cases hex : ∃ e ∈ extraEdges, e.toFinset ⊆ U
      · exact Or.inl (Finset.mem_filter.mpr ⟨hU, hex⟩)
      · right
        rw [Finset.mem_filter]
        refine ⟨hU, ?_⟩
        have hUcard : U.card = R := (Finset.mem_powersetCard.mp hU).2
        let eU : Fin R ≃ U := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hUcard])).symm
        let embU : Fin R ↪ Fin N := eU.toEmbedding.trans (Function.Embedding.subtype _)
        have hne_last : ∀ x y : Fin R, ∀ h : x ≠ y,
            c.get (embU x) (embU y) (embU.injective.ne h) ≠ Fin.last k := by
          intro x y h hlast
          apply hex
          refine ⟨s(embU x, embU y), ?_, ?_⟩
          · rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
            have hadj : (⊤ : SimpleGraph (Fin N)).Adj (embU x) (embU y) := embU.injective.ne h
            exact ⟨hadj, ⟨hadj, hlast⟩⟩
          · intro z hz
            rw [Sym2.mem_toFinset, Sym2.mem_iff] at hz
            rcases hz with rfl | rfl
            · exact (eU x).2
            · exact (eU y).2
        let cU : (⊤ : SimpleGraph (Fin R)).EdgeLabeling (Fin k) :=
          SimpleGraph.EdgeLabeling.mk
            (fun x y h ↦ (c.get (embU x) (embU y) (embU.injective.ne h)).castPred
              (hne_last x y h))
            (fun x y h ↦ by
              apply Fin.castSucc_injective
              rw [Fin.castSucc_castPred, Fin.castSucc_castPred, SimpleGraph.EdgeLabeling.get_comm])
        obtain ⟨i, ⟨f⟩⟩ :=
          SimpleGraph.isEdgeRamsey_iff.mp (isEdgeRamsey_top_ramseyNumber n k) cU
        let S : Finset (Fin N) := Finset.univ.image (fun x : Fin n ↦ embU (f x))
        have hS_inj : Function.Injective (fun x : Fin n ↦ embU (f x)) :=
          embU.injective.comp f.injective
        have hS_card : S.card = n := by
          rw [Finset.card_image_of_injective _ hS_inj, Finset.card_univ, Fintype.card_fin]
        refine ⟨S, ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.subset_univ _, hS_card⟩, ⟨i, fun u hu v hv huv ↦ ?_⟩⟩
          obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hv
          have hab : a ≠ b := fun h ↦ huv (congrArg (fun x ↦ embU (f x)) h)
          have hfadj : (cU.labelGraph i).Adj (f a) (f b) := f.toHom.map_adj hab
          obtain ⟨hfab, hget⟩ := (SimpleGraph.TopEdgeLabeling.labelGraph_adj (f a) (f b)).mp hfadj
          change (c.get (embU (f a)) (embU (f b)) (embU.injective.ne hfab)).castPred
            (hne_last (f a) (f b) hfab) = i at hget
          have hcast := congrArg Fin.castSucc hget
          rwa [Fin.castSucc_castPred] at hcast
        · intro z hz
          obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hz
          exact (eU (f a)).2
    have hcard_badEdge : badEdge.card ≤ extraEdges.card * (N - 2).choose (R - 2) := by
      have hsub : badEdge ⊆ extraEdges.biUnion (fun e ↦ 𝒰.filter (fun U ↦ e.toFinset ⊆ U)) := by
        intro U hU
        obtain ⟨hU𝒰, e, he, heU⟩ := Finset.mem_filter.mp hU
        exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨hU𝒰, heU⟩⟩
      calc badEdge.card
          ≤ (extraEdges.biUnion (fun e ↦ 𝒰.filter (fun U ↦ e.toFinset ⊆ U))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ e ∈ extraEdges, (𝒰.filter (fun U ↦ e.toFinset ⊆ U)).card :=
            Finset.card_biUnion_le
        _ = ∑ _e ∈ extraEdges, (N - 2).choose (R - 2) := by
            refine Finset.sum_congr rfl fun e he ↦ ?_
            have he_mem : e ∈ (⊤ : SimpleGraph (Fin N)).edgeFinset := (Finset.mem_filter.mp he).1
            have hnotdiag : ¬ e.IsDiag := by
              rw [SimpleGraph.mem_edgeFinset] at he_mem
              exact (⊤ : SimpleGraph (Fin N)).not_isDiag_of_mem_edgeSet he_mem
            have hcard_e : e.toFinset.card = 2 := Sym2.card_toFinset_of_not_isDiag e hnotdiag
            simpa [𝒰, hcard_e] using
              card_powersetCard_superset e.toFinset (by omega : e.toFinset.card ≤ R)
        _ = extraEdges.card * (N - 2).choose (R - 2) := by simp
    have hcard_badClique : badClique.card ≤ monoCliques.card * (N - n).choose (R - n) := by
      have hsub : badClique ⊆ monoCliques.biUnion (fun S ↦ 𝒰.filter (fun U ↦ S ⊆ U)) := by
        intro U hU
        obtain ⟨hU𝒰, S, hS, hSU⟩ := Finset.mem_filter.mp hU
        exact Finset.mem_biUnion.mpr ⟨S, hS, Finset.mem_filter.mpr ⟨hU𝒰, hSU⟩⟩
      calc badClique.card
          ≤ (monoCliques.biUnion (fun S ↦ 𝒰.filter (fun U ↦ S ⊆ U))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ S ∈ monoCliques, (𝒰.filter (fun U ↦ S ⊆ U)).card :=
            Finset.card_biUnion_le
        _ = ∑ _S ∈ monoCliques, (N - n).choose (R - n) := by
            refine Finset.sum_congr rfl fun S hS ↦ ?_
            have hcard_S : S.card = n :=
              (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
            simpa [𝒰, hcard_S] using card_powersetCard_superset S (by omega : S.card ≤ R)
        _ = monoCliques.card * (N - n).choose (R - n) := by simp
    have hdouble_nat :
        N.choose R ≤
          extraEdges.card * (N - 2).choose (R - 2) +
            monoCliques.card * (N - n).choose (R - n) := by
      calc N.choose R
          = 𝒰.card := by simp [𝒰]
        _ ≤ (badEdge ∪ badClique).card := Finset.card_le_card hcover
        _ ≤ badEdge.card + badClique.card := Finset.card_union_le _ _
        _ ≤ extraEdges.card * (N - 2).choose (R - 2) +
              monoCliques.card * (N - n).choose (R - n) :=
            Nat.add_le_add hcard_badEdge hcard_badClique
    have hdouble :
        (N.choose R : ℝ) ≤
          (extraEdges.card : ℝ) * ((N - 2).choose (R - 2) : ℝ) +
            (monoCliques.card : ℝ) * ((N - n).choose (R - n) : ℝ) := by
      exact_mod_cast hdouble_nat
    by_contra hboth
    push Not at hboth
    obtain ⟨hltE, hltM⟩ := hboth
    have hpos_NR : (0 : ℝ) < (N.choose R : ℝ) := by exact_mod_cast Nat.choose_pos hRN
    have hpos_2 : (0 : ℝ) < ((N - 2).choose (R - 2) : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hRN 2)
    have hpos_n : (0 : ℝ) < ((N - n).choose (R - n) : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hRN n)
    have htermE :
        (extraEdges.card : ℝ) * ((N - 2).choose (R - 2) : ℝ) < (1 / 2 : ℝ) * (N.choose R : ℝ) := by
      calc (extraEdges.card : ℝ) * ((N - 2).choose (R - 2) : ℝ)
          < (1 / 2 : ℝ) * ((N : ℝ) / (R : ℝ)) ^ 2 * ((N - 2).choose (R - 2) : ℝ) :=
            mul_lt_mul_of_pos_right hltE hpos_2
        _ = (1 / 2 : ℝ) * (((N - 2).choose (R - 2) : ℝ) * ((N : ℝ) / (R : ℝ)) ^ 2) := by ring
        _ ≤ (1 / 2 : ℝ) * (N.choose R : ℝ) :=
            mul_le_mul_of_nonneg_left (choose_sub_mul_pow_le h2R hRN) (by positivity)
    have htermM :
        (monoCliques.card : ℝ) * ((N - n).choose (R - n) : ℝ) < (1 / 2 : ℝ) * (N.choose R : ℝ) := by
      calc (monoCliques.card : ℝ) * ((N - n).choose (R - n) : ℝ)
          < (1 / 2 : ℝ) * ((N : ℝ) / (R : ℝ)) ^ n * ((N - n).choose (R - n) : ℝ) :=
            mul_lt_mul_of_pos_right hltM hpos_n
        _ = (1 / 2 : ℝ) * (((N - n).choose (R - n) : ℝ) * ((N : ℝ) / (R : ℝ)) ^ n) := by ring
        _ ≤ (1 / 2 : ℝ) * (N.choose R : ℝ) :=
            mul_le_mul_of_nonneg_left (choose_sub_mul_pow_le hnR hRN) (by positivity)
    linarith

end Supersaturation

end Papers.arxiv_1910_09208

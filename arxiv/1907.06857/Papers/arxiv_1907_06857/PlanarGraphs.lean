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
public import Papers.arxiv_1907_06857.GeneralLabeling
public import Papers.arxiv_1907_06857.PlanarGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.2 (Part 2): Prioritized Distance Labeling Lower Bound for Planar Graphs (Theorem 5.2)

Formalizes Theorem 5.2 of `arXiv:1907.06857`: every exact
prioritized distance labeling scheme for unweighted connected planar graphs must have prioritized
bit-label size $\Omega(j)$ (and in particular, no $o(j)$-bit prioritized scheme exists).

Building on the unweighted connected topologically planar subdivided grid family
`planarGridGraphOfMatrix A` from `PlanarGrid.lean`, this module establishes:
1. Exact shortest-path distances between the `2 * n + 1` outer-face vertices `{(r + 1, 0)}` and
   `{(0, c)}` in `G_A` (`planarGridGraphOfMatrix_dist_outer`), proved via a two-case box potential
   and global $\ell_1$ escape argument.
2. Injectivity of outer-face distances with respect to `A : Fin n → Fin n → Bool`
   (`planarGridGraphOfMatrix_outer_dist_injective`).
3. Quantitative counting bound `n² ≤ ∑_{j=1}^{2n+1} (β(j) + 1)` (`thm_planar_prioritized_lb_sum`),
   explicit $\Omega(j)$ lower bound (`thm_planar_prioritized_lb`), and $o(j)$ impossibility
   (`thm_planar_prioritized_lb_not_little_o`).

## Main definitions

* `Papers.arxiv_1907_06857.canonDist`: exact outer-face shortest-path distance in `G_A`.
* `Papers.arxiv_1907_06857.outerVert`: the `2 * n + 1` outer-face boundary vertices.
* `Papers.arxiv_1907_06857.outerPriorityEquiv`: priority ordering placing `outerVert` first.

## Main results

* `Papers.arxiv_1907_06857.planarGridGraphOfMatrix_dist_outer`: exact outer-face distance in
  `G_A`.
* `Papers.arxiv_1907_06857.planarGridGraphOfMatrix_outer_dist_injective`: outer-face distances
  uniquely determine `A`.
* `Papers.arxiv_1907_06857.thm_planar_prioritized_lb_sum`: quantitative counting bound.
* `Papers.arxiv_1907_06857.thm_planar_prioritized_lb`: Theorem 5.2.
* `Papers.arxiv_1907_06857.thm_planar_prioritized_lb_not_little_o`: Theorem 5.2 ($o(j)$
  impossibility).
-/

public section

namespace Papers.arxiv_1907_06857

/-! ### 1. Exact outer-face shortest-path distances in `G_A` -/

/-- Target canonical distance between outer-face vertices `grid (r + 1) 0` and `grid 0 c` in
`planarGridGraphOfMatrix A`. -/
def canonDist {n : ℕ} (A : Fin n → Fin n → Bool) (r : Fin n) (c : Fin (n + 1)) : ℕ :=
  (∑ k : Fin c.val, (hLen n (r.val + 1) - if A r ⟨k.val, by omega⟩ then 1 else 0)) +
    (r.val + 1) * vLen n c.val

private lemma planarGridGraphOfMatrix_dist_outer_le {n : ℕ} (A : Fin n → Fin n → Bool)
    (r : Fin n) (c : Fin (n + 1)) :
    (planarGridGraphOfMatrix A).dist
      (.grid ⟨r.val + 1, by omega⟩ ⟨0, by omega⟩) (.grid ⟨0, by omega⟩ c) ≤
      canonDist A r c := by
  let r1 : Fin (n + 1) := ⟨r.val + 1, by omega⟩
  have hhoriz : ∀ (m : ℕ) (hm : m ≤ n),
      ∃ p : (planarGridGraphOfMatrix A).Walk (.grid r1 ⟨0, by omega⟩) (.grid r1 ⟨m, by omega⟩),
        p.length = ∑ k : Fin m, (hLen n (r.val + 1) - if A r ⟨k.val, by omega⟩ then 1 else 0) := by
    intro m
    induction m with
    | zero => intro _; exact ⟨.nil, by simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨p, hp⟩ := ih (by omega)
      let cm : Fin n := ⟨m, by omega⟩
      have hstep : ∃ q : (planarGridGraphOfMatrix A).Walk
          (.grid r1 ⟨m, by omega⟩) (.grid r1 ⟨m + 1, by omega⟩),
          q.length = hLen n (r.val + 1) - if A r cm then 1 else 0 := by
        cases hA : A r cm
        · obtain ⟨q, hq⟩ := hBlock_walk_base (matrixToShort A) r1 cm
          exact ⟨q, by simpa [r1] using hq⟩
        · have hs : matrixToShort A r1 cm = true := by
            rw [matrixToShort_of_pos A (by dsimp [r1]; omega)]
            have hidx : (⟨r1.val - 1, by omega⟩ : Fin n) = r := Fin.ext (by dsimp [r1])
            rw [hidx]
            exact hA
          obtain ⟨q, hq⟩ := hBlock_walk_short (matrixToShort A) r1 cm hs
          exact ⟨q, by simpa [r1] using hq⟩
      obtain ⟨q, hq⟩ := hstep
      refine ⟨p.append q, ?_⟩
      rw [SimpleGraph.Walk.length_append, hp, hq, Fin.sum_univ_castSucc]
      rfl
  have hvert : ∀ (m : ℕ) (hm : m ≤ n),
      ∃ p : (planarGridGraphOfMatrix A).Walk (.grid ⟨m, by omega⟩ c) (.grid ⟨0, by omega⟩ c),
        p.length = m * vLen n c.val := by
    intro m
    induction m with
    | zero => intro _; exact ⟨.nil, by simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨q, hq⟩ := vBlock_walk (matrixToShort A) ⟨m, by omega⟩ c
      obtain ⟨p, hp⟩ := ih (by omega)
      refine ⟨q.reverse.append p, ?_⟩
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hq, hp]
      ring
  obtain ⟨pH, hpH⟩ := hhoriz c.val (Nat.le_of_lt_succ c.isLt)
  obtain ⟨pV, hpV⟩ := hvert (r.val + 1) (by omega)
  have hlen : (pH.append pV).length = canonDist A r c := by
    rw [SimpleGraph.Walk.length_append, hpH, hpV]
    rfl
  exact hlen ▸ SimpleGraph.dist_le (pH.append pV)

/-- Step function `0 ↦ 1`, `s ↦ s` (`s ≥ 1`), which is 1-Lipschitz along every horizontal block
including the shortcut edge `0 — 2`. -/
private def hStepPos (s : ℕ) : ℕ := if s = 0 then 1 else s

/-- Global row coordinate `rowCoord` (changes by `≤ 1` only on vertical edges, `0` on horizontal
edges). -/
private def rowCoord (n : ℕ) : PlanarGridVert n → ℤ
  | .grid r _ => (r.val * (gridM n - 2 * n) : ℕ)
  | .hInt r _ _ => (r.val * (gridM n - 2 * n) : ℕ)
  | .vInt r _ s => (r.val * (gridM n - 2 * n) + min (s.val + 1) (gridM n - 2 * n) : ℕ)

/-- Global column coordinate `colCoord` (changes by `≤ 1` only on horizontal edges, `0` on vertical
edges). -/
private def colCoord (n : ℕ) : PlanarGridVert n → ℤ
  | .grid _ c => (c.val * (gridM n - 2 * n ^ 2 - 1) : ℕ)
  | .hInt _ c s =>
      (c.val * (gridM n - 2 * n ^ 2 - 1) + min (hStepPos s.val) (gridM n - 2 * n ^ 2 - 1) : ℕ)
  | .vInt _ c _ => (c.val * (gridM n - 2 * n ^ 2 - 1) : ℕ)

private lemma l1_coord_step {n : ℕ} (hasShort : Fin (n + 1) → Fin n → Bool)
    {u v : PlanarGridVert n} (h : (planarGridGraph hasShort).Adj u v) :
    |rowCoord n u - rowCoord n v| + |colCoord n u - colCoord n v| ≤ 1 := by
  have hdir : ∀ {a b : PlanarGridVert n}, planarGridDirAdj hasShort a b →
      |rowCoord n a - rowCoord n b| + |colCoord n a - colCoord n b| ≤ 1 := by
    intro a b hab
    set Vmin := gridM n - 2 * n
    set Hmin := gridM n - 2 * n ^ 2 - 1
    have hVmin_pos : 1 ≤ Vmin := one_le_gridM_sub_two_mul n
    have hHmin_pos : 1 ≤ Hmin := one_le_gridM_sub_two_sq_sub_one n
    cases a with
    | grid r c =>
      cases b with
      | grid _ _ => exact False.elim hab
      | hInt r' c' s =>
        rcases hab with ⟨rfl, hc, hs0⟩
        simp only [rowCoord, colCoord, hc, hs0, hStepPos, ↓reduceIte, sub_self, abs_zero, zero_add]
        have hmin1 : min 1 Hmin = 1 := min_eq_left hHmin_pos
        rw [hmin1]; push_cast; rw [abs_le]; constructor <;> linarith
      | vInt r' c' s =>
        rcases hab with ⟨hr, rfl, hs0⟩
        simp only [rowCoord, colCoord, hr, hs0, sub_self, abs_zero, add_zero]
        have hmin1 : min 1 Vmin = 1 := min_eq_left hVmin_pos
        rw [zero_add, hmin1]; push_cast; rw [abs_le]; constructor <;> linarith
    | hInt r c s₁ =>
      cases b with
      | grid r' c' =>
        rcases hab with ⟨rfl, hc, hs⟩
        have hH : 10 ≤ hLen n r.val := hLen_ge_ten (Nat.le_of_lt_succ r.isLt)
        have hHmin_le : Hmin ≤ hLen n r.val - 1 :=
          gridM_sub_two_sq_sub_one_le_hLen_sub_one (Nat.le_of_lt_succ r.isLt)
        simp only [rowCoord, colCoord, ← hc, sub_self, abs_zero, zero_add]
        have hs_pos : s₁.val ≠ 0 := by omega
        have hstep_eq : hStepPos s₁.val = hLen n r.val - 2 := by simp [hStepPos, hs_pos]; omega
        rw [hstep_eq]
        have hrw : (((c.val + 1) * Hmin : ℕ) : ℤ) = ((c.val * Hmin + Hmin : ℕ) : ℤ) := by
          congr 1; ring
        change |((c.val * Hmin + min (hLen n r.val - 2) Hmin : ℕ) : ℤ) -
          (((c.val + 1) * Hmin : ℕ) : ℤ)| ≤ 1
        rw [hrw]
        rw [abs_le]; constructor <;> omega
      | hInt r' c' s₂ =>
        rcases hab with ⟨rfl, rfl, hstep | ⟨_, hs1, hs2⟩⟩
        · simp only [rowCoord, colCoord, sub_self, abs_zero, zero_add]
          have hd1 : hStepPos s₁.val ≤ hStepPos s₂.val := by
            simp [hStepPos]; split_ifs <;> omega
          have hd2 : hStepPos s₂.val ≤ hStepPos s₁.val + 1 := by
            simp [hStepPos]; split_ifs <;> omega
          rw [abs_le]; constructor <;> omega
        · simp only [rowCoord, colCoord, hs1, hs2, hStepPos, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte,
            sub_self, abs_zero, zero_add]
          rw [abs_le]; constructor <;> omega
      | vInt _ _ _ => exact False.elim hab
    | vInt r c s₁ =>
      cases b with
      | grid r' c' =>
        rcases hab with ⟨hr, rfl, hs⟩
        have hV : 10 ≤ vLen n c.val := vLen_ge_ten (Nat.le_of_lt_succ c.isLt)
        have hVmin_le : Vmin ≤ vLen n c.val :=
          gridM_sub_two_mul_le_vLen (Nat.le_of_lt_succ c.isLt)
        simp only [rowCoord, colCoord, ← hr, sub_self, abs_zero, add_zero]
        have hs_eq : s₁.val + 1 = vLen n c.val - 1 := by omega
        rw [hs_eq]
        have hrw : (((r.val + 1) * Vmin : ℕ) : ℤ) = ((r.val * Vmin + Vmin : ℕ) : ℤ) := by
          congr 1; ring
        change |((r.val * Vmin + min (vLen n c.val - 1) Vmin : ℕ) : ℤ) -
          (((r.val + 1) * Vmin : ℕ) : ℤ)| ≤ 1
        rw [hrw]
        rw [abs_le]; constructor <;> omega
      | hInt _ _ _ => exact False.elim hab
      | vInt r' c' s₂ =>
        rcases hab with ⟨rfl, rfl, hstep⟩
        simp only [rowCoord, colCoord, sub_self, abs_zero, add_zero]
        rw [abs_le]; constructor <;> omega
  rcases h with h1 | h2
  · exact hdir h1
  · rw [abs_sub_comm (rowCoord n u), abs_sub_comm (colCoord n u)]
    exact hdir h2

private lemma l1_coord_le_walk_length {n : ℕ} (hasShort : Fin (n + 1) → Fin n → Bool)
    {u v : PlanarGridVert n} (p : (planarGridGraph hasShort).Walk u v) :
    |rowCoord n u - rowCoord n v| + |colCoord n u - colCoord n v| ≤ (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons a b d hadj rest ih =>
    have h1 := l1_coord_step hasShort hadj
    have htr1 : |rowCoord n a - rowCoord n d| ≤
        |rowCoord n a - rowCoord n b| + |rowCoord n b - rowCoord n d| := abs_sub_le _ _ _
    have htr2 : |colCoord n a - colCoord n d| ≤
        |colCoord n a - colCoord n b| + |colCoord n b - colCoord n d| := abs_sub_le _ _ _
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Safe box region `[0 .. r + 1] × [0 .. c]` (including interior edges starting in the box). -/
private def inSafeBox {n : ℕ} (r : Fin n) (c : Fin (n + 1)) : PlanarGridVert n → Prop
  | .grid r' c' => r'.val ≤ r.val + 1 ∧ c'.val ≤ c.val
  | .hInt r' c' _ => r'.val ≤ r.val + 1 ∧ c'.val ≤ c.val
  | .vInt r' c' _ => r'.val ≤ r.val + 1 ∧ c'.val ≤ c.val

private lemma boundary_exit_of_adj {n : ℕ} (hasShort : Fin (n + 1) → Fin n → Bool)
    (r : Fin n) (c : Fin (n + 1)) {u v : PlanarGridVert n}
    (hu : inSafeBox r c u) (hv : ¬ inSafeBox r c v) (hadj : (planarGridGraph hasShort).Adj u v) :
    ∃ r' c', v = .grid r' c' ∧ (r'.val = r.val + 2 ∨ c'.val = c.val + 1) :=
  planarGridGraph_box_exit hasShort (r.val + 1) c.val hu hv hadj

private lemma split_walk_at_exit {n : ℕ} (hasShort : Fin (n + 1) → Fin n → Bool)
    (r : Fin n) (c : Fin (n + 1)) :
    ∀ {u v : PlanarGridVert n} (p : (planarGridGraph hasShort).Walk u v),
      inSafeBox r c u → (∃ w ∈ p.support, ¬ inSafeBox r c w) →
      ∃ (r' c' : Fin (n + 1))
        (p₁ : (planarGridGraph hasShort).Walk u (.grid r' c'))
        (p₂ : (planarGridGraph hasShort).Walk (.grid r' c') v),
        (r'.val = r.val + 2 ∨ c'.val = c.val + 1) ∧ p₁.length + p₂.length = p.length := by
  intro u v p
  induction p with
  | nil =>
    intro hu ⟨w, hw, hwnot⟩
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    exact absurd (hw ▸ hu) hwnot
  | @cons a b d hadj rest ih =>
    intro ha ⟨w, hw, hwnot⟩
    by_cases hb : inSafeBox r c b
    · have hw_rest : w ∈ rest.support := by
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hmem
        · exact absurd ha hwnot
        · exact hmem
      obtain ⟨r', c', p₁, p₂, hbd, hlen⟩ := ih hb ⟨w, hw_rest, hwnot⟩
      exact ⟨r', c', SimpleGraph.Walk.cons hadj p₁, p₂, hbd, by simp [← hlen]; omega⟩
    · obtain ⟨r', c', hbeq, hbd⟩ := boundary_exit_of_adj hasShort r c ha hb hadj
      subst hbeq
      exact ⟨r', c', SimpleGraph.Walk.cons hadj .nil, rest, hbd, by simp; omega⟩

/-- Prefix sum of row-`(r + 1)` horizontal block target lengths up to column `m`. -/
private def boxColSum {n : ℕ} (A : Fin n → Fin n → Bool) (r : Fin n) (c : Fin (n + 1))
    (m : ℕ) : ℕ :=
  ∑ k : Fin (min m c.val), (hLen n (r.val + 1) - if A r ⟨k.val, by omega⟩ then 1 else 0)

/-- Box potential `φ_{r, c} : PlanarGridVert n → ℤ`, 1-Lipschitz on every edge inside `inSafeBox`,
with `φ (grid (r + 1) 0) = 0` and `φ (grid 0 c) = canonDist A r c`. -/
private def boxPotential {n : ℕ} (A : Fin n → Fin n → Bool) (r : Fin n) (c : Fin (n + 1)) :
    PlanarGridVert n → ℤ
  | .grid r' c' =>
      (boxColSum A r c c'.val : ℤ) + (((r.val + 1 - r'.val) * vLen n c.val : ℕ) : ℤ)
  | .hInt r' c' s =>
      let base : ℤ :=
        (boxColSum A r c c'.val : ℤ) + (((r.val + 1 - r'.val) * vLen n c.val : ℕ) : ℤ)
      if hc' : c'.val < c.val then
        let Δ := hLen n (r.val + 1) - if A r ⟨c'.val, by omega⟩ then 1 else 0
        if r'.val = r.val + 1 ∧ A r ⟨c'.val, by omega⟩ = false then
          base + (s.val + 1 : ℕ)
        else
          base + (min (hStepPos s.val) Δ : ℕ)
      else base
  | .vInt r' c' s =>
      let base : ℤ :=
        (boxColSum A r c c'.val : ℤ) + (((r.val + 1 - r'.val) * vLen n c.val : ℕ) : ℤ)
      if r'.val < r.val + 1 then
        base - (min (s.val + 1) (vLen n c.val) : ℕ)
      else base

private lemma boxColSum_succ {n : ℕ} (A : Fin n → Fin n → Bool) (r : Fin n) (c : Fin (n + 1))
    {m : ℕ} (hm : m < c.val) :
    boxColSum A r c (m + 1) =
      boxColSum A r c m + (hLen n (r.val + 1) - if A r ⟨m, by omega⟩ then 1 else 0) := by
  unfold boxColSum
  have h1 : min (m + 1) c.val = m + 1 := min_eq_left (by omega)
  have h2 : min m c.val = m := min_eq_left (by omega)
  have hsum : ∀ (k : ℕ) (hk : k = m + 1),
      (∑ i : Fin k, (hLen n (r.val + 1) - if A r ⟨i.val, by omega⟩ then 1 else 0)) =
        (∑ i : Fin m, (hLen n (r.val + 1) - if A r ⟨i.val, by omega⟩ then 1 else 0)) +
          (hLen n (r.val + 1) - if A r ⟨m, by omega⟩ then 1 else 0) := by
    rintro _ rfl
    rw [Fin.sum_univ_castSucc]
    rfl
  have hsum2 : ∀ (k : ℕ) (hk : k = m),
      (∑ i : Fin k, (hLen n (r.val + 1) - if A r ⟨i.val, by omega⟩ then 1 else 0)) =
        ∑ i : Fin m, (hLen n (r.val + 1) - if A r ⟨i.val, by omega⟩ then 1 else 0) := by
    rintro _ rfl; rfl
  rw [hsum _ h1, hsum2 _ h2]

private lemma boxPotential_step_safe {n : ℕ} (A : Fin n → Fin n → Bool) (r : Fin n)
    (c : Fin (n + 1)) {u v : PlanarGridVert n} (hu : inSafeBox r c u) (hv : inSafeBox r c v)
    (hadj : (planarGridGraphOfMatrix A).Adj u v) :
    |boxPotential A r c u - boxPotential A r c v| ≤ 1 := by
  have hdir : ∀ {a b : PlanarGridVert n}, inSafeBox r c a → inSafeBox r c b →
      planarGridDirAdj (matrixToShort A) a b →
      |boxPotential A r c a - boxPotential A r c b| ≤ 1 := by
    intro a b ha hb hab
    cases a with
    | grid r' c' =>
      cases b with
      | grid _ _ => exact False.elim hab
      | hInt r'' c'' s =>
        rcases hab with ⟨rfl, hc, hs0⟩
        simp only [boxPotential, hc, hs0, hStepPos, ↓reduceIte]
        by_cases hc'' : c''.val < c.val
        · simp only [hc'', ↓reduceDIte]
          have hH : 10 ≤ hLen n (r.val + 1) := hLen_ge_ten (by omega)
          by_cases hcase : r'.val = r.val + 1 ∧ A r ⟨c''.val, by omega⟩ = false
          · simp only [hcase, and_self, ↓reduceIte]; rw [abs_le]; constructor <;> omega
          · simp only [hcase, ↓reduceIte]
            have hΔ_ge : 1 ≤ hLen n (r.val + 1) - (if A r ⟨c''.val, by omega⟩ then 1 else 0) := by
              split_ifs <;> omega
            rw [abs_le]; constructor <;> omega
        · simp only [hc'', ↓reduceDIte, sub_self, abs_zero]; norm_num
      | vInt r'' c'' s =>
        rcases hab with ⟨hr, rfl, hs0⟩
        simp only [boxPotential, hr, hs0]
        by_cases hr'' : r''.val < r.val + 1
        · simp only [hr'', ↓reduceIte]
          have hV : 10 ≤ vLen n c.val := vLen_ge_ten (Nat.le_of_lt_succ c.isLt)
          rw [abs_le]; constructor <;> omega
        · simp only [hr'', ↓reduceIte, sub_self, abs_zero]; norm_num
    | hInt r' c' s₁ =>
      cases b with
      | grid r'' c'' =>
        rcases hab with ⟨rfl, hc, hs⟩
        have hlt_c : c'.val < c.val := by
          simp only [inSafeBox] at hb; omega
        have hr_le : r'.val ≤ r.val + 1 := ha.1
        have hHr' : 10 ≤ hLen n r'.val := hLen_ge_ten (Nat.le_of_lt_succ r'.isLt)
        have hHr1 : 10 ≤ hLen n (r.val + 1) := hLen_ge_ten (by omega)
        simp only [boxPotential, hlt_c, ↓reduceDIte, ← hc, boxColSum_succ A r c hlt_c]
        have hs1_ne0 : s₁.val ≠ 0 := by omega
        have hs1_eq : hStepPos s₁.val = hLen n r'.val - 2 := by simp [hStepPos, hs1_ne0]; omega
        by_cases hcase : r'.val = r.val + 1 ∧ A r ⟨c'.val, by omega⟩ = false
        · rcases hcase with ⟨hr_eq, hAfalse⟩
          simp only [hr_eq, hAfalse, and_self, ↓reduceIte, Bool.false_eq_true, Nat.sub_zero]
          have hs' : s₁.val + 2 = hLen n (r.val + 1) := by rw [← hr_eq]; exact hs
          rw [abs_le]; constructor <;> omega
        · simp only [hcase, ↓reduceIte, hs1_eq]
          have hΔ_le : hLen n (r.val + 1) - (if A r ⟨c'.val, by omega⟩ then 1 else 0) ≤
              hLen n r'.val - 1 := by
            by_cases hreq : r'.val = r.val + 1
            · rw [hreq]
              have hAtrue : A r ⟨c'.val, by omega⟩ = true := by
                cases hA : A r ⟨c'.val, by omega⟩
                · exact absurd ⟨hreq, hA⟩ hcase
                · rfl
              simp [hAtrue]
            · have hlt_r : r'.val < r.val + 1 := by omega
              have hn_pos : 1 ≤ n := by omega
              have hgap : hLen n (r.val + 1) + 2 ≤ hLen n r'.val :=
                hLen_add_two_le_of_lt hn_pos hlt_r r.isLt
              split_ifs <;> omega
          rw [abs_le]; constructor <;> omega
      | hInt r'' c'' s₂ =>
        rcases hab with ⟨rfl, rfl, hstep | ⟨hshort, hs1, hs2⟩⟩
        · simp only [boxPotential]
          by_cases hc' : c'.val < c.val
          · simp only [hc', ↓reduceDIte]
            by_cases hcase : r'.val = r.val + 1 ∧ A r ⟨c'.val, by omega⟩ = false
            · simp only [hcase, and_self, ↓reduceIte]; rw [abs_le]; constructor <;> omega
            · simp only [hcase, ↓reduceIte]
              have hd1 : hStepPos s₁.val ≤ hStepPos s₂.val := by
                simp [hStepPos]; split_ifs <;> omega
              have hd2 : hStepPos s₂.val ≤ hStepPos s₁.val + 1 := by
                simp [hStepPos]; split_ifs <;> omega
              rw [abs_le]; constructor <;> omega
          · simp only [hc', ↓reduceDIte, sub_self, abs_zero]; norm_num
        · simp only [boxPotential]
          by_cases hc' : c'.val < c.val
          · simp only [hc', ↓reduceDIte]
            have hnot_case : ¬ (r'.val = r.val + 1 ∧ A r ⟨c'.val, by omega⟩ = false) := by
              rintro ⟨hr_eq, hAfalse⟩
              rw [matrixToShort_of_pos A (by omega)] at hshort
              have hidx : (⟨r'.val - 1, by omega⟩ : Fin n) = r := Fin.ext (by dsimp only; omega)
              rw [hidx] at hshort
              have hc_eq : c' = ⟨c'.val, by omega⟩ := Fin.ext rfl
              rw [← hc_eq] at hAfalse
              rw [hAfalse] at hshort
              cases hshort
            simp only [hnot_case, ↓reduceIte, hs1, hs2, hStepPos, show (2 : ℕ) ≠ 0 by decide]
            rw [abs_le]; constructor <;> omega
          · simp only [hc', ↓reduceDIte, sub_self, abs_zero]; norm_num
      | vInt _ _ _ => exact False.elim hab
    | vInt r' c' s₁ =>
      cases b with
      | grid r'' c'' =>
        rcases hab with ⟨hr, rfl, hs⟩
        have hlt_r : r'.val < r.val + 1 := by simp only [inSafeBox] at hb; omega
        have hc_le : c'.val ≤ c.val := ha.2
        have hVc_le : vLen n c.val ≤ vLen n c'.val := vLen_anti hc_le
        have hVc : 10 ≤ vLen n c.val := vLen_ge_ten (Nat.le_of_lt_succ c.isLt)
        simp only [boxPotential, hlt_r, ↓reduceIte, ← hr]
        have hsub : (r.val + 1 - r'.val) * vLen n c.val =
            (r.val + 1 - (r'.val + 1)) * vLen n c.val + vLen n c.val := by
          have : r.val + 1 - r'.val = (r.val + 1 - (r'.val + 1)) + 1 := by omega
          rw [this, Nat.add_mul, one_mul]
        rw [hsub]
        have hs_eq : s₁.val + 1 = vLen n c'.val - 1 := by omega
        rw [hs_eq]
        rw [abs_le]; constructor <;> omega
      | hInt _ _ _ => exact False.elim hab
      | vInt r'' c'' s₂ =>
        rcases hab with ⟨rfl, rfl, hstep⟩
        simp only [boxPotential]
        by_cases hr' : r'.val < r.val + 1
        · simp only [hr', ↓reduceIte]
          rw [abs_le]; constructor <;> omega
        · simp only [hr', ↓reduceIte, sub_self, abs_zero]; norm_num
  rcases hadj with h1 | h2
  · exact hdir hu hv h1
  · rw [abs_sub_comm]
    exact hdir hv hu h2

private lemma boxPotential_le_walk_length {n : ℕ} (A : Fin n → Fin n → Bool) (r : Fin n)
    (c : Fin (n + 1)) :
    ∀ {u v : PlanarGridVert n} (p : (planarGridGraphOfMatrix A).Walk u v),
      (∀ w ∈ p.support, inSafeBox r c w) →
      |boxPotential A r c u - boxPotential A r c v| ≤ (p.length : ℤ) := by
  intro u v p
  induction p with
  | nil => intro _; simp
  | @cons a b d hadj rest ih =>
    intro hsafe
    have ha : inSafeBox r c a := hsafe a (List.mem_cons_self)
    have hb : inSafeBox r c b := hsafe b (List.mem_cons_of_mem _ rest.start_mem_support)
    have h1 := boxPotential_step_safe A r c ha hb hadj
    have h2 := ih fun w hw ↦ hsafe w (List.mem_cons_of_mem _ hw)
    have htr := abs_sub_le (boxPotential A r c a) (boxPotential A r c b) (boxPotential A r c d)
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- Exact shortest-path distance in `planarGridGraphOfMatrix A` between outer-face vertices
`grid (r + 1) 0` and `grid 0 c`. -/
theorem planarGridGraphOfMatrix_dist_outer {n : ℕ} (A : Fin n → Fin n → Bool)
    (r : Fin n) (c : Fin (n + 1)) :
    (planarGridGraphOfMatrix A).dist
      (.grid ⟨r.val + 1, by omega⟩ ⟨0, by omega⟩) (.grid ⟨0, by omega⟩ c) =
      canonDist A r c := by
  apply le_antisymm (planarGridGraphOfMatrix_dist_outer_le A r c)
  obtain ⟨p, hp⟩ := (planarGridGraph_connected (matrixToShort A)
    (.grid ⟨r.val + 1, by omega⟩ ⟨0, by omega⟩) (.grid ⟨0, by omega⟩ c)).exists_walk_length_eq_dist
  rw [← hp]
  by_cases hsafe : ∀ w ∈ p.support, inSafeBox r c w
  · have hbound := boxPotential_le_walk_length A r c p hsafe
    have hstart : boxPotential A r c (.grid ⟨r.val + 1, by omega⟩ ⟨0, by omega⟩) = 0 := by
      simp [boxPotential, boxColSum]
    have hend : boxPotential A r c (.grid ⟨0, by omega⟩ c) = (canonDist A r c : ℤ) := by
      have hcol : boxColSum A r c c.val =
          ∑ k : Fin c.val, (hLen n (r.val + 1) - if A r ⟨k.val, by omega⟩ then 1 else 0) := by
        unfold boxColSum
        have hgen : ∀ (k : ℕ) (hk : k = c.val),
            (∑ i : Fin k, (hLen n (r.val + 1) - if A r ⟨i.val, by omega⟩ then 1 else 0)) =
              ∑ i : Fin c.val, (hLen n (r.val + 1) - if A r ⟨i.val, by omega⟩ then 1 else 0) := by
          rintro _ rfl; rfl
        exact hgen _ (min_self c.val)
      simp only [boxPotential, canonDist, hcol, Nat.sub_zero, Nat.cast_add]
    rw [hstart, hend, zero_sub, abs_neg, abs_of_nonneg (Int.natCast_nonneg _)] at hbound
    exact_mod_cast hbound
  · push Not at hsafe
    have hstart_safe : inSafeBox r c (.grid ⟨r.val + 1, by omega⟩ ⟨0, by omega⟩) :=
      ⟨le_rfl, Nat.zero_le _⟩
    obtain ⟨r', c', p₁, p₂, hbd, hlen⟩ :=
      split_walk_at_exit (matrixToShort A) r c p hstart_safe hsafe
    have h1 := l1_coord_le_walk_length (matrixToShort A) p₁
    have h2 := l1_coord_le_walk_length (matrixToShort A) p₂
    simp only [rowCoord, colCoord, zero_mul, Nat.cast_zero, sub_zero, zero_sub, abs_neg,
      abs_of_nonneg (Int.natCast_nonneg _)] at h1 h2
    set Vmin : ℤ := ((gridM n - 2 * n : ℕ) : ℤ)
    set Hmin : ℤ := ((gridM n - 2 * n ^ 2 - 1 : ℕ) : ℤ)
    have hcanon_le : (canonDist A r c : ℤ) ≤ ((r.val + 1 + c.val) * gridM n : ℕ) := by
      have hsum_le : (∑ k : Fin c.val,
          (hLen n (r.val + 1) - if A r ⟨k.val, by omega⟩ then 1 else 0)) ≤
          c.val * gridM n := by
        calc ∑ k : Fin c.val, (hLen n (r.val + 1) - if A r ⟨k.val, by omega⟩ then 1 else 0)
            ≤ ∑ _k : Fin c.val, gridM n := Finset.sum_le_sum fun k _ ↦
              le_trans (Nat.sub_le _ _) (hLen_le_gridM n _)
          _ = c.val * gridM n := by simp
      have hv_le : (r.val + 1) * vLen n c.val ≤ (r.val + 1) * gridM n :=
        Nat.mul_le_mul_left _ (vLen_le_gridM n _)
      have hnat : canonDist A r c ≤ (r.val + 1 + c.val) * gridM n := by
        unfold canonDist
        calc (∑ k : Fin c.val, (hLen n (r.val + 1) - if A r ⟨k.val, by omega⟩ then 1 else 0)) +
              (r.val + 1) * vLen n c.val
            ≤ c.val * gridM n + (r.val + 1) * gridM n := add_le_add hsum_le hv_le
          _ = (r.val + 1 + c.val) * gridM n := by ring
      exact_mod_cast hnat
    have hVmin_eq : Vmin = (gridM n : ℤ) - 2 * (n : ℤ) := by
      have hle : 2 * n ≤ gridM n := two_mul_le_gridM n
      have h2n : ((2 * n : ℕ) : ℤ) = 2 * (n : ℤ) := by push_cast; ring
      unfold Vmin; rw [Nat.cast_sub hle, h2n]
    have hHmin_eq : Hmin = (gridM n : ℤ) - 2 * (n : ℤ) ^ 2 - 1 := by
      have hle : 2 * n ^ 2 + 1 ≤ gridM n := two_mul_sq_add_one_le_gridM n
      have hsq : ((2 * n ^ 2 + 1 : ℕ) : ℤ) = 2 * (n : ℤ) ^ 2 + 1 := by push_cast; ring
      unfold Hmin; rw [Nat.sub_sub, Nat.cast_sub hle, hsq]; ring
    have hr_le : (r.val : ℤ) + 1 ≤ (n : ℤ) := by exact_mod_cast r.isLt
    have hc_le : (c.val : ℤ) ≤ (n : ℤ) := by exact_mod_cast Nat.le_of_lt_succ c.isLt
    have hn_ge : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hM_eq : (gridM n : ℤ) = 4 * (n : ℤ) ^ 3 + 6 * (n : ℤ) ^ 2 + 10 := gridM_cast_int n
    have hplen : (p.length : ℤ) = (p₁.length : ℤ) + (p₂.length : ℤ) := by exact_mod_cast hlen.symm
    rcases hbd with hr' | hc'
    · have hv1 : Vmin ≤ |(((r.val + 1) * (gridM n - 2 * n) : ℕ) : ℤ) -
          ((r'.val * (gridM n - 2 * n) : ℕ) : ℤ)| := by
        rw [hr']; push_cast
        rw [show (((r.val : ℤ) + 1) * Vmin - ((r.val : ℤ) + 2) * Vmin) = -Vmin by ring]
        rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      have hv2 : ((r.val : ℤ) + 2) * Vmin = ((r'.val * (gridM n - 2 * n) : ℕ) : ℤ) := by
        rw [hr']; push_cast; rfl
      have hhc : (c.val : ℤ) * Hmin ≤ ((c'.val * (gridM n - 2 * n ^ 2 - 1) : ℕ) : ℤ) +
          |((c'.val * (gridM n - 2 * n ^ 2 - 1) : ℕ) : ℤ) -
            ((c.val * (gridM n - 2 * n ^ 2 - 1) : ℕ) : ℤ)| := by
        have hle := le_abs_self (((c.val * (gridM n - 2 * n ^ 2 - 1) : ℕ) : ℤ) -
          ((c'.val * (gridM n - 2 * n ^ 2 - 1) : ℕ) : ℤ))
        rw [abs_sub_comm] at hle
        push_cast at hle ⊢
        linarith
      have htot : ((r.val : ℤ) + 3) * Vmin + (c.val : ℤ) * Hmin ≤ (p.length : ℤ) := by linarith
      have hgap : ((r.val + 1 + c.val) * gridM n : ℕ) <
          ((r.val : ℤ) + 3) * Vmin + (c.val : ℤ) * Hmin := by
        push_cast
        rw [hVmin_eq, hHmin_eq, hM_eq]
        nlinarith [sq_nonneg ((n : ℤ) - 1)]
      omega
    · have hhv : ((r.val : ℤ) + 1) * Vmin ≤
          |(((r.val + 1) * (gridM n - 2 * n) : ℕ) : ℤ) - ((r'.val * (gridM n - 2 * n) : ℕ) : ℤ)| +
          ((r'.val * (gridM n - 2 * n) : ℕ) : ℤ) := by
        have hle := le_abs_self ((((r.val + 1) * (gridM n - 2 * n) : ℕ) : ℤ) -
          ((r'.val * (gridM n - 2 * n) : ℕ) : ℤ))
        push_cast at hle ⊢
        linarith
      have hh1 : ((c.val : ℤ) + 1) * Hmin = ((c'.val * (gridM n - 2 * n ^ 2 - 1) : ℕ) : ℤ) := by
        rw [hc']; push_cast; rfl
      have hh2 : Hmin ≤ |((c'.val * (gridM n - 2 * n ^ 2 - 1) : ℕ) : ℤ) -
          ((c.val * (gridM n - 2 * n ^ 2 - 1) : ℕ) : ℤ)| := by
        rw [hc']; push_cast
        rw [show (((c.val : ℤ) + 1) * Hmin - (c.val : ℤ) * Hmin) = Hmin by ring,
          abs_of_nonneg (Nat.cast_nonneg _)]
      have htot : ((r.val : ℤ) + 1) * Vmin + ((c.val : ℤ) + 2) * Hmin ≤ (p.length : ℤ) := by
        linarith
      have hgap : ((r.val + 1 + c.val) * gridM n : ℕ) <
          ((r.val : ℤ) + 1) * Vmin + ((c.val : ℤ) + 2) * Hmin := by
        push_cast
        rw [hVmin_eq, hHmin_eq, hM_eq]
        nlinarith [sq_nonneg ((n : ℤ) - 1)]
      omega

/-- Outer-face distances in `planarGridGraphOfMatrix A` uniquely determine
`A : Fin n → Fin n → Bool`. -/
theorem planarGridGraphOfMatrix_outer_dist_injective {n : ℕ}
    {A₁ A₂ : Fin n → Fin n → Bool}
    (heq : ∀ (r : Fin n) (c : Fin (n + 1)),
      (planarGridGraphOfMatrix A₁).dist (.grid ⟨r.val + 1, by omega⟩ ⟨0, by omega⟩)
        (.grid ⟨0, by omega⟩ c) =
      (planarGridGraphOfMatrix A₂).dist (.grid ⟨r.val + 1, by omega⟩ ⟨0, by omega⟩)
        (.grid ⟨0, by omega⟩ c)) :
    A₁ = A₂ := by
  funext r c
  have h1 := heq r ⟨c.val, by omega⟩
  have h2 := heq r ⟨c.val + 1, by omega⟩
  rw [planarGridGraphOfMatrix_dist_outer, planarGridGraphOfMatrix_dist_outer] at h1 h2
  have hstep : ∀ A : Fin n → Fin n → Bool,
      canonDist A r ⟨c.val + 1, by omega⟩ + 2 * (r.val + 1) =
        canonDist A r ⟨c.val, by omega⟩ + (hLen n (r.val + 1) - if A r c then 1 else 0) := by
    intro A
    unfold canonDist
    rw [Fin.sum_univ_castSucc]
    have hv : vLen n (c.val + 1) + 2 = vLen n c.val := vLen_succ_add_two c.isLt
    have hmul : (r.val + 1) * vLen n (c.val + 1) + 2 * (r.val + 1) =
        (r.val + 1) * vLen n c.val := by
      calc (r.val + 1) * vLen n (c.val + 1) + 2 * (r.val + 1)
          = (r.val + 1) * (vLen n (c.val + 1) + 2) := by ring
        _ = (r.val + 1) * vLen n c.val := by rw [hv]
    have hlast : (⟨(Fin.last c.val).val, by omega⟩ : Fin n) = c := Fin.ext rfl
    simp only [Fin.val_castSucc, hlast]
    omega
  have hs1 := hstep A₁
  have hs2 := hstep A₂
  have hH : 10 ≤ hLen n (r.val + 1) := hLen_ge_ten (by omega)
  rw [h1, h2] at hs1
  cases hA1 : A₁ r c <;> cases hA2 : A₂ r c
  · rfl
  · simp only [hA1, hA2, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at hs1 hs2
    omega
  · simp only [hA1, hA2, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero] at hs1 hs2
    omega
  · rfl

/-! ### 2. Outer-face priority ordering and Theorem 5.2 -/

/-- The `2 * n + 1` outer-face boundary vertices of `PlanarGridVert n`:
- indices `0 .. n - 1`: left boundary `grid (i + 1) 0`,
- indices `n .. 2 * n`: top boundary `grid 0 (i - n)`. -/
def outerVert (n : ℕ) (i : Fin (2 * n + 1)) : PlanarGridVert n :=
  if h : i.val < n then
    .grid ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩
  else
    .grid ⟨0, by omega⟩ ⟨i.val - n, by omega⟩

private lemma outerVert_injective (n : ℕ) : Function.Injective (outerVert n) := by
  intro i j heq
  unfold outerVert at heq
  split_ifs at heq with hi hj hj
  · have hval := congrArg Fin.val (PlanarGridVert.grid.inj heq).1
    dsimp only at hval
    exact Fin.ext (by omega)
  · have hval := congrArg Fin.val (PlanarGridVert.grid.inj heq).1
    dsimp only at hval
    omega
  · have hval := congrArg Fin.val (PlanarGridVert.grid.inj heq).1
    dsimp only at hval
    omega
  · have hval := congrArg Fin.val (PlanarGridVert.grid.inj heq).2
    dsimp only at hval
    exact Fin.ext (by omega)

/-- Priority ordering `outerPriorityEquiv n` of `PlanarGridVert n` placing the `2 * n + 1`
outer-face vertices `outerVert n` in the first `2 * n + 1` positions. -/
noncomputable def outerPriorityEquiv (n : ℕ) :
    Fin (Fintype.card (PlanarGridVert n)) ≃ PlanarGridVert n := by
  let S : Finset (PlanarGridVert n) := Finset.univ.image (outerVert n)
  have hScard : S.card = 2 * n + 1 := by
    rw [Finset.card_image_of_injective _ (outerVert_injective n), Finset.card_fin]
  have hle : 2 * n + 1 ≤ Fintype.card (PlanarGridVert n) := by
    rw [← hScard]
    exact Finset.card_le_univ S
  let eS : Fin (2 * n + 1) ≃ {x : PlanarGridVert n // x ∈ S} :=
    Equiv.ofBijective (fun i ↦ ⟨outerVert n i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
      ⟨fun i j h ↦ outerVert_injective n (congrArg Subtype.val h),
       fun ⟨x, hx⟩ ↦ by
         obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
         exact ⟨i, rfl⟩⟩
  let eC : Fin (Fintype.card (PlanarGridVert n) - (2 * n + 1)) ≃
      {x : PlanarGridVert n // x ∉ S} := by
    refine (Fintype.equivFinOfCardEq ?_).symm
    rw [Fintype.card_subtype_compl, Fintype.card_coe, hScard]
  let eSum : {x : PlanarGridVert n // x ∈ S} ⊕ {x : PlanarGridVert n // x ∉ S} ≃
      PlanarGridVert n :=
    Equiv.sumCompl (· ∈ S)
  let eFin : Fin (Fintype.card (PlanarGridVert n)) ≃
      Fin (2 * n + 1) ⊕ Fin (Fintype.card (PlanarGridVert n) - (2 * n + 1)) :=
    (finCongr (by omega)).trans finSumFinEquiv.symm
  exact eFin.trans ((Equiv.sumCongr eS eC).trans eSum)

private lemma card_outer_le (n : ℕ) : 2 * n + 1 ≤ Fintype.card (PlanarGridVert n) := by
  have := Fintype.card_le_of_injective (outerVert n) (outerVert_injective n)
  simpa using this

private lemma outerPriorityEquiv_apply_lt (n : ℕ) (i : Fin (2 * n + 1)) :
    outerPriorityEquiv n ⟨i.val, lt_of_lt_of_le i.isLt (card_outer_le n)⟩ = outerVert n i := by
  unfold outerPriorityEquiv
  simp only [Equiv.trans_apply, finCongr_apply, Fin.cast_mk]
  have hcast : finSumFinEquiv.symm (⟨i.val, by omega⟩ :
      Fin (2 * n + 1 + (Fintype.card (PlanarGridVert n) - (2 * n + 1)))) = Sum.inl i := by
    apply finSumFinEquiv.injective
    simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
    exact Fin.ext rfl
  rw [hcast]
  rfl

/-- **Theorem 5.2 (Quantitative Counting Bound, `thm:PlanarPrioritzedLB`)**: for every `n`,
every oblivious bit-string decoder `dec`, and every prioritized bit-size bound `β`, if every
unweighted connected topologically planar graph `planarGridGraphOfMatrix A` admits an exact
bit-labeling with decoder `dec` and prioritized size `β` w.r.t. `outerPriorityEquiv n`, then
`n² ≤ ∑_{j=1}^{2n+1} (β(j) + 1)`. -/
theorem thm_planar_prioritized_lb_sum {n : ℕ}
    (dec : List Bool → List Bool → ℝ) (β : ℕ → ℕ)
    (hscheme : ∀ A : Fin n → Fin n → Bool,
      let _ := simpleGraphMetricSpace (planarGridGraphOfMatrix A)
        (planarGridGraph_connected (matrixToShort A))
      ∃ lab : PlanarGridVert n → List Bool,
        BitLabeling.IsExact ⟨dec, lab⟩ ∧
        BitLabeling.HasPrioritizedSize ⟨dec, lab⟩ (outerPriorityEquiv n) β) :
    n ^ 2 ≤ ∑ i : Fin (2 * n + 1), (β (i.val + 1) + 1) := by
  classical
  choose lab hexact hprior using hscheme
  let enc : (Fin n → Fin n → Bool) → Fin (2 * n + 1) → List Bool :=
    fun A i ↦ lab A (outerVert n i)
  have hinj : Function.Injective enc := by
    intro A₁ A₂ heq
    apply planarGridGraphOfMatrix_outer_dist_injective
    intro r c
    let iR : Fin (2 * n + 1) := ⟨r.val, by omega⟩
    let iC : Fin (2 * n + 1) := ⟨n + c.val, by omega⟩
    have hvR : outerVert n iR = .grid ⟨r.val + 1, by omega⟩ ⟨0, by omega⟩ := by
      simp [outerVert, iR, r.isLt]
    have hvC : outerVert n iC = .grid ⟨0, by omega⟩ c := by
      have hnot : ¬ (n + c.val < n) := by omega
      simp only [outerVert, iC, hnot, ↓reduceDIte]
      congr 1
      exact Fin.ext (by dsimp only; omega)
    have h1 := (@BitLabeling.isExact_iff _
      (simpleGraphMetricSpace (planarGridGraphOfMatrix A₁)
        (planarGridGraph_connected (matrixToShort A₁))).toPseudoMetricSpace _).mp
      (hexact A₁) (outerVert n iR) (outerVert n iC)
    have h2 := (@BitLabeling.isExact_iff _
      (simpleGraphMetricSpace (planarGridGraphOfMatrix A₂)
        (planarGridGraph_connected (matrixToShort A₂))).toPseudoMetricSpace _).mp
      (hexact A₂) (outerVert n iR) (outerVert n iC)
    have hlR : lab A₁ (outerVert n iR) = lab A₂ (outerVert n iR) := congrFun heq iR
    have hlC : lab A₁ (outerVert n iC) = lab A₂ (outerVert n iC) := congrFun heq iC
    dsimp only at h1 h2
    rw [hlR, hlC] at h1
    have hdist : ((planarGridGraphOfMatrix A₁).dist (outerVert n iR) (outerVert n iC) : ℝ) =
        ((planarGridGraphOfMatrix A₂).dist (outerVert n iR) (outerVert n iC) : ℝ) := by
      simpa [simpleGraphMetricSpace_dist] using h1.symm.trans h2
    rw [hvR, hvC] at hdist
    exact Nat.cast_injective hdist
  have hlen : ∀ A (i : Fin (2 * n + 1)), (enc A i).length ≤ β (i.val + 1) := by
    intro A i
    let k : Fin (Fintype.card (PlanarGridVert n)) :=
      ⟨i.val, lt_of_lt_of_le i.isLt (card_outer_le n)⟩
    have hk := (BitLabeling.hasPrioritizedSize_iff.mp (hprior A)) k
    simpa [enc, k, outerPriorityEquiv_apply_lt] using hk
  have hbound := card_le_two_pow_sum_bit_lengths enc (fun i : Fin (2 * n + 1) ↦ β (i.val + 1))
    hinj hlen
  have hcard : Fintype.card (Fin n → Fin n → Bool) = 2 ^ (n ^ 2) := by
    simp [← pow_mul, sq]
  rw [hcard] at hbound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hbound

/-- **Theorem 5.2 (`thm:PlanarPrioritzedLB`)**: every exact prioritized distance bit-labeling
scheme for unweighted connected topologically planar graphs has prioritized bit-label size
$\Omega(j)$ — concretely, for every `c < 1 / 2` and every threshold `N₀`, there exists `j ≥ N₀`
such that `c * j < β j`. -/
theorem thm_planar_prioritized_lb (dec : List Bool → List Bool → ℝ) (β : ℕ → ℕ)
    (hscheme : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (hconn : G.Connected),
      G.IsTopologicallyPlanar →
      ∀ π : Fin (Fintype.card V) ≃ V,
      let _ := simpleGraphMetricSpace G hconn
      ∃ lab : V → List Bool,
        BitLabeling.IsExact ⟨dec, lab⟩ ∧
        BitLabeling.HasPrioritizedSize ⟨dec, lab⟩ π β) :
    ∀ c : ℝ, c < 1 / 2 → ∀ N₀ : ℕ, ∃ j : ℕ, N₀ ≤ j ∧ c * (j : ℝ) < (β j : ℝ) := by
  intro c hc N₀
  by_contra hnot
  push Not at hnot
  let C₀ : ℝ := ∑ j ∈ Finset.range N₀, ((β j : ℝ) + 1)
  have hC₀_nonneg : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hsum_step : ∀ n : ℕ, (n : ℝ) ^ 2 ≤
      C₀ + (max c 0) * ((2 * (n : ℝ) + 1) * ((n : ℝ) + 1)) + (2 * (n : ℝ) + 1) := by
    intro n
    have hnat : n ^ 2 ≤ ∑ i : Fin (2 * n + 1), (β (i.val + 1) + 1) :=
      thm_planar_prioritized_lb_sum dec β fun A ↦
        hscheme (PlanarGridVert n) (planarGridGraphOfMatrix A)
          (planarGridGraph_connected (matrixToShort A))
          (planarGridGraph_isTopologicallyPlanar (matrixToShort A))
          (outerPriorityEquiv n)
    have hreal : (n : ℝ) ^ 2 ≤ ∑ i : Fin (2 * n + 1), ((β (i.val + 1) : ℝ) + 1) := by
      exact_mod_cast hnat
    have hterm : ∀ i : Fin (2 * n + 1),
        ((β (i.val + 1) : ℝ) + 1) ≤
          (if i.val + 1 < N₀ then ((β (i.val + 1) : ℝ) + 1) else 0) +
          (max c 0) * ((i.val + 1 : ℕ) : ℝ) + 1 := by
      intro i
      by_cases hi : i.val + 1 < N₀
      · simp only [hi, ↓reduceIte]
        have : 0 ≤ max c 0 * ((i.val + 1 : ℕ) : ℝ) := by positivity
        linarith
      · simp only [hi, ↓reduceIte, zero_add]
        have hle := hnot (i.val + 1) (not_lt.mp hi)
        have hcm : c * ((i.val + 1 : ℕ) : ℝ) ≤ max c 0 * ((i.val + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left c 0) (Nat.cast_nonneg _)
        linarith
    have hprefix : (∑ i : Fin (2 * n + 1),
        if i.val + 1 < N₀ then ((β (i.val + 1) : ℝ) + 1) else 0) ≤ C₀ := by
      let f : ℕ → ℝ := fun j ↦ (β j : ℝ) + 1
      have hrew : (∑ i : Fin (2 * n + 1), if i.val + 1 < N₀ then f (i.val + 1) else 0) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * n + 1) ↦ i.val + 1 < N₀), f (i.val + 1) := by
        rw [Finset.sum_filter]
      rw [hrew]
      have hinj : Set.InjOn (fun i : Fin (2 * n + 1) ↦ i.val + 1)
          (Finset.univ.filter (fun i : Fin (2 * n + 1) ↦ i.val + 1 < N₀) :
            Set (Fin (2 * n + 1))) := by
        intro a _ b _ hab
        dsimp only at hab
        exact Fin.ext (by omega)
      rw [← Finset.sum_image hinj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    have hlin : (∑ i : Fin (2 * n + 1), ((i.val + 1 : ℕ) : ℝ)) =
        (2 * (n : ℝ) + 1) * ((n : ℝ) + 1) := by
      have hnat_sum : 2 * (∑ i : Fin (2 * n + 1), (i.val + 1)) = (2 * n + 1) * (2 * n + 2) := by
        have h1 : ∑ i : Fin (2 * n + 1), (i.val + 1) =
            ∑ k ∈ Finset.range (2 * n + 1), (k + 1) :=
          Fin.sum_univ_eq_sum_range (fun k ↦ k + 1) (2 * n + 1)
        rw [h1]
        have h2 : ∀ m : ℕ, 2 * (∑ k ∈ Finset.range m, (k + 1)) = m * (m + 1) := by
          intro m
          induction m with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
        exact h2 (2 * n + 1)
      have hcast : 2 * (∑ i : Fin (2 * n + 1), ((i.val + 1 : ℕ) : ℝ)) =
          ((2 * n + 1 : ℕ) : ℝ) * ((2 * n + 2 : ℕ) : ℝ) := by
        exact_mod_cast hnat_sum
      have hrhs : ((2 * n + 1 : ℕ) : ℝ) * ((2 * n + 2 : ℕ) : ℝ) =
          2 * ((2 * (n : ℝ) + 1) * ((n : ℝ) + 1)) := by push_cast; ring
      linarith
    calc (n : ℝ) ^ 2 ≤ ∑ i : Fin (2 * n + 1), ((β (i.val + 1) : ℝ) + 1) := hreal
      _ ≤ ∑ i : Fin (2 * n + 1),
            ((if i.val + 1 < N₀ then ((β (i.val + 1) : ℝ) + 1) else 0) +
              (max c 0) * ((i.val + 1 : ℕ) : ℝ) + 1) := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (∑ i : Fin (2 * n + 1), if i.val + 1 < N₀ then ((β (i.val + 1) : ℝ) + 1) else 0) +
          (max c 0) * (∑ i : Fin (2 * n + 1), ((i.val + 1 : ℕ) : ℝ)) + (2 * (n : ℝ) + 1) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
              nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      _ ≤ C₀ + (max c 0) * ((2 * (n : ℝ) + 1) * ((n : ℝ) + 1)) + (2 * (n : ℝ) + 1) := by
            rw [hlin]; linarith
  set c' : ℝ := max c 0
  have hc'_lt : c' < 1 / 2 := max_lt hc (by norm_num)
  have hgap_pos : 0 < 1 - 2 * c' := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((C₀ + 4 + 4) / (1 - 2 * c') + 1)
  have h1 := hsum_step n
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : 0 ≤ (C₀ + 4 + 4) / (1 - 2 * c') := by positivity
    linarith
  have hlin_bd : C₀ + c' * ((2 * (n : ℝ) + 1) * ((n : ℝ) + 1)) + (2 * (n : ℝ) + 1) ≤
      2 * c' * (n : ℝ) ^ 2 + (C₀ + 8) * (n : ℝ) := by
    have hc'0 : 0 ≤ c' := le_max_right c 0
    nlinarith
  have hquad : (1 - 2 * c') * (n : ℝ) ^ 2 ≤ (C₀ + 8) * (n : ℝ) := by linarith
  have hdiv : (1 - 2 * c') * (n : ℝ) ≤ C₀ + 8 := by nlinarith
  have hcontra : C₀ + 8 < (1 - 2 * c') * (n : ℝ) := by
    have hmul := (div_lt_iff₀ hgap_pos).mp (by linarith : (C₀ + 4 + 4) / (1 - 2 * c') < (n : ℝ))
    linarith
  linarith

/-- **Theorem 5.2 (Impossibility of $o(j)$, `thm:PlanarPrioritzedLB`)**: no function
`β : ℕ → ℕ` with `β(j) = o(j)` can bound the prioritized bit-label size of an exact distance
labeling scheme for unweighted connected topologically planar graphs. -/
theorem thm_planar_prioritized_lb_not_little_o (β : ℕ → ℕ)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ j : ℕ, N₀ ≤ j → (β j : ℝ) ≤ ε * (j : ℝ)) :
    ¬ ∃ dec : List Bool → List Bool → ℝ,
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (hconn : G.Connected),
        G.IsTopologicallyPlanar →
        ∀ π : Fin (Fintype.card V) ≃ V,
        let _ := simpleGraphMetricSpace G hconn
        ∃ lab : V → List Bool,
          BitLabeling.IsExact ⟨dec, lab⟩ ∧
          BitLabeling.HasPrioritizedSize ⟨dec, lab⟩ π β := by
  rintro ⟨dec, hscheme⟩
  obtain ⟨N₀, hN₀⟩ := hsmall (1 / 4) (by norm_num)
  obtain ⟨j, hjN, hgt⟩ := thm_planar_prioritized_lb dec β hscheme (1 / 4) (by norm_num) N₀
  linarith [hN₀ j hjN]

end Papers.arxiv_1907_06857

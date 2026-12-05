module

public import Papers.arxiv_1911_05998.CycleLengths

/-!
# Claim 5, Periodicity, and the Non-Adjacent `y_i, y_j` Case (`arXiv:1911.05998`)

Formalization of Section 4 (`main.tex`, lines 600–693) of Samvel Kh. Darbinyan, *Cycles of many
lengths in digraphs with Meyniel-like condition* (`arXiv:1911.05998`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. **Equation (23)** (`missing_cycle_length_eq23`): `x → x_i ↔ ¬ (x_{i+r-2} → x)`.
2. **Gap-cut decomposition** (`HasGapCuts`, `gapCutLen`, `gapSecondLen`, `blockLen`,
   `gapCutVertexIdx`) and arc-reversal duality (`hasGapCuts_reverse`, `gapCutLen_reverse`,
   `gapSecondLen_reverse`, `blockLen_reverse`).
3. **Claim 5** (`theoremD_claim5`): `|C[y_i, y_j]| = r` (`i ≠ j`) forces matching gap blocks.
4. **Intervals `I_l`, `(24)–(27)`, and non-adjacent `y_i, y_j` case**:
   `exists_isDirectedCycle_of_interval`, `periodicity_of_max_first_half`,
   `periodicity_primal_or_reverse`, `nonadj_pair_case_of_max_first_half`,
   `nonadj_pair_case_completeBipartite`, `nonadj_pair_case_of_unitInterval`.

## Main declarations

`missing_cycle_length_eq23`, `HasGapCuts`, `hasGapCuts_of_unitInterval`, `gapCutLen`,
`gapSecondLen`, `blockLen`, `gapCutVertexIdx`, `hasGapCuts_reverse`, `gapCutLen_reverse`,
`gapSecondLen_reverse`, `blockLen_reverse`, `cyclicDist_nonAdj_eq_sum_blockLen`,
`cycleSubpath_nonAdj_length`, `sum_blockLen_full`, `theoremD_claim5`, `intervalLeft`,
`intervalRight`, `exists_isDirectedCycle_of_interval`, `periodicity_of_max_first_half`,
`periodicity_primal_or_reverse`, `nonadj_pair_case_of_max_first_half`,
`nonadj_pair_case_completeBipartite`, `nonadj_pair_case_of_unitInterval`.
-/

public section

namespace Papers.arxiv_1911_05998

open Digraph Finset Function Relation

variable {V : Type*}

private lemma list_getElem_eq {α : Type*} {l : List α} {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by subst h; rfl
private lemma list_getElem_congr {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂) {i : ℕ}
    (h1 : i < l₁.length) (h2 : i < l₂.length) : l₁[i]'h1 = l₂[i]'h2 := by subst h; rfl
private lemma list_getElem_mod_lt {α : Type*} {l : List α} {i : ℕ} (hi : i < l.length) :
    l[i % l.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi)) = l[i]'hi :=
  list_getElem_eq _ hi (Nat.mod_eq_of_lt hi)
private lemma cycleSubpath_getElem {C : List V} (hne : C ≠ []) (a b t : ℕ)
    (ht : t < (cycleSubpath C hne a b).length) :
    (cycleSubpath C hne a b)[t]'ht = cycleGet C hne (a + t) := by
  rw [list_getElem_congr (cycleSubpath_eq_map_range C hne a b) ht
    (by rwa [← cycleSubpath_eq_map_range]), List.getElem_map, List.getElem_range]
private lemma cyclicDist_lt_sub {m a c : ℕ} (hm : 0 < m) (ha : a ≤ c) (hc : c < m) :
    cyclicDist m a c = c - a := by
  simpa [show a + (c - a) = c by omega] using cyclicDist_add_self hm a (c - a) (by omega)
private lemma cyclicDist_wrap {m a c : ℕ} (hm : 0 < m) (hc : c < m) (hca : c < a) (ha : a < m) :
    cyclicDist m a c = c + m - a := by
  rw [← cyclicDist_mod_right, show c % m = (a + (c + m - a)) % m by
    rw [show a + (c + m - a) = c + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hc],
    cyclicDist_mod_right, cyclicDist_add_self hm a _ (by omega)]
private lemma add_sub_mod_cancel {m : ℕ} (hm : 0 < m) (a u : ℕ) :
    (u + a + (m - a % m)) % m = u % m := by
  have := Nat.mod_lt a hm; have := Nat.div_add_mod a m
  rw [show u + a + (m - a % m) = u + m * (a / m + 1) by rw [Nat.mul_add, Nat.mul_one]; omega,
    Nat.add_mul_mod_self_left]
private lemma cancel_add_mod {m a u v : ℕ} (hm : 0 < m) (h : (u + a) % m = (v + a) % m) :
    u % m = v % m := by
  have h1 := congrArg (fun z ↦ (z + (m - a % m)) % m) h
  rwa [Nat.mod_add_mod, Nat.mod_add_mod, add_sub_mod_cancel hm, add_sub_mod_cancel hm] at h1
private lemma add_mod_ne_self {n : ℕ} (hn : 0 < n) (a : ℕ) {q : ℕ} (hq1 : 1 ≤ q) (hqn : q < n) :
    a % n ≠ (a + q) % n := fun hEq ↦ by
  have h1 := cancel_add_mod hn
    (show (q + a) % n = (0 + a) % n by rw [zero_add, Nat.add_comm q]; exact hEq.symm)
  rw [Nat.zero_mod, Nat.mod_eq_of_lt hqn] at h1; omega
private lemma cyclicDist_eq_of_cross_mod {m u₁ v₁ u₂ v₂ : ℕ} (hm : 0 < m)
    (h : (v₁ + u₂) % m = (v₂ + u₁) % m) : cyclicDist m u₁ v₁ = cyclicDist m u₂ v₂ := by
  have hres := cancel_add_mod hm (show (cyclicDist m u₁ v₁ + (u₁ + u₂)) % m =
      (cyclicDist m u₂ v₂ + (u₁ + u₂)) % m by
    rw [show cyclicDist m u₁ v₁ + (u₁ + u₂) = u₁ + cyclicDist m u₁ v₁ + u₂ by omega,
      show cyclicDist m u₂ v₂ + (u₁ + u₂) = u₂ + cyclicDist m u₂ v₂ + u₁ by omega,
      Nat.add_mod (u₁ + _), mod_add_cyclicDist hm, ← Nat.add_mod v₁, h, Nat.add_mod v₂,
      ← mod_add_cyclicDist hm u₂ v₂, ← Nat.add_mod (u₂ + _)])
  rwa [Nat.mod_eq_of_lt (cyclicDist_lt hm _ _), Nat.mod_eq_of_lt (cyclicDist_lt hm _ _)] at hres
private lemma cyclicDist_add_trans {m a b c : ℕ} (hm : 0 < m)
    (h : cyclicDist m a b + cyclicDist m b c < m) :
    cyclicDist m a c = cyclicDist m a b + cyclicDist m b c := by
  rw [← cyclicDist_mod_right, show c % m = (a + (cyclicDist m a b + cyclicDist m b c)) % m by
    rw [← Nat.add_assoc, ← Nat.mod_add_mod (a + _), mod_add_cyclicDist hm, Nat.mod_add_mod,
      mod_add_cyclicDist hm], cyclicDist_mod_right]; exact cyclicDist_add_self hm a _ h
private lemma add_two_mod_two_mul {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (k + 2) % (2 * n) = 2 * ((k / 2 + 1) % n) + k % 2 := by
  have := Nat.div_add_mod (k / 2 + 1) n; have := Nat.mod_lt (k / 2 + 1) hn
  have := Nat.div_add_mod k 2; have := Nat.mod_lt k (by decide : 0 < 2)
  rw [show k + 2 = (2 * ((k / 2 + 1) % n) + k % 2) + 2 * n * ((k / 2 + 1) / n) by
    rw [Nat.mul_assoc]; omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
private lemma sum_fin_cycleGet [DecidableEq V] {C : List V} (hnd : C.Nodup) (hne : C ≠ [])
    (s : ℕ) (g : V → ℕ) :
    (∑ k : Fin C.length, g (cycleGet C hne (k.val + s))) = ∑ w ∈ C.toFinset, g w := by
  have hpos := List.length_pos_iff.mpr hne
  refine Finset.sum_bij (fun k _ ↦ cycleGet C hne (k.val + s))
    (fun _ _ ↦ List.mem_toFinset.mpr (cycleGet_mem C hne _)) (fun a _ b _ hEq ↦ by
      have h1 := cancel_add_mod hpos ((cycleGet_inj_mod hnd hne).mp hEq)
      rwa [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt, ← Fin.ext_iff] at h1)
    (fun w hw ↦ let ⟨t, ht, hE⟩ := List.getElem_of_mem (List.mem_toFinset.mp hw)
      ⟨⟨(t + C.length - s % C.length) % C.length, Nat.mod_lt _ hpos⟩, Finset.mem_univ _, by
        rw [← hE, cycleGet_def]; congr 1; have := Nat.mod_lt s hpos; rw [Nat.mod_add_mod,
          show t + C.length - s % C.length + s = t + s + (C.length - s % C.length) by omega,
          add_sub_mod_cancel hpos, Nat.mod_eq_of_lt ht]⟩) fun _ _ ↦ rfl
private lemma nonAdj_getElem_lt {D : Digraph V} {C : List V} (hne : C ≠ []) {x : V} {i : ℕ}
    (hi : i < (nonAdjCycleIndices D C hne x).length) :
    (nonAdjCycleIndices D C hne x)[i]'hi < C.length :=
  ((mem_nonAdjCycleIndices hne).mp (List.getElem_mem hi)).1
private lemma nonAdj_getElem_na {D : Digraph V} {C : List V} (hne : C ≠ []) {x : V} {i : ℕ}
    (hi : i < (nonAdjCycleIndices D C hne x).length) :
    ¬ D.Adj x (cycleGet C hne ((nonAdjCycleIndices D C hne x)[i]'hi)) ∧
      ¬ D.Adj (cycleGet C hne ((nonAdjCycleIndices D C hne x)[i]'hi)) x :=
  ((mem_nonAdjCycleIndices hne).mp (List.getElem_mem hi)).2
private lemma nonAdj_getElem_ne_mod {D : Digraph V} {C : List V} (hne : C ≠ []) {x : V}
    {i j : ℕ} (hi : i < (nonAdjCycleIndices D C hne x).length)
    (hj : j < (nonAdjCycleIndices D C hne x).length) (hij : i ≠ j) :
    (nonAdjCycleIndices D C hne x)[i]'hi % C.length ≠
      (nonAdjCycleIndices D C hne x)[j]'hj % C.length := by
  rw [Nat.mod_eq_of_lt (nonAdj_getElem_lt hne hi), Nat.mod_eq_of_lt (nonAdj_getElem_lt hne hj)]
  exact fun h ↦ hij ((List.Nodup.getElem_inj_iff (nonAdjCycleIndices_nodup D C hne x)).mp h)

/-! ### Equation (23) (`main.tex` lines 600–605) -/

/-- **Equation (23) (`main.tex` line 603)**: if `C` is a directed cycle, `x ∉ C` has
`d(x, V(C)) = |C|`, and `D` lacks a directed cycle of length `r ∈ [2, |C| - 1]`, then for all
`i : ℕ`, `x → x_i` holds iff `x_{i+r-2} → x` does not hold. -/
theorem missing_cycle_length_eq23 {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C)
    {x : V} (hxC : x ∉ C) (hdegx : D.degreeOn (by classical exact C.toFinset) x = C.length)
    {r : ℕ} (hr2 : 2 ≤ r) (hrm : r ≤ C.length - 1)
    (hno_r : ¬ ∃ C' : List V, D.IsDirectedCycle C' ∧ C'.length = r) (i : ℕ) :
    D.Adj x (cycleGet C hC.ne_nil i) ↔ ¬ D.Adj (cycleGet C hC.ne_nil (i + r - 2)) x := by
  classical
  have hpos := hC.isDirectedPath.length_pos
  have hnb : ∀ k : ℕ, ¬ (D.Adj x (cycleGet C hC.ne_nil k) ∧
      D.Adj (cycleGet C hC.ne_nil (k + r - 2)) x) := fun k ⟨h1, h2⟩ ↦
    let ⟨hC', hl'⟩ := isDirectedCycle_cons_cycleSubpath hC hxC (a := k) (d := r - 1)
      (by omega) (by omega) h1 (by rwa [show k + (r - 1) - 1 = k + r - 2 by omega])
    hno_r ⟨_, hC', by rw [hl']; omega⟩
  let f : Fin C.length → ℕ := fun k ↦ (if D.Adj x (cycleGet C hC.ne_nil k.val) then 1 else 0) +
    (if D.Adj (cycleGet C hC.ne_nil (k.val + r - 2)) x then 1 else 0)
  have hsum : ∑ k : Fin C.length, f k = ∑ _k : Fin C.length, 1 := by
    have ho := sum_fin_cycleGet hC.nodup hC.ne_nil 0 fun w ↦ if D.Adj x w then 1 else 0
    have hi := sum_fin_cycleGet hC.nodup hC.ne_nil (r - 2) fun w ↦ if D.Adj w x then 1 else 0
    simp only [add_zero] at ho; simp only [f, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    simp_rw [show ∀ k : Fin C.length, k.val + r - 2 = k.val + (r - 2) by intro k; omega]
    rw [ho, hi, ← Finset.sum_add_distrib, ← degreeOn_eq_sum D C.toFinset x]; convert hdegx
  have hk := ((Finset.sum_eq_sum_iff_of_le (fun k _ ↦ by
    dsimp [f]; split_ifs with h1 h2
    · exact absurd ⟨h1, h2⟩ (hnb k.val)
    all_goals decide)).mp hsum) ⟨i % C.length, Nat.mod_lt _ hpos⟩ (Finset.mem_univ _)
  have hm : (i % C.length + r - 2) % C.length = (i + r - 2) % C.length := by
    rw [show i % C.length + r - 2 = i % C.length + (r - 2) by omega,
      show i + r - 2 = i + (r - 2) by omega, Nat.mod_add_mod]
  dsimp only [f] at hk; rw [cycleGet_mod, cycleGet_congr hC.ne_nil hm] at hk
  exact ⟨fun h1 h2 ↦ hnb i ⟨h1, h2⟩, fun h2 ↦ by by_contra h1; simp [h1, h2] at hk⟩

/-! ### Gap-Cut Decomposition and Arc-Reversal Duality (`main.tex` lines 607–613) -/

/-- Every maximal adjacent gap path `Q_i = nonAdjGapPath D C hne x i` along `C` admits a
monotone cut index `l_i` separating `O(x, Q_i)` from `I(x, Q_i)`. -/
@[expose] def HasGapCuts (D : Digraph V) (C : List V) (hne : C ≠ []) (x : V) : Prop :=
  ∀ i : ℕ, ∃ l : Fin (nonAdjGapPath D C hne x i).length,
    (∀ j : Fin (nonAdjGapPath D C hne x i).length,
      D.Adj x ((nonAdjGapPath D C hne x i)[j.val]) ↔ j.val ≤ l.val) ∧
    (∀ j : Fin (nonAdjGapPath D C hne x i).length,
      D.Adj ((nonAdjGapPath D C hne x i)[j.val]) x ↔ l.val ≤ j.val)

@[simp, grind =] theorem hasGapCuts_iff {D : Digraph V} {C : List V} {hne : C ≠ []} {x : V} :
    HasGapCuts D C hne x ↔
      ∀ i : ℕ, ∃ l : Fin (nonAdjGapPath D C hne x i).length,
        (∀ j : Fin (nonAdjGapPath D C hne x i).length,
          D.Adj x ((nonAdjGapPath D C hne x i)[j.val]) ↔ j.val ≤ l.val) ∧
        (∀ j : Fin (nonAdjGapPath D C hne x i).length,
          D.Adj ((nonAdjGapPath D C hne x i)[j.val]) x ↔ l.val ≤ j.val) := .rfl

/-- In the unit-interval regime (`|B_k| = 1` for all `k`), `HasGapCuts` holds by `(19)`. -/
theorem hasGapCuts_of_unitInterval [Fintype V] {D : Digraph V} {C : List V}
    {hC : D.IsDirectedCycle C} {h : ℕ} {A_part : Fin h → Finset V}
    {idx_a idx_b : Fin h → ℕ} (hdec : IsAttachmentDecomp D hC h A_part idx_a idx_b)
    (hB1 : ∀ k : Fin h, (cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)).length = 1)
    {k₀ : Fin h} (hk₀ : k₀.val = 0) {x : V} (hx : x ∈ A_part k₀) :
    HasGapCuts D C hC.ne_nil x := fun i ↦ (unit_interval_eq19 hdec hB1 hk₀ hx i).2

/-- First-half block size `f_{2i+1} = |F_{2i+1}|` (`0`-based `l_i`) on `Q_i`. -/
@[expose] noncomputable def gapCutLen (D : Digraph V) (C : List V) (hne : C ≠ []) (x : V)
    (i : ℕ) : ℕ :=
  let _inst := Classical.propDecidable
  if h : HasGapCuts D C hne x then
    (Classical.choose (h (i % (nonAdjCycleIndices D C hne x).length))).val else 0

theorem gapCutLen_lt {D : Digraph V} {C : List V} {hne : C ≠ []} {x : V}
    (hcuts : HasGapCuts D C hne x) (i : ℕ) :
    gapCutLen D C hne x i < (nonAdjGapPath D C hne x i).length := by
  simp only [gapCutLen, hcuts, ↓reduceDIte]
  rw [← nonAdjGapPath_mod D C hne x i]; exact (Classical.choose (hcuts _)).isLt

theorem gapCutLen_spec {D : Digraph V} {C : List V} {hne : C ≠ []} {x : V}
    (hcuts : HasGapCuts D C hne x) (i : ℕ) :
    (∀ j : Fin (nonAdjGapPath D C hne x i).length,
      D.Adj x ((nonAdjGapPath D C hne x i)[j.val]) ↔ j.val ≤ gapCutLen D C hne x i) ∧
    (∀ j : Fin (nonAdjGapPath D C hne x i).length,
      D.Adj ((nonAdjGapPath D C hne x i)[j.val]) x ↔ gapCutLen D C hne x i ≤ j.val) := by
  let k := i % (nonAdjCycleIndices D C hne x).length
  have hm := nonAdjGapPath_mod D C hne x i; have hsp := Classical.choose_spec (hcuts k)
  have hv : gapCutLen D C hne x i = (Classical.choose (hcuts k)).val := by
    simp only [gapCutLen, hcuts, ↓reduceDIte]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;>
  · have hj' : j.val < (nonAdjGapPath D C hne x k).length := by rw [hm]; exact j.isLt
    dsimp only [k] at hv hsp hj'
    first | simpa [list_getElem_congr hm hj' j.isLt, ← hv] using hsp.1 ⟨j.val, hj'⟩
          | simpa [list_getElem_congr hm hj' j.isLt, ← hv] using hsp.2 ⟨j.val, hj'⟩

theorem gapCutLen_eq_of_cut {D : Digraph V} {C : List V} {hne : C ≠ []} {x : V}
    (hcuts : HasGapCuts D C hne x) {i l : ℕ} (hl : l < (nonAdjGapPath D C hne x i).length)
    (h1 : ∀ j : Fin (nonAdjGapPath D C hne x i).length,
      D.Adj x ((nonAdjGapPath D C hne x i)[j.val]) ↔ j.val ≤ l)
    (h2 : ∀ j : Fin (nonAdjGapPath D C hne x i).length,
      D.Adj ((nonAdjGapPath D C hne x i)[j.val]) x ↔ l ≤ j.val) :
    gapCutLen D C hne x i = l :=
  have hsp := gapCutLen_spec hcuts i
  le_antisymm ((hsp.2 ⟨l, hl⟩).mp ((h2 ⟨l, hl⟩).mpr le_rfl))
    ((hsp.1 ⟨l, hl⟩).mp ((h1 ⟨l, hl⟩).mpr le_rfl))

theorem gapCutLen_mod (D : Digraph V) (C : List V) (hne : C ≠ []) (x : V) (i : ℕ) :
    gapCutLen D C hne x (i % (nonAdjCycleIndices D C hne x).length) = gapCutLen D C hne x i := by
  by_cases hcuts : HasGapCuts D C hne x
  · let k := i % (nonAdjCycleIndices D C hne x).length
    have hm := nonAdjGapPath_mod D C hne x i; have hsp := gapCutLen_spec hcuts k
    refine (gapCutLen_eq_of_cut hcuts (by rw [← hm]; exact gapCutLen_lt hcuts _)
      (fun j ↦ ?_) (fun j ↦ ?_)).symm <;>
    · have hj' : j.val < (nonAdjGapPath D C hne x k).length := by rw [hm]; exact j.isLt
      rw [list_getElem_congr hm.symm j.isLt hj']
      first | exact hsp.1 ⟨j.val, hj'⟩ | exact hsp.2 ⟨j.val, hj'⟩
  · simp only [gapCutLen, hcuts, ↓reduceDIte]

/-- Second-half block size `f_{2i+2} = |F_{2i+2}|` on `nonAdjGapPath D C hne x i`. -/
@[expose] noncomputable def gapSecondLen (D : Digraph V) (C : List V) (hne : C ≠ []) (x : V)
    (i : ℕ) : ℕ := (nonAdjGapPath D C hne x i).length - 1 - gapCutLen D C hne x i

theorem gapSecondLen_mod (D : Digraph V) (C : List V) (hne : C ≠ []) (x : V) (i : ℕ) :
    gapSecondLen D C hne x (i % (nonAdjCycleIndices D C hne x).length) =
      gapSecondLen D C hne x i := by simp only [gapSecondLen, nonAdjGapPath_mod, gapCutLen_mod]

theorem gapCutLen_add_gapSecondLen {D : Digraph V} {C : List V} {hne : C ≠ []} {x : V}
    (hcuts : HasGapCuts D C hne x) (i : ℕ) :
    gapCutLen D C hne x i + 1 + gapSecondLen D C hne x i =
      (nonAdjGapPath D C hne x i).length := by
  have := gapCutLen_lt hcuts i; rw [gapSecondLen]; omega

/-- Cyclic block size `blockLen D C hne x i` (`0`-based), alternating `gapCutLen (i / 2)` for
even `i` and `gapSecondLen (i / 2)` for odd `i`. -/
@[expose] noncomputable def blockLen (D : Digraph V) (C : List V) (hne : C ≠ []) (x : V)
    (i : ℕ) : ℕ :=
  if i % 2 = 0 then gapCutLen D C hne x (i / 2) else gapSecondLen D C hne x (i / 2)

@[simp] theorem blockLen_two_mul (D : Digraph V) (C : List V) (hne : C ≠ []) (x : V) (i : ℕ) :
    blockLen D C hne x (2 * i) = gapCutLen D C hne x i := by simp [blockLen]

@[simp] theorem blockLen_two_mul_add_one (D : Digraph V) (C : List V) (hne : C ≠ []) (x : V)
    (i : ℕ) : blockLen D C hne x (2 * i + 1) = gapSecondLen D C hne x i := by
  simp [blockLen, show (2 * i + 1) % 2 = 1 by omega, show (2 * i + 1) / 2 = i by omega]

theorem blockLen_mod (D : Digraph V) (C : List V) (hne : C ≠ []) (x : V) (i : ℕ) :
    blockLen D C hne x (i % (2 * (nonAdjCycleIndices D C hne x).length)) =
      blockLen D C hne x i := by
  set n := (nonAdjCycleIndices D C hne x).length; by_cases hn0 : n = 0
  · simp [hn0]
  · rw [blockLen, blockLen, Nat.mod_mod_of_dvd i (dvd_mul_right 2 n),
      Nat.mul_comm 2 n, Nat.mod_mul_left_div_self]
    split_ifs <;> [exact gapCutLen_mod D C hne x _; exact gapSecondLen_mod D C hne x _]

theorem blockLen_add_two_mul_length (D : Digraph V) (C : List V) (hne : C ≠ []) (x : V) (i : ℕ) :
    blockLen D C hne x (i + 2 * (nonAdjCycleIndices D C hne x).length) =
      blockLen D C hne x i := by rw [← blockLen_mod, Nat.add_mod_right, blockLen_mod]

/-- Cyclic index along `C` of the cut vertex `z_{i+1} = Q_i[gapCutLen i]` in `Q_i`. -/
@[expose] noncomputable def gapCutVertexIdx (D : Digraph V) (C : List V) (hne : C ≠ []) (x : V)
    (i : ℕ) : ℕ :=
  (nonAdjCycleIndices D C hne x).getD (i % (nonAdjCycleIndices D C hne x).length) 0 + 1 +
    gapCutLen D C hne x i

theorem gapCutVertexIdx_mod (D : Digraph V) (C : List V) (hne : C ≠ []) (x : V) (i : ℕ) :
    gapCutVertexIdx D C hne x (i % (nonAdjCycleIndices D C hne x).length) =
      gapCutVertexIdx D C hne x i := by simp only [gapCutVertexIdx, gapCutLen_mod, Nat.mod_mod]

private lemma gapCutVertexIdx_eq {D : Digraph V} {C : List V} (hne : C ≠ []) {x : V}
    (hts : nonAdjCycleIndices D C hne x ≠ []) (i : ℕ) :
    gapCutVertexIdx D C hne x i = (nonAdjCycleIndices D C hne x)[i %
      (nonAdjCycleIndices D C hne x).length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hts)) + 1 +
      gapCutLen D C hne x i := by
  simp only [gapCutVertexIdx, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (Nat.mod_lt _ (List.length_pos_iff.mpr hts)), Option.getD_some]

private lemma nonAdjGapPath_getElem {D : Digraph V} {C : List V} (hne : C ≠ []) {x : V}
    (hts : nonAdjCycleIndices D C hne x ≠ []) (i t : ℕ)
    (ht : t < (nonAdjGapPath D C hne x i).length) :
    (nonAdjGapPath D C hne x i)[t]'ht = cycleGet C hne ((nonAdjCycleIndices D C hne x)[i %
      (nonAdjCycleIndices D C hne x).length]'(Nat.mod_lt _ (List.length_pos_iff.mpr hts)) +
      1 + t) := by
  have hEq := nonAdjGapPath_eq_cycleSubpath hne hts i
  rw [list_getElem_congr hEq ht (hEq ▸ ht), cycleSubpath_getElem]

theorem cycleGet_gapCutVertexIdx {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C)
    {x : V} (hts : nonAdjCycleIndices D C hC.ne_nil x ≠ [])
    (hcuts : HasGapCuts D C hC.ne_nil x) (i : ℕ) :
    cycleGet C hC.ne_nil (gapCutVertexIdx D C hC.ne_nil x i) =
      (nonAdjGapPath D C hC.ne_nil x i)[gapCutLen D C hC.ne_nil x i]'(gapCutLen_lt hcuts i) := by
  rw [nonAdjGapPath_getElem hC.ne_nil hts i _ (gapCutLen_lt hcuts i),
    gapCutVertexIdx_eq hC.ne_nil hts i]

theorem adj_gapCutVertexIdx {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C)
    {x : V} (hts : nonAdjCycleIndices D C hC.ne_nil x ≠ [])
    (hcuts : HasGapCuts D C hC.ne_nil x) (i : ℕ) :
    D.Adj x (cycleGet C hC.ne_nil (gapCutVertexIdx D C hC.ne_nil x i)) ∧
    D.Adj (cycleGet C hC.ne_nil (gapCutVertexIdx D C hC.ne_nil x i)) x := by
  rw [cycleGet_gapCutVertexIdx hC hts hcuts i]; have hsp := gapCutLen_spec hcuts i
  exact ⟨(hsp.1 ⟨_, gapCutLen_lt hcuts i⟩).mpr le_rfl,
    (hsp.2 ⟨_, gapCutLen_lt hcuts i⟩).mpr le_rfl⟩

/-! ### Arc-Reversal Duality for Gap Cuts (`D.reverse`, `C.reverse`) -/

private lemma eq_of_pairwise_lt_mem_iff : ∀ {l₁ l₂ : List ℕ},
    l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → (∀ a : ℕ, a ∈ l₁ ↔ a ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).mpr List.mem_cons_self) List.not_mem_nil
  | a :: _, [], _, _, h => absurd ((h a).mp List.mem_cons_self) List.not_mem_nil
  | a :: _, b :: _, hp₁, hp₂, h => by
    rw [List.pairwise_cons] at hp₁ hp₂
    have hab : a = b := (List.mem_cons.mp ((h a).mp List.mem_cons_self)).elim id fun ha ↦
      (List.mem_cons.mp ((h b).mpr List.mem_cons_self)).elim Eq.symm fun hb ↦
        by have := hp₂.1 a ha; have := hp₁.1 b hb; omega
    subst hab; exact congrArg (a :: ·) (eq_of_pairwise_lt_mem_iff hp₁.2 hp₂.2 fun w ↦
      ⟨fun hw ↦ (List.mem_cons.mp ((h w).mp (List.mem_cons_of_mem _ hw))).resolve_left
        fun hEq ↦ absurd (hEq ▸ hp₁.1 w hw) (Nat.lt_irrefl _),
       fun hw ↦ (List.mem_cons.mp ((h w).mpr (List.mem_cons_of_mem _ hw))).resolve_left
        fun hEq ↦ absurd (hEq ▸ hp₂.1 w hw) (Nat.lt_irrefl _)⟩)

theorem nonAdjCycleIndices_reverse (D : Digraph V) (C : List V) (hne : C ≠ []) (x : V) :
    nonAdjCycleIndices D.reverse C.reverse (List.reverse_ne_nil_iff.mpr hne) x =
      ((nonAdjCycleIndices D C hne x).map (fun t ↦ C.length - 1 - t)).reverse := by
  have hp₂ : (((nonAdjCycleIndices D C hne x).map (fun t ↦ C.length - 1 - t)).reverse).Pairwise
      (· < ·) := by
    rw [List.pairwise_iff_getElem]; intro i j hi hj hij
    simp only [List.length_reverse, List.length_map, List.getElem_reverse,
      List.getElem_map] at hi hj ⊢
    have hi' : (nonAdjCycleIndices D C hne x).length - 1 - i <
        (nonAdjCycleIndices D C hne x).length := by omega
    have h1 := nonAdj_getElem_lt hne hi'; have hlt := @nonAdjCycleIndices_mono V D C hne x
      ⟨_, (by omega : (nonAdjCycleIndices D C hne x).length - 1 - j < _)⟩ ⟨_, hi'⟩
      (by simp; omega)
    dsimp only at hlt; omega
  refine eq_of_pairwise_lt_mem_iff (nonAdjCycleIndices_pairwise_lt D.reverse C.reverse _ x) hp₂
    fun s ↦ ?_
  simp only [mem_nonAdjCycleIndices, List.length_reverse, List.mem_reverse, List.mem_map]
  refine ⟨fun ⟨hs, h1, h2⟩ ↦ ?_, fun ⟨t, ⟨ht, h1, h2⟩, hEq⟩ ↦ ?_⟩
  · rw [Digraph.reverse_adj, cycleGet_reverse_eq hne, Nat.mod_eq_of_lt hs] at h1 h2
    exact ⟨C.length - 1 - s, ⟨by omega, h2, h1⟩, by omega⟩
  · subst hEq; refine ⟨by omega, ?_, ?_⟩ <;> rwa [Digraph.reverse_adj, cycleGet_reverse_eq hne,
      Nat.mod_eq_of_lt (by omega : C.length - 1 - t < C.length),
      show C.length - 1 - (C.length - 1 - t) = t by omega]

theorem nonAdjCycleIndices_reverse_length (D : Digraph V) (C : List V) (hne : C ≠ []) (x : V) :
    (nonAdjCycleIndices D.reverse C.reverse (List.reverse_ne_nil_iff.mpr hne) x).length =
      (nonAdjCycleIndices D C hne x).length := by
  rw [nonAdjCycleIndices_reverse, List.length_reverse, List.length_map]

theorem nonAdjCycleIndices_reverse_getElem (D : Digraph V) (C : List V) (hne : C ≠ []) (x : V)
    {i : ℕ} (hi : i < (nonAdjCycleIndices D.reverse C.reverse
      (List.reverse_ne_nil_iff.mpr hne) x).length) :
    (nonAdjCycleIndices D.reverse C.reverse (List.reverse_ne_nil_iff.mpr hne) x)[i]'hi =
      C.length - 1 - (nonAdjCycleIndices D C hne x)[(nonAdjCycleIndices D C hne x).length -
        1 - i]'(by rw [nonAdjCycleIndices_reverse_length D C hne x] at hi; omega) := by
  have hi' := (nonAdjCycleIndices_reverse_length D C hne x) ▸ hi
  rw [list_getElem_congr (nonAdjCycleIndices_reverse D C hne x) hi (by simpa using hi')]
  simp only [List.getElem_reverse, List.getElem_map, List.length_map]

theorem nonAdjGapPath_reverse {D : Digraph V} (hloop : D.IsLoopless) {C : List V}
    (hC : D.IsDirectedCycle C) {x : V} (hts : nonAdjCycleIndices D C hC.ne_nil x ≠ []) (i : ℕ) :
    nonAdjGapPath D.reverse C.reverse (isDirectedCycle_reverse_iff.mpr hC).ne_nil x i =
      (nonAdjGapPath D C hC.ne_nil x ((nonAdjCycleIndices D C hC.ne_nil x).length - 1 -
        (i + 1) % (nonAdjCycleIndices D C hC.ne_nil x).length)).reverse := by
  have _ := hloop; have hpos := hC.isDirectedPath.length_pos
  have hCrev := isDirectedCycle_reverse_iff.mpr hC; let ts := nonAdjCycleIndices D C hC.ne_nil x
  let ts_rev := nonAdjCycleIndices D.reverse C.reverse hCrev.ne_nil x; let n := ts.length
  have hn : 0 < n := List.length_pos_iff.mpr hts
  have hrl : ts_rev.length = n := nonAdjCycleIndices_reverse_length D C hC.ne_nil x
  have hrev_ne : ts_rev ≠ [] := List.ne_nil_of_length_pos (by rw [hrl]; exact hn)
  let j := n - 1 - (i + 1) % n; have hj_lt : j < n := by dsimp [j]; omega
  have hj1_eq : (j + 1) % n = n - 1 - i % n := by
    have := Nat.mod_lt i hn; dsimp [j]; rw [Nat.add_mod i 1 n]
    by_cases hn1 : n = 1
    · rw [hn1]; simp
    · rw [Nat.mod_eq_of_lt (by omega : 1 < n)]
      by_cases hw : i % n + 1 < n
      · rw [Nat.mod_eq_of_lt hw, show n - 1 - (i % n + 1) + 1 = n - 1 - i % n by omega,
          Nat.mod_eq_of_lt (by omega)]
      · rw [show i % n + 1 = n by omega, Nat.mod_self, show n - 1 - 0 + 1 = n by omega,
          Nat.mod_self]; omega
  let a := ts[j]'hj_lt; let b := ts[(j + 1) % n]'(Nat.mod_lt _ hn)
  let a' := ts_rev[i % ts_rev.length]'(Nat.mod_lt _ (by rw [hrl]; exact hn))
  let b' := ts_rev[(i + 1) % ts_rev.length]'(Nat.mod_lt _ (by rw [hrl]; exact hn))
  have ha_lt : a < C.length := nonAdj_getElem_lt hC.ne_nil hj_lt
  have hb_lt : b < C.length := nonAdj_getElem_lt hC.ne_nil (Nat.mod_lt (j + 1) hn)
  have hrev_get : ∀ {m k : ℕ} (hm : m < ts_rev.length) (hk : k < n), n - 1 - m = k →
      ts_rev[m]'hm = C.length - 1 - ts[k]'hk := fun hm hk hE ↦
    (nonAdjCycleIndices_reverse_getElem D C hC.ne_nil x hm).trans (congrArg (C.length - 1 - ·)
      (list_getElem_eq (by rw [hrl] at hm; dsimp [n, ts] at hm ⊢; omega) hk
        (by dsimp [n, ts] at hE; exact hE)))
  have ha'_eq : a' = C.length - 1 - b := hrev_get _ _ (by rw [hrl, hj1_eq])
  have hb'_eq : b' = C.length - 1 - a := hrev_get _ _ (by rw [hrl])
  rw [nonAdjGapPath_eq_cycleSubpath hCrev.ne_nil hrev_ne i,
    nonAdjGapPath_eq_cycleSubpath hC.ne_nil hts j, list_getElem_mod_lt hj_lt, List.length_reverse]
  change cycleSubpath C.reverse hCrev.ne_nil (a' + 1) (b' + C.length - 1) =
    (cycleSubpath C hC.ne_nil (a + 1) (b + C.length - 1)).reverse
  have hcd_eq : cyclicDist C.length (a' + 1) (b' + C.length - 1) =
      cyclicDist C.length (a + 1) (b + C.length - 1) := cyclicDist_eq_of_cross_mod hpos (by
    rw [ha'_eq, hb'_eq, show C.length - 1 - a + C.length - 1 + (a + 1) =
      b + C.length - 1 + (C.length - 1 - b + 1) by omega])
  have hL := cycleSubpath_length_cyclicDist hC.ne_nil (a + 1) (b + C.length - 1)
  refine List.ext_getElem (by
    simp only [cycleSubpath_length_cyclicDist, List.length_reverse, hcd_eq]) fun t ht1 ht2 ↦ ?_
  rw [List.getElem_reverse, cycleSubpath_getElem, cycleSubpath_getElem,
    cycleGet_reverse_eq hC.ne_nil]; apply cycleGet_congr hC.ne_nil
  have ht_le : t ≤ cyclicDist C.length (a + 1) (b + C.length - 1) := by
    simp only [List.length_reverse] at ht2; omega
  refine cancel_add_mod hpos (Eq.trans (by
    have := Nat.mod_lt (a' + 1 + t) hpos; have := Nat.mod_add_div (a' + 1 + t) C.length
    rw [show C.length - 1 - (a' + 1 + t) % C.length + (a' + 1 + t) =
      (C.length - 1) + C.length * ((a' + 1 + t) / C.length) by omega, Nat.add_mul_mod_self_left])
    (by rw [show a + 1 + ((cycleSubpath C hC.ne_nil (a + 1) (b + C.length - 1)).length - 1 - t) +
        (a' + 1 + t) = (a + 1 + cyclicDist C.length (a + 1) (b + C.length - 1)) + (a' + 1) by
      omega, Nat.add_mod (a + 1 + _), mod_add_cyclicDist hpos, ← Nat.add_mod (b + C.length - 1),
      ha'_eq, show b + C.length - 1 + (C.length - 1 - b + 1) = C.length - 1 + C.length by omega,
      Nat.add_mod_right]))

private lemma nonAdjGapPath_reverse_cut_aux {D : Digraph V} (hloop : D.IsLoopless) {C : List V}
    (hC : D.IsDirectedCycle C) {x : V} (hts : nonAdjCycleIndices D C hC.ne_nil x ≠ [])
    (hcuts : HasGapCuts D C hC.ne_nil x) (i : ℕ) :
    let j := (nonAdjCycleIndices D C hC.ne_nil x).length - 1 -
      (i + 1) % (nonAdjCycleIndices D C hC.ne_nil x).length
    let Q := nonAdjGapPath D C hC.ne_nil x j
    let Qrev := nonAdjGapPath D.reverse C.reverse (isDirectedCycle_reverse_iff.mpr hC).ne_nil x i
    let l' := Q.length - 1 - gapCutLen D C hC.ne_nil x j
    Qrev.length = Q.length ∧ l' < Qrev.length ∧
      (∀ t : Fin Qrev.length, D.reverse.Adj x Qrev[t.val] ↔ t.val ≤ l') ∧
      (∀ t : Fin Qrev.length, D.reverse.Adj Qrev[t.val] x ↔ l' ≤ t.val) := by
  intro j Q Qrev l'; have hrev : Qrev = Q.reverse := nonAdjGapPath_reverse hloop hC hts i
  have hlen : Qrev.length = Q.length := by rw [hrev, List.length_reverse]
  have hsp := gapCutLen_spec hcuts j; have hl_lt := gapCutLen_lt hcuts j
  refine ⟨hlen, by rw [hlen]; dsimp only [l', Q]; omega, fun t ↦ ?_, fun t ↦ ?_⟩ <;>
  · have ht : t.val < (nonAdjGapPath D C hC.ne_nil x j).length := hlen ▸ t.isLt
    have hidx : (nonAdjGapPath D C hC.ne_nil x j).length - 1 - t.val <
        (nonAdjGapPath D C hC.ne_nil x j).length := by omega
    rw [Digraph.reverse_adj, list_getElem_congr hrev t.isLt
      (by rw [List.length_reverse, ← hlen]; exact t.isLt), List.getElem_reverse]; dsimp only [Q]
    first | rw [hsp.2 ⟨_, hidx⟩]; dsimp only [l', Q]; omega
          | rw [hsp.1 ⟨_, hidx⟩]; dsimp only [l', Q]; omega

theorem hasGapCuts_reverse {D : Digraph V} (hloop : D.IsLoopless) {C : List V}
    (hC : D.IsDirectedCycle C) {x : V} (hts : nonAdjCycleIndices D C hC.ne_nil x ≠ [])
    (hcuts : HasGapCuts D C hC.ne_nil x) :
    HasGapCuts D.reverse C.reverse (isDirectedCycle_reverse_iff.mpr hC).ne_nil x := fun i ↦
  let ⟨_, hl', h1, h2⟩ := nonAdjGapPath_reverse_cut_aux hloop hC hts hcuts i; ⟨⟨_, hl'⟩, h1, h2⟩

theorem gapCutLen_reverse {D : Digraph V} (hloop : D.IsLoopless) {C : List V}
    (hC : D.IsDirectedCycle C) {x : V} (hts : nonAdjCycleIndices D C hC.ne_nil x ≠ [])
    (hcuts : HasGapCuts D C hC.ne_nil x) (i : ℕ) :
    gapCutLen D.reverse C.reverse (isDirectedCycle_reverse_iff.mpr hC).ne_nil x i =
      gapSecondLen D C hC.ne_nil x ((nonAdjCycleIndices D C hC.ne_nil x).length - 1 -
        (i + 1) % (nonAdjCycleIndices D C hC.ne_nil x).length) :=
  let ⟨_, hl', h1, h2⟩ := nonAdjGapPath_reverse_cut_aux hloop hC hts hcuts i
  gapCutLen_eq_of_cut (hasGapCuts_reverse hloop hC hts hcuts) hl' h1 h2

theorem gapSecondLen_reverse {D : Digraph V} (hloop : D.IsLoopless) {C : List V}
    (hC : D.IsDirectedCycle C) {x : V} (hts : nonAdjCycleIndices D C hC.ne_nil x ≠ [])
    (hcuts : HasGapCuts D C hC.ne_nil x) (i : ℕ) :
    gapSecondLen D.reverse C.reverse (isDirectedCycle_reverse_iff.mpr hC).ne_nil x i =
      gapCutLen D C hC.ne_nil x ((nonAdjCycleIndices D C hC.ne_nil x).length - 1 -
        (i + 1) % (nonAdjCycleIndices D C hC.ne_nil x).length) := by
  have := gapCutLen_lt hcuts ((nonAdjCycleIndices D C hC.ne_nil x).length - 1 -
    (i + 1) % (nonAdjCycleIndices D C hC.ne_nil x).length)
  rw [gapSecondLen, nonAdjGapPath_reverse hloop hC hts i, List.length_reverse,
    gapCutLen_reverse hloop hC hts hcuts i, gapSecondLen]; omega

theorem blockLen_reverse {D : Digraph V} (hloop : D.IsLoopless) {C : List V}
    (hC : D.IsDirectedCycle C) {x : V} (hts : nonAdjCycleIndices D C hC.ne_nil x ≠ [])
    (hcuts : HasGapCuts D C hC.ne_nil x) (k : ℕ) :
    blockLen D.reverse C.reverse (isDirectedCycle_reverse_iff.mpr hC).ne_nil x k =
      blockLen D C hC.ne_nil x (2 * (nonAdjCycleIndices D C hC.ne_nil x).length - 1 -
        (k + 2) % (2 * (nonAdjCycleIndices D C hC.ne_nil x).length)) := by
  set n := (nonAdjCycleIndices D C hC.ne_nil x).length
  have hn : 0 < n := List.length_pos_iff.mpr hts
  have hmod := add_two_mod_two_mul hn k; have hlt := Nat.mod_lt (k / 2 + 1) hn
  rw [blockLen, blockLen]; split_ifs with hk2 hpar <;> try omega
  · rw [show (2 * n - 1 - (k + 2) % (2 * n)) / 2 = n - 1 - (k / 2 + 1) % n by omega]
    exact gapCutLen_reverse hloop hC hts hcuts (k / 2)
  · rw [show (2 * n - 1 - (k + 2) % (2 * n)) / 2 = n - 1 - (k / 2 + 1) % n by omega]
    exact gapSecondLen_reverse hloop hC hts hcuts (k / 2)

/-! ### Subpath Lengths from Block Sizes and Claim 5 (`main.tex` lines 615–635) -/

private lemma nonAdjCycleIndices_step_dist {D : Digraph V} (hloop : D.IsLoopless) {C : List V}
    (hC : D.IsDirectedCycle C) (hmax : ∀ C', D.IsDirectedCycle C' → C'.length ≤ C.length)
    {x : V} (hxC : x ∉ C) (hdegx : D.degreeOn (by classical exact C.toFinset) x = C.length)
    (hts2 : 2 ≤ (nonAdjCycleIndices D C hC.ne_nil x).length) (hcuts : HasGapCuts D C hC.ne_nil x)
    (i : ℕ) : let ts := nonAdjCycleIndices D C hC.ne_nil x
    2 ≤ cyclicDist C.length
        (ts[i % ts.length]'(Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) hts2)))
        (ts[(i + 1) % ts.length]'(Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) hts2))) ∧
      cyclicDist C.length
          (ts[i % ts.length]'(Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) hts2)))
          (ts[(i + 1) % ts.length]'(Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) hts2))) =
        blockLen D C hC.ne_nil x (2 * i) + blockLen D C hC.ne_nil x (2 * i + 1) + 2 := by
  have h := congrArg List.length
    (nonAdjGapPath_eq_cycleOpenBetween hloop hC hmax hxC hdegx hts2 i)
  rw [cycleOpenBetween_length_cyclicDist hC.ne_nil, ← gapCutLen_add_gapSecondLen hcuts i,
    ← blockLen_two_mul, ← blockLen_two_mul_add_one] at h; exact ⟨by omega, by omega⟩

private lemma cyclicDist_nonAdj_succ_split {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C)
    {x : V} (hn : 0 < (nonAdjCycleIndices D C hC.ne_nil x).length) (k : ℕ) {q : ℕ}
    (hq1 : 1 ≤ q) (hqn : q + 1 < (nonAdjCycleIndices D C hC.ne_nil x).length) :
    let ts := nonAdjCycleIndices D C hC.ne_nil x
    cyclicDist C.length (ts[k % ts.length]'(Nat.mod_lt _ hn))
        (ts[(k + q) % ts.length]'(Nat.mod_lt _ hn)) +
      cyclicDist C.length (ts[(k + q) % ts.length]'(Nat.mod_lt _ hn))
        (ts[(k + q + 1) % ts.length]'(Nat.mod_lt _ hn)) =
      cyclicDist C.length (ts[k % ts.length]'(Nat.mod_lt _ hn))
        (ts[(k + q + 1) % ts.length]'(Nat.mod_lt _ hn)) := by
  intro ts; have hpos := hC.isDirectedPath.length_pos
  let ai := k % ts.length; let bi := (k + q) % ts.length; let ci := (k + q + 1) % ts.length
  have hai : ai < ts.length := Nat.mod_lt _ hn; have hbi : bi < ts.length := Nat.mod_lt _ hn
  have hci : ci < ts.length := Nat.mod_lt _ hn
  have ha_lt : ts[ai]'hai < C.length := nonAdj_getElem_lt hC.ne_nil hai
  have hb_lt : ts[bi]'hbi < C.length := nonAdj_getElem_lt hC.ne_nil hbi
  have hc_lt : ts[ci]'hci < C.length := nonAdj_getElem_lt hC.ne_nil hci
  have h_ac : ai ≠ ci := add_mod_ne_self hn k (by omega) hqn
  have h_ab : ai ≠ bi := add_mod_ne_self hn k hq1 (by omega)
  have hmono : ∀ {i j} (hi : i < ts.length) (hj : j < ts.length), i < j → ts[i]'hi < ts[j]'hj :=
    fun hi hj hij ↦ @nonAdjCycleIndices_mono V D C hC.ne_nil x ⟨_, hi⟩ ⟨_, hj⟩ hij
  change cyclicDist C.length (ts[ai]'hai) (ts[bi]'hbi) +
      cyclicDist C.length (ts[bi]'hbi) (ts[ci]'hci) =
    cyclicDist C.length (ts[ai]'hai) (ts[ci]'hci); by_cases hlast : bi + 1 < ts.length
  · have hcb : ci = bi + 1 := by dsimp [ci, bi]; rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt hlast]
    rcases (by omega : ai < bi ∨ ci < ai) with hab | hca
    · have ht1 := hmono hai hbi hab; have ht2 := hmono hbi hci (by omega)
      rw [cyclicDist_lt_sub hpos ht1.le hb_lt, cyclicDist_lt_sub hpos ht2.le hc_lt,
        cyclicDist_lt_sub hpos (ht1.trans ht2).le hc_lt]; omega
    · have ht1 := hmono hci hai hca; have ht2 := hmono hbi hci (by omega)
      rw [cyclicDist_wrap hpos hb_lt (ht2.trans ht1) ha_lt,
        cyclicDist_lt_sub hpos ht2.le hc_lt, cyclicDist_wrap hpos hc_lt ht1 ha_lt]; omega
  · have hc0 : ci = 0 := by
      dsimp [ci]; rw [← Nat.mod_add_mod, show bi + 1 = ts.length by omega, Nat.mod_self]
    have ht1 := hmono hci hai (hc0 ▸ Nat.pos_of_ne_zero fun h ↦ h_ac (h.trans hc0.symm))
    have ht2 := hmono hai hbi (by omega)
    rw [cyclicDist_lt_sub hpos ht2.le hb_lt, cyclicDist_wrap hpos hc_lt (ht1.trans ht2) hb_lt,
      cyclicDist_wrap hpos hc_lt ht1 ha_lt]; omega

theorem cyclicDist_nonAdj_eq_sum_blockLen {D : Digraph V} (hloop : D.IsLoopless) {C : List V}
    (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    {x : V} (hxC : x ∉ C) (hdegx : D.degreeOn (by classical exact C.toFinset) x = C.length)
    (hts2 : 2 ≤ (nonAdjCycleIndices D C hC.ne_nil x).length)
    (hcuts : HasGapCuts D C hC.ne_nil x) (k : ℕ) {q : ℕ}
    (hq : q < (nonAdjCycleIndices D C hC.ne_nil x).length) :
    cyclicDist C.length
      ((nonAdjCycleIndices D C hC.ne_nil x)[k % (nonAdjCycleIndices D C hC.ne_nil x).length]'(
        Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) hts2)))
      ((nonAdjCycleIndices D C hC.ne_nil x)[(k + q) %
        (nonAdjCycleIndices D C hC.ne_nil x).length]'(
          Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) hts2))) =
      ∑ j ∈ Finset.range (2 * q), blockLen D C hC.ne_nil x (2 * k + j) + 2 * q := by
  have hpos := hC.isDirectedPath.length_pos; induction q with
  | zero => simp [(cyclicDist_eq_zero_iff hpos _ _).mpr rfl]
  | succ q ih =>
    have ihq := ih (by omega)
    have hstep := nonAdjCycleIndices_step_dist hloop hC hmax hxC hdegx hts2 hcuts (k + q)
    rw [show 2 * (q + 1) = 2 * q + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
      show 2 * k + 2 * q = 2 * (k + q) by omega,
      show 2 * k + (2 * q + 1) = 2 * (k + q) + 1 by omega, show k + (q + 1) = k + q + 1 by omega]
    by_cases hq0 : q = 0
    · subst hq0; simp only [add_zero, Finset.sum_range_zero, mul_zero] at hstep ⊢
      rw [hstep.2]; omega
    · rw [← cyclicDist_nonAdj_succ_split hC (Nat.lt_of_lt_of_le (by decide) hts2) k
        (Nat.one_le_iff_ne_zero.mpr hq0) hq, ihq, hstep.2]; omega

theorem cycleSubpath_nonAdj_length {D : Digraph V} (hloop : D.IsLoopless) {C : List V}
    (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    {x : V} (hxC : x ∉ C) (hdegx : D.degreeOn (by classical exact C.toFinset) x = C.length)
    (hts2 : 2 ≤ (nonAdjCycleIndices D C hC.ne_nil x).length)
    (hcuts : HasGapCuts D C hC.ne_nil x) (k : ℕ) {q : ℕ}
    (hq : q < (nonAdjCycleIndices D C hC.ne_nil x).length) :
    (cycleSubpath C hC.ne_nil
      ((nonAdjCycleIndices D C hC.ne_nil x)[k % (nonAdjCycleIndices D C hC.ne_nil x).length]'(
        Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) hts2)))
      ((nonAdjCycleIndices D C hC.ne_nil x)[(k + q) %
        (nonAdjCycleIndices D C hC.ne_nil x).length]'(
          Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) hts2)))).length =
      ∑ j ∈ Finset.range (2 * q), blockLen D C hC.ne_nil x (2 * k + j) + 2 * q + 1 := by
  rw [cycleSubpath_length_cyclicDist,
    cyclicDist_nonAdj_eq_sum_blockLen hloop hC hmax hxC hdegx hts2 hcuts k hq]

theorem sum_blockLen_full {D : Digraph V} (hloop : D.IsLoopless) {C : List V}
    (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    {x : V} (hxC : x ∉ C) (hdegx : D.degreeOn (by classical exact C.toFinset) x = C.length)
    (hts2 : 2 ≤ (nonAdjCycleIndices D C hC.ne_nil x).length)
    (hcuts : HasGapCuts D C hC.ne_nil x) (k : ℕ) :
    ∑ j ∈ Finset.range (2 * (nonAdjCycleIndices D C hC.ne_nil x).length),
        blockLen D C hC.ne_nil x (2 * k + j) +
      2 * (nonAdjCycleIndices D C hC.ne_nil x).length = C.length := by
  have hpos := hC.isDirectedPath.length_pos; set ts := nonAdjCycleIndices D C hC.ne_nil x
  have hn : 0 < ts.length := Nat.lt_of_lt_of_le (by decide) hts2
  have hsub := cyclicDist_nonAdj_eq_sum_blockLen hloop hC hmax hxC hdegx hts2 hcuts k
    (q := ts.length - 1) (Nat.sub_lt hn Nat.zero_lt_one)
  have hstep :=
    nonAdjCycleIndices_step_dist hloop hC hmax hxC hdegx hts2 hcuts (k + (ts.length - 1))
  have hsymm := cyclicDist_add_symm hpos (nonAdj_getElem_ne_mod hC.ne_nil (Nat.mod_lt k hn)
    (Nat.mod_lt (k + (ts.length - 1)) hn) (add_mod_ne_self hn k (by omega) (by omega)))
  have hsymm_eq : cyclicDist C.length (ts[(k + (ts.length - 1)) % ts.length]'(Nat.mod_lt _ hn))
      (ts[k % ts.length]'(Nat.mod_lt _ hn)) =
      cyclicDist C.length (ts[(k + (ts.length - 1)) % ts.length]'(Nat.mod_lt _ hn))
        (ts[(k + (ts.length - 1) + 1) % ts.length]'(Nat.mod_lt _ hn)) :=
    congrArg _ (list_getElem_eq (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) (by
      rw [show k + (ts.length - 1) + 1 = k + ts.length by omega, Nat.add_mod_right]))
  rw [hsymm_eq, hstep.2, hsub] at hsymm
  rw [show 2 * ts.length = 2 * (ts.length - 1) + 1 + 1 by omega, Finset.sum_range_succ,
    Finset.sum_range_succ, show 2 * k + (2 * (ts.length - 1) + 1) = 2 * (k + (ts.length - 1)) + 1
      by omega, show 2 * k + 2 * (ts.length - 1) = 2 * (k + (ts.length - 1)) by omega]; omega

private lemma cyclicDist_nonAdj_next_eq {D : Digraph V} (hloop : D.IsLoopless) {C : List V}
    (hC : D.IsDirectedCycle C) (hmax : ∀ C', D.IsDirectedCycle C' → C'.length ≤ C.length)
    {x : V} (hxC : x ∉ C) (hdegx : D.degreeOn (by classical exact C.toFinset) x = C.length)
    (hts2 : 2 ≤ (nonAdjCycleIndices D C hC.ne_nil x).length) (hcuts : HasGapCuts D C hC.ne_nil x)
    (j : Fin (nonAdjCycleIndices D C hC.ne_nil x).length) {δ : ℕ} (hδ1 : 1 ≤ δ)
    (hδm : δ < C.length) (hδ_mem : ((nonAdjCycleIndices D C hC.ne_nil x)[j.val] + δ) %
      C.length ∈ nonAdjCycleIndices D C hC.ne_nil x)
    (hδ_min : ∀ d, 1 ≤ d → d < δ → ((nonAdjCycleIndices D C hC.ne_nil x)[j.val] + d) %
      C.length ∉ nonAdjCycleIndices D C hC.ne_nil x) :
    let ts := nonAdjCycleIndices D C hC.ne_nil x
    cyclicDist C.length (ts[j.val])
      (ts[(j.val + 1) % ts.length]'(Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) hts2))) =
      δ := by
  intro ts; have hpos := hC.isDirectedPath.length_pos
  have hts2' : 2 ≤ ts.length := hts2; have hn : 0 < ts.length := by omega
  have hj_mod := list_getElem_mod_lt j.isLt
  let b := ts[(j.val + 1) % ts.length]'(Nat.mod_lt _ hn)
  have hd_ge2 : 2 ≤ cyclicDist C.length ts[j.val] b := by
    have h1 := (nonAdjCycleIndices_step_dist hloop hC hmax hxC hdegx hts2 hcuts j.val).1
    dsimp only [ts, b]; rwa [← hj_mod]
  have hle1 : δ ≤ cyclicDist C.length ts[j.val] b := by
    by_contra hlt; push Not at hlt; refine hδ_min _ (by omega) hlt ?_; dsimp only [b]
    rw [mod_add_cyclicDist hpos, Nat.mod_eq_of_lt (nonAdj_getElem_lt hC.ne_nil (Nat.mod_lt _ hn))]
    exact List.getElem_mem _
  have hle2 : cyclicDist C.length ts[j.val] b ≤ δ := by
    by_contra hlt; push Not at hlt
    have hmg : cycleGet C hC.ne_nil (ts[j.val] + δ) ∈ nonAdjGapPath D C hC.ne_nil x j.val := by
      rw [nonAdjGapPath_eq_cycleOpenBetween hloop hC hmax hxC hdegx hts2 j.val, hj_mod,
        cycleGet_mem_cycleOpenBetween_iff hC.nodup hC.ne_nil, cyclicDist_add_self hpos _ δ hδm]
      exact ⟨hδ1, hlt⟩
    obtain ⟨t, ht, hEq⟩ := List.getElem_of_mem hmg; have hsp := gapCutLen_spec hcuts j.val
    have hadj : D.Adj x (cycleGet C hC.ne_nil (ts[j.val] + δ)) ∨
        D.Adj (cycleGet C hC.ne_nil (ts[j.val] + δ)) x := by
      rw [← hEq]; by_cases htl : t ≤ gapCutLen D C hC.ne_nil x j.val
      exacts [.inl ((hsp.1 ⟨t, ht⟩).mpr htl), .inr ((hsp.2 ⟨t, ht⟩).mpr (by dsimp; omega))]
    have hna := ((mem_nonAdjCycleIndices hC.ne_nil).mp hδ_mem).2; rw [cycleGet_mod] at hna
    exact hadj.elim hna.1 hna.2
  dsimp only [b] at hd_ge2 hle1 hle2; omega

/-- **Theorem D, Claim 5 (`main.tex` lines 615–635)**: if `i ≠ j` in `Fin n` satisfy
`|C[y_i, y_j]| = r` and `D` contains no directed cycle of length `r`, then
`gapCutLen i = gapCutLen j` and `gapSecondLen i = gapSecondLen j`. -/
theorem theoremD_claim5 {D : Digraph V} (hloop : D.IsLoopless) {C : List V}
    (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    {x : V} (hxC : x ∉ C) (hdegx : D.degreeOn (by classical exact C.toFinset) x = C.length)
    (hts2 : 2 ≤ (nonAdjCycleIndices D C hC.ne_nil x).length)
    (hcuts : HasGapCuts D C hC.ne_nil x)
    {r : ℕ} (hno_r : ¬ ∃ C' : List V, D.IsDirectedCycle C' ∧ C'.length = r)
    {i j : Fin (nonAdjCycleIndices D C hC.ne_nil x).length} (hij : i ≠ j)
    (hr_eq : (cycleSubpath C hC.ne_nil
      ((nonAdjCycleIndices D C hC.ne_nil x)[i.val])
      ((nonAdjCycleIndices D C hC.ne_nil x)[j.val])).length = r) :
    gapCutLen D C hC.ne_nil x i.val = gapCutLen D C hC.ne_nil x j.val ∧
      gapSecondLen D C hC.ne_nil x i.val = gapSecondLen D C hC.ne_nil x j.val := by
  have hpos := hC.isDirectedPath.length_pos; let ts := nonAdjCycleIndices D C hC.ne_nil x
  have hts2' : 2 ≤ ts.length := hts2; have hn : 0 < ts.length := by omega
  have hts_ne := List.ne_nil_of_length_pos hn; let a := ts[i.val]; let c := ts[j.val]
  let b := ts[(i.val + 1) % ts.length]'(Nat.mod_lt _ hn)
  have hd_ac0 : cyclicDist C.length a c ≠ 0 := fun hz ↦ nonAdj_getElem_ne_mod hC.ne_nil
    i.isLt j.isLt (Fin.val_ne_of_ne hij) ((cyclicDist_eq_zero_iff hpos a c).mp hz)
  have hd_ac1 : cyclicDist C.length a c ≠ 1 := fun h1 ↦ by
    have hm := mod_add_cyclicDist hpos a c
    rw [h1, Nat.mod_eq_of_lt (nonAdj_getElem_lt hC.ne_nil j.isLt)] at hm
    exact nonAdjCycleIndices_succ_notMem hloop hC hmax hxC hdegx (List.getElem_mem i.isLt)
      (hm ▸ List.getElem_mem j.isLt)
  have hr_sub : r = cyclicDist C.length a c + 1 := hr_eq ▸ cycleSubpath_length_cyclicDist _ a c
  have hrc : r ≤ C.length - 1 := by
    have := cyclicDist_lt hpos a c; by_contra; exact hno_r ⟨C, hC, by omega⟩
  have heq23 := missing_cycle_length_eq23 hC hxC hdegx (by omega) hrc hno_r
  have hsh : ∀ t : ℕ, (a + 2 + t + r - 2) % C.length = (c + 1 + t) % C.length := fun t ↦ by
    rw [show a + 2 + t + r - 2 = (a + cyclicDist C.length a c) + (1 + t) by omega,
      Nat.add_mod (a + _), mod_add_cyclicDist hpos a c, ← Nat.add_mod c,
      show c + (1 + t) = c + 1 + t by omega]
  let li := gapCutLen D C hC.ne_nil x i.val; let si := gapSecondLen D C hC.ne_nil x i.val
  have hQ_len := gapCutLen_add_gapSecondLen hcuts i.val
  have hi_mod := list_getElem_mod_lt i.isLt; have hj_mod := list_getElem_mod_lt j.isLt
  have h_ab_dist : cyclicDist C.length a b = li + si + 2 := by
    have h2 := (nonAdjCycleIndices_step_dist hloop hC hmax hxC hdegx hts2 hcuts i.val).2
    simpa only [li, si, hi_mod, blockLen_two_mul, blockLen_two_mul_add_one] using h2
  have h_ab_lt : li + si + 2 < C.length := h_ab_dist ▸ cyclicDist_lt hpos a b
  have hQi : ∀ t (ht : t < (nonAdjGapPath D C hC.ne_nil x i.val).length),
      (nonAdjGapPath D C hC.ne_nil x i.val)[t]'ht = cycleGet C hC.ne_nil (a + 1 + t) :=
    fun t ht ↦ (nonAdjGapPath_getElem hC.ne_nil hts_ne i.val t ht).trans
      (cycleGet_congr hC.ne_nil (by rw [hi_mod]))
  have hsp_i := gapCutLen_spec hcuts i.val; have hc_na := nonAdj_getElem_na hC.ne_nil j.isLt
  have hb_na := nonAdj_getElem_na hC.ne_nil (Nat.mod_lt (i.val + 1) hn)
  have hout_c : ∀ t ≤ li, D.Adj x (cycleGet C hC.ne_nil (c + 1 + t)) := fun t htl ↦ by
    cases t with
    | zero => simpa using ((proposition1 hloop hC hmax hxC hdegx c).2.2 hc_na).2
    | succ t =>
      have h1t : 1 + t < (nonAdjGapPath D C hC.ne_nil x i.val).length := by omega
      have h23 := (heq23 (a + 2 + t)).mp (by
        rw [show a + 2 + t = a + 1 + (1 + t) by omega, ← hQi (1 + t) h1t]
        exact (hsp_i.1 ⟨1 + t, h1t⟩).mpr (by dsimp; omega))
      rw [cycleGet_congr hC.ne_nil (hsh t)] at h23
      simpa only [Nat.add_assoc] using (proposition1 hloop hC hmax hxC hdegx (c + 1 + t)).1 h23
  have hin_c : ∀ t ≤ si, D.Adj (cycleGet C hC.ne_nil (c + 1 + li + t)) x := fun t hts_le ↦ by
    have hnot_ax : ¬ D.Adj x (cycleGet C hC.ne_nil (a + 2 + li + t)) := by
      by_cases ht_lt : t < si
      · have hidx : li + 1 + t < (nonAdjGapPath D C hC.ne_nil x i.val).length := by omega
        intro h; rw [show a + 2 + li + t = a + 1 + (li + 1 + t) by omega, ← hQi _ hidx] at h
        have hle := (hsp_i.1 ⟨li + 1 + t, hidx⟩).mp h; dsimp at hle; omega
      · rw [cycleGet_congr hC.ne_nil (b := b) (by
          rw [show a + 2 + li + t = a + (li + si + 2) by omega, ← h_ab_dist]
          exact mod_add_cyclicDist hpos a b)]; exact hb_na.1
    have h23 := by_contra fun hnot ↦ hnot_ax ((heq23 (a + 2 + li + t)).mpr hnot)
    rwa [cycleGet_congr hC.ne_nil (b := c + 1 + li + t) (by
      rw [show a + 2 + li + t + r - 2 = a + 2 + (li + t) + r - 2 by omega, hsh (li + t),
        show c + 1 + (li + t) = c + 1 + li + t by omega])] at h23
  have hnext_na : ¬ D.Adj x (cycleGet C hC.ne_nil (c + li + si + 2)) ∧
      ¬ D.Adj (cycleGet C hC.ne_nil (c + li + si + 2)) x := ⟨fun hxw ↦ by
    let u := c + 1 + li + si
    have hlen_u : (cycleSubpath C hC.ne_nil u (u + C.length - 1)).length = C.length := by
      rw [cycleSubpath_length_cyclicDist, show u + C.length - 1 = u + (C.length - 1) by omega,
        cyclicDist_add_self hpos u (C.length - 1) (by omega)]; omega
    exact not_insert_into_cycleSubpath_full hC hmax hxC u ⟨0, by omega⟩
      ⟨by simpa only [cycleSubpath_getElem, add_zero] using hin_c si le_rfl,
       by simpa only [cycleSubpath_getElem, show u + 1 = c + li + si + 2 by omega] using hxw⟩,
    fun hadj ↦ by
      have h23 := (heq23 (a + li + si + 3)).mp (by
        rw [cycleGet_congr hC.ne_nil (b := b + 1) (by
          rw [show a + li + si + 3 = (a + (li + si + 2)) + 1 by omega, Nat.add_mod,
            ← h_ab_dist, mod_add_cyclicDist hpos a b, ← Nat.add_mod b 1])]
        exact ((proposition1 hloop hC hmax hxC hdegx b).2.2 hb_na).2)
      rw [cycleGet_congr hC.ne_nil (b := c + li + si + 2) (by
        rw [show a + li + si + 3 + r - 2 = a + 2 + (li + si + 1) + r - 2 by omega,
          hsh (li + si + 1), show c + 1 + (li + si + 1) = c + li + si + 2 by omega])] at h23
      exact h23 hadj⟩
  have hmem_next : (c + (li + si + 2)) % C.length ∈ ts := (mem_nonAdjCycleIndices hC.ne_nil).mpr
    ⟨Nat.mod_lt _ hpos, by rwa [cycleGet_mod, show c + (li + si + 2) = c + li + si + 2 by omega]⟩
  have h_not_before : ∀ d', 1 ≤ d' → d' < li + si + 2 → (c + d') % C.length ∉ ts :=
    fun d' hd'1 hd'2 hmem ↦ by
      have hna := ((mem_nonAdjCycleIndices hC.ne_nil).mp hmem).2; rw [cycleGet_mod] at hna
      by_cases hle : d' - 1 ≤ li
      · exact hna.1 (by simpa [show c + 1 + (d' - 1) = c + d' by omega] using hout_c _ hle)
      · have h_in := hin_c (d' - 1 - li) (by omega)
        exact hna.2 (by simpa [show c + 1 + li + (d' - 1 - li) = c + d' by omega] using h_in)
  have h_cd := cyclicDist_nonAdj_next_eq hloop hC hmax hxC hdegx hts2 hcuts j
    (by omega : 1 ≤ li + si + 2) h_ab_lt hmem_next h_not_before
  have hQj_len : (nonAdjGapPath D C hC.ne_nil x j.val).length = li + 1 + si := by
    rw [nonAdjGapPath_eq_cycleOpenBetween hloop hC hmax hxC hdegx hts2 j.val,
      cycleOpenBetween_length_cyclicDist hC.ne_nil, hj_mod, h_cd]; omega
  have hQj_li : (nonAdjGapPath D C hC.ne_nil x j.val)[li]'(by omega) =
      cycleGet C hC.ne_nil (c + 1 + li) :=
    (nonAdjGapPath_getElem hC.ne_nil hts_ne j.val li (by omega)).trans
      (cycleGet_congr hC.ne_nil (by rw [hj_mod]))
  have hsp_j := gapCutLen_spec hcuts j.val; have hsum_j := gapCutLen_add_gapSecondLen hcuts j.val
  have hle : li = gapCutLen D C hC.ne_nil x j.val := le_antisymm ((hsp_j.1 ⟨li, by omega⟩).mp
    (hQj_li ▸ hout_c li le_rfl)) ((hsp_j.2 ⟨li, by omega⟩).mp (hQj_li ▸ hin_c 0 (Nat.zero_le _)))
  exact ⟨hle, by omega⟩

/-! ### Intervals `I_l`, Periodicity, and Non-Adjacent `y_i, y_j` (`main.tex` lines 639–693) -/

/-- Left endpoint of the `l`-th interval `I_{l+1}` (`0`-based `l`, origin `k₀` for `y_n`,
`main.tex` line 641). -/
@[expose] noncomputable def intervalLeft (D : Digraph V) (C : List V) (hne : C ≠ []) (x : V)
    (k₀ l : ℕ) : ℕ :=
  if l = 0 then 2
  else ∑ j ∈ Finset.range (2 * l), blockLen D C hne x (2 * k₀ + 1 + j) + 2 * l + 2

/-- Right endpoint of the `l`-th interval `I_{l+1}` (`0`-based `l`, origin `k₀` for `y_n`,
`main.tex` line 641). -/
@[expose] noncomputable def intervalRight (D : Digraph V) (C : List V) (hne : C ≠ []) (x : V)
    (k₀ l : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (2 * (l + 1)), blockLen D C hne x (2 * k₀ + j) + 2 * l + 2

private lemma sum_blockLen_shift1 (D : Digraph V) (C : List V) (hne : C ≠ []) (x : V) (k₀ l : ℕ) :
    blockLen D C hne x (2 * k₀) +
        ∑ j ∈ Finset.range (2 * l), blockLen D C hne x (2 * k₀ + 1 + j) =
      ∑ j ∈ Finset.range (2 * l), blockLen D C hne x (2 * k₀ + j) +
        blockLen D C hne x (2 * k₀ + 2 * l) := by
  have hsh : ∑ j ∈ Finset.range (2 * l), blockLen D C hne x (2 * k₀ + (1 + j)) =
      ∑ j ∈ Finset.range (2 * l), blockLen D C hne x (2 * k₀ + 1 + j) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring_nf
  have hA := Finset.sum_range_add (fun j ↦ blockLen D C hne x (2 * k₀ + j)) 1 (2 * l)
  rw [Finset.sum_range_one, add_zero, hsh, show 1 + 2 * l = 2 * l + 1 by omega] at hA
  exact hA.symm.trans (Finset.sum_range_succ _ (2 * l))

private lemma intervalLeft_add_blockLen (D : Digraph V) (C : List V) (hne : C ≠ []) (x : V)
    (k₀ l : ℕ) (hl : 1 ≤ l) :
    intervalLeft D C hne x k₀ l + blockLen D C hne x (2 * k₀) =
      intervalRight D C hne x k₀ (l - 1) + blockLen D C hne x (2 * k₀ + 2 * l) + 2 := by
  have := sum_blockLen_shift1 D C hne x k₀ l
  simp only [intervalLeft, intervalRight, show l ≠ 0 by omega, ↓reduceIte,
    show l - 1 + 1 = l by omega]; omega

/-- Every integer `k ∈ [intervalLeft k₀ l, intervalRight k₀ l]` (`l < n`) is realized as the
length of a directed cycle in `D` through `x` (`main.tex` lines 640–646). -/
theorem exists_isDirectedCycle_of_interval {D : Digraph V} (hloop : D.IsLoopless) {C : List V}
    (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    {x : V} (hxC : x ∉ C) (hdegx : D.degreeOn (by classical exact C.toFinset) x = C.length)
    (hts2 : 2 ≤ (nonAdjCycleIndices D C hC.ne_nil x).length)
    (hcuts : HasGapCuts D C hC.ne_nil x)
    (k₀ : Fin (nonAdjCycleIndices D C hC.ne_nil x).length)
    {l k : ℕ} (hl : l < (nonAdjCycleIndices D C hC.ne_nil x).length)
    (hk1 : intervalLeft D C hC.ne_nil x k₀.val l ≤ k)
    (hk2 : k ≤ intervalRight D C hC.ne_nil x k₀.val l) :
    ∃ C' : List V, D.IsDirectedCycle C' ∧ C'.length = k := by
  have hpos := hC.isDirectedPath.length_pos; let ts := nonAdjCycleIndices D C hC.ne_nil x
  have hts2' : 2 ≤ ts.length := hts2; have hn : 0 < ts.length := by omega
  have hts_ne := List.ne_nil_of_length_pos hn; have hk0_mod := list_getElem_mod_lt k₀.isLt
  have hfull := sum_blockLen_full hloop hC hmax hxC hdegx hts2 hcuts k₀.val; by_cases hl0 : l = 0
  · subst hl0; have hk1' : 2 ≤ k := by simpa [intervalLeft] using hk1
    let f1 := gapCutLen D C hC.ne_nil x k₀.val
    have hk2' : k ≤ f1 + gapSecondLen D C hC.ne_nil x k₀.val + 2 := by
      simpa [intervalRight, Finset.sum_range_succ] using hk2
    have := gapCutLen_add_gapSecondLen hcuts k₀.val
    have hQ_lt : (nonAdjGapPath D C hC.ne_nil x k₀.val).length < C.length := by
      have hs := hfull; rw [show 2 * ts.length = 2 + (2 * ts.length - 2) by omega,
        Finset.sum_range_add] at hs; simp only [Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, add_zero, blockLen_two_mul, blockLen_two_mul_add_one] at hs; omega
    let start := min f1 ((nonAdjGapPath D C hC.ne_nil x k₀.val).length - (k - 1))
    have hsp := gapCutLen_spec hcuts k₀.val
    have := Nat.min_le_right f1 ((nonAdjGapPath D C hC.ne_nil x k₀.val).length - (k - 1))
    have hend : start + (k - 1) - 1 < (nonAdjGapPath D C hC.ne_nil x k₀.val).length := by
      dsimp [start] at *; omega
    obtain ⟨hC', hlen'⟩ := isDirectedCycle_cons_cycleSubpath hC hxC (a := ts[k₀.val] + 1 + start)
      (d := k - 1) (by omega) (by omega)
      (by have h1 := (hsp.1 ⟨start, by omega⟩).mpr (Nat.min_le_left _ _)
          rwa [nonAdjGapPath_getElem hC.ne_nil hts_ne k₀.val start (by omega), hk0_mod] at h1)
      (by have h1 := (hsp.2 ⟨start + (k - 1) - 1, hend⟩).mpr
            (by dsimp [start]; rw [Nat.min_def]; split_ifs <;> omega)
          rwa [nonAdjGapPath_getElem hC.ne_nil hts_ne k₀.val _ hend, hk0_mod,
            show (nonAdjCycleIndices D C hC.ne_nil x)[k₀.val] + 1 + (start + (k - 1) - 1) =
              ts[k₀.val] + 1 + start + (k - 1) - 1 by dsimp [ts]; omega] at h1)
    exact ⟨_, hC', by rw [hlen']; omega⟩
  · have hl' : l < ts.length := hl; have hk_le_m : k ≤ C.length := hk2.trans (by
      simp only [intervalRight, ← hfull]
      rw [show 2 * ts.length = 2 * (l + 1) + (2 * ts.length - 2 * (l + 1)) by omega,
        Finset.sum_range_add]; omega)
    have hleft_eq : intervalLeft D C hC.ne_nil x k₀.val l =
        ∑ j ∈ Finset.range (2 * l), blockLen D C hC.ne_nil x (2 * k₀.val + 1 + j) + 2 * l + 2 :=
      ite_eq_right_iff.mpr fun h ↦ absurd h hl0
    have hright_eq : intervalRight D C hC.ne_nil x k₀.val l =
        intervalLeft D C hC.ne_nil x k₀.val l + gapCutLen D C hC.ne_nil x k₀.val +
          gapSecondLen D C hC.ne_nil x (k₀.val + l) := by
      have := sum_blockLen_shift1 D C hC.ne_nil x k₀.val l; simp only [intervalRight, hleft_eq,
        show 2 * (l + 1) = 2 * l + 1 + 1 by omega, Finset.sum_range_succ, ← blockLen_two_mul,
        show 2 * k₀.val + (2 * l + 1) = 2 * (k₀.val + l) + 1 by omega,
        ← blockLen_two_mul_add_one, show 2 * (k₀.val + l) = 2 * k₀.val + 2 * l by omega]; omega
    let f1 := gapCutLen D C hC.ne_nil x k₀.val
    let f2l2 := gapSecondLen D C hC.ne_nil x (k₀.val + l)
    let excess := k - intervalLeft D C hC.ne_nil x k₀.val l
    let j_step := min excess f1; let i_step := excess - j_step; have hi_le : i_step ≤ f2l2 := by
      dsimp [i_step, j_step, excess, f1, f2l2] at *; rw [Nat.min_def]; split_ifs <;> omega
    let a0 := ts[k₀.val]; let al := ts[(k₀.val + l) % ts.length]'(Nat.mod_lt _ hn)
    let fl2 := gapCutLen D C hC.ne_nil x (k₀.val + l)
    have := gapCutLen_add_gapSecondLen hcuts k₀.val
    have := gapCutLen_add_gapSecondLen hcuts (k₀.val + l)
    have hmr := Nat.min_le_right excess f1; have hml := Nat.min_le_left excess f1
    have hidx0 : f1 - j_step < (nonAdjGapPath D C hC.ne_nil x k₀.val).length := by
      dsimp [f1]; omega
    have hidxl : fl2 + i_step < (nonAdjGapPath D C hC.ne_nil x (k₀.val + l)).length := by
      dsimp [fl2]; omega
    have hdist_al :=
      cyclicDist_nonAdj_eq_sum_blockLen hloop hC hmax hxC hdegx hts2 hcuts k₀.val hl
    rw [hk0_mod] at hdist_al; have hshift := sum_blockLen_shift1 D C hC.ne_nil x k₀.val l
    have hmod_end : (a0 + 1 + (f1 - j_step) + (k - 1) - 1) % C.length =
        (al + 1 + (fl2 + i_step)) % C.length := by
      rw [show a0 + 1 + (f1 - j_step) + (k - 1) - 1 =
            (a0 + cyclicDist C.length a0 al) + (1 + (fl2 + i_step)) by
          dsimp [i_step, j_step, excess, f1, fl2] at hmr hml ⊢; rw [hleft_eq] at hk1 hml ⊢
          rw [hdist_al, ← blockLen_two_mul (i := k₀.val), ← blockLen_two_mul (i := k₀.val + l),
            show 2 * (k₀.val + l) = 2 * k₀.val + 2 * l by omega]; omega,
        Nat.add_mod (a0 + _), mod_add_cyclicDist hpos a0 al, ← Nat.add_mod al,
        show al + (1 + (fl2 + i_step)) = al + 1 + (fl2 + i_step) by omega]
    obtain ⟨hC', hlen'⟩ := isDirectedCycle_cons_cycleSubpath hC hxC
      (a := a0 + 1 + (f1 - j_step)) (d := k - 1) (by rw [hleft_eq] at hk1; omega) (by omega)
      (by have h1 := ((gapCutLen_spec hcuts k₀.val).1 ⟨f1 - j_step, hidx0⟩).mpr
            (by dsimp [f1]; omega)
          rwa [nonAdjGapPath_getElem hC.ne_nil hts_ne k₀.val (f1 - j_step) hidx0, hk0_mod] at h1)
      (by have h1 := ((gapCutLen_spec hcuts (k₀.val + l)).2 ⟨fl2 + i_step, hidxl⟩).mpr
            (by dsimp [fl2]; omega)
          rw [nonAdjGapPath_getElem hC.ne_nil hts_ne (k₀.val + l) (fl2 + i_step) hidxl] at h1
          rwa [cycleGet_congr hC.ne_nil hmod_end])
    exact ⟨_, hC', by rw [hlen']; omega⟩

private lemma sum_blockLen_shift_step (D : Digraph V) (C : List V) (hne : C ≠ []) (x : V)
    (m q : ℕ) :
    blockLen D C hne x (2 * m) + blockLen D C hne x (2 * m + 1) +
        ∑ j ∈ Finset.range (2 * q), blockLen D C hne x (2 * (m + 1) + j) =
      ∑ j ∈ Finset.range (2 * q), blockLen D C hne x (2 * m + j) +
        blockLen D C hne x (2 * (m + q)) + blockLen D C hne x (2 * (m + q) + 1) := by
  have hL := Finset.sum_range_add (fun j ↦ blockLen D C hne x (2 * m + j)) 2 (2 * q)
  have hR := Finset.sum_range_add (fun j ↦ blockLen D C hne x (2 * m + j)) (2 * q) 2
  rw [show 2 + 2 * q = 2 * q + 2 by omega] at hL; rw [hL] at hR
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero] at hR
  have hsh : ∑ j ∈ Finset.range (2 * q), blockLen D C hne x (2 * m + (2 + j)) =
      ∑ j ∈ Finset.range (2 * q), blockLen D C hne x (2 * (m + 1) + j) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring_nf
  rw [hsh, show 2 * m + 2 * q = 2 * (m + q) by omega,
    show 2 * m + (2 * q + 1) = 2 * (m + q) + 1 by omega] at hR; omega

/-- **Periodicity (`(24)–(27)`, `main.tex` lines 646–668)**: when the maximum of `blockLen` is
attained at a first-half block `k₀` and `D` lacks a cycle of length `r ∈ [2, |C| - 1]`,
there exists `q ∈ [1, n - 1]` satisfying `(25)`, `(26)`, `2q`-periodicity `f_{j+2q} = f_j`, and
`(27)` for all shifts `s : ℕ`. -/
theorem periodicity_of_max_first_half {D : Digraph V} (hloop : D.IsLoopless) {C : List V}
    (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    {x : V} (hxC : x ∉ C) (hdegx : D.degreeOn (by classical exact C.toFinset) x = C.length)
    (hts2 : 2 ≤ (nonAdjCycleIndices D C hC.ne_nil x).length)
    (hcuts : HasGapCuts D C hC.ne_nil x)
    (k₀ : Fin (nonAdjCycleIndices D C hC.ne_nil x).length)
    (hmax_b : ∀ j : ℕ, blockLen D C hC.ne_nil x j ≤ gapCutLen D C hC.ne_nil x k₀.val)
    {r : ℕ} (hr2 : 2 ≤ r) (hrm : r ≤ C.length - 1)
    (hno_r : ¬ ∃ C' : List V, D.IsDirectedCycle C' ∧ C'.length = r) :
    ∃ q : ℕ, 1 ≤ q ∧ q < (nonAdjCycleIndices D C hC.ne_nil x).length ∧
      r = ∑ j ∈ Finset.range (2 * q), blockLen D C hC.ne_nil x (2 * k₀.val + j) + 2 * q + 1 ∧
      (cycleSubpath C hC.ne_nil
        ((nonAdjCycleIndices D C hC.ne_nil x)[k₀.val])
        ((nonAdjCycleIndices D C hC.ne_nil x)[(k₀.val + q) %
          (nonAdjCycleIndices D C hC.ne_nil x).length]'(
            Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) hts2)))).length = r ∧
      (∀ j : ℕ, blockLen D C hC.ne_nil x (j + 2 * q) = blockLen D C hC.ne_nil x j) ∧
      (∀ s : ℕ, (cycleSubpath C hC.ne_nil
        ((nonAdjCycleIndices D C hC.ne_nil x)[(k₀.val + s) %
          (nonAdjCycleIndices D C hC.ne_nil x).length]'(
            Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) hts2)))
        ((nonAdjCycleIndices D C hC.ne_nil x)[(k₀.val + s + q) %
          (nonAdjCycleIndices D C hC.ne_nil x).length]'(
            Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) hts2)))).length = r) := by
  let ts := nonAdjCycleIndices D C hC.ne_nil x; have hts2' : 2 ≤ ts.length := hts2
  have hk0_mod := list_getElem_mod_lt k₀.isLt; have hn : 0 < ts.length := by omega
  have hnot_int : ∀ l < ts.length, ¬ (intervalLeft D C hC.ne_nil x k₀.val l ≤ r ∧
      r ≤ intervalRight D C hC.ne_nil x k₀.val l) := fun l hl ⟨h1, h2⟩ ↦
    hno_r (exists_isDirectedCycle_of_interval hloop hC hmax hxC hdegx hts2 hcuts k₀ hl h1 h2)
  have hfull := sum_blockLen_full hloop hC hmax hxC hdegx hts2 hcuts k₀.val
  let S : Finset ℕ := (Finset.Ico 1 ts.length).filter (r < intervalLeft D C hC.ne_nil x k₀.val ·)
  have hn1_S : ts.length - 1 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by_contra fun hle ↦ by
      push Not at hle; refine hnot_int (ts.length - 1) (by omega) ⟨hle, ?_⟩
      rw [intervalRight, show ts.length - 1 + 1 = ts.length by omega, Nat.add_assoc,
        show 2 * (ts.length - 1) + 2 = 2 * ts.length by omega, hfull]; omega⟩
  let q := S.min' ⟨ts.length - 1, hn1_S⟩
  have hq_mem := Finset.mem_filter.mp (S.min'_mem ⟨ts.length - 1, hn1_S⟩)
  obtain ⟨hq1, hqn⟩ : 1 ≤ q ∧ q < ts.length := Finset.mem_Ico.mp hq_mem.1
  have hq_lt : r < intervalLeft D C hC.ne_nil x k₀.val q := hq_mem.2
  have hq_prev_gt : intervalRight D C hC.ne_nil x k₀.val (q - 1) < r := by
    by_cases hqeq1 : q = 1
    · rw [hqeq1]; by_contra hle; push Not at hle
      exact hnot_int 0 (by omega) ⟨by simp only [intervalLeft, ↓reduceIte]; exact hr2, hle⟩
    · by_contra hle; push Not at hle
      refine hnot_int (q - 1) (by omega) ⟨by_contra fun hlt ↦ ?_, hle⟩
      push Not at hlt; exact absurd (S.min'_le _ (Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hlt⟩)) (by omega)
  have hid := intervalLeft_add_blockLen D C hC.ne_nil x k₀.val q hq1
  have hle_b := hmax_b (2 * k₀.val + 2 * q); rw [← blockLen_two_mul] at hle_b
  have hr_eq25 : r = ∑ j ∈ Finset.range (2 * q),
      blockLen D C hC.ne_nil x (2 * k₀.val + j) + 2 * q + 1 := by
    rw [show r = intervalRight D C hC.ne_nil x k₀.val (q - 1) + 1 by omega,
      intervalRight, show q - 1 + 1 = q by omega]; omega
  have hlen0 : (cycleSubpath C hC.ne_nil ts[k₀.val]
      (ts[(k₀.val + q) % ts.length]'(Nat.mod_lt _ hn))).length = r := by
    have hs := cycleSubpath_nonAdj_length hloop hC hmax hxC hdegx hts2 hcuts k₀.val hqn
    rw [hk0_mod] at hs; rw [hs, ← hr_eq25]
  have hne_shift : ∀ a : ℕ, (⟨a % ts.length, Nat.mod_lt _ hn⟩ : Fin ts.length) ≠
      ⟨(a + q) % ts.length, Nat.mod_lt _ hn⟩ :=
    fun a ↦ Fin.ne_of_val_ne (add_mod_ne_self hn a hq1 hqn)
  have hshift_all : ∀ s : ℕ, gapCutLen D C hC.ne_nil x ((k₀.val + s) % ts.length) =
        gapCutLen D C hC.ne_nil x ((k₀.val + s + q) % ts.length) ∧
      gapSecondLen D C hC.ne_nil x ((k₀.val + s) % ts.length) =
        gapSecondLen D C hC.ne_nil x ((k₀.val + s + q) % ts.length) ∧
      (cycleSubpath C hC.ne_nil (ts[(k₀.val + s) % ts.length]'(Nat.mod_lt _ hn))
        (ts[(k₀.val + s + q) % ts.length]'(Nat.mod_lt _ hn))).length = r := fun s ↦ by
    induction s with
    | zero =>
      have hne : k₀ ≠ ⟨(k₀.val + q) % ts.length, Nat.mod_lt _ hn⟩ := fun hE ↦ hne_shift k₀.val
        (Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt k₀.isLt]; exact congrArg Fin.val hE))
      have hc5 := theoremD_claim5 hloop hC hmax hxC hdegx hts2 hcuts hno_r hne hlen0
      rw [add_zero, gapCutLen_mod, gapSecondLen_mod, hk0_mod]; exact ⟨hc5.1, hc5.2, hlen0⟩
    | succ s ih =>
      obtain ⟨hcut_s, hsec_s, hlen_s⟩ := ih
      have hlen_s1 : (cycleSubpath C hC.ne_nil
          (ts[(k₀.val + (s + 1)) % ts.length]'(Nat.mod_lt _ hn))
          (ts[(k₀.val + (s + 1) + q) % ts.length]'(Nat.mod_lt _ hn))).length = r := by
        have hs := cycleSubpath_nonAdj_length hloop hC hmax hxC hdegx hts2 hcuts (k₀.val + s) hqn
        have hs1 :=
          cycleSubpath_nonAdj_length hloop hC hmax hxC hdegx hts2 hcuts (k₀.val + s + 1) hqn
        have := sum_blockLen_shift_step D C hC.ne_nil x (k₀.val + s) q
        have hb0 : blockLen D C hC.ne_nil x (2 * (k₀.val + s)) =
            blockLen D C hC.ne_nil x (2 * (k₀.val + s + q)) := by
          rw [blockLen_two_mul, blockLen_two_mul, ← gapCutLen_mod,
            ← gapCutLen_mod D C _ x (k₀.val + s + q)]; exact hcut_s
        have hb1 : blockLen D C hC.ne_nil x (2 * (k₀.val + s) + 1) =
            blockLen D C hC.ne_nil x (2 * (k₀.val + s + q) + 1) := by
          rw [blockLen_two_mul_add_one, blockLen_two_mul_add_one, ← gapSecondLen_mod,
            ← gapSecondLen_mod D C _ x (k₀.val + s + q)]; exact hsec_s
        dsimp [ts] at hlen_s; rw [hs] at hlen_s
        rw [show k₀.val + (s + 1) = k₀.val + s + 1 by omega, hs1]; omega
      have hc5 := theoremD_claim5 hloop hC hmax hxC hdegx hts2 hcuts hno_r
        (hne_shift (k₀.val + (s + 1))) hlen_s1; exact ⟨hc5.1, hc5.2, hlen_s1⟩
  refine ⟨q, hq1, hqn, hr_eq25, hlen0, fun j ↦ ?_, fun s ↦ (hshift_all s).2.2⟩
  let i := j / 2; let s := i + (ts.length - k₀.val % ts.length)
  have hmod_s : (k₀.val + s) % ts.length = i % ts.length := by
    have := Nat.div_add_mod k₀.val ts.length; have := Nat.mod_lt k₀.val hn
    rw [show k₀.val + s = i + ts.length * (k₀.val / ts.length + 1) by
      dsimp [s]; rw [Nat.mul_add, Nat.mul_one]; omega, Nat.add_mul_mod_self_left]
  have hmod_sq : (k₀.val + s + q) % ts.length = (i + q) % ts.length := by
    rw [Nat.add_mod (k₀.val + s), hmod_s, ← Nat.add_mod i q]
  obtain ⟨hcut_s, hsec_s, _⟩ := hshift_all s
  rw [hmod_s, hmod_sq, gapCutLen_mod, gapCutLen_mod] at hcut_s
  rw [hmod_s, hmod_sq, gapSecondLen_mod, gapSecondLen_mod] at hsec_s; by_cases hj2 : j % 2 = 0
  · rw [show j = 2 * i by omega, show 2 * i + 2 * q = 2 * (i + q) by omega,
      blockLen_two_mul, blockLen_two_mul]; exact hcut_s.symm
  · rw [show j = 2 * i + 1 by omega, show 2 * i + 1 + 2 * q = 2 * (i + q) + 1 by omega,
      blockLen_two_mul_add_one, blockLen_two_mul_add_one]; exact hsec_s.symm

/-- When `|C[y_{k₀}, y_{(k₀+q)%n}]| = r` (`4 ≤ r ≤ |C| - 1`), the shifted subpath
`C[y_{k₀} + 2, y_{(k₀+q)%n} - 1]` has length `r - 3`. -/
theorem cycleSubpath_shifted_length_eq_sub_three {C : List V} (hne : C ≠ [])
    {a b r : ℕ} (hr4 : 4 ≤ r) (_hrm : r ≤ C.length - 1)
    (hlen : (cycleSubpath C hne a b).length = r) :
    (cycleSubpath C hne (a + 2) (b + C.length - 1)).length = r - 3 := by
  have hpos := List.length_pos_iff.mpr hne; rw [cycleSubpath_length_cyclicDist] at hlen ⊢
  have hd_pred : cyclicDist C.length a (b + C.length - 1) = r - 2 := by
    rw [cyclicDist_pred_right hpos a b fun h ↦ by
      have := (cyclicDist_eq_zero_iff hpos a b).mpr h; omega]; omega
  have hd_s1 : cyclicDist C.length (a + 1) (b + C.length - 1) = r - 3 := by
    rw [cyclicDist_succ_left hpos a _ fun h ↦ by
      have := (cyclicDist_eq_zero_iff hpos a _).mpr h; omega, hd_pred]; omega
  rw [show a + 2 = (a + 1) + 1 by omega, cyclicDist_succ_left hpos (a + 1) _ fun h ↦ by
    have := (cyclicDist_eq_zero_iff hpos (a + 1) _).mpr h; omega, hd_s1]; omega

/-- Either the maximum of `blockLen` is attained at a first-half block `k₀` in primal `D`, or
it is attained at a first-half block `k₀` in `D.reverse`. -/
theorem periodicity_primal_or_reverse {D : Digraph V} (hloop : D.IsLoopless) {C : List V}
    (hC : D.IsDirectedCycle C) {x : V}
    (hts2 : 2 ≤ (nonAdjCycleIndices D C hC.ne_nil x).length)
    (hcuts : HasGapCuts D C hC.ne_nil x) :
    (∃ k₀ : Fin (nonAdjCycleIndices D C hC.ne_nil x).length,
      ∀ j : ℕ, blockLen D C hC.ne_nil x j ≤ gapCutLen D C hC.ne_nil x k₀.val) ∨
    (∃ k₀ : Fin (nonAdjCycleIndices D.reverse C.reverse
        (isDirectedCycle_reverse_iff.mpr hC).ne_nil x).length,
      ∀ j : ℕ, blockLen D.reverse C.reverse (isDirectedCycle_reverse_iff.mpr hC).ne_nil x j ≤
        gapCutLen D.reverse C.reverse (isDirectedCycle_reverse_iff.mpr hC).ne_nil x k₀.val) := by
  classical
  set n := (nonAdjCycleIndices D C hC.ne_nil x).length
  have hn : 0 < n := Nat.lt_of_lt_of_le (by decide) hts2
  obtain ⟨j₀, _, hj₀⟩ := Finset.univ.exists_max_image
    (fun j : Fin (2 * n) ↦ blockLen D C hC.ne_nil x j.val) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hmax_all : ∀ m : ℕ, blockLen D C hC.ne_nil x m ≤ blockLen D C hC.ne_nil x j₀.val := fun m ↦
    (blockLen_mod D C hC.ne_nil x m) ▸ hj₀ ⟨_, Nat.mod_lt m (by omega)⟩ (Finset.mem_univ _)
  by_cases hj2 : j₀.val % 2 = 0
  · exact .inl ⟨⟨j₀.val / 2, by omega⟩, fun j ↦ (hmax_all j).trans_eq
      (by rw [← blockLen_two_mul]; congr 1; dsimp; omega)⟩
  · have hCrev := isDirectedCycle_reverse_iff.mpr hC; have hts_ne := List.ne_nil_of_length_pos hn
    set t := j₀.val / 2; set i₀ := (2 * n - 2 - t) % n
    let k₀ : Fin (nonAdjCycleIndices D.reverse C.reverse hCrev.ne_nil x).length :=
      ⟨i₀, by rw [nonAdjCycleIndices_reverse_length]; exact Nat.mod_lt _ hn⟩
    have h1 : (i₀ + 1) % n = n - 1 - t := by
      dsimp [i₀]; rw [Nat.mod_add_mod, show 2 * n - 2 - t + 1 = (n - 1 - t) + n by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hrev : gapCutLen D.reverse C.reverse hCrev.ne_nil x k₀.val =
        blockLen D C hC.ne_nil x j₀.val := by
      rw [← blockLen_two_mul, blockLen_reverse hloop hC hts_ne hcuts (2 * k₀.val)]
      congr 1; dsimp [k₀]
      rw [show 2 * i₀ + 2 = 2 * (i₀ + 1) by omega, Nat.mul_mod_mul_left, h1]; omega
    exact .inr ⟨k₀, fun j ↦ by
      rw [hrev, blockLen_reverse hloop hC hts_ne hcuts j]; exact hmax_all _⟩

/-- **Non-adjacent `y_i, y_j` case (`f_1 = 0`, `main.tex` lines 679–682)**: under Claim 4's
neighborhood agreement `(28)`, if the maximum of `blockLen` lies at a first-half block `k₀`,
then `gapCutLen k₀ = 0`, forcing `∀ j, blockLen j = 0`. -/
theorem nonadj_pair_case_of_max_first_half {D : Digraph V} (hloop : D.IsLoopless) {C : List V}
    (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    {x : V} (hxC : x ∉ C) (hdegx : D.degreeOn (by classical exact C.toFinset) x = C.length)
    (hts2 : 2 ≤ (nonAdjCycleIndices D C hC.ne_nil x).length)
    (hcuts : HasGapCuts D C hC.ne_nil x)
    (hagree : ∀ t ∈ nonAdjCycleIndices D C hC.ne_nil x, ∀ w ∈ C,
      (D.Adj x w ↔ D.Adj (cycleGet C hC.ne_nil t) w) ∧
      (D.Adj w x ↔ D.Adj w (cycleGet C hC.ne_nil t)))
    {r : ℕ} (hr2 : 2 ≤ r) (hrm : r ≤ C.length - 1)
    (hno_r : ¬ ∃ C' : List V, D.IsDirectedCycle C' ∧ C'.length = r)
    (k₀ : Fin (nonAdjCycleIndices D C hC.ne_nil x).length)
    (hmax_b : ∀ j : ℕ, blockLen D C hC.ne_nil x j ≤ gapCutLen D C hC.ne_nil x k₀.val) :
    gapCutLen D C hC.ne_nil x k₀.val = 0 := by
  have hpos := hC.isDirectedPath.length_pos; let ts := nonAdjCycleIndices D C hC.ne_nil x
  have hts2' : 2 ≤ ts.length := hts2; have hn : 0 < ts.length := by omega
  have hts_ne := List.ne_nil_of_length_pos hn; by_contra hnz
  have hcut1 : 1 ≤ gapCutLen D C hC.ne_nil x k₀.val := Nat.pos_of_ne_zero hnz
  obtain ⟨q, hq1, hqn, _, hlen26, _, _⟩ :=
    periodicity_of_max_first_half hloop hC hmax hxC hdegx hts2 hcuts k₀ hmax_b hr2 hrm hno_r
  have hqn' : q < ts.length := hqn; have hr4 : 4 ≤ r := by
    have hs := Finset.sum_range_add (fun j ↦ blockLen D C hC.ne_nil x (2 * k₀.val + j))
      1 (2 * q - 1); rw [show 1 + (2 * q - 1) = 2 * q by omega, Finset.sum_range_one, add_zero,
      blockLen_two_mul] at hs; omega
  let a := ts[k₀.val]; let b := ts[(k₀.val + q) % ts.length]'(Nat.mod_lt _ hn)
  let P := cycleSubpath C hC.ne_nil (a + 2) (b + C.length - 1); have hP_len : P.length = r - 3 :=
    cycleSubpath_shifted_length_eq_sub_three hC.ne_nil hr4 hrm hlen26
  have hP := cycleSubpath_isDirectedPathFromTo hC (a + 2) (b + C.length - 1)
  let yn := cycleGet C hC.ne_nil a; let prev := (k₀.val + ts.length - 1) % ts.length
  have hprev_lt : prev < ts.length := Nat.mod_lt _ hn; have ha_mem := List.getElem_mem k₀.isLt
  let g := gapCutVertexIdx D C hC.ne_nil x prev; let zn := cycleGet C hC.ne_nil g
  have hzn_adj := adj_gapCutVertexIdx hC hts_ne hcuts prev
  have hx_head : D.Adj x (cycleGet C hC.ne_nil (a + 2)) := by
    have := gapCutLen_add_gapSecondLen hcuts k₀.val
    have h1 := ((gapCutLen_spec hcuts k₀.val).1 ⟨1, by omega⟩).mpr hcut1
    rw [show a + 2 = a + 1 + 1 by omega]
    rwa [nonAdjGapPath_getElem hC.ne_nil hts_ne k₀.val 1 (by omega), list_getElem_mod_lt k₀.isLt]
      at h1
  have hlast_yn : D.Adj (cycleGet C hC.ne_nil (b + C.length - 1)) yn :=
    ((hagree a ha_mem _ (cycleGet_mem C hC.ne_nil _)).2).mp ((proposition1 hloop hC hmax
      hxC hdegx b).2.2 ((mem_nonAdjCycleIndices hC.ne_nil).mp
        (List.getElem_mem (Nat.mod_lt _ hn))).2).1
  have hyn_zn : D.Adj yn zn := ((hagree a ha_mem zn (cycleGet_mem C hC.ne_nil g)).1).mp hzn_adj.1
  have hyn_ne_zn : yn ≠ zn := fun hEq ↦ ((mem_nonAdjCycleIndices hC.ne_nil).mp ha_mem).2.1
    (by change D.Adj x yn; rw [hEq]; exact hzn_adj.1)
  have hd_P : cyclicDist C.length (a + 2) (b + C.length - 1) = r - 4 := by
    have := cycleSubpath_length_cyclicDist hC.ne_nil (a + 2) (b + C.length - 1)
    dsimp [P] at hP_len; omega
  have hyn_not_P : yn ∉ P := by
    have hd_a : cyclicDist C.length (a + 2) a = C.length - 2 := by
      rw [← cyclicDist_mod_right, show a % C.length = (a + 2 + (C.length - 2)) % C.length by
        rw [show a + 2 + (C.length - 2) = a + C.length by omega, Nat.add_mod_right],
        cyclicDist_mod_right]; exact cyclicDist_add_self hpos _ (C.length - 2) (by omega)
    rw [cycleGet_mem_cycleSubpath_iff hC.nodup hC.ne_nil]; omega
  have hzn_not_P : zn ∉ P := fun hmem ↦ by
    obtain ⟨t, ht, hEq⟩ := (mem_cycleSubpath_iff hC.ne_nil).mp hmem; dsimp [P] at ht hP_len
    have h_ab : cyclicDist C.length a b = r - 1 := by
      change (cycleSubpath C hC.ne_nil a b).length = r at hlen26
      rw [cycleSubpath_length_cyclicDist] at hlen26; omega
    have h_az := cyclicDist_add_self hpos a (2 + t) (by omega)
    rw [show a + (2 + t) = a + 2 + t by omega] at h_az; let tp := ts[prev]'hprev_lt
    have hprev1 : (prev + 1) % ts.length = k₀.val := by
      rw [Nat.mod_add_mod, show k₀.val + ts.length - 1 + 1 = k₀.val + ts.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt k₀.isLt]
    have hzn_o : 1 ≤ cyclicDist C.length tp g ∧
        cyclicDist C.length tp g < cyclicDist C.length tp a := by
      have hq : zn ∈ nonAdjGapPath D C hC.ne_nil x prev := by
        dsimp [zn, g]; rw [cycleGet_gapCutVertexIdx hC hts_ne hcuts prev]
        exact List.getElem_mem _
      rw [nonAdjGapPath_eq_cycleOpenBetween hloop hC hmax hxC hdegx hts2 prev,
        list_getElem_mod_lt hprev_lt, list_getElem_eq (Nat.mod_lt _ hn) k₀.isLt hprev1] at hq
      exact (cycleGet_mem_cycleOpenBetween_iff hC.nodup hC.ne_nil tp a g).mp hq
    have h_atp := cyclicDist_nonAdj_eq_sum_blockLen hloop hC hmax hxC hdegx hts2 hcuts k₀.val
      (q := ts.length - 1) (Nat.sub_lt hn Nat.zero_lt_one)
    rw [list_getElem_mod_lt k₀.isLt, list_getElem_eq (Nat.mod_lt _ hn) hprev_lt
      (by dsimp [prev]; congr 1; omega)] at h_atp
    have h_ab' := cyclicDist_nonAdj_eq_sum_blockLen hloop hC hmax hxC hdegx hts2 hcuts k₀.val hqn
    rw [list_getElem_mod_lt k₀.isLt] at h_ab'
    have h_le : cyclicDist C.length a b ≤ cyclicDist C.length a tp := by
      rw [h_ab', h_atp, show 2 * (ts.length - 1) = 2 * q + (2 * (ts.length - 1) - 2 * q) by
        omega, Finset.sum_range_add]; omega
    have ha_tp : a % C.length ≠ tp % C.length := nonAdj_getElem_ne_mod hC.ne_nil k₀.isLt hprev_lt
      fun hEq' ↦ add_mod_ne_self hn prev (by omega) hts2
        (by rw [Nat.mod_eq_of_lt hprev_lt, hprev1, hEq'])
    have hsymm := cyclicDist_add_symm hpos ha_tp
    have hg := cyclicDist_add_trans hpos (a := a) (b := tp) (c := g) (by omega)
    have heq : cyclicDist C.length a (a + 2 + t) = cyclicDist C.length a g := by
      rw [← cyclicDist_mod_right, (cycleGet_inj_mod hC.nodup hC.ne_nil).mp hEq,
        cyclicDist_mod_right]
    omega
  have h2 : D.IsDirectedPathFromTo [yn, zn] yn zn :=
    ⟨⟨List.cons_ne_nil _ _, by simp [hyn_ne_zn], by simp [hyn_zn]⟩, rfl, rfl⟩
  have hxP := isDirectedPathFromTo_append_of_adj (isDirectedPathFromTo_singleton D x) hP
    (fun _ h hP' ↦ hxC ((List.mem_singleton.mp h) ▸ cycleSubpath_subset hC.ne_nil _ _ _ hP'))
    hx_head
  have hxP2 := isDirectedPathFromTo_append_of_adj hxP h2 (fun _ h h2' ↦ by
    rcases List.mem_cons.mp h2' with rfl | h2''
    · exact (List.mem_append.mp h).elim (fun h1 ↦ hxC ((List.mem_singleton.mp h1) ▸
        cycleGet_mem C hC.ne_nil a)) hyn_not_P
    · rcases List.mem_singleton.mp h2'' with rfl
      exact (List.mem_append.mp h).elim (fun h1 ↦ hxC ((List.mem_singleton.mp h1) ▸
        cycleGet_mem C hC.ne_nil g)) hzn_not_P) hlast_yn
  exact hno_r ⟨_, isDirectedCycle_of_isDirectedPathFromTo hxP2 hzn_adj.2, by
    rw [List.length_append, List.length_append, List.length_singleton]
    change 1 + P.length + 2 = r; omega⟩

private lemma nonadj_pair_blockLen_zero {D : Digraph V} (hloop : D.IsLoopless) {C : List V}
    (hC : D.IsDirectedCycle C) (hmax : ∀ C', D.IsDirectedCycle C' → C'.length ≤ C.length)
    {x : V} (hxC : x ∉ C) (hdegx : D.degreeOn (by classical exact C.toFinset) x = C.length)
    (hts2 : 2 ≤ (nonAdjCycleIndices D C hC.ne_nil x).length) (hcuts : HasGapCuts D C hC.ne_nil x)
    (hagree : ∀ t ∈ nonAdjCycleIndices D C hC.ne_nil x, ∀ w ∈ C,
      (D.Adj x w ↔ D.Adj (cycleGet C hC.ne_nil t) w) ∧
      (D.Adj w x ↔ D.Adj w (cycleGet C hC.ne_nil t)))
    {r : ℕ} (hr2 : 2 ≤ r) (hrm : r ≤ C.length - 1)
    (hno_r : ¬ ∃ C' : List V, D.IsDirectedCycle C' ∧ C'.length = r) :
    ∀ j : ℕ, blockLen D C hC.ne_nil x j = 0 := by
  set ts := nonAdjCycleIndices D C hC.ne_nil x; have hts2' : 2 ≤ ts.length := hts2
  have hn : 0 < ts.length := by omega
  have hts_ne := List.ne_nil_of_length_pos hn
  rcases periodicity_primal_or_reverse hloop hC hts2 hcuts with ⟨k₀, hmax_b⟩ | ⟨k₀, hmax_b⟩
  · have hk₀0 := nonadj_pair_case_of_max_first_half hloop hC hmax hxC hdegx hts2 hcuts hagree
      hr2 hrm hno_r k₀ hmax_b
    exact fun j ↦ Nat.eq_zero_of_le_zero ((hmax_b j).trans hk₀0.le)
  · have hCrev := isDirectedCycle_reverse_iff.mpr hC
    have hk₀0 := nonadj_pair_case_of_max_first_half (Digraph.isLoopless_reverse_iff.mpr hloop)
      hCrev (fun C' hC' ↦ by
        simpa using hmax C'.reverse (isDirectedCycle_reverse_iff.mp (by simpa using hC')))
      (by simpa using hxC)
      (by simpa [degreeOn_reverse, List.toFinset_reverse, List.length_reverse] using hdegx)
      (by rw [nonAdjCycleIndices_reverse_length]; exact hts2)
      (hasGapCuts_reverse hloop hC hts_ne hcuts) (fun t ht w hw ↦ by
        have ht_lt := ((mem_nonAdjCycleIndices hCrev.ne_nil).mp ht).1
        rw [List.length_reverse] at ht_lt; have ht' : C.length - 1 - t ∈ ts := by
          rw [nonAdjCycleIndices_reverse D C hC.ne_nil x, List.mem_reverse, List.mem_map] at ht
          obtain ⟨s, hs, _⟩ := ht; have := ((mem_nonAdjCycleIndices hC.ne_nil).mp hs).1
          rwa [show C.length - 1 - t = s by omega]
        rw [cycleGet_reverse_eq hC.ne_nil, Nat.mod_eq_of_lt ht_lt]
        simpa only [Digraph.reverse_adj] using (hagree _ ht' w (List.mem_reverse.mp hw)).symm)
      hr2 (by simpa using hrm) (by rwa [exists_isDirectedCycle_length_reverse_iff]) k₀ hmax_b
    intro j; set m := j % (2 * ts.length); set k := (4 * ts.length - 3 - m) % (2 * ts.length)
    have hm_lt : m < 2 * ts.length := Nat.mod_lt j (by omega)
    have hmk : (k + 2) % (2 * ts.length) = 2 * ts.length - 1 - m := by
      dsimp [k]; rw [Nat.mod_add_mod, show 4 * ts.length - 3 - m + 2 = (2 * ts.length - 1 - m) +
        2 * ts.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h := Nat.eq_zero_of_le_zero ((hmax_b k).trans hk₀0.le)
    rwa [blockLen_reverse hloop hC hts_ne hcuts k, hmk,
      show 2 * ts.length - 1 - (2 * ts.length - 1 - m) = m by omega, blockLen_mod] at h

private lemma cycleGet_lt_eq {C : List V} (hne : C ≠ []) {t : ℕ} (ht : t < C.length) :
    cycleGet C hne t = C[t]'ht := by rw [cycleGet_def]; congr 1; exact Nat.mod_eq_of_lt ht

private lemma nonAdj_injOn_cycleGet {D : Digraph V} {C : List V} (hnd : C.Nodup) (hne : C ≠ [])
    (x : V) : Set.InjOn (cycleGet C hne) (nonAdjCycleIndices D C hne x).toFinset :=
  fun _ ha _ hb hEq ↦ by
    have hm := (cycleGet_inj_mod hnd hne).mp hEq
    rwa [Nat.mod_eq_of_lt ((mem_nonAdjCycleIndices hne).mp (List.mem_toFinset.mp ha)).1,
      Nat.mod_eq_of_lt ((mem_nonAdjCycleIndices hne).mp (List.mem_toFinset.mp hb)).1] at hm

/-- **Non-adjacent `y_i, y_j` extremal theorem (`main.tex` lines 672–692)**:
from `(28)` (`hagree`), `x → A \ {x}` (`hA_x`), `y → A \ {x}` (`hA_y`), `2 ≤ n`, and a missing
cycle length `r ∈ [2, |C| - 1]`, proves `|V|` is odd and `D ≅ K^*_{\lfloor |V|/2 \rfloor,
\lfloor |V|/2 \rfloor + 1}`. -/
theorem nonadj_pair_case_completeBipartite [Fintype V] {D : Digraph V} (hloop : D.IsLoopless)
    (hstrong : D.IsStronglyConnected) {C : List V} (hC : D.IsDirectedCycle C)
    (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    {x : V} (hxC : x ∉ C) (hdegx : D.degreeOn (by classical exact C.toFinset) x = C.length)
    (hcuts : HasGapCuts D C hC.ne_nil x)
    (hagree : ∀ t ∈ nonAdjCycleIndices D C hC.ne_nil x, ∀ w ∈ C,
      (D.Adj x w ↔ D.Adj (cycleGet C hC.ne_nil t) w) ∧
      (D.Adj w x ↔ D.Adj w (cycleGet C hC.ne_nil t)))
    (hA_x : ∀ w : V, w ∉ C → w ≠ x → D.Adj x w ∧ ¬ D.Adj w x)
    (hA_y : ∀ t ∈ nonAdjCycleIndices D C hC.ne_nil x, ∀ w : V, w ∉ C → w ≠ x →
      D.Adj (cycleGet C hC.ne_nil t) w)
    (hts2 : 2 ≤ (nonAdjCycleIndices D C hC.ne_nil x).length)
    {r : ℕ} (hr2 : 2 ≤ r) (hrm : r ≤ C.length - 1)
    (hno_r : ¬ ∃ C' : List V, D.IsDirectedCycle C' ∧ C'.length = r) :
    Odd (Fintype.card V) ∧
      IsIso D (completeBipartiteDigraph (Fintype.card V / 2) (Fintype.card V / 2 + 1)) := by
  classical
  have hpos := hC.isDirectedPath.length_pos; let ts := nonAdjCycleIndices D C hC.ne_nil x
  have hts2' : 2 ≤ ts.length := hts2; have hn : 0 < ts.length := by omega
  have hts_ne := List.ne_nil_of_length_pos hn
  have hblock0 :=
    nonadj_pair_blockLen_zero hloop hC hmax hxC hdegx hts2 hcuts hagree hr2 hrm hno_r
  have hC_len : C.length = 2 * ts.length := by
    simpa [hblock0] using (sum_blockLen_full hloop hC hmax hxC hdegx hts2 hcuts 0).symm
  have hts_eq : ∀ i (hi : i < ts.length), ts[i]'hi = ts[0]'hn + 2 * i := fun i hi ↦ by
    induction i with | zero => simp | succ i ih =>
    have hi' : i < ts.length := by omega
    have hlt_s : ts[i]'hi' < ts[i + 1]'hi :=
      @nonAdjCycleIndices_mono V D C hC.ne_nil x ⟨i, hi'⟩ ⟨i + 1, hi⟩ (Nat.lt_succ_self i)
    have hd := (nonAdjCycleIndices_step_dist hloop hC hmax hxC hdegx hts2 hcuts i).2
    rw [hblock0, hblock0, list_getElem_mod_lt hi', list_getElem_mod_lt hi,
      cyclicDist_lt_sub hpos hlt_s.le (nonAdj_getElem_lt hC.ne_nil hi)] at hd
    have := ih hi'; omega
  have hts0_lt : ts[0]'hn < 2 := by
    have := nonAdj_getElem_lt hC.ne_nil (Nat.sub_lt hn Nat.zero_lt_one)
    rw [hts_eq _ (Nat.sub_lt hn Nat.zero_lt_one), hC_len] at this; omega
  have hmem_ts_iff : ∀ c < C.length, c ∈ ts ↔ c % 2 = ts[0]'hn := fun c hc ↦
    ⟨fun h ↦ by obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h; rw [hts_eq i hi]; omega,
     fun h ↦ by have hl : c / 2 < ts.length := by omega
                rw [show c = ts[c / 2]'hl by rw [hts_eq _ hl]; omega]; exact List.getElem_mem hl⟩
  have hprev_ts : ∀ c < C.length, c ∉ ts → (c + C.length - 1) % C.length ∈ ts := fun c hc hnt ↦ by
    rw [hmem_ts_iff _ (Nat.mod_lt _ hpos)]
    have hpar : c % 2 ≠ ts[0]'hn := fun h ↦ hnt ((hmem_ts_iff c hc).mpr h); by_cases hc0 : c = 0
    · subst hc0; have hcl : C.length - 1 < C.length := by omega
      rw [zero_add, Nat.mod_eq_of_lt hcl, hC_len]; omega
    · rw [show c + C.length - 1 = c - 1 + C.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : c - 1 < C.length)]; omega
  have hnot_ts_adj_x : ∀ c < C.length, c ∉ ts →
      D.Adj x (cycleGet C hC.ne_nil c) ∧ D.Adj (cycleGet C hC.ne_nil c) x := fun c hc hnt ↦
    let ⟨j, hj, hj_eq⟩ := List.getElem_of_mem (hprev_ts c hc hnt)
    (cycleGet_congr hC.ne_nil (by
      rw [gapCutVertexIdx_eq hC.ne_nil hts_ne j, list_getElem_mod_lt hj, ← blockLen_two_mul,
        hblock0, add_zero, hj_eq, Nat.mod_add_mod,
        show c + C.length - 1 + 1 = c + C.length by omega, Nat.add_mod_right] :
      gapCutVertexIdx D C hC.ne_nil x j % C.length = c % C.length)) ▸
      adj_gapCutVertexIdx hC hts_ne hcuts j
  have hA_empty : ∀ w : V, w ∈ C ∨ w = x := fun w ↦ by_contra fun hnot ↦ by
    obtain ⟨u, huS, v, hvS, huv⟩ := hstrong.exists_adj_mem_notMem (S := {w : V | w ∉ C ∧ w ≠ x})
      ⟨w, not_or.mp hnot⟩ fun hEq ↦ (Set.eq_univ_iff_forall.mp hEq x).2 rfl
    have hvC : v ∈ C := by_contra fun hvC ↦
      (hA_x u huS.1 huS.2).2 ((by_contra fun hne ↦ hvS ⟨hvC, hne⟩ : v = x) ▸ huv)
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hvC
    have hmc1 : (c + C.length - 1 + 1) % C.length = c % C.length := by
      rw [show c + C.length - 1 + 1 = c + C.length by omega, Nat.add_mod_right]
    have hva : D.Adj u (cycleGet C hC.ne_nil (c + C.length - 1 + 1)) := by
      rwa [cycleGet_congr hC.ne_nil hmc1, cycleGet_lt_eq hC.ne_nil hc]
    by_cases hcts : c ∈ ts
    · have hpxu : D.IsDirectedPathFromTo [x, u] x u :=
        ⟨⟨List.cons_ne_nil _ _, by simp [huS.2.symm], by simp [(hA_x u huS.1 huS.2).1]⟩, rfl, rfl⟩
      let ⟨C', hC', hlen'⟩ := exists_isDirectedCycle_of_insert_arc hC hpxu (fun _ hw ↦
        (List.mem_cons.mp hw).elim (· ▸ hxC) fun h ↦ (List.mem_singleton.mp h) ▸ huS.1)
        (c + C.length - 1) ((proposition1 hloop hC hmax hxC hdegx c).2.2
          ((mem_nonAdjCycleIndices hC.ne_nil).mp hcts).2).1 hva
      exact absurd (hmax C' hC') (by simp [hlen'])
    · let ⟨C', hC', hlen'⟩ := exists_isDirectedCycle_of_insert_arc hC
        (isDirectedPathFromTo_singleton D u) (fun _ hw ↦ (List.mem_singleton.mp hw) ▸ huS.1)
        (c + C.length - 1)
        ((cycleGet_mod C hC.ne_nil _).symm ▸ hA_y _ (hprev_ts c hc hcts) u huS.1 huS.2) hva
      exact absurd (hmax C' hC') (by simp [hlen'])
  let N : Finset V := ts.toFinset.image (cycleGet C hC.ne_nil)
  let L_set : Finset V := C.toFinset \ N; let R_set : Finset V := insert x N
  have hN_sub : N ⊆ C.toFinset :=
    Finset.image_subset_iff.mpr fun _ _ ↦ List.mem_toFinset.mpr (cycleGet_mem _ _ _)
  have hN_card : #N = ts.length := (Finset.card_image_of_injOn (nonAdj_injOn_cycleGet hC.nodup
    hC.ne_nil x)).trans (List.toFinset_card_of_nodup (nonAdjCycleIndices_nodup _ _ _ _))
  have hL_card : #L_set = ts.length := by rw [Finset.card_sdiff_of_subset hN_sub,
    List.toFinset_card_of_nodup hC.nodup, hC_len, hN_card]; omega
  have hR_card : #R_set = ts.length + 1 := by
    rw [Finset.card_insert_of_notMem fun h ↦ hxC (List.mem_toFinset.mp (hN_sub h)), hN_card]
  have hdisj_LR : Disjoint L_set R_set := Finset.disjoint_left.mpr fun _ hwL hwR ↦
    (Finset.mem_insert.mp hwR).elim (fun h ↦ hxC (List.mem_toFinset.mp
      (h ▸ (Finset.mem_sdiff.mp hwL).1))) (Finset.mem_sdiff.mp hwL).2
  have hunion_LR : L_set ∪ R_set = Finset.univ := Finset.eq_univ_iff_forall.mpr fun w ↦ by
    rcases hA_empty w with hw | rfl <;> [by_cases h : w ∈ N <;> simp [L_set, R_set, hw, h];
      simp [R_set]]
  have hV_card : Fintype.card V = 2 * ts.length + 1 := by rw [← Finset.card_univ, ← hunion_LR,
    Finset.card_union_of_disjoint hdisj_LR, hL_card, hR_card]; omega
  have hLR_adj : ∀ u ∈ L_set, ∀ v ∈ R_set, D.Adj u v ∧ D.Adj v u := fun u huL v hvR ↦ by
    have huC := List.mem_toFinset.mp (Finset.mem_sdiff.mp huL).1
    obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem huC
    have hux := (cycleGet_lt_eq hC.ne_nil hc).symm ▸ hnot_ts_adj_x c hc fun h ↦
      (Finset.mem_sdiff.mp huL).2 (Finset.mem_image.mpr
        ⟨c, List.mem_toFinset.mpr h, cycleGet_lt_eq hC.ne_nil hc⟩)
    rcases Finset.mem_insert.mp hvR with rfl | hvN
    · exact ⟨hux.2, hux.1⟩
    · exact let ⟨t, ht, hEq⟩ := Finset.mem_image.mp hvN
        let hag := hagree t (List.mem_toFinset.mp ht) (C[c]'hc) huC
        hEq ▸ ⟨hag.2.mp hux.2, hag.1.mp hux.1⟩
  have hR_no : ∀ u ∈ R_set, ∀ v ∈ R_set, ¬ D.Adj u v := fun u huR v hvR huv ↦ by
    rcases Finset.mem_insert.mp huR with rfl | huN <;>
      rcases Finset.mem_insert.mp hvR with rfl | hvN
    · exact hloop _ huv
    · exact let ⟨_, ht, hEq⟩ := Finset.mem_image.mp hvN
        ((mem_nonAdjCycleIndices hC.ne_nil).mp (List.mem_toFinset.mp ht)).2.1 (hEq ▸ huv)
    · exact let ⟨_, ht, hEq⟩ := Finset.mem_image.mp huN
        ((mem_nonAdjCycleIndices hC.ne_nil).mp (List.mem_toFinset.mp ht)).2.2 (hEq ▸ huv)
    · exact let ⟨t, ht, hEu⟩ := Finset.mem_image.mp huN
        let ⟨_, hs, hEv⟩ := Finset.mem_image.mp hvN
        ((mem_nonAdjCycleIndices hC.ne_nil).mp (List.mem_toFinset.mp hs)).2.1
          (((hagree t (List.mem_toFinset.mp ht) _ (cycleGet_mem _ _ _)).1).mpr (hEu ▸ hEv ▸ huv))
  let eL : L_set ≃ Fin ts.length := Fintype.equivFinOfCardEq (by simp [hL_card])
  let eR : R_set ≃ Fin (ts.length + 1) := Fintype.equivFinOfCardEq (by simp [hR_card])
  have hR_notL : ∀ v : V, v ∉ L_set → v ∈ R_set := fun v hvL ↦
    (Finset.mem_union.mp (hunion_LR ▸ Finset.mem_univ v)).resolve_left hvL
  let φ : V ≃ Fin ts.length ⊕ Fin (ts.length + 1) :=
    { toFun := fun v ↦ if hv : v ∈ L_set then .inl (eL ⟨v, hv⟩) else .inr (eR ⟨v, hR_notL v hv⟩)
      invFun := fun | .inl i => (eL.symm i).1 | .inr j => (eR.symm j).1
      left_inv := fun v ↦ by by_cases hv : v ∈ L_set <;> simp [hv]
      right_inv := fun | .inl i => by simp [(eL.symm i).2]
                       | .inr j => by simp [Finset.disjoint_right.mp hdisj_LR (eR.symm j).2] }
  have hφL : ∀ v : V, (φ v).isLeft ↔ v ∈ L_set := fun v ↦ by dsimp [φ]; split_ifs <;> simp [*]
  have hφR : ∀ v : V, (φ v).isRight ↔ v ∈ R_set := fun v ↦ by
    have := hR_notL v; dsimp [φ]; split_ifs <;> simp [Finset.disjoint_left.mp hdisj_LR, *]
  let D' := D.mapEquiv φ
  have hsub : completeBipartiteDigraph ts.length (ts.length + 1) ≤ D' := fun a b hab ↦ by
    rw [completeBipartiteDigraph_adj] at hab; rw [Digraph.mapEquiv_adj]
    have ha' := φ.apply_symm_apply a; have hb' := φ.apply_symm_apply b
    rcases hab with ⟨haL, hbR⟩ | ⟨haR, hbL⟩
    · exact (hLR_adj _ ((hφL _).mp (ha'.symm ▸ haL)) _ ((hφR _).mp (hb'.symm ▸ hbR))).1
    · exact (hLR_adj _ ((hφL _).mp (hb'.symm ▸ hbL)) _ ((hφR _).mp (ha'.symm ▸ haR))).2
  have hno_r' : ¬ ∃ C', D'.IsDirectedCycle C' ∧ C'.length = r := fun ⟨C', hC', hlen'⟩ ↦
    let ⟨C'', hC'', hlen''⟩ := Iso.exists_isDirectedCycle_of (D.isoMapEquiv φ) hC'
    hno_r ⟨C'', hC'', hlen''.trans hlen'⟩
  have hno_left : ∀ a b : Fin ts.length, ¬ D'.Adj (.inl a) (.inl b) := fun a b hadj ↦ by
    have hab : a ≠ b := fun hEq ↦
      hloop (φ.symm (.inl a)) ((Digraph.mapEquiv_adj D φ _ _).mp (hEq ▸ hadj))
    rcases Nat.even_or_odd r with heven | hodd
    · obtain ⟨C', hC', hlen'⟩ := exists_isDirectedCycle_even_completeBipartiteDigraph
        (a := ts.length) (b := ts.length + 1) hr2 heven (by rw [hC_len] at hrm; omega)
      exact hno_r' ⟨C', hC'.mono hsub, hlen'⟩
    · have hr3 : 3 ≤ r := by have := Nat.odd_iff.mp hodd; omega
      obtain ⟨C', hC', hlen'⟩ := exists_isDirectedCycle_odd_of_arc_in_left hsub hab hadj hr3
        (by rw [hC_len] at hrm; omega) hodd; exact hno_r' ⟨C', hC', hlen'⟩
  refine ⟨⟨ts.length, hV_card⟩, by
    rw [show Fintype.card V / 2 = ts.length by omega]; refine ⟨⟨φ, fun {u v} ↦ ?_⟩⟩
    rw [completeBipartiteDigraph_adj, hφL u, hφL v, hφR u, hφR v]
    by_cases huL : u ∈ L_set <;> by_cases hvL : v ∈ L_set
    · refine iff_of_false (fun h ↦ h.elim (fun h ↦ Finset.disjoint_left.mp hdisj_LR hvL h.2)
        (fun h ↦ Finset.disjoint_left.mp hdisj_LR huL h.1)) fun huv ↦ hno_left (eL ⟨u, huL⟩)
        (eL ⟨v, hvL⟩) (by simpa [D', φ, huL, hvL, Digraph.mapEquiv_adj] using huv)
    · exact iff_of_true (.inl ⟨huL, hR_notL v hvL⟩) (hLR_adj u huL v (hR_notL v hvL)).1
    · exact iff_of_true (.inr ⟨hR_notL u huL, hvL⟩) (hLR_adj v hvL u (hR_notL u huL)).2
    · exact iff_of_false (fun h ↦ h.elim (fun h ↦ huL h.1) (fun h ↦ hvL h.2))
        (hR_no u (hR_notL u huL) v (hR_notL v hvL))⟩

/-- Wrapper of `nonadj_pair_case_completeBipartite` directly from `IsAttachmentDecomp` and the
unit-interval hypothesis (`|B_k| = 1` for all `k`). -/
theorem nonadj_pair_case_of_unitInterval [Fintype V] {D : Digraph V} {C : List V}
    {hC : D.IsDirectedCycle C} {h : ℕ} {A_part : Fin h → Finset V}
    {idx_a idx_b : Fin h → ℕ}
    (hdec : IsAttachmentDecomp D hC h A_part idx_a idx_b)
    (hB1 : ∀ k : Fin h, (cycleOpenBetween C hC.ne_nil (idx_a k) (idx_b k)).length = 1)
    {k₀ : Fin h} (hk₀ : k₀.val = 0) {x : V} (hx : x ∈ A_part k₀)
    (hts2 : 2 ≤ (nonAdjCycleIndices D C hC.ne_nil x).length)
    {r : ℕ} (hr2 : 2 ≤ r) (hrm : r ≤ C.length - 1)
    (hno_r : ¬ ∃ C' : List V, D.IsDirectedCycle C' ∧ C'.length = r)
    (hnonadj : ∃ t₁ ∈ nonAdjCycleIndices D C hC.ne_nil x,
      ∃ t₂ ∈ nonAdjCycleIndices D C hC.ne_nil x,
        t₁ ≠ t₂ ∧ ¬ D.Adj (cycleGet C hC.ne_nil t₁) (cycleGet C hC.ne_nil t₂) ∧
          ¬ D.Adj (cycleGet C hC.ne_nil t₂) (cycleGet C hC.ne_nil t₁)) :
    Odd (Fintype.card V) ∧
      IsIso D (completeBipartiteDigraph (Fintype.card V / 2) (Fintype.card V / 2 + 1)) := by
  classical
  obtain ⟨_, hmax, hstrong, _, hloop, _⟩ := isAttachmentDecomp_iff.mp hdec
  obtain ⟨_, hxC, hdegx, _, hA_x⟩ := unit_interval_x_degree hdec hB1 hk₀ hx
  let N : Finset V := (nonAdjCycleIndices D C hC.ne_nil x).toFinset.image (cycleGet C hC.ne_nil)
  have hN_iff : ∀ y : V, y ∈ N ↔ y ∈ C ∧ ¬ D.Adj x y ∧ ¬ D.Adj y x := fun y ↦ by
    simp only [N, Finset.mem_image, List.mem_toFinset, mem_nonAdjCycleIndices]
    exact ⟨fun ⟨t, ⟨_, hna⟩, hEq⟩ ↦ ⟨hEq ▸ cycleGet_mem C hC.ne_nil t, hEq ▸ hna⟩,
      fun ⟨hyC, hna⟩ ↦ let ⟨t, ht, hEq⟩ := List.getElem_of_mem hyC
        ⟨t, ⟨ht, (cycleGet_lt_eq hC.ne_nil ht) ▸ hEq ▸ hna⟩,
          (cycleGet_lt_eq hC.ne_nil ht).trans hEq⟩⟩
  have hdegN : ∀ y ∈ N, D.degreeOn (by classical exact C.toFinset) y = C.length := fun y hy ↦
    let ⟨_, ht, hEq⟩ := Finset.mem_image.mp hy
    hEq ▸ (unit_interval_eq20 hdec hB1 hk₀ hx (List.mem_toFinset.mp ht)).1
  obtain ⟨t₁, ht₁, t₂, ht₂, ht12, hna12, hna21⟩ := hnonadj
  exact nonadj_pair_case_completeBipartite hloop hstrong hC hmax hxC hdegx
    (hasGapCuts_of_unitInterval hdec hB1 hk₀ hx)
    (fun t ht w hw ↦ (theoremD_claim4 hloop hC hmax hxC hdegx hN_iff hdegN
      (Finset.mem_image.mpr ⟨t₁, List.mem_toFinset.mpr ht₁, rfl⟩)
      (Finset.mem_image.mpr ⟨t₂, List.mem_toFinset.mpr ht₂, rfl⟩)
      (fun hE ↦ ht12 (nonAdj_injOn_cycleGet hC.nodup hC.ne_nil x
        (List.mem_toFinset.mpr ht₁) (List.mem_toFinset.mpr ht₂) hE)) ⟨hna12, hna21⟩).2
      _ (Finset.mem_image.mpr ⟨t, List.mem_toFinset.mpr ht, rfl⟩) w hw)
    hA_x (fun t ht w hwC hwx ↦ (unit_interval_eq20 hdec hB1 hk₀ hx ht).2.2.1 w hwC hwx)
    hts2 hr2 hrm hno_r

end Papers.arxiv_1911_05998

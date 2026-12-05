module

public import Papers.arxiv_1911_05998.Preliminaries

/-!
# Cyclic Distance, Subpath Surgery, and Degree Helpers (`arXiv:1911.05998`)

Shared cyclic-distance arithmetic, `cycleSubpath` / `cycleOpenBetween` structural lemmas, complete
subdigraph path/cycle constructions, degree-counting helpers, and path/cycle insertion surgery used
across Section 4 of Samvel Kh. Darbinyan, *Cycles of many lengths in digraphs with Meyniel-like
condition* (`arXiv:1911.05998`).

## Main declarations

- `Papers.arxiv_1911_05998.cyclicDist`, `Papers.arxiv_1911_05998.cyclicDist_split`,
  `Papers.arxiv_1911_05998.cyclicDist_add_symm`
- `Papers.arxiv_1911_05998.cycleSubpath_eq_map_range`,
  `Papers.arxiv_1911_05998.cycleOpenBetween_eq_map_range`,
  `Papers.arxiv_1911_05998.cycleSubpath_head`,
  `Papers.arxiv_1911_05998.cycleSubpath_getLast`
- `Papers.arxiv_1911_05998.exists_isDirectedCycle_of_isCompleteOn`,
  `Papers.arxiv_1911_05998.exists_isDirectedPathFromTo_of_isCompleteOn`
- `Papers.arxiv_1911_05998.insert_path_into_directedPathFromTo`,
  `Papers.arxiv_1911_05998.exists_isDirectedCycle_of_insert_arc`,
  `Papers.arxiv_1911_05998.exists_isDirectedCycle_of_replace_cycleSubpath_ba`,
  `Papers.arxiv_1911_05998.not_insert_into_cycleSubpath_full`

## Source correspondence

- `main.tex` (`arXiv:1911.05998`, Section 2 & Section 4):
  cyclic subpath notation `C[x_a, x_b]`, degree partition bounds, and cycle-extension arguments.
-/

public section

namespace Papers.arxiv_1911_05998

open Digraph Finset Function Relation

/-! ### Cyclic Distance Arithmetic -/

section CyclicArithmetic

/-- Cyclic forward distance `(b % m + m - a % m) % m` from `a` to `b` modulo `m`. -/
@[expose] def cyclicDist (m a b : ℕ) : ℕ :=
  (b % m + m - a % m) % m

lemma cyclicDist_def (m a b : ℕ) :
    cyclicDist m a b = (b % m + m - a % m) % m := rfl

theorem cyclicDist_lt {m : ℕ} (hm : 0 < m) (a b : ℕ) : cyclicDist m a b < m := by
  rw [cyclicDist_def]; exact Nat.mod_lt _ hm

theorem cyclicDist_eq_zero_iff {m : ℕ} (hm : 0 < m) (a b : ℕ) :
    cyclicDist m a b = 0 ↔ a % m = b % m := by
  have ha := Nat.mod_lt a hm; have hb := Nat.mod_lt b hm
  rw [cyclicDist_def]
  by_cases hle : a % m ≤ b % m
  · rw [show b % m + m - a % m = (b % m - a % m) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem cyclicDist_pos_of_ne {m : ℕ} (hm : 0 < m) {a b : ℕ} (hab : a % m ≠ b % m) :
    0 < cyclicDist m a b :=
  Nat.pos_of_ne_zero fun hz ↦ hab ((cyclicDist_eq_zero_iff hm a b).mp hz)

@[simp] theorem cyclicDist_mod_left (m a b : ℕ) :
    cyclicDist m (a % m) b = cyclicDist m a b := by
  simp [cyclicDist_def]

@[simp] theorem cyclicDist_mod_right (m a b : ℕ) :
    cyclicDist m a (b % m) = cyclicDist m a b := by
  simp [cyclicDist_def]

theorem mod_add_cyclicDist {m : ℕ} (hm : 0 < m) (a b : ℕ) :
    (a + cyclicDist m a b) % m = b % m := by
  have ha := Nat.mod_lt a hm; have hb := Nat.mod_lt b hm
  rw [cyclicDist_def]
  by_cases hle : a % m ≤ b % m
  · have hd : (b % m + m - a % m) % m = b % m - a % m := by
      rw [show b % m + m - a % m = (b % m - a % m) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [← Nat.mod_add_mod, hd, show a % m + (b % m - a % m) = b % m by omega, Nat.mod_eq_of_lt hb]
  · have hd : (b % m + m - a % m) % m = b % m + m - a % m := Nat.mod_eq_of_lt (by omega)
    rw [← Nat.mod_add_mod, hd, show a % m + (b % m + m - a % m) = b % m + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hb]

theorem cyclicDist_add_self {m : ℕ} (hm : 0 < m) (a d : ℕ) (hd : d < m) :
    cyclicDist m a (a + d) = d := by
  have h1 := mod_add_cyclicDist hm a (a + d)
  have ha := Nat.mod_lt a hm
  have h2 : (a + cyclicDist m a (a + d) + (m - a % m)) % m = (a + d + (m - a % m)) % m := by
    rw [Nat.add_mod (a + cyclicDist _ _ _), h1, ← Nat.add_mod (a + d)]
  have hdiv := Nat.div_add_mod a m
  have hsimp : ∀ t < m, (a + t + (m - a % m)) % m = t := fun t ht ↦ by
    rw [show a + t + (m - a % m) = t + m * (a / m + 1) by rw [Nat.mul_add, Nat.mul_one]; omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
  rwa [hsimp _ (cyclicDist_lt hm a (a + d)), hsimp d hd] at h2

theorem cyclicDist_add_symm {m : ℕ} (hm : 0 < m) {a b : ℕ} (hab : a % m ≠ b % m) :
    cyclicDist m b a + cyclicDist m a b = m := by
  have ha := Nat.mod_lt a hm; have hb := Nat.mod_lt b hm
  rw [cyclicDist_def, cyclicDist_def]
  by_cases hle : a % m ≤ b % m
  · have h1 : (a % m + m - b % m) % m = a % m + m - b % m := Nat.mod_eq_of_lt (by omega)
    have h2 : (b % m + m - a % m) % m = b % m - a % m := by
      rw [show b % m + m - a % m = (b % m - a % m) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    omega
  · have h1 : (a % m + m - b % m) % m = a % m - b % m := by
      rw [show a % m + m - b % m = (a % m - b % m) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    have h2 : (b % m + m - a % m) % m = b % m + m - a % m := Nat.mod_eq_of_lt (by omega)
    omega

theorem cyclicDist_split {m : ℕ} (hm : 0 < m) (a c b : ℕ)
    (hc : cyclicDist m a c ≤ cyclicDist m a b) :
    cyclicDist m a c + cyclicDist m c b = cyclicDist m a b := by
  have h1 := cyclicDist_lt hm a b
  have h2 := mod_add_cyclicDist hm a c
  have h3 : cyclicDist m c b = cyclicDist m (a + cyclicDist m a c) b := by
    rw [← cyclicDist_mod_left m c b, ← h2, cyclicDist_mod_left]
  have h4 : cyclicDist m a (a + cyclicDist m a b) = cyclicDist m a b := by
    rw [← cyclicDist_mod_right m a (a + cyclicDist m a b), mod_add_cyclicDist hm a b,
      cyclicDist_mod_right]
  have h5 : cyclicDist m (a + cyclicDist m a c) (a + cyclicDist m a b) =
      cyclicDist m a b - cyclicDist m a c := by
    have heq : a + cyclicDist m a b =
        (a + cyclicDist m a c) + (cyclicDist m a b - cyclicDist m a c) := by omega
    rw [heq, cyclicDist_add_self hm _ _ (by omega)]
  have h6 : cyclicDist m (a + cyclicDist m a c) b =
      cyclicDist m (a + cyclicDist m a c) (a + cyclicDist m a b) := by
    rw [← cyclicDist_mod_right m _ b, ← mod_add_cyclicDist hm a b, cyclicDist_mod_right]
  omega

theorem cyclicDist_pred_right {m : ℕ} (hm : 0 < m) (a b : ℕ) (hne : a % m ≠ b % m) :
    cyclicDist m a (b + m - 1) = cyclicDist m a b - 1 := by
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    apply hne; rw [hm1, Nat.mod_one, Nat.mod_one]
  have hd_pos := cyclicDist_pos_of_ne hm hne
  have hd_lt := cyclicDist_lt hm a b
  have hb1 : (a + (cyclicDist m a b - 1) + 1) % m = b % m := by
    rw [show a + (cyclicDist m a b - 1) + 1 = a + cyclicDist m a b by omega]
    exact mod_add_cyclicDist hm a b
  have hsub : (b + m - 1 + 1) % m = b % m := by
    rw [show b + m - 1 + 1 = b + m by omega, Nat.add_mod_right]
  have hxy : (b + m - 1 + 1) % m = (a + (cyclicDist m a b - 1) + 1) % m := hb1 ▸ hsub
  have hback : ∀ z : ℕ, (z + 1 + (m - 1)) % m = z % m := fun z ↦ by
    rw [show z + 1 + (m - 1) = z + m by omega, Nat.add_mod_right]
  have hmod : (b + m - 1) % m = (a + (cyclicDist m a b - 1)) % m := by
    rw [← hback (b + m - 1), ← hback (a + (cyclicDist m a b - 1)),
      Nat.add_mod (b + m - 1 + 1), hxy, ← Nat.add_mod (a + (cyclicDist m a b - 1) + 1)]
  rw [← cyclicDist_mod_right, hmod, cyclicDist_mod_right]
  exact cyclicDist_add_self hm a (cyclicDist m a b - 1) (by omega)

theorem cyclicDist_succ_left {m : ℕ} (hm : 0 < m) (a b : ℕ) (hne : a % m ≠ b % m) :
    cyclicDist m (a + 1) b = cyclicDist m a b - 1 := by
  have hm2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    apply hne; rw [hm1, Nat.mod_one, Nat.mod_one]
  have hd_pos := cyclicDist_pos_of_ne hm hne
  have h1 : cyclicDist m a (a + 1) = 1 := cyclicDist_add_self hm a 1 (by omega)
  have hsp := cyclicDist_split hm a (a + 1) b (by omega)
  omega

theorem cyclicDist_add_right {m : ℕ} (hm : 0 < m) (a b t : ℕ)
    (ht : cyclicDist m a b + t < m) :
    cyclicDist m a (b + t) = cyclicDist m a b + t := by
  have hmod : (b + t) % m = (a + (cyclicDist m a b + t)) % m := by
    rw [show a + (cyclicDist m a b + t) = (a + cyclicDist m a b) + t by omega,
      Nat.add_mod (a + cyclicDist m a b) t, mod_add_cyclicDist hm a b, ← Nat.add_mod b t]
  rw [← cyclicDist_mod_right, hmod, cyclicDist_mod_right]
  exact cyclicDist_add_self hm a (cyclicDist m a b + t) ht

end CyclicArithmetic

/-! ### Cycle Indexing and Subpath Calculus -/

section CycleSubpathCalculus

variable {V : Type*}

theorem cycleGet_congr {C : List V} (hne : C ≠ []) {a b : ℕ} (hab : a % C.length = b % C.length) :
    cycleGet C hne a = cycleGet C hne b := by
  rw [← cycleGet_mod C hne a, ← cycleGet_mod C hne b, hab]

theorem cycleGet_reverse_eq {C : List V} (hne : C ≠ []) (k : ℕ) :
    cycleGet C.reverse (List.reverse_ne_nil_iff.mpr hne) k =
      cycleGet C hne (C.length - 1 - k % C.length) := by
  have hpos := List.length_pos_iff.mpr hne
  simp only [cycleGet_def, List.length_reverse]
  rw [List.getElem_reverse]
  congr 1; exact (Nat.mod_eq_of_lt (by have := Nat.mod_lt k hpos; omega)).symm

theorem cycleSubpath_eq_map_range (C : List V) (hne : C ≠ []) (a b : ℕ) :
    cycleSubpath C hne a b =
      (List.range (cyclicDist C.length a b + 1)).map fun t ↦ cycleGet C hne (a + t) := by
  rw [cycleSubpath_def, cyclicDist_def]

theorem cycleOpenBetween_eq_map_range (C : List V) (hne : C ≠ []) (a b : ℕ) :
    cycleOpenBetween C hne a b =
      (List.range (cyclicDist C.length a b - 1)).map fun t ↦ cycleGet C hne (a + 1 + t) := by
  rw [cycleOpenBetween_def, cyclicDist_def]

theorem cycleSubpath_length_cyclicDist {C : List V} (hne : C ≠ []) (a b : ℕ) :
    (cycleSubpath C hne a b).length = cyclicDist C.length a b + 1 := by
  rw [cycleSubpath_eq_map_range, List.length_map, List.length_range]

theorem cycleOpenBetween_length_cyclicDist {C : List V} (hne : C ≠ []) (a b : ℕ) :
    (cycleOpenBetween C hne a b).length = cyclicDist C.length a b - 1 := by
  rw [cycleOpenBetween_eq_map_range, List.length_map, List.length_range]

theorem mem_cycleSubpath_iff {C : List V} (hne : C ≠ []) {a b : ℕ} {w : V} :
    w ∈ cycleSubpath C hne a b ↔
      ∃ t < cyclicDist C.length a b + 1, cycleGet C hne (a + t) = w := by
  rw [cycleSubpath_eq_map_range, List.mem_map]
  simp only [List.mem_range]

theorem mem_cycleOpenBetween_iff {C : List V} (hne : C ≠ []) {a b : ℕ} {w : V} :
    w ∈ cycleOpenBetween C hne a b ↔
      ∃ t < cyclicDist C.length a b - 1, cycleGet C hne (a + 1 + t) = w := by
  rw [cycleOpenBetween_eq_map_range, List.mem_map]
  simp only [List.mem_range]

theorem cycleGet_mem_cycleSubpath_iff {C : List V} (hnd : C.Nodup) (hne : C ≠ []) (a b c : ℕ) :
    cycleGet C hne c ∈ cycleSubpath C hne a b ↔
      cyclicDist C.length a c ≤ cyclicDist C.length a b := by
  have hpos := List.length_pos_iff.mpr hne
  have hlt := cyclicDist_lt hpos a b
  rw [mem_cycleSubpath_iff hne]
  constructor
  · rintro ⟨t, ht, hEq⟩
    have hmod : (a + t) % C.length = c % C.length := (cycleGet_inj_mod hnd hne).mp hEq
    have hcd : cyclicDist C.length a c = cyclicDist C.length a (a + t) := by
      rw [← cyclicDist_mod_right, ← hmod, cyclicDist_mod_right]
    rw [hcd, cyclicDist_add_self hpos a t (by omega)]
    omega
  · intro hc
    refine ⟨cyclicDist C.length a c, by omega, ?_⟩
    exact cycleGet_congr hne (mod_add_cyclicDist hpos a c)

theorem cycleGet_mem_cycleOpenBetween_iff {C : List V} (hnd : C.Nodup) (hne : C ≠ [])
    (a b c : ℕ) :
    cycleGet C hne c ∈ cycleOpenBetween C hne a b ↔
      1 ≤ cyclicDist C.length a c ∧ cyclicDist C.length a c < cyclicDist C.length a b := by
  have hpos := List.length_pos_iff.mpr hne
  have hlt := cyclicDist_lt hpos a b
  rw [mem_cycleOpenBetween_iff hne]
  constructor
  · rintro ⟨t, ht, hEq⟩
    have hmod : (a + 1 + t) % C.length = c % C.length := (cycleGet_inj_mod hnd hne).mp hEq
    have hcd : cyclicDist C.length a c = cyclicDist C.length a (a + (1 + t)) := by
      rw [← cyclicDist_mod_right, ← hmod, show a + (1 + t) = a + 1 + t by omega,
        cyclicDist_mod_right]
    rw [hcd, cyclicDist_add_self hpos a (1 + t) (by omega)]
    omega
  · rintro ⟨hc1, hcb⟩
    refine ⟨cyclicDist C.length a c - 1, by omega, ?_⟩
    apply cycleGet_congr hne
    rw [show a + 1 + (cyclicDist C.length a c - 1) = a + cyclicDist C.length a c by omega]
    exact mod_add_cyclicDist hpos a c

theorem cycleSubpath_disjoint_of_cyclicDist {C : List V} (hnd : C.Nodup) (hne : C ≠ [])
    {a₁ b₁ a₂ b₂ : ℕ} (h1 : cyclicDist C.length a₁ b₁ < cyclicDist C.length a₁ a₂)
    (h2 : cyclicDist C.length a₁ a₂ + cyclicDist C.length a₂ b₂ < C.length) :
    List.Disjoint (cycleSubpath C hne a₁ b₁) (cycleSubpath C hne a₂ b₂) := by
  have hpos := List.length_pos_iff.mpr hne
  intro w hw1 hw2
  obtain ⟨t, ht, rfl⟩ := (mem_cycleSubpath_iff hne).mp hw2
  have hd : cyclicDist C.length a₁ (a₂ + t) = cyclicDist C.length a₁ a₂ + t :=
    cyclicDist_add_right hpos a₁ a₂ t (by omega)
  have hle := (cycleGet_mem_cycleSubpath_iff hnd hne a₁ b₁ (a₂ + t)).mp hw1
  omega

theorem cycleSubpath_subset {C : List V} (hne : C ≠ []) (a b : ℕ) :
    ∀ w ∈ cycleSubpath C hne a b, w ∈ C := fun _ hw ↦ by
  obtain ⟨_, _, rfl⟩ := (mem_cycleSubpath_iff hne).mp hw
  exact cycleGet_mem C hne _

theorem cycleOpenBetween_subset {C : List V} (hne : C ≠ []) (a b : ℕ) :
    ∀ w ∈ cycleOpenBetween C hne a b, w ∈ C := fun _ hw ↦ by
  obtain ⟨_, _, rfl⟩ := (mem_cycleOpenBetween_iff hne).mp hw
  exact cycleGet_mem C hne _

theorem cycleSubpath_nodup {C : List V} (hnd : C.Nodup) (hne : C ≠ []) (a b : ℕ) :
    (cycleSubpath C hne a b).Nodup := by
  have hpos := List.length_pos_iff.mpr hne
  have hd_lt := cyclicDist_lt hpos a b
  rw [cycleSubpath_eq_map_range]
  refine (List.nodup_map_iff_inj_on List.nodup_range).mpr fun i hi j hj hEq ↦ ?_
  rw [List.mem_range] at hi hj
  have hmod : (a + i) % C.length = (a + j) % C.length := (cycleGet_inj_mod hnd hne).mp hEq
  have ha := Nat.mod_lt a hpos; have hdiv := Nat.div_add_mod a C.length
  have h1 : (a + i + (C.length - a % C.length)) % C.length =
      (a + j + (C.length - a % C.length)) % C.length := by
    rw [Nat.add_mod (a + i), hmod, ← Nat.add_mod (a + j)]
  have hsimp : ∀ k < C.length, (a + k + (C.length - a % C.length)) % C.length = k := fun k hk ↦ by
    rw [show a + k + (C.length - a % C.length) = k + C.length * (a / C.length + 1) by
      rw [Nat.mul_add, Nat.mul_one]; omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk]
  simpa only [hsimp i (by omega), hsimp j (by omega)] using h1

theorem cycleSubpath_head {C : List V} (hne : C ≠ []) (a b : ℕ)
    (hneP : cycleSubpath C hne a b ≠ []) :
    (cycleSubpath C hne a b).head hneP = cycleGet C hne a := by
  rw [List.head_eq_getElem_zero]
  simp only [cycleSubpath_eq_map_range, List.getElem_map, List.getElem_range, add_zero]

theorem cycleSubpath_getLast {C : List V} (hnd : C.Nodup) (hne : C ≠ []) (a b : ℕ)
    (hneP : cycleSubpath C hne a b ≠ []) :
    (cycleSubpath C hne a b).getLast hneP = cycleGet C hne b := by
  have hpos := List.length_pos_iff.mpr hne
  rw [List.getLast_eq_getElem]
  simp only [cycleSubpath_eq_map_range, List.getElem_map, List.getElem_range, List.length_map,
    List.length_range, Nat.add_sub_cancel]
  exact (cycleGet_inj_mod hnd hne).mpr (mod_add_cyclicDist hpos a b)

theorem cycleSubpath_toFinset_eq_of_dist_eq_sub_one [DecidableEq V] {C : List V}
    (hnd : C.Nodup) (hne : C ≠ []) {a b : ℕ} (hd : cyclicDist C.length a b = C.length - 1) :
    (cycleSubpath C hne a b).toFinset = C.toFinset := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro w hw
    exact List.mem_toFinset.mpr (cycleSubpath_subset hne a b w (List.mem_toFinset.mp hw))
  · rw [List.toFinset_card_of_nodup (cycleSubpath_nodup hnd hne a b),
      List.toFinset_card_of_nodup hnd, cycleSubpath_length_cyclicDist, hd]
    have := List.length_pos_iff.mpr hne; omega

theorem cycleOpenBetween_eq_cycleSubpath {C : List V} (hne : C ≠ []) {a b : ℕ}
    (hd2 : 2 ≤ cyclicDist C.length a b) :
    cycleOpenBetween C hne a b =
      cycleSubpath C hne (a + 1) (a + cyclicDist C.length a b - 1) := by
  have hpos := List.length_pos_iff.mpr hne
  have hd_lt := cyclicDist_lt hpos a b
  have hd_sub : cyclicDist C.length (a + 1) (a + cyclicDist C.length a b - 1) =
      cyclicDist C.length a b - 2 := by
    have heq : a + cyclicDist C.length a b - 1 = (a + 1) + (cyclicDist C.length a b - 2) := by
      omega
    rw [heq]; exact cyclicDist_add_self hpos (a + 1) (cyclicDist C.length a b - 2) (by omega)
  rw [cycleOpenBetween_eq_map_range, cycleSubpath_eq_map_range, hd_sub,
    show cyclicDist C.length a b - 2 + 1 = cyclicDist C.length a b - 1 by omega]

theorem exists_isDirectedCycle_rotate_last {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C)
    {v : V} (hv : v ∈ C) :
    ∃ C' : List V, D.IsDirectedCycle C' ∧ C'.length = C.length ∧
      (∀ w, w ∈ C' ↔ w ∈ C) ∧
      ∀ hpos : 0 < C'.length, C'[C'.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) = v := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
  let C' := C.rotate (k + 1)
  have hrot : C ~r C' := ⟨k + 1, rfl⟩
  have hC' : D.IsDirectedCycle C' := hC.of_isRotated hrot
  have hlen : C'.length = C.length := List.length_rotate _ _
  have hmem : ∀ w, w ∈ C' ↔ w ∈ C := fun _ ↦ hrot.mem_iff.symm
  have hlast : ∀ hpos : 0 < C'.length,
      C'[C'.length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) = C[k]'hk := fun hpos' ↦ by
    dsimp only [C']
    rw [List.getElem_rotate]
    congr 1
    have hpos0 := hC.isDirectedPath.length_pos
    have hlen' : C'.length = C.length := hlen
    rw [hlen', show (C.length - 1 + (k + 1)) % C.length = (k + C.length) % C.length by
      congr 1; omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  exact ⟨C', hC', hlen, hmem, hlast⟩

end CycleSubpathCalculus

/-! ### Completeness, Degrees, and Cycle/Path Surgery -/

section CompletenessAndSurgery

variable {V : Type*}

theorem degreeOn_filter_eq_totalDegree_induce [Fintype V] (D : Digraph V)
    (P : V → Prop) [DecidablePred P] {v : V} (hv : P v) :
    D.degreeOn (Finset.univ.filter P) v = (D.induce {w : V | P w}).totalDegree ⟨v, hv⟩ := by
  classical
  rw [degreeOn_eq_card_filter, totalDegree_def, outDegree_eq_card_filter, inDegree_eq_card_filter]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.card_bij (fun w hw ↦ ⟨w, (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2⟩)
      (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        induce_adj.mpr (Finset.mem_filter.mp hw).2⟩)
      (fun _ _ _ _ hEq ↦ congrArg Subtype.val hEq)
      (fun ⟨w, hwP⟩ hw ↦ ⟨w, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwP⟩,
          induce_adj.mp (Finset.mem_filter.mp hw).2⟩, rfl⟩)
  · refine Finset.card_bij (fun w hw ↦ ⟨w, (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2⟩)
      (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        induce_adj.mpr (Finset.mem_filter.mp hw).2⟩)
      (fun _ _ _ _ hEq ↦ congrArg Subtype.val hEq)
      (fun ⟨w, hwP⟩ hw ↦ ⟨w, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwP⟩,
          induce_adj.mp (Finset.mem_filter.mp hw).2⟩, rfl⟩)

theorem adj_both_of_mem_of_degreeOn_eq_two_mul_card_sub_one {D : Digraph V}
    (hloop : D.IsLoopless) {S : Finset V} {u : V} (hu : u ∈ S)
    (hdeg : D.degreeOn S u = 2 * (#S - 1)) {v : V} (hv : v ∈ S) (hvu : v ≠ u) :
    D.Adj u v ∧ D.Adj v u := by
  classical
  have hdisj : Disjoint ({u} : Finset V) (S.erase u) := Finset.disjoint_singleton_left.mpr
    (Finset.notMem_erase u S)
  have hunion : ({u} : Finset V) ∪ S.erase u = S := Finset.insert_erase hu
  have hdeg0 : D.degreeOn {u} u = 0 := (degreeOn_singleton_eq_zero_iff D).mpr ⟨hloop u, hloop u⟩
  have hdeg_er : D.degreeOn (S.erase u) u = 2 * #(S.erase u) := by
    have hsum := degreeOn_union_disjoint D hdisj u
    rw [hunion, hdeg0, zero_add] at hsum
    rw [Finset.card_erase_of_mem hu]; omega
  exact adj_both_of_degreeOn_eq_two_mul_card hdeg_er (Finset.mem_erase.mpr ⟨hvu, hv⟩)

theorem exists_isDirectedCycle_of_isCompleteOn {D : Digraph V} {S : Finset V}
    (hcomp : D.IsCompleteOn (S : Set V)) (hcard : 2 ≤ #S) :
    ∃ C : List V, D.IsDirectedCycle C ∧ C.length = #S ∧ ∀ v ∈ C, v ∈ S := by
  let e : Fin #S ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let C : List V := (List.finRange #S).map fun i ↦ (e i).1
  have hne : C ≠ [] :=
    List.ne_nil_of_length_pos (by rw [List.length_map, List.length_finRange]; omega)
  have hnd : C.Nodup :=
    (List.nodup_finRange #S).map (Subtype.val_injective.comp e.injective)
  have hmem : ∀ v ∈ C, v ∈ S := by
    intro v hv; simp only [C, List.mem_map] at hv
    obtain ⟨i, _, rfl⟩ := hv; exact (e i).2
  have hch : C.IsChain D.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [C, List.getElem_map, List.getElem_finRange]
    have hne_ij : (e ⟨i, by simp [C] at hi; omega⟩).1 ≠
        (e ⟨i + 1, by simp [C] at hi; omega⟩).1 := by
      intro hEq; have := Fin.mk.inj (e.injective (Subtype.ext hEq)); omega
    exact hcomp (e _).2 (e _).2 hne_ij
  have hcl : D.Adj (C.getLast hne) (C.head hne) := by
    rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
    simp only [C, List.getElem_map, List.getElem_finRange, List.length_map, List.length_finRange]
    have hlt : #S - 1 < #S := by omega
    have hne0 : (e ⟨#S - 1, hlt⟩).1 ≠ (e ⟨0, by omega⟩).1 := by
      intro hEq; have := Fin.mk.inj (e.injective (Subtype.ext hEq)); omega
    exact hcomp (e _).2 (e _).2 hne0
  exact ⟨C, ⟨hne, hnd, hch, hcl⟩, by simp [C], hmem⟩

theorem exists_isDirectedPathFromTo_of_isCompleteOn {D : Digraph V} {S : Finset V}
    (hcomp : D.IsCompleteOn (S : Set V)) (hcard : 1 ≤ #S) :
    ∃ u ∈ S, ∃ v ∈ S, ∃ P : List V,
      D.IsDirectedPathFromTo P u v ∧ P.length = #S ∧ ∀ w ∈ P, w ∈ S := by
  let e : Fin #S ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let P : List V := (List.finRange #S).map fun i ↦ (e i).1
  have hne : P ≠ [] :=
    List.ne_nil_of_length_pos (by rw [List.length_map, List.length_finRange]; omega)
  have hnd : P.Nodup :=
    (List.nodup_finRange #S).map (Subtype.val_injective.comp e.injective)
  have hch : P.IsChain D.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [P, List.getElem_map, List.getElem_finRange]
    have hne_ij : (e ⟨i, by simp [P] at hi; omega⟩).1 ≠
        (e ⟨i + 1, by simp [P] at hi; omega⟩).1 := by
      intro hEq; have := Fin.mk.inj (e.injective (Subtype.ext hEq)); omega
    exact hcomp (e _).2 (e _).2 hne_ij
  have hlt : #S - 1 < #S := by omega
  refine ⟨(e ⟨0, by omega⟩).1, (e ⟨0, by omega⟩).2,
    (e ⟨#S - 1, hlt⟩).1, (e ⟨#S - 1, hlt⟩).2, P,
    ⟨⟨hne, hnd, hch⟩, ?_, ?_⟩, by simp [P], fun w hw ↦ ?_⟩
  · rw [List.head?_eq_some_head hne, List.head_eq_getElem_zero]; simp [P]
  · rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]; simp [P]
  · simp only [P, List.mem_map] at hw; obtain ⟨i, _, rfl⟩ := hw; exact (e i).2

theorem complete_list_directedPath {D : Digraph V} {L : List V} (hL : L ≠ [])
    (hnd : L.Nodup) (hcomp : D.IsCompleteOn {v : V | v ∈ L}) :
    D.IsDirectedPath L := by
  refine ⟨hL, hnd, List.isChain_iff_getElem.mpr fun i hi ↦ ?_⟩
  have hne : L[i]'(by omega) ≠ L[i + 1]'hi := fun hEq ↦ by
    have := (List.Nodup.getElem_inj_iff hnd).mp hEq; omega
  exact hcomp (List.getElem_mem (by omega)) (List.getElem_mem hi) hne

theorem degreeOn_biUnion_pairwiseDisjoint [DecidableEq V] {ι : Type*} (D : Digraph V)
    (s : Finset ι) (f : ι → Finset V) (hdisj : (s : Set ι).PairwiseDisjoint f) (x : V) :
    D.degreeOn (s.biUnion f) x = ∑ i ∈ s, D.degreeOn (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hda : Disjoint (f a) (t.biUnion f) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun b hb ↦ hdisj (Finset.mem_insert_self a t)
        (Finset.mem_insert_of_mem hb) (ne_of_mem_of_not_mem hb ha).symm
    rw [degreeOn_union_disjoint D hda x, ih (hdisj.subset (Finset.subset_insert a t))]

theorem degreeOn_le_card_of_not_adj_out (D : Digraph V) {S : Finset V} {x : V}
    (hout : ∀ w ∈ S, ¬ D.Adj x w) : D.degreeOn S x ≤ #S := by
  classical
  rw [degreeOn_eq_card_filter]
  have h0 : #{w ∈ S | D.Adj x w} = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr hout)
  have h1 := Finset.card_filter_le S fun w ↦ D.Adj w x
  omega

theorem degreeOn_le_card_of_not_adj_in (D : Digraph V) {S : Finset V} {x : V}
    (hin : ∀ w ∈ S, ¬ D.Adj w x) : D.degreeOn S x ≤ #S := by
  classical
  rw [degreeOn_eq_card_filter]
  have h0 : #{w ∈ S | D.Adj w x} = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr hin)
  have h1 := Finset.card_filter_le S fun w ↦ D.Adj x w
  omega

theorem degreeOn_eq_zero_of_not_adj (D : Digraph V) {S : Finset V} {x : V}
    (hno : ∀ w ∈ S, ¬ D.Adj x w ∧ ¬ D.Adj w x) : D.degreeOn S x = 0 := by
  classical
  rw [degreeOn_eq_card_filter]
  have h1 : #{w ∈ S | D.Adj x w} = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun w hw ↦ (hno w hw).1)
  have h2 : #{w ∈ S | D.Adj w x} = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun w hw ↦ (hno w hw).2)
  omega

theorem forall_adj_in_of_degreeOn_eq_card (D : Digraph V) {S : Finset V} {x : V}
    (hout : ∀ w ∈ S, ¬ D.Adj x w) (hdeg : D.degreeOn S x = #S) :
    ∀ w ∈ S, D.Adj w x := by
  classical
  rw [degreeOn_eq_card_filter] at hdeg
  have h0 : #{w ∈ S | D.Adj x w} = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr hout)
  have h1 : #{w ∈ S | D.Adj w x} = #S := by omega
  have hsub : S.filter (fun w ↦ D.Adj w x) = S :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (h1 ▸ le_rfl)
  intro w hw; rw [← hsub] at hw; exact (Finset.mem_filter.mp hw).2

theorem forall_adj_out_of_degreeOn_eq_card (D : Digraph V) {S : Finset V} {x : V}
    (hin : ∀ w ∈ S, ¬ D.Adj w x) (hdeg : D.degreeOn S x = #S) :
    ∀ w ∈ S, D.Adj x w := by
  classical
  rw [degreeOn_eq_card_filter] at hdeg
  have h0 : #{w ∈ S | D.Adj w x} = 0 :=
    Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr hin)
  have h1 : #{w ∈ S | D.Adj x w} = #S := by omega
  have hsub : S.filter (fun w ↦ D.Adj x w) = S :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (h1 ▸ le_rfl)
  intro w hw; rw [← hsub] at hw; exact (Finset.mem_filter.mp hw).2

theorem exists_directedPathFromTo_of_reflTransGen {D : Digraph V} {u v : V}
    (h : ReflTransGen D.Adj u v) : ∃ P : List V, D.IsDirectedPathFromTo P u v := by
  classical
  have hsplit : ∀ {L : List V} {y : V}, y ∈ L → ∃ A B : List V, L = A ++ y :: B := by
    intro L y hyL
    induction L with
    | nil => simp at hyL
    | cons a t ihL =>
      by_cases haw : a = y
      · exact haw ▸ ⟨[], t, rfl⟩
      · obtain ⟨A, B, hEq⟩ := ihL ((List.mem_cons.mp hyL).resolve_left (Ne.symm haw))
        exact ⟨a :: A, B, by rw [hEq]; rfl⟩
  induction h with
  | refl => exact ⟨[u], ⟨isDirectedPath_singleton D u, rfl, rfl⟩⟩
  | @tail x y _ hxy ih =>
    obtain ⟨P, hP⟩ := ih
    if hy : y ∈ P then
      obtain ⟨A, B, hEq⟩ := hsplit hy
      have hsub : List.Sublist (A ++ [y]) P := by
        rw [hEq]; exact (List.Sublist.refl A).append (List.Sublist.cons_cons y (List.nil_sublist B))
      have hpref : A ++ [y] <+: P := ⟨B, by rw [hEq]; simp [List.append_assoc]⟩
      have hhead : (A ++ [y]).head? = some u := by
        cases A <;> { have hh := hP.2.1; rw [hEq] at hh; simpa using hh }
      exact ⟨A ++ [y], ⟨⟨by simp, hP.1.nodup.sublist hsub, hP.1.isChain.prefix hpref⟩,
        hhead, List.getLast?_concat⟩⟩
    else
      have hyx : x ≠ y := fun hEq ↦ hy (hEq ▸ List.mem_of_getLast? hP.2.2)
      have hpair : D.IsDirectedPathFromTo [x, y] x y :=
        ⟨⟨by simp, List.nodup_cons.mpr ⟨by simp [hyx], List.nodup_singleton _⟩,
          List.isChain_cons_cons.mpr ⟨hxy, List.isChain_singleton _⟩⟩, rfl, rfl⟩
      exact ⟨P ++ [y], hP.append_tail hpair (by simp [hy])⟩

theorem insert_path_into_directedPathFromTo {D : Digraph V} {P R : List V} {x₁ xₘ y₀ y₁ : V}
    (hP : D.IsDirectedPathFromTo P x₁ xₘ) (hR : D.IsDirectedPathFromTo R y₀ y₁)
    (hRA : ∀ w ∈ R, w ∉ P) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < P.length)
    (hleft : D.Adj (P[k - 1]'(by omega)) y₀) (hright : D.Adj y₁ (P[k]'(by omega))) :
    D.IsDirectedPathFromTo (P.take k ++ R ++ P.drop k) x₁ xₘ := by
  let A := P.take k
  let B := P.drop k
  have hAne : A ≠ [] := List.ne_nil_of_length_pos (by simp [A]; omega)
  have hBne : B ≠ [] := List.ne_nil_of_length_pos (by simp [B]; omega)
  have hPnd : P.Nodup := hP.1.nodup
  have hA_sub : A <+: P := List.take_prefix k P
  have hB_suf : B <:+ P := List.drop_suffix k P
  have hAB_disj : List.Disjoint A B := fun w hwA hwB ↦ by
    obtain ⟨i, hi, hEq1⟩ := List.getElem_of_mem hwA
    obtain ⟨j, hj, hEq2⟩ := List.getElem_of_mem hwB
    simp only [A, List.length_take, List.getElem_take] at hi hEq1
    simp only [B, List.length_drop, List.getElem_drop] at hj hEq2
    have := (List.Nodup.getElem_inj_iff hPnd).mp
      (hEq1.trans hEq2.symm : P[i]'(by omega) = P[k + j]'(by omega))
    omega
  have hA : D.IsDirectedPathFromTo A x₁ (P[k - 1]'(by omega)) := by
    refine ⟨hP.1.take hk1, ?_, ?_⟩
    · rw [List.head?_eq_some_head hAne, List.head_eq_getElem_zero]
      have h0 : A[0]'(List.length_pos_iff.mpr hAne) = P[0]'hP.1.length_pos := by simp [A]
      rw [h0, ← List.head_eq_getElem_zero (hl := hP.1.ne_nil),
        ← List.head?_eq_some_head hP.1.ne_nil]
      exact hP.2.1
    · rw [List.getLast?_eq_some_getLast hAne, List.getLast_eq_getElem]
      have hAlen : A.length = k := by simp [A]; omega
      have h1 : A[A.length - 1]'(by omega) = P[k - 1]'(by omega) := by
        simp only [A, List.getElem_take, hAlen]
      rw [h1]
  have hB : D.IsDirectedPathFromTo B (P[k]'(by omega)) xₘ := by
    refine ⟨hP.1.drop hk2, ?_, ?_⟩
    · rw [List.head?_eq_some_head hBne, List.head_eq_getElem_zero]
      have h0 : B[0]'(List.length_pos_iff.mpr hBne) = P[k]'(by omega) := by simp [B]
      rw [h0]
    · rw [List.getLast?_eq_some_getLast hBne, List.getLast_eq_getElem]
      have hBlen : B.length = P.length - k := by simp [B]
      have h1 : B[B.length - 1]'(by omega) = P[P.length - 1]'(by omega) := by
        simp only [B, List.getElem_drop, hBlen]; congr 1; omega
      rw [h1, ← List.getLast_eq_getElem (h := hP.1.ne_nil),
        ← List.getLast?_eq_some_getLast hP.1.ne_nil]
      exact hP.2.2
  have hAR_nd : (A ++ R).Nodup := List.nodup_append.mpr
    ⟨hA.1.nodup, hR.1.nodup, fun _ hwA z hwR hEq ↦ hRA z hwR (hEq ▸ hA_sub.subset hwA)⟩
  have hAR_ch : (A ++ R).IsChain D.Adj := by
    rw [List.isChain_append]
    refine ⟨hA.1.isChain, hR.1.isChain, fun u hu v hv ↦ ?_⟩
    have hu' : u = P[k - 1]'(by omega) := by
      have := (Option.some.inj (hA.2.2.symm.trans hu)).symm; exact this
    have hv' : v = y₀ := by
      have := (Option.some.inj (hR.2.1.symm.trans hv)).symm; exact this
    rw [hu', hv']; exact hleft
  have hAR : D.IsDirectedPathFromTo (A ++ R) x₁ y₁ :=
    ⟨⟨List.append_ne_nil_of_left_ne_nil hAne R, hAR_nd, hAR_ch⟩,
      by rw [List.head?_append_of_ne_nil _ hAne]; exact hA.2.1,
      by rw [List.getLast?_append_of_ne_nil _ hR.1.ne_nil]; exact hR.2.2⟩
  have hARB_nd : ((A ++ R) ++ B).Nodup := List.nodup_append.mpr ⟨hAR_nd, hB.1.nodup,
    fun w hwAR z hwB hEq ↦ by
      rcases List.mem_append.mp hwAR with hwA | hwR
      · exact hAB_disj hwA (hEq ▸ hwB)
      · exact hRA w hwR (hEq ▸ hB_suf.subset hwB)⟩
  have hARB_ch : ((A ++ R) ++ B).IsChain D.Adj := by
    rw [List.isChain_append]
    refine ⟨hAR_ch, hB.1.isChain, fun u hu v hv ↦ ?_⟩
    have hu' : u = y₁ := by
      have := (Option.some.inj (hAR.2.2.symm.trans hu)).symm; exact this
    have hv' : v = P[k]'(by omega) := by
      have := (Option.some.inj (hB.2.1.symm.trans hv)).symm; exact this
    rw [hu', hv']; exact hright
  exact ⟨⟨List.append_ne_nil_of_right_ne_nil _ hBne, hARB_nd, hARB_ch⟩,
    by rw [List.head?_append_of_ne_nil _ hAR.1.ne_nil]; exact hAR.2.1,
    by rw [List.getLast?_append_of_ne_nil _ hBne]; exact hB.2.2⟩

theorem exists_isDirectedCycle_of_insert_arc {D : Digraph V} {C R : List V} {u v : V}
    (hC : D.IsDirectedCycle C) (hR : D.IsDirectedPathFromTo R u v) (hRC : ∀ w ∈ R, w ∉ C)
    (a : ℕ) (hau : D.Adj (cycleGet C hC.ne_nil a) u)
    (hva : D.Adj v (cycleGet C hC.ne_nil (a + 1))) :
    ∃ C' : List V, D.IsDirectedCycle C' ∧ C'.length = C.length + R.length := by
  have hpos := hC.isDirectedPath.length_pos
  let P := cycleSubpath C hC.ne_nil (a + 1) (a + C.length)
  have hP := cycleSubpath_isDirectedPathFromTo hC (a + 1) (a + C.length)
  have hPlen : P.length = C.length := by
    rw [cycleSubpath_length_cyclicDist]
    have heq : a + C.length = (a + 1) + (C.length - 1) := by omega
    rw [heq, cyclicDist_add_self hpos (a + 1) (C.length - 1) (by omega)]; omega
  have hPsub : ∀ w ∈ P, w ∈ C := cycleSubpath_subset hC.ne_nil _ _
  have hheadP : P.head hP.1.ne_nil = cycleGet C hC.ne_nil (a + 1) :=
    cycleSubpath_head hC.ne_nil _ _ hP.1.ne_nil
  have hlastP : P.getLast hP.1.ne_nil = cycleGet C hC.ne_nil a := by
    rw [cycleSubpath_getLast hC.nodup hC.ne_nil _ _ hP.1.ne_nil]
    exact cycleGet_congr hC.ne_nil (Nat.add_mod_right a C.length)
  have hheadR : R.head hR.1.ne_nil = u := by
    simpa [List.head?_eq_some_head hR.1.ne_nil] using hR.2.1
  have hlastR : R.getLast hR.1.ne_nil = v := by
    simpa [List.getLast?_eq_some_getLast hR.1.ne_nil] using hR.2.2
  have hnd : (P ++ R).Nodup := List.nodup_append.mpr
    ⟨hP.1.nodup, hR.1.nodup, fun _ hwP z hwR hEq ↦ hRC z hwR (hEq ▸ hPsub _ hwP)⟩
  have hch : (P ++ R).IsChain D.Adj := by
    rw [List.isChain_append]
    refine ⟨hP.1.isChain, hR.1.isChain, fun x hx y hy ↦ ?_⟩
    have hx' : x = cycleGet C hC.ne_nil a := by
      rw [← hlastP, ← Option.some_inj, ← List.getLast?_eq_some_getLast hP.1.ne_nil]; exact hx.symm
    have hy' : y = u := by
      rw [← hheadR, ← Option.some_inj, ← List.head?_eq_some_head hR.1.ne_nil]; exact hy.symm
    rw [hx', hy']; exact hau
  have hcl : D.Adj ((P ++ R).getLast (List.append_ne_nil_of_right_ne_nil P hR.1.ne_nil))
      ((P ++ R).head (List.append_ne_nil_of_left_ne_nil hP.1.ne_nil R)) := by
    rw [List.getLast_append_of_ne_nil _ hR.1.ne_nil,
      List.head_append_of_ne_nil hP.1.ne_nil, hlastR, hheadP]
    exact hva
  exact ⟨P ++ R, ⟨List.append_ne_nil_of_left_ne_nil hP.1.ne_nil R, hnd, hch, hcl⟩,
    by rw [List.length_append, hPlen]⟩

theorem exists_isDirectedCycle_of_replace_cycleSubpath_ba {D : Digraph V} {C Q : List V}
    (hC : D.IsDirectedCycle C) {a b : ℕ} (hab : a % C.length ≠ b % C.length)
    (hQ : D.IsDirectedPathFromTo Q (cycleGet C hC.ne_nil b) (cycleGet C hC.ne_nil a))
    (hQB : ∀ w ∈ Q, w ∉ cycleOpenBetween C hC.ne_nil a b) :
    ∃ C' : List V, D.IsDirectedCycle C' ∧
      C'.length = Q.length + (cycleOpenBetween C hC.ne_nil a b).length := by
  have hpos := hC.isDirectedPath.length_pos
  set B := cycleOpenBetween C hC.ne_nil a b
  set d := cyclicDist C.length a b
  have hd_pos := cyclicDist_pos_of_ne hpos hab
  have hd_lt := cyclicDist_lt hpos a b
  have hheadQ : Q.head hQ.1.ne_nil = cycleGet C hC.ne_nil b := by
    simpa [List.head?_eq_some_head hQ.1.ne_nil] using hQ.2.1
  have hlastQ : Q.getLast hQ.1.ne_nil = cycleGet C hC.ne_nil a := by
    simpa [List.getLast?_eq_some_getLast hQ.1.ne_nil] using hQ.2.2
  by_cases hB : B = []
  · have hd1 : d = 1 := by
      have hlen : B.length = 0 := by simp [hB]
      rw [cycleOpenBetween_length_cyclicDist] at hlen; omega
    have hbmod : (a + 1) % C.length = b % C.length := by
      rw [← hd1]; exact mod_add_cyclicDist hpos a b
    have hab_adj : D.Adj (cycleGet C hC.ne_nil a) (cycleGet C hC.ne_nil b) := by
      rw [← cycleGet_congr hC.ne_nil hbmod]; exact adj_cycleGet hC a
    refine ⟨Q, ⟨hQ.1.ne_nil, hQ.1.nodup, hQ.1.isChain, ?_⟩, by simp [hB]⟩
    rw [hlastQ, hheadQ]; exact hab_adj
  · have hd2 : 2 ≤ d := by
      have hlen : 0 < B.length := List.length_pos_iff.mpr hB
      rw [cycleOpenBetween_length_cyclicDist] at hlen; omega
    have hB_eq : B = cycleSubpath C hC.ne_nil (a + 1) (a + d - 1) :=
      cycleOpenBetween_eq_cycleSubpath hC.ne_nil hd2
    have hBp : D.IsDirectedPathFromTo B (cycleGet C hC.ne_nil (a + 1))
        (cycleGet C hC.ne_nil (a + d - 1)) := by
      rw [hB_eq]; exact cycleSubpath_isDirectedPathFromTo hC (a + 1) (a + d - 1)
    have hheadB : B.head hB = cycleGet C hC.ne_nil (a + 1) := by
      simpa [List.head?_eq_some_head hB] using hBp.2.1
    have hlastB : B.getLast hB = cycleGet C hC.ne_nil (a + d - 1) := by
      simpa [List.getLast?_eq_some_getLast hB] using hBp.2.2
    have hnd : (Q ++ B).Nodup := List.nodup_append.mpr
      ⟨hQ.1.nodup, hBp.1.nodup, fun w hwQ z hwB hEq ↦ hQB w hwQ (hEq ▸ hwB)⟩
    have hch : (Q ++ B).IsChain D.Adj := by
      rw [List.isChain_append]
      refine ⟨hQ.1.isChain, hBp.1.isChain, fun x hx y hy ↦ ?_⟩
      have hx' : x = cycleGet C hC.ne_nil a := by
        rw [← hlastQ, ← Option.some_inj, ← List.getLast?_eq_some_getLast hQ.1.ne_nil]; exact hx.symm
      have hy' : y = cycleGet C hC.ne_nil (a + 1) := by
        rw [← hheadB, ← Option.some_inj, ← List.head?_eq_some_head hB]; exact hy.symm
      rw [hx', hy']; exact adj_cycleGet hC a
    have hcl : D.Adj ((Q ++ B).getLast (List.append_ne_nil_of_right_ne_nil Q hB))
        ((Q ++ B).head (List.append_ne_nil_of_left_ne_nil hQ.1.ne_nil B)) := by
      rw [List.getLast_append_of_ne_nil _ hB,
        List.head_append_of_ne_nil hQ.1.ne_nil, hlastB, hheadQ]
      have hmod : (a + d - 1 + 1) % C.length = b % C.length := by
        rw [show a + d - 1 + 1 = a + d by omega]; exact mod_add_cyclicDist hpos a b
      rw [← cycleGet_congr hC.ne_nil hmod]
      exact adj_cycleGet hC (a + d - 1)
    exact ⟨Q ++ B, ⟨List.append_ne_nil_of_left_ne_nil hQ.1.ne_nil B, hnd, hch, hcl⟩,
      List.length_append⟩

theorem isDirectedCycle_cons_cycleSubpath {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) {x : V} (hxC : x ∉ C) {a d : ℕ} (hd1 : 1 ≤ d)
    (hdm : d < C.length) (hxa : D.Adj x (cycleGet C hC.ne_nil a))
    (hbx : D.Adj (cycleGet C hC.ne_nil (a + d - 1)) x) :
    D.IsDirectedCycle (x :: cycleSubpath C hC.ne_nil a (a + d - 1)) ∧
      (x :: cycleSubpath C hC.ne_nil a (a + d - 1)).length = d + 1 := by
  have hpos := hC.isDirectedPath.length_pos
  have hP := cycleSubpath_isDirectedPathFromTo hC a (a + d - 1)
  have hPne := hP.1.ne_nil
  have hxP : x ∉ cycleSubpath C hC.ne_nil a (a + d - 1) := fun hmem ↦
    hxC (cycleSubpath_subset hC.ne_nil a (a + d - 1) x hmem)
  have hhead : (cycleSubpath C hC.ne_nil a (a + d - 1)).head hPne = cycleGet C hC.ne_nil a :=
    cycleSubpath_head hC.ne_nil a (a + d - 1) hPne
  have hlast : (cycleSubpath C hC.ne_nil a (a + d - 1)).getLast hPne =
      cycleGet C hC.ne_nil (a + d - 1) :=
    cycleSubpath_getLast hC.nodup hC.ne_nil a (a + d - 1) hPne
  have hlen : (x :: cycleSubpath C hC.ne_nil a (a + d - 1)).length = d + 1 := by
    rw [List.length_cons, cycleSubpath_length_cyclicDist,
      show a + d - 1 = a + (d - 1) by omega, cyclicDist_add_self hpos a (d - 1) (by omega)]
    omega
  refine ⟨⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨hxP, hP.1.nodup⟩, ?_, ?_⟩, hlen⟩
  · rcases hPeq : cycleSubpath C hC.ne_nil a (a + d - 1) with _ | ⟨p₀, ps⟩
    · exact absurd hPeq hPne
    · have hp₀ : p₀ = cycleGet C hC.ne_nil a := by rw [← hhead]; simp [hPeq]
      exact List.isChain_cons_cons.mpr ⟨hp₀ ▸ hxa, hPeq ▸ hP.1.isChain⟩
  · rw [List.getLast_cons hPne, List.head_cons, hlast]; exact hbx

theorem not_insert_into_cycleSubpath_full {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) (hmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    {x : V} (hxC : x ∉ C) (b : ℕ) :
    ∀ i : Fin ((cycleSubpath C hC.ne_nil b (b + C.length - 1)).length - 1),
      ¬ (D.Adj ((cycleSubpath C hC.ne_nil b (b + C.length - 1))[i.val]'(by omega)) x ∧
        D.Adj x ((cycleSubpath C hC.ne_nil b (b + C.length - 1))[i.val + 1]'(by omega))) := by
  have hpos := hC.isDirectedPath.length_pos
  set P := cycleSubpath C hC.ne_nil b (b + C.length - 1)
  have hP := cycleSubpath_isDirectedPathFromTo hC b (b + C.length - 1)
  have hPlen : P.length = C.length := by
    rw [cycleSubpath_length_cyclicDist, show b + C.length - 1 = b + (C.length - 1) by omega,
      cyclicDist_add_self hpos b (C.length - 1) (by omega)]; omega
  have hxP : x ∉ P := fun hmem ↦ hxC (cycleSubpath_subset hC.ne_nil b (b + C.length - 1) x hmem)
  intro i ⟨h1, h2⟩
  obtain ⟨Q, hQ, hQlen, _⟩ := insert_into_directedPathFromTo hP hxP i h1 h2
  have hQne := hQ.1.ne_nil
  have hhead : Q.head hQne = cycleGet C hC.ne_nil b := by
    simpa [List.head?_eq_some_head hQne] using hQ.2.1
  have hlast : Q.getLast hQne = cycleGet C hC.ne_nil (b + C.length - 1) := by
    simpa [List.getLast?_eq_some_getLast hQne] using hQ.2.2
  have hclose : D.Adj (cycleGet C hC.ne_nil (b + C.length - 1)) (cycleGet C hC.ne_nil b) := by
    have hmod : (b + C.length - 1 + 1) % C.length = b % C.length := by
      rw [show b + C.length - 1 + 1 = b + C.length by omega, Nat.add_mod_right]
    rw [← cycleGet_congr hC.ne_nil hmod]
    exact adj_cycleGet hC (b + C.length - 1)
  have hQcyc : D.IsDirectedCycle Q :=
    ⟨hQne, hQ.1.nodup, hQ.1.isChain, by rw [hlast, hhead]; exact hclose⟩
  change Q.length = P.length + 1 at hQlen
  have hQle := hmax Q hQcyc; omega

theorem adj_endpoints_of_not_insert_of_degreeOn_eq_add_one [DecidableEq V] {D : Digraph V}
    {P : List V} (hP : D.IsDirectedPath P) {x : V} (hxP : x ∉ P)
    (hnoins : ∀ i : Fin (P.length - 1),
      ¬ (D.Adj (P[i.val]'(by omega)) x ∧ D.Adj x (P[i.val + 1]'(by omega))))
    (hdeg : D.degreeOn P.toFinset x = P.length + 1) :
    D.Adj x (P.head hP.ne_nil) ∧ D.Adj (P.getLast hP.ne_nil) x := by
  by_cases h1 : P.length = 1
  · cases P with
    | nil => exact absurd rfl hP.ne_nil
    | cons v t =>
      cases t with
      | nil =>
        have hdeg' : D.degreeOn {v} x = 2 * #{v} := by simpa using hdeg
        exact adj_both_of_degreeOn_eq_two_mul_card hdeg' (Finset.mem_singleton_self v)
      | cons _ _ => simp at h1
  · have h2 : 2 ≤ P.length := by have := hP.length_pos; omega
    refine ⟨?_, ?_⟩
    · by_contra hn
      obtain ⟨i, hi1, hi2⟩ := path_insertion_lemma2 hP h2 hxP (.inr (.inl ⟨by omega, .inl hn⟩))
      exact hnoins i ⟨hi1, hi2⟩
    · by_contra hn
      obtain ⟨i, hi1, hi2⟩ := path_insertion_lemma2 hP h2 hxP (.inr (.inl ⟨by omega, .inr hn⟩))
      exact hnoins i ⟨hi1, hi2⟩

theorem isDirectedPathFromTo_singleton (D : Digraph V) (x : V) :
    D.IsDirectedPathFromTo [x] x x :=
  ⟨isDirectedPath_singleton D x, rfl, rfl⟩

theorem isDirectedPathFromTo_append_of_adj {D : Digraph V} {P Q : List V} {u₁ v₁ u₂ v₂ : V}
    (hP : D.IsDirectedPathFromTo P u₁ v₁) (hQ : D.IsDirectedPathFromTo Q u₂ v₂)
    (hdisj : List.Disjoint P Q) (hadj : D.Adj v₁ u₂) :
    D.IsDirectedPathFromTo (P ++ Q) u₁ v₂ := by
  refine ⟨⟨List.append_ne_nil_of_left_ne_nil hP.1.ne_nil Q,
    List.nodup_append.mpr ⟨hP.1.nodup, hQ.1.nodup, fun a ha b hb hEq ↦ hdisj ha (hEq ▸ hb)⟩,
    ?_⟩,
    by rw [List.head?_append_of_ne_nil _ hP.1.ne_nil]; exact hP.2.1,
    by rw [List.getLast?_append_of_ne_nil _ hQ.1.ne_nil]; exact hQ.2.2⟩
  rw [List.isChain_append]
  refine ⟨hP.1.isChain, hQ.1.isChain, fun a ha b hb ↦ ?_⟩
  have ha' : a = v₁ := (Option.some.inj (hP.2.2.symm.trans ha)).symm
  have hb' : b = u₂ := (Option.some.inj (hQ.2.1.symm.trans hb)).symm
  rw [ha', hb']; exact hadj

theorem isDirectedCycle_of_isDirectedPathFromTo {D : Digraph V} {P : List V} {u v : V}
    (hP : D.IsDirectedPathFromTo P u v) (hadj : D.Adj v u) :
    D.IsDirectedCycle P := by
  refine ⟨hP.1.ne_nil, hP.1.nodup, hP.1.isChain, ?_⟩
  have hhd : P.head hP.1.ne_nil = u := by
    simpa [List.head?_eq_some_head hP.1.ne_nil] using hP.2.1
  have hgl : P.getLast hP.1.ne_nil = v := by
    simpa [List.getLast?_eq_some_getLast hP.1.ne_nil] using hP.2.2
  rw [hgl, hhd]; exact hadj

private lemma notMem_erase_of_nodup [DecidableEq V] :
    ∀ {l : List V}, l.Nodup → ∀ x : V, x ∉ l.erase x
  | [], _, _ => List.not_mem_nil
  | a :: t, hnd, x => by
    rw [List.nodup_cons] at hnd
    by_cases hax : a = x
    · subst hax; simp [List.erase_cons_head, hnd.1]
    · simp [hax, Ne.symm hax, notMem_erase_of_nodup hnd.2 x]

theorem exists_complete_hamilton_path_endpoints {D : Digraph V}
    {B : List V} (hBnd : B.Nodup) (hBcomp : D.IsCompleteOn {v : V | v ∈ B})
    {y₁ y₂ : V} (hy₁ : y₁ ∈ B) (hy₂ : y₂ ∈ B) (hne : y₁ ≠ y₂) :
    ∃ H : List V, D.IsDirectedPathFromTo H y₁ y₂ ∧ H.length = B.length ∧ ∀ w, w ∈ H ↔ w ∈ B := by
  classical
  let M : List V := (B.erase y₁).erase y₂
  have hMnd : M.Nodup := (hBnd.erase y₁).erase y₂
  have hy₁_not_M : y₁ ∉ M := fun h ↦
    notMem_erase_of_nodup hBnd y₁ (List.mem_of_mem_erase h)
  have hy₂_not_M : y₂ ∉ M := notMem_erase_of_nodup (hBnd.erase y₁) y₂
  have hMsub : ∀ w ∈ M, w ∈ B := fun w hw ↦
    List.mem_of_mem_erase (List.mem_of_mem_erase hw)
  let H : List V := y₁ :: (M ++ [y₂])
  have hHnd : H.Nodup := List.nodup_cons.mpr ⟨by simp [hy₁_not_M, hne],
    List.nodup_append.mpr ⟨hMnd, List.nodup_singleton _, fun w hw z hz hEq ↦ by
      rw [List.mem_singleton.mp hz] at hEq; exact hy₂_not_M (hEq ▸ hw)⟩⟩
  have hHmem : ∀ w, w ∈ H ↔ w ∈ B := by
    intro w; simp only [H, M, List.mem_cons, List.mem_append]
    constructor
    · rintro (rfl | hw | rfl | hnil)
      · exact hy₁
      · exact hMsub w hw
      · exact hy₂
      · simp at hnil
    · intro hwB
      by_cases hw1 : w = y₁
      · exact .inl hw1
      · by_cases hw2 : w = y₂
        · exact .inr (.inr (.inl hw2))
        · exact .inr (.inl ((List.mem_erase_of_ne hw2).mpr ((List.mem_erase_of_ne hw1).mpr hwB)))
  have hHpath : D.IsDirectedPath H :=
    complete_list_directedPath (List.cons_ne_nil _ _) hHnd fun u hu v hv huv ↦
      hBcomp ((hHmem u).mp hu) ((hHmem v).mp hv) huv
  have hy₂_in_erase : y₂ ∈ B.erase y₁ := (List.mem_erase_of_ne hne.symm).mpr hy₂
  have hHlen : H.length = B.length := by
    simp only [H, M, List.length_cons, List.length_append, List.length_nil,
      List.length_erase_of_mem hy₁, List.length_erase_of_mem hy₂_in_erase]
    have h2 : 2 ≤ B.length := by
      have hc := Finset.card_le_card
        (Finset.insert_subset (List.mem_toFinset.mpr hy₁)
          (Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr hy₂)))
      rw [Finset.card_pair hne, List.toFinset_card_of_nodup hBnd] at hc; exact hc
    omega
  refine ⟨H, ⟨hHpath, rfl, ?_⟩, hHlen, hHmem⟩
  change ((y₁ :: M) ++ [y₂]).getLast? = some y₂
  exact List.getLast?_concat

end CompletenessAndSurgery

end Papers.arxiv_1911_05998

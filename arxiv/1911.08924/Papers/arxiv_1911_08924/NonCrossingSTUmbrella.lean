module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Aritra Banik, Sujoy
   Bhore, Martin Nöllenburg, "Geometric Planar Networks on Bichromatic Points",
   arXiv:1911.08924, https://arxiv.org/abs/1911.08924, DOI:
   https://doi.org/10.1016/j.tcs.2021.09.035. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1911_08924.NonCrossingSTStructure
import Mathlib.Tactic.Linarith

/-!
# Section 3.2: Umbrella Lattice-Path DP and Prefix Optimality

This module formalizes the umbrella DP recurrences and lower-bound theory of Section 3.2
(`main.tex:386-398`), feeding the quadratic-time algorithm in `NonCrossingSpanningTree.lean`:

- **Umbrella Lattice-Path DP (`umbrellaOpt`, `IsLatticeList`, `prefixOpt`)**: exact dynamic
  programming recurrences for an optimum 1-page non-crossing spanning tree inside an outermost arc
  `(a, b)` between consecutive chunks (`umbrella_edges_lower_bound`) and across the prefix `[0, b]`
  (`consecutiveChunkTree_weight_ge_prefixOpt`).
- **Section 3.2 Observation 3 (`main.tex:395-397`)**:
  - `greedy_umbrella_counterexample`: disproof of the literal greedy claim on the balanced
    6-point configuration `R = {0, 2, 200}`, `B = {202, 205, 208}`, where `w(0, 4) = 205 < 206 =
    w(1, 5)`, yet the unique optimum 1-page non-crossing spanning tree has weight `429` (using
    `(1, 5)`) whereas every 1-page non-crossing spanning tree containing `(0, 4)` has weight
    `≥ 623`.
  - `umbrella_opt_contains_next`: repaired DP characterization — every 1-page non-crossing
    spanning tree on a two-chunk interval `[a, b]` containing `(a, b)` (with `a + 1 ∈ P_i` and
    `b - 1 ∈ P_{i+1}`) contains either `(a, b - 1)` or `(a + 1, b)`, and an optimum one picks
    whichever minimizes the full subtree DP cost `min(umbrellaOpt P a (b - 1), umbrellaOpt P
    (a + 1) b)`.
-/

namespace Papers.arxiv_1911_08924

public section

/-! ### Exact 2D Umbrella Recurrence & Lattice-Path Characterization -/

/-- Exact optimal weight of a 1-page non-crossing bichromatic spanning tree on the two-chunk
interval `[a, b]` (`P.chunkId b = P.chunkId a + 1`) containing the outermost arc `(a, b)`. -/
noncomputable def umbrellaOpt {N : ℕ} (P : CollinearBichromatic N) (a b : Fin N) : ℝ :=
  if hlt : a.val < b.val then
    let a1 : Fin N := ⟨a.val + 1, by omega⟩
    let b1 : Fin N := ⟨b.val - 1, by omega⟩
    if P.chunkId a1 = P.chunkId a then
      if P.chunkId b1 = P.chunkId b then
        P.edgeWeight s(a, b) + min (umbrellaOpt P a b1) (umbrellaOpt P a1 b)
      else
        P.edgeWeight s(a, b) + umbrellaOpt P a1 b
    else if P.chunkId b1 = P.chunkId b then
      P.edgeWeight s(a, b) + umbrellaOpt P a b1
    else
      P.edgeWeight s(a, b)
  else 0
termination_by b.val - a.val

/-- Weakly nested lattice-path edge list spanning a two-chunk interval `[a, b]`
(`P.chunkId b = P.chunkId a + 1`) from outermost arc `(a, b)` down to the adjacent chunk-boundary
edge. -/
inductive IsLatticeList {N : ℕ} (P : CollinearBichromatic N) :
    Fin N → Fin N → List (Fin N × Fin N) → Prop where
  | base {a b : Fin N} (hab : b.val = a.val + 1) (hc : P.chunkId b = P.chunkId a + 1) :
      IsLatticeList P a b [(a, b)]
  | stepLeft {a b : Fin N} (hlt : a.val < b.val) (hc : P.chunkId b = P.chunkId a + 1)
      (ha1 : P.chunkId ⟨a.val + 1, by omega⟩ = P.chunkId a) {rest : List (Fin N × Fin N)}
      (hrest : IsLatticeList P ⟨a.val + 1, by omega⟩ b rest) :
      IsLatticeList P a b ((a, b) :: rest)
  | stepRight {a b : Fin N} (hlt : a.val < b.val) (hc : P.chunkId b = P.chunkId a + 1)
      (hb1 : P.chunkId ⟨b.val - 1, by omega⟩ = P.chunkId b) {rest : List (Fin N × Fin N)}
      (hrest : IsLatticeList P a ⟨b.val - 1, by omega⟩ rest) :
      IsLatticeList P a b ((a, b) :: rest)

/-- Sum of Euclidean weights of an edge-pair list. -/
noncomputable def edgeListWeight {N : ℕ} (P : CollinearBichromatic N)
    (es : List (Fin N × Fin N)) : ℝ :=
  (es.map fun p => P.edgeWeight s(p.1, p.2)).sum

@[simp] theorem edgeListWeight_nil {N : ℕ} (P : CollinearBichromatic N) :
    edgeListWeight P [] = 0 := by simp [edgeListWeight]

@[simp] theorem edgeListWeight_cons {N : ℕ} (P : CollinearBichromatic N)
    (e : Fin N × Fin N) (es : List (Fin N × Fin N)) :
    edgeListWeight P (e :: es) = P.edgeWeight s(e.1, e.2) + edgeListWeight P es := by
  simp [edgeListWeight]

theorem edgeListWeight_append {N : ℕ} (P : CollinearBichromatic N)
    (es₁ es₂ : List (Fin N × Fin N)) :
    edgeListWeight P (es₁ ++ es₂) = edgeListWeight P es₁ + edgeListWeight P es₂ := by
  simp [edgeListWeight]

theorem isLatticeList_props {N : ℕ} {P : CollinearBichromatic N}
    {a b : Fin N} {es : List (Fin N × Fin N)} (hl : IsLatticeList P a b es) :
    es.length = b.val - a.val ∧
    (∀ p ∈ es, a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b ∧
      P.chunkId p.1 = P.chunkId a ∧ P.chunkId p.2 = P.chunkId b) ∧
    (es.map fun p => s(p.1, p.2)).Nodup ∧
    (∀ p₁ ∈ es, ∀ p₂ ∈ es, (p₁.1 ≤ p₂.1 ∧ p₂.2 ≤ p₁.2) ∨ (p₂.1 ≤ p₁.1 ∧ p₁.2 ≤ p₂.2)) := by
  induction hl with
  | @base a b hab hc =>
    have hlt : a < b := by change a.val < b.val; omega
    refine ⟨by simp; omega, ?_, by simp, ?_⟩
    · intro p hp; simp only [List.mem_singleton] at hp; subst hp
      exact ⟨le_rfl, hlt, le_rfl, rfl, rfl⟩
    · intro p₁ h₁ p₂ h₂
      simp only [List.mem_singleton] at h₁ h₂; subst h₁; subst h₂
      exact Or.inl ⟨le_rfl, le_rfl⟩
  | @stepLeft a b hlt hc ha1 rest hrest ih =>
    let a1 : Fin N := ⟨a.val + 1, by omega⟩
    have ha1_lt_b : a1.val < b.val := by
      by_contra hge
      have hle : b ≤ a1 := not_lt.mp hge
      have := P.chunkId_mono hle
      rw [ha1, hc] at this; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons, ih.1]; omega
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨le_rfl, hlt, le_rfl, rfl, rfl⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := ih.2.1 p hp'
        exact ⟨le_trans (by change a.val ≤ a.val + 1; omega) h1, h2, h3, h4.trans ha1, h5⟩
    · simp only [List.map_cons, List.nodup_cons, List.mem_map]
      refine ⟨?_, ih.2.2.1⟩
      rintro ⟨p, hp, hsym⟩
      obtain ⟨h1, h2, h3, _, _⟩ := ih.2.1 p hp
      have hp_len : p.2.val - p.1.val < b.val - a.val := by
        have : a.val + 1 ≤ p.1.val := h1
        have : p.2.val ≤ b.val := h3
        omega
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · have : p.1.val < p.2.val := h2; omega
    · intro p₁ h₁ p₂ h₂
      rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
      · exact Or.inl ⟨le_rfl, le_rfl⟩
      · obtain ⟨h1, _, h3, _, _⟩ := ih.2.1 p₂ h₂'
        exact Or.inl ⟨le_trans (by change a.val ≤ a.val + 1; omega) h1, h3⟩
      · obtain ⟨h1, _, h3, _, _⟩ := ih.2.1 p₁ h₁'
        exact Or.inr ⟨le_trans (by change a.val ≤ a.val + 1; omega) h1, h3⟩
      · exact ih.2.2.2 p₁ h₁' p₂ h₂'
  | @stepRight a b hlt hc hb1 rest hrest ih =>
    let b1 : Fin N := ⟨b.val - 1, by omega⟩
    have ha_lt_b1 : a.val < b1.val := by
      by_contra hge
      have hle : b1 ≤ a := not_lt.mp hge
      have := P.chunkId_mono hle
      rw [hb1, hc] at this; omega
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [List.length_cons, ih.1]; omega
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact ⟨le_rfl, hlt, le_rfl, rfl, rfl⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := ih.2.1 p hp'
        exact ⟨h1, h2, le_trans h3 (by change b.val - 1 ≤ b.val; omega), h4, h5.trans hb1⟩
    · simp only [List.map_cons, List.nodup_cons, List.mem_map]
      refine ⟨?_, ih.2.2.1⟩
      rintro ⟨p, hp, hsym⟩
      obtain ⟨h1, h2, h3, _, _⟩ := ih.2.1 p hp
      have hp_len : p.2.val - p.1.val < b.val - a.val := by
        have : a.val ≤ p.1.val := h1
        have : p.2.val ≤ b.val - 1 := h3
        omega
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · have : p.1.val < p.2.val := h2; omega
    · intro p₁ h₁ p₂ h₂
      rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
      · exact Or.inl ⟨le_rfl, le_rfl⟩
      · obtain ⟨h1, _, h3, _, _⟩ := ih.2.1 p₂ h₂'
        exact Or.inl ⟨h1, le_trans h3 (by change b.val - 1 ≤ b.val; omega)⟩
      · obtain ⟨h1, _, h3, _, _⟩ := ih.2.1 p₁ h₁'
        exact Or.inr ⟨h1, le_trans h3 (by change b.val - 1 ≤ b.val; omega)⟩
      · exact ih.2.2.2 p₁ h₁' p₂ h₂'

theorem isLatticeList_reachable {N : ℕ} {P : CollinearBichromatic N}
    {a b : Fin N} {es : List (Fin N × Fin N)} (hl : IsLatticeList P a b es) :
    ∀ z : Fin N, a ≤ z → z ≤ b → (graphOfEdgePairs es).Reachable z a := by
  induction hl with
  | @base a b hab hc =>
    intro z haz hzb
    have hlt : a < b := by change a.val < b.val; omega
    rcases eq_or_lt_of_le haz with rfl | haz_lt
    · exact SimpleGraph.Reachable.refl _
    · have hzb_eq : z = b := Fin.ext (by
        have : a.val < z.val := haz_lt
        have : z.val ≤ b.val := hzb
        omega)
      subst hzb_eq
      exact ((graphOfEdgePairs_adj [(a, z)] z a).mpr
        ⟨hlt.ne', (a, z), List.mem_cons_self .., Sym2.eq_swap⟩).reachable
  | @stepLeft a b hlt hc ha1 rest hrest ih =>
    let a1 : Fin N := ⟨a.val + 1, by omega⟩
    have hle_g : graphOfEdgePairs rest ≤ graphOfEdgePairs ((a, b) :: rest) := by
      intro x y hxy
      obtain ⟨hne, p, hp, hsym⟩ := (graphOfEdgePairs_adj rest x y).mp hxy
      exact (graphOfEdgePairs_adj _ x y).mpr ⟨hne, p, List.mem_cons_of_mem _ hp, hsym⟩
    have hab_adj : (graphOfEdgePairs ((a, b) :: rest)).Adj a b :=
      (graphOfEdgePairs_adj _ a b).mpr ⟨Fin.ne_of_lt hlt, (a, b), List.mem_cons_self .., rfl⟩
    have ha1_le_b : a1 ≤ b := by
      by_contra hgt
      have := P.chunkId_mono (le_of_lt (lt_of_not_ge hgt))
      rw [ha1, hc] at this; omega
    have hb_reach_a1 : (graphOfEdgePairs rest).Reachable b a1 := ih b ha1_le_b le_rfl
    intro z haz hzb
    rcases eq_or_lt_of_le haz with rfl | haz_lt
    · exact SimpleGraph.Reachable.refl _
    · have ha1_le_z : a1 ≤ z := by change a.val + 1 ≤ z.val; exact haz_lt
      exact ((ih z ha1_le_z hzb).mono hle_g).trans
        (((hb_reach_a1.symm).mono hle_g).trans hab_adj.symm.reachable)
  | @stepRight a b hlt hc hb1 rest hrest ih =>
    let b1 : Fin N := ⟨b.val - 1, by omega⟩
    have hle_g : graphOfEdgePairs rest ≤ graphOfEdgePairs ((a, b) :: rest) := by
      intro x y hxy
      obtain ⟨hne, p, hp, hsym⟩ := (graphOfEdgePairs_adj rest x y).mp hxy
      exact (graphOfEdgePairs_adj _ x y).mpr ⟨hne, p, List.mem_cons_of_mem _ hp, hsym⟩
    have hab_adj : (graphOfEdgePairs ((a, b) :: rest)).Adj a b :=
      (graphOfEdgePairs_adj _ a b).mpr ⟨Fin.ne_of_lt hlt, (a, b), List.mem_cons_self .., rfl⟩
    intro z haz hzb
    rcases eq_or_lt_of_le hzb with rfl | hzb_lt
    · exact hab_adj.symm.reachable
    · have hz_le_b1 : z ≤ b1 := by change z.val ≤ b.val - 1; have : z.val < b.val := hzb_lt; omega
      exact (ih z haz hz_le_b1).mono hle_g

/-- **Umbrella Lattice-Path Lower Bound**: Any weakly nested set `E` of `b - a` edges between
consecutive chunks `c` and `c + 1` inside `[a, b]` (`P.chunkId a = c`, `P.chunkId b = c + 1`)
necessarily contains `s(a, b)`, has total weight at least `umbrellaOpt P a b`, and when `a + 1`
lies in chunk `c` and `b - 1` lies in chunk `c + 1`, contains either `s(a, b - 1)` (with weight
`≥ w(a, b) + umbrellaOpt P a (b - 1)`) or `s(a + 1, b)` (with weight
`≥ w(a, b) + umbrellaOpt P (a + 1) b`). -/
theorem umbrella_edges_lower_bound {N : ℕ} (P : CollinearBichromatic N) :
    ∀ (d : ℕ) (a b : Fin N) (E : Finset (Sym2 (Fin N))),
      b.val - a.val = d →
      P.chunkId b = P.chunkId a + 1 →
      E.card = d →
      (∀ e ∈ E, a ≤ sym2Min e ∧ sym2Max e ≤ b ∧
        P.chunkId (sym2Min e) = P.chunkId a ∧ P.chunkId (sym2Max e) = P.chunkId b) →
      (∀ e₁ ∈ E, ∀ e₂ ∈ E,
        (sym2Min e₁ ≤ sym2Min e₂ ∧ sym2Max e₂ ≤ sym2Max e₁) ∨
        (sym2Min e₂ ≤ sym2Min e₁ ∧ sym2Max e₁ ≤ sym2Max e₂)) →
      s(a, b) ∈ E ∧
      umbrellaOpt P a b ≤ ∑ e ∈ E, P.edgeWeight e ∧
      (∀ (ha1 : a.val + 1 < N) (hb1 : 0 < b.val),
        P.chunkId ⟨a.val + 1, ha1⟩ = P.chunkId a →
        P.chunkId ⟨b.val - 1, by omega⟩ = P.chunkId b →
        (s(a, ⟨b.val - 1, by omega⟩) ∈ E ∧
          P.edgeWeight s(a, b) + umbrellaOpt P a ⟨b.val - 1, by omega⟩ ≤
            ∑ e ∈ E, P.edgeWeight e) ∨
        (s(⟨a.val + 1, ha1⟩, b) ∈ E ∧
          P.edgeWeight s(a, b) + umbrellaOpt P ⟨a.val + 1, ha1⟩ b ≤
            ∑ e ∈ E, P.edgeWeight e)) := by
  intro d
  induction d with
  | zero =>
    intro a b E hd hc _ _ _
    have hab_lt : a < b := by by_contra h; have := P.chunkId_mono (not_lt.mp h); omega
    have : a.val < b.val := hab_lt; omega
  | succ d ih =>
    intro a b E hd hc hcard hbounds hnest
    have hab_lt : a < b := by change a.val < b.val; omega
    have hab_val : a.val < b.val := hab_lt
    let len : Sym2 (Fin N) → ℕ := fun e => (sym2Max e).val - (sym2Min e).val
    have hlt_edge : ∀ e ∈ E, sym2Min e < sym2Max e := by
      intro e he
      obtain ⟨_, _, hc1, hc2⟩ := hbounds e he
      by_contra h; have := P.chunkId_mono (not_lt.mp h); omega
    have hlen_sub : E.image len ⊆ Finset.Icc 1 (d + 1) := by
      intro k hk
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨h1, h2, _, _⟩ := hbounds e he
      have hlt_e : (sym2Min e).val < (sym2Max e).val := hlt_edge e he
      have h1' : a.val ≤ (sym2Min e).val := h1
      have h2' : (sym2Max e).val ≤ b.val := h2
      rw [Finset.mem_Icc]
      dsimp only [len]; omega
    have hlen_inj : Set.InjOn len (E : Set (Sym2 (Fin N))) := by
      intro e₁ h₁ e₂ h₂ heq
      have hlt1 : (sym2Min e₁).val < (sym2Max e₁).val := hlt_edge e₁ h₁
      have hlt2 : (sym2Min e₂).val < (sym2Max e₂).val := hlt_edge e₂ h₂
      dsimp only [len] at heq
      rcases hnest e₁ h₁ e₂ h₂ with ⟨hm, hM⟩ | ⟨hm, hM⟩
      · have hm' : (sym2Min e₁).val ≤ (sym2Min e₂).val := hm
        have hM' : (sym2Max e₂).val ≤ (sym2Max e₁).val := hM
        exact sym2_eq_of_min_max (Fin.ext (by omega)) (Fin.ext (by omega))
      · have hm' : (sym2Min e₂).val ≤ (sym2Min e₁).val := hm
        have hM' : (sym2Max e₁).val ≤ (sym2Max e₂).val := hM
        exact sym2_eq_of_min_max (Fin.ext (by omega)) (Fin.ext (by omega))
    have himg_eq : E.image len = Finset.Icc 1 (d + 1) := by
      refine Finset.eq_of_subset_of_card_le hlen_sub ?_
      rw [Finset.card_image_of_injOn hlen_inj, hcard, Nat.card_Icc]
      omega
    have hd1_mem : d + 1 ∈ E.image len := by rw [himg_eq, Finset.mem_Icc]; omega
    obtain ⟨e₀, he₀, hlen₀⟩ := Finset.mem_image.mp hd1_mem
    have he₀_eq : e₀ = s(a, b) := by
      obtain ⟨h1, h2, _, _⟩ := hbounds e₀ he₀
      have h1' : a.val ≤ (sym2Min e₀).val := h1
      have h2' : (sym2Max e₀).val ≤ b.val := h2
      dsimp only [len] at hlen₀
      apply sym2_eq_of_min_max
      · rw [sym2Min_mk, min_eq_left hab_lt.le]; exact Fin.ext (by omega)
      · rw [sym2Max_mk, max_eq_right hab_lt.le]; exact Fin.ext (by omega)
    have hab_in : s(a, b) ∈ E := he₀_eq ▸ he₀
    have hlen_ab : len s(a, b) = d + 1 := by
      dsimp only [len]
      rw [sym2Min_mk, sym2Max_mk, min_eq_left hab_lt.le, max_eq_right hab_lt.le]
      exact hd
    cases d with
    | zero =>
      have hb_eq : b.val = a.val + 1 := by omega
      have hE_eq : E = {s(a, b)} := by
        refine (Finset.eq_singleton_iff_unique_mem.mpr ⟨hab_in, fun e he => ?_⟩)
        have hle1 : len e ≤ 1 := (Finset.mem_Icc.mp (hlen_sub (Finset.mem_image_of_mem len he))).2
        have hge1 : 1 ≤ len e := (Finset.mem_Icc.mp (hlen_sub (Finset.mem_image_of_mem len he))).1
        exact hlen_inj he hab_in (by omega)
      have ha1_ne : P.chunkId ⟨a.val + 1, by omega⟩ ≠ P.chunkId a := by
        have : (⟨a.val + 1, by omega⟩ : Fin N) = b := Fin.ext hb_eq.symm
        rw [this, hc]; omega
      have hb1_ne : P.chunkId ⟨b.val - 1, by omega⟩ ≠ P.chunkId b := by
        have : (⟨b.val - 1, by omega⟩ : Fin N) = a := Fin.ext (by dsimp only; omega)
        rw [this, hc]; omega
      refine ⟨hab_in, ?_, fun ha1 hb1 hc1 _ => absurd hc1 ha1_ne⟩
      rw [hE_eq, Finset.sum_singleton, umbrellaOpt]
      simp only [hab_val, ↓reduceDIte, ha1_ne, hb1_ne, ↓reduceIte, le_refl]
    | succ d' =>
      let E' := E.erase s(a, b)
      have hE'_card : E'.card = d' + 1 := by
        rw [Finset.card_erase_of_mem hab_in, hcard]; omega
      have hd'_mem : d' + 1 ∈ E.image len := by rw [himg_eq, Finset.mem_Icc]; omega
      obtain ⟨e₁, he₁, hlen₁⟩ := Finset.mem_image.mp hd'_mem
      have he₁_ne : e₁ ≠ s(a, b) := by
        intro heq; rw [heq] at hlen₁; omega
      have he₁_in' : e₁ ∈ E' := Finset.mem_erase.mpr ⟨he₁_ne, he₁⟩
      let a' := sym2Min e₁
      let b' := sym2Max e₁
      obtain ⟨ha_le_a', hb'_le_b, hca', hcb'⟩ := hbounds e₁ he₁
      have hlen₁' : b'.val - a'.val = d' + 1 := hlen₁
      have hE'_nest : ∀ e ∈ E', a' ≤ sym2Min e ∧ sym2Max e ≤ b' ∧
          P.chunkId (sym2Min e) = P.chunkId a' ∧ P.chunkId (sym2Max e) = P.chunkId b' := by
        intro e he
        have heE : e ∈ E := Finset.mem_of_mem_erase he
        have he_ne : e ≠ s(a, b) := (Finset.mem_erase.mp he).1
        have hlen_e_lt : len e < d' + 2 := by
          have hmem_Icc := hlen_sub (Finset.mem_image_of_mem len heE)
          rw [Finset.mem_Icc] at hmem_Icc
          refine lt_of_le_of_ne hmem_Icc.2 fun heq => he_ne (hlen_inj heE hab_in ?_)
          omega
        obtain ⟨_, _, hc1, hc2⟩ := hbounds e heE
        refine ⟨?_, ?_, hc1.trans hca'.symm, hc2.trans hcb'.symm⟩
        · rcases hnest e₁ he₁ e heE with ⟨h1, _⟩ | ⟨h1, h2⟩
          · exact h1
          · have hlt_e : (sym2Min e).val < (sym2Max e).val := hlt_edge e heE
            have h1' : (sym2Min e).val ≤ a'.val := h1
            have h2' : b'.val ≤ (sym2Max e).val := h2
            dsimp only [len] at hlen_e_lt
            change a'.val ≤ (sym2Min e).val; omega
        · rcases hnest e₁ he₁ e heE with ⟨_, h2⟩ | ⟨h1, h2⟩
          · exact h2
          · have hlt_e : (sym2Min e).val < (sym2Max e).val := hlt_edge e heE
            have h1' : (sym2Min e).val ≤ a'.val := h1
            have h2' : b'.val ≤ (sym2Max e).val := h2
            dsimp only [len] at hlen_e_lt
            change (sym2Max e).val ≤ b'.val; omega
      have hih := ih a' b' E' hlen₁' (by rw [hca', hcb', hc]) hE'_card hE'_nest
        (fun x hx y hy => hnest x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
      have hsum_split : ∑ e ∈ E, P.edgeWeight e =
          P.edgeWeight s(a, b) + ∑ e ∈ E', P.edgeWeight e :=
        (Finset.add_sum_erase E P.edgeWeight hab_in).symm
      have ha'b'_cases : (a' = a ∧ b' = ⟨b.val - 1, by omega⟩) ∨
          (a' = ⟨a.val + 1, by omega⟩ ∧ b' = b) := by
        have h1 : a.val ≤ a'.val := ha_le_a'
        have h2 : b'.val ≤ b.val := hb'_le_b
        have hlt1 : a'.val < b'.val := hlt_edge e₁ he₁
        by_cases hza : a'.val = a.val
        · left; exact ⟨Fin.ext hza, Fin.ext (by dsimp only; omega)⟩
        · right; exact ⟨Fin.ext (by dsimp only; omega), Fin.ext (by omega)⟩
      refine ⟨hab_in, ?_, ?_⟩
      · rw [hsum_split, umbrellaOpt]
        simp only [hab_val, ↓reduceDIte]
        rcases ha'b'_cases with ⟨ha'_eq, hb'_eq⟩ | ⟨ha'_eq, hb'_eq⟩
        · have hb1_c : P.chunkId ⟨b.val - 1, by omega⟩ = P.chunkId b := by
            have hsub := hcb'
            have hval : b' = ⟨b.val - 1, by omega⟩ := hb'_eq
            rw [← hval]; exact hsub
          have hsub_le : umbrellaOpt P a ⟨b.val - 1, by omega⟩ ≤ ∑ e ∈ E', P.edgeWeight e := by
            have h1 := hih.2.1; rw [ha'_eq, hb'_eq] at h1; exact h1
          split_ifs
          · linarith [min_le_left (umbrellaOpt P a ⟨b.val - 1, by omega⟩)
              (umbrellaOpt P ⟨a.val + 1, by omega⟩ b)]
          · linarith
        · have ha1_c : P.chunkId ⟨a.val + 1, by omega⟩ = P.chunkId a := by
            have hval : a' = ⟨a.val + 1, by omega⟩ := ha'_eq
            rw [← hval]; exact hca'
          have hsub_le : umbrellaOpt P ⟨a.val + 1, by omega⟩ b ≤ ∑ e ∈ E', P.edgeWeight e := by
            have h1 := hih.2.1; rw [ha'_eq, hb'_eq] at h1; exact h1
          split_ifs with h1 h2
          · linarith [min_le_right (umbrellaOpt P a ⟨b.val - 1, by omega⟩)
              (umbrellaOpt P ⟨a.val + 1, by omega⟩ b)]
          · linarith
          · exact absurd ha1_c h1
          · exact absurd ha1_c h1
      · intro ha1 hb1 _ _
        rcases ha'b'_cases with ⟨ha'_eq, hb'_eq⟩ | ⟨ha'_eq, hb'_eq⟩
        · left
          refine ⟨Finset.mem_of_mem_erase (ha'_eq ▸ hb'_eq ▸ hih.1), ?_⟩
          have h1 := hih.2.1; rw [ha'_eq, hb'_eq] at h1
          rw [hsum_split]; linarith
        · right
          refine ⟨Finset.mem_of_mem_erase (ha'_eq ▸ hb'_eq ▸ hih.1), ?_⟩
          have h1 := hih.2.1; rw [ha'_eq, hb'_eq] at h1
          rw [hsum_split]; linarith

/-! ### Section 3.2 Observation 3 (`main.tex:395-397`): disproof & DP repair -/

/-- **Repaired Section 3.2 Observation 3 (`main.tex:395-397`)**: For any two-chunk collinear
bichromatic point set (`P_0 = {0, ..., l}`, `P_1 = {l + 1, ..., N - 1}` with `1 ≤ l ≤ N - 3`),
any 1-page non-crossing bichromatic spanning tree `T` contains `(0, N - 1)` and either `(0, N - 2)`
or `(1, N - 1)`. Moreover, any optimum 1-page non-crossing spanning tree achieves
`umbrellaOpt P 0 (N - 1) = w(0, N - 1) + min(umbrellaOpt P 0 (N - 2), umbrellaOpt P 1 (N - 1))`,
selecting whichever of `(0, N - 2)` or `(1, N - 1)` minimizes the full subtree DP cost. -/
theorem umbrella_opt_contains_next {N : ℕ} (P : CollinearBichromatic N) (hN : 4 ≤ N)
    (hchunks : P.chunkId ⟨N - 1, by omega⟩ = 1)
    (ha1 : P.chunkId ⟨1, by omega⟩ = 0)
    (hb1 : P.chunkId ⟨N - 2, by omega⟩ = 1)
    {T : SimpleGraph (Fin N)} (hT : IsNonCrossingSpanningTree P T) :
    let p0 : Fin N := ⟨0, by omega⟩
    let p1 : Fin N := ⟨1, by omega⟩
    let pk : Fin N := ⟨N - 2, by omega⟩
    let pk1 : Fin N := ⟨N - 1, by omega⟩
    T.Adj p0 pk1 ∧
    ((T.Adj p0 pk ∧ P.edgeWeight s(p0, pk1) + umbrellaOpt P p0 pk ≤ P.totalWeight T) ∨
     (T.Adj p1 pk1 ∧ P.edgeWeight s(p0, pk1) + umbrellaOpt P p1 pk1 ≤ P.totalWeight T)) := by
  classical
  intro p0 p1 pk pk1
  have hT' := (isNonCrossingSpanningTree_iff P T).mp hT
  have hTree := (isBichromaticSpanningTree_iff P T).mp hT'.1
  have hc0 : P.chunkId p0 = 0 := P.chunkId_zero (by omega)
  have hcard : T.edgeFinset.card = N - 1 := by
    have h1 := (SimpleGraph.isTree_iff_connected_and_card.mp hTree.2).2
    have h2 : Nat.card T.edgeSet = T.edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [h2, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
    omega
  have hchunks' : P.chunkId pk1 = 1 := hchunks
  have hbounds : ∀ e ∈ T.edgeFinset, p0 ≤ sym2Min e ∧ sym2Max e ≤ pk1 ∧
      P.chunkId (sym2Min e) = P.chunkId p0 ∧ P.chunkId (sym2Max e) = P.chunkId pk1 := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : T.Adj u v := (SimpleGraph.mem_edgeFinset.mp he)
      have hcol : P.color u ≠ P.color v := (P.bipartiteGraph_adj u v).mp (hTree.1 huv)
      have hle_m : ∀ x : Fin N, P.chunkId x ≤ 1 := fun x => by
        have := P.chunkId_mono (show x ≤ pk1 by change x.val ≤ N - 1; omega)
        omega
      have hmin_lt_max : min u v < max u v := by
        rcases lt_trichotomy u v with h | rfl | h
        · simpa [min_eq_left h.le, max_eq_right h.le] using h
        · exact absurd rfl huv.ne
        · simpa [min_eq_right h.le, max_eq_left h.le] using h
      have hcol_mm : P.color (min u v) ≠ P.color (max u v) := by
        rcases le_total u v with h | h
        · simpa [min_eq_left h, max_eq_right h] using hcol
        · simpa [min_eq_right h, max_eq_left h] using hcol.symm
      have hclt := chunkId_lt_of_ne_color_of_lt hmin_lt_max hcol_mm
      have hm1 := hle_m (min u v)
      have hM1 := hle_m (max u v)
      simp only [sym2Min_mk, sym2Max_mk]
      exact ⟨Nat.zero_le _, by change (max u v).val ≤ N - 1; omega, by omega, by omega⟩
  have hnest : ∀ e₁ ∈ T.edgeFinset, ∀ e₂ ∈ T.edgeFinset,
      (sym2Min e₁ ≤ sym2Min e₂ ∧ sym2Max e₂ ≤ sym2Max e₁) ∨
      (sym2Min e₂ ≤ sym2Min e₁ ∧ sym2Max e₁ ≤ sym2Max e₂) := by
    intro e₁ h₁ e₂ h₂
    have hadj_mm : ∀ e ∈ T.edgeFinset, T.Adj (sym2Min e) (sym2Max e) := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : T.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        simp only [sym2Min_mk, sym2Max_mk]
        rcases le_total u v with h | h
        · simpa [min_eq_left h, max_eq_right h] using huv
        · simpa [min_eq_right h, max_eq_left h] using huv.symm
    obtain ⟨_, _, hc1, hc2⟩ := hbounds e₁ h₁
    obtain ⟨_, _, hd1, hd2⟩ := hbounds e₂ h₂
    exact minNonCrossingST_weak_nesting hT'.2 (hadj_mm e₁ h₁) (hadj_mm e₂ h₂)
      (hc1.trans hc0) (hd1.trans hc0) (hc2.trans hchunks) (hd2.trans hchunks)
  have hlb := umbrella_edges_lower_bound P (N - 1) p0 pk1 T.edgeFinset (by dsimp [p0, pk1])
    (by rw [hc0, hchunks']) hcard hbounds hnest
  have hmem_adj : ∀ u v : Fin N, s(u, v) ∈ T.edgeFinset → T.Adj u v :=
    fun _ _ h => SimpleGraph.mem_edgeFinset.mp h
  refine ⟨hmem_adj p0 pk1 hlb.1, ?_⟩
  rw [P.totalWeight_eq_sum T]
  have hpk_eq : (⟨pk1.val - 1, by dsimp [pk1]; omega⟩ : Fin N) = pk :=
    Fin.ext (by dsimp [pk, pk1]; omega)
  have hdisj := hlb.2.2 (by dsimp [p0]; omega) (by dsimp [pk1]; omega)
    (by rw [hc0]; exact ha1) (by rw [hchunks', hpk_eq]; exact hb1)
  rcases hdisj with ⟨hm, hw⟩ | ⟨hm, hw⟩
  · left
    rw [hpk_eq] at hm hw
    exact ⟨hmem_adj p0 pk hm, hw⟩
  · right
    have hp1_eq : (⟨p0.val + 1, by dsimp [p0]; omega⟩ : Fin N) = p1 := Fin.ext rfl
    rw [hp1_eq] at hm hw
    exact ⟨hmem_adj p1 pk1 hm, hw⟩

/-- Counterexample 6-point balanced configuration `R = {0, 2, 200}`, `B = {202, 205, 208}`
refuting the literal greedy claim of Section 3.2 Observation 3 (`main.tex:395-397`). -/
def cexGreedyUmbrellaConfig : CollinearBichromatic 6 where
  coord := fun i => ![0, 2, 200, 202, 205, 208] i
  coord_strictMono := by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> linarith
  color := fun i => ![.red, .red, .red, .blue, .blue, .blue] i

/-- **Disproof of literal Section 3.2 Observation 3 (`main.tex:395-397`)**: On the balanced
6-point two-chunk configuration `R = {0, 2, 200}`, `B = {202, 205, 208}`, the edge `(0, 4)` is
strictly shorter than `(1, 5)` (`205 < 206`), yet there exists a 1-page non-crossing spanning tree
`T_opt` containing `(0, 5)` and `(1, 5)` of total weight `429`, while every 1-page non-crossing
spanning tree containing `(0, 5)` and `(0, 4)` has weight `≥ 623`. Consequently, NO optimum
1-page non-crossing spanning tree contains the shorter edge `(0, 4)`. -/
theorem greedy_umbrella_counterexample :
    ∃ (P : CollinearBichromatic 6) (T_opt : SimpleGraph (Fin 6)),
      P.IsBalanced ∧
      P.chunkId 0 = 0 ∧ P.chunkId 1 = 0 ∧ P.chunkId 2 = 0 ∧
      P.chunkId 3 = 1 ∧ P.chunkId 4 = 1 ∧ P.chunkId 5 = 1 ∧
      P.edgeWeight s(0, 4) < P.edgeWeight s(1, 5) ∧
      IsNonCrossingSpanningTree P T_opt ∧
      T_opt.Adj 0 5 ∧ T_opt.Adj 1 5 ∧ P.totalWeight T_opt = 429 ∧
      (∀ T : SimpleGraph (Fin 6), IsNonCrossingSpanningTree P T →
        T.Adj 0 5 → T.Adj 0 4 → 623 ≤ P.totalWeight T) ∧
      (∀ T : SimpleGraph (Fin 6), IsMinNonCrossingSpanningTree P T → ¬ T.Adj 0 4) := by
  classical
  let P := cexGreedyUmbrellaConfig
  have hbal : P.IsBalanced := by
    rw [P.isBalanced_iff, P.redFinset_eq_filter, P.blueFinset_eq_filter]
    decide
  have hc0 : P.chunkId 0 = 0 := P.chunkId_zero (by omega)
  have hc1 : P.chunkId 1 = 0 := by
    have h := P.chunkId_succ (k := 0) (by omega)
    have hcol : P.color 0 = P.color 1 := by decide
    change P.chunkId 1 = P.chunkId 0 + if P.color 0 = P.color 1 then 0 else 1 at h
    simp only [hc0, hcol, ↓reduceIte, add_zero] at h; exact h
  have hc2 : P.chunkId 2 = 0 := by
    have h := P.chunkId_succ (k := 1) (by omega)
    have hcol : P.color 1 = P.color 2 := by decide
    change P.chunkId 2 = P.chunkId 1 + if P.color 1 = P.color 2 then 0 else 1 at h
    simp only [hc1, hcol, ↓reduceIte, add_zero] at h; exact h
  have hc3 : P.chunkId 3 = 1 := by
    have h := P.chunkId_succ (k := 2) (by omega)
    have hcol : P.color 2 ≠ P.color 3 := by decide
    change P.chunkId 3 = P.chunkId 2 + if P.color 2 = P.color 3 then 0 else 1 at h
    simp only [hc2, hcol, ↓reduceIte, zero_add] at h; exact h
  have hc4 : P.chunkId 4 = 1 := by
    have h := P.chunkId_succ (k := 3) (by omega)
    have hcol : P.color 3 = P.color 4 := by decide
    change P.chunkId 4 = P.chunkId 3 + if P.color 3 = P.color 4 then 0 else 1 at h
    simp only [hc3, hcol, ↓reduceIte, add_zero] at h; exact h
  have hc5 : P.chunkId 5 = 1 := by
    have h := P.chunkId_succ (k := 4) (by omega)
    have hcol : P.color 4 = P.color 5 := by decide
    change P.chunkId 5 = P.chunkId 4 + if P.color 4 = P.color 5 then 0 else 1 at h
    simp only [hc4, hcol, ↓reduceIte, add_zero] at h; exact h
  have hw04_lt_15 : P.edgeWeight s(0, 4) < P.edgeWeight s(1, 5) := by
    rw [P.edgeWeight_of_le (by decide : (0 : Fin 6) ≤ 4),
      P.edgeWeight_of_le (by decide : (1 : Fin 6) ≤ 5)]
    norm_num [P, cexGreedyUmbrellaConfig]
  -- Explicit lattice-path tree `T_opt` with edges `(0,5), (1,5), (2,5), (2,4), (2,3)` of
  -- weight `429`.
  let es : List (Fin 6 × Fin 6) := [(0, 5), (1, 5), (2, 5), (2, 4), (2, 3)]
  have hl_es : IsLatticeList P 0 5 es :=
    IsLatticeList.stepLeft (by decide) (by rw [hc0, hc5])
      (by change P.chunkId 1 = P.chunkId 0; rw [hc1, hc0])
      (IsLatticeList.stepLeft (by decide)
        (by change P.chunkId 5 = P.chunkId 1 + 1; rw [hc1, hc5])
        (by change P.chunkId 2 = P.chunkId 1; rw [hc2, hc1])
        (IsLatticeList.stepRight (by decide)
          (by change P.chunkId 5 = P.chunkId 2 + 1; rw [hc2, hc5])
          (by change P.chunkId 4 = P.chunkId 5; rw [hc4, hc5])
          (IsLatticeList.stepRight (by decide)
            (by change P.chunkId 4 = P.chunkId 2 + 1; rw [hc2, hc4])
            (by change P.chunkId 3 = P.chunkId 4; rw [hc3, hc4])
            (IsLatticeList.base (by decide)
              (by change P.chunkId 3 = P.chunkId 2 + 1; rw [hc2, hc3])))))
  let T_opt := graphOfEdgePairs es
  have hprops := isLatticeList_props hl_es
  have hT_opt_bip : T_opt ≤ P.bipartiteGraph := by
    intro u v huv
    obtain ⟨_, p, hp, hsym⟩ := (graphOfEdgePairs_adj es u v).mp huv
    obtain ⟨_, _, _, hc_1, hc_2⟩ := hprops.2.1 p hp
    have hcol : P.color p.1 ≠ P.color p.2 := by
      intro h; rw [P.color_eq_iff_chunkId_mod_two, hc_1, hc_2, hc0, hc5] at h; omega
    rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (P.bipartiteGraph_adj _ _).mpr hcol
    · exact (P.bipartiteGraph_adj _ _).mpr hcol.symm
  have hT_opt_conn : T_opt.Connected := by
    have : Nonempty (Fin 6) := ⟨0⟩
    refine ⟨fun u v => (isLatticeList_reachable hl_es u (Nat.zero_le _) (by omega)).trans
      (isLatticeList_reachable hl_es v (Nat.zero_le _) (by omega)).symm⟩
  have hT_opt_edges : T_opt.edgeFinset = (es.map fun p => s(p.1, p.2)).toFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, T_opt,
        graphOfEdgePairs_adj, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨_, p, hp, hsym⟩; exact ⟨p, hp, hsym⟩
      · rintro ⟨p, hp, hsym⟩
        obtain ⟨_, hlt_p, _, _, _⟩ := hprops.2.1 p hp
        refine ⟨?_, p, hp, hsym⟩
        intro heq; subst heq
        rcases Sym2.eq_iff.mp hsym with ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact hlt_p.ne h.symm
        · exact hlt_p.ne h.symm
  have hT_opt_tree : T_opt.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨hT_opt_conn, ?_⟩
    have hc : Nat.card T_opt.edgeSet = T_opt.edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [hc, hT_opt_edges, List.toFinset_card_of_nodup hprops.2.2.1, List.length_map, hprops.1]
    simp
  have hT_opt_nc : IsOnePageNonCrossing P T_opt := by
    rw [isOnePageNonCrossing_iff_ordered]
    intro u v w x huv hwx huw hwv hvx
    obtain ⟨_, p₁, hp₁, hsym₁⟩ := (graphOfEdgePairs_adj es u v).mp huv
    obtain ⟨_, p₂, hp₂, hsym₂⟩ := (graphOfEdgePairs_adj es w x).mp hwx
    obtain ⟨_, hlt1, _, _, _⟩ := hprops.2.1 p₁ hp₁
    obtain ⟨_, hlt2, _, _, _⟩ := hprops.2.1 p₂ hp₂
    have hp₁_eq : p₁ = (u, v) := by
      rcases Sym2.eq_iff.mp hsym₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd (lt_trans huw hwv) (not_lt.mpr hlt1.le)
    have hp₂_eq : p₂ = (w, x) := by
      rcases Sym2.eq_iff.mp hsym₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact absurd (lt_trans hwv hvx) (not_lt.mpr hlt2.le)
    rw [hp₁_eq] at hp₁; rw [hp₂_eq] at hp₂
    rcases hprops.2.2.2 (u, v) hp₁ (w, x) hp₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact not_lt.mpr h2 hvx
    · exact not_lt.mpr h1 huw
  have hT_opt_w : P.totalWeight T_opt = 429 := by
    rw [P.totalWeight_eq_sum T_opt, hT_opt_edges, List.sum_toFinset _ hprops.2.2.1]
    simp only [es, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [P.edgeWeight_of_le (by decide : (0 : Fin 6) ≤ 5),
      P.edgeWeight_of_le (by decide : (1 : Fin 6) ≤ 5),
      P.edgeWeight_of_le (by decide : (2 : Fin 6) ≤ 5),
      P.edgeWeight_of_le (by decide : (2 : Fin 6) ≤ 4),
      P.edgeWeight_of_le (by decide : (2 : Fin 6) ≤ 3)]
    norm_num [P, cexGreedyUmbrellaConfig]
  -- Evaluate `umbrellaOpt P 0 4 = 415`.
  have humb23 : umbrellaOpt P 2 3 = 2 := by
    rw [umbrellaOpt]
    have hlt : (2 : Fin 6).val < (3 : Fin 6).val := by decide
    have ha : P.chunkId ⟨(2 : Fin 6).val + 1, by omega⟩ ≠ P.chunkId 2 := by
      change P.chunkId 3 ≠ P.chunkId 2; rw [hc3, hc2]; decide
    have hb : P.chunkId ⟨(3 : Fin 6).val - 1, by omega⟩ ≠ P.chunkId 3 := by
      change P.chunkId 2 ≠ P.chunkId 3; rw [hc2, hc3]; decide
    simp only [hlt, ↓reduceDIte, ha, hb, ↓reduceIte]
    rw [P.edgeWeight_of_le (by decide : (2 : Fin 6) ≤ 3)]
    norm_num [P, cexGreedyUmbrellaConfig]
  have humb13 : umbrellaOpt P 1 3 = 202 := by
    rw [umbrellaOpt]
    have hlt : (1 : Fin 6).val < (3 : Fin 6).val := by decide
    have ha : P.chunkId ⟨(1 : Fin 6).val + 1, by omega⟩ = P.chunkId 1 := by
      change P.chunkId 2 = P.chunkId 1; rw [hc2, hc1]
    have hb : P.chunkId ⟨(3 : Fin 6).val - 1, by omega⟩ ≠ P.chunkId 3 := by
      change P.chunkId 2 ≠ P.chunkId 3; rw [hc2, hc3]; decide
    simp only [hlt, ↓reduceDIte, ha, hb, ↓reduceIte]
    change P.edgeWeight s(1, 3) + umbrellaOpt P 2 3 = 202
    rw [humb23, P.edgeWeight_of_le (by decide : (1 : Fin 6) ≤ 3)]
    norm_num [P, cexGreedyUmbrellaConfig]
  have humb03 : umbrellaOpt P 0 3 = 404 := by
    rw [umbrellaOpt]
    have hlt : (0 : Fin 6).val < (3 : Fin 6).val := by decide
    have ha : P.chunkId ⟨(0 : Fin 6).val + 1, by omega⟩ = P.chunkId 0 := by
      change P.chunkId 1 = P.chunkId 0; rw [hc1, hc0]
    have hb : P.chunkId ⟨(3 : Fin 6).val - 1, by omega⟩ ≠ P.chunkId 3 := by
      change P.chunkId 2 ≠ P.chunkId 3; rw [hc2, hc3]; decide
    simp only [hlt, ↓reduceDIte, ha, hb, ↓reduceIte]
    change P.edgeWeight s(0, 3) + umbrellaOpt P 1 3 = 404
    rw [humb13, P.edgeWeight_of_le (by decide : (0 : Fin 6) ≤ 3)]
    norm_num [P, cexGreedyUmbrellaConfig]
  have humb24 : umbrellaOpt P 2 4 = 7 := by
    rw [umbrellaOpt]
    have hlt : (2 : Fin 6).val < (4 : Fin 6).val := by decide
    have ha : P.chunkId ⟨(2 : Fin 6).val + 1, by omega⟩ ≠ P.chunkId 2 := by
      change P.chunkId 3 ≠ P.chunkId 2; rw [hc3, hc2]; decide
    have hb : P.chunkId ⟨(4 : Fin 6).val - 1, by omega⟩ = P.chunkId 4 := by
      change P.chunkId 3 = P.chunkId 4; rw [hc3, hc4]
    simp only [hlt, ↓reduceDIte, ha, hb, ↓reduceIte]
    change P.edgeWeight s(2, 4) + umbrellaOpt P 2 3 = 7
    rw [humb23, P.edgeWeight_of_le (by decide : (2 : Fin 6) ≤ 4)]
    norm_num [P, cexGreedyUmbrellaConfig]
  have humb14 : umbrellaOpt P 1 4 = 210 := by
    rw [umbrellaOpt]
    have hlt : (1 : Fin 6).val < (4 : Fin 6).val := by decide
    have ha : P.chunkId ⟨(1 : Fin 6).val + 1, by omega⟩ = P.chunkId 1 := by
      change P.chunkId 2 = P.chunkId 1; rw [hc2, hc1]
    have hb : P.chunkId ⟨(4 : Fin 6).val - 1, by omega⟩ = P.chunkId 4 := by
      change P.chunkId 3 = P.chunkId 4; rw [hc3, hc4]
    simp only [hlt, ↓reduceDIte, ha, hb, ↓reduceIte]
    change P.edgeWeight s(1, 4) + min (umbrellaOpt P 1 3) (umbrellaOpt P 2 4) = 210
    rw [humb13, humb24, P.edgeWeight_of_le (by decide : (1 : Fin 6) ≤ 4)]
    norm_num [P, cexGreedyUmbrellaConfig]
  have humb04 : umbrellaOpt P 0 4 = 415 := by
    rw [umbrellaOpt]
    have hlt : (0 : Fin 6).val < (4 : Fin 6).val := by decide
    have ha : P.chunkId ⟨(0 : Fin 6).val + 1, by omega⟩ = P.chunkId 0 := by
      change P.chunkId 1 = P.chunkId 0; rw [hc1, hc0]
    have hb : P.chunkId ⟨(4 : Fin 6).val - 1, by omega⟩ = P.chunkId 4 := by
      change P.chunkId 3 = P.chunkId 4; rw [hc3, hc4]
    simp only [hlt, ↓reduceDIte, ha, hb, ↓reduceIte]
    change P.edgeWeight s(0, 4) + min (umbrellaOpt P 0 3) (umbrellaOpt P 1 4) = 415
    rw [humb03, humb14, P.edgeWeight_of_le (by decide : (0 : Fin 6) ≤ 4)]
    norm_num [P, cexGreedyUmbrellaConfig]
  have hge623 : ∀ T : SimpleGraph (Fin 6), IsNonCrossingSpanningTree P T →
      T.Adj 0 5 → T.Adj 0 4 → 623 ≤ P.totalWeight T := by
    intro T hT h05 h04
    have hT' := (isNonCrossingSpanningTree_iff P T).mp hT
    have hTree := (isBichromaticSpanningTree_iff P T).mp hT'.1
    have hcard : T.edgeFinset.card = 5 := by
      have h1 := (SimpleGraph.isTree_iff_connected_and_card.mp hTree.2).2
      have h2 : Nat.card T.edgeSet = T.edgeFinset.card := by
        rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
      rw [h2, Nat.card_eq_fintype_card, Fintype.card_fin] at h1; omega
    let E' := T.edgeFinset.erase s(0, 5)
    have h05_in : s((0 : Fin 6), (5 : Fin 6)) ∈ T.edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr h05
    have hE'_card : E'.card = 4 := by rw [Finset.card_erase_of_mem h05_in, hcard]
    have hchunk_edge : ∀ e ∈ T.edgeFinset,
        P.chunkId (sym2Min e) = 0 ∧ P.chunkId (sym2Max e) = 1 := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : T.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        have hcol := (P.bipartiteGraph_adj u v).mp (hTree.1 huv)
        have hle1 : ∀ x : Fin 6, P.chunkId x ≤ 1 := fun x => by
          have := P.chunkId_mono (show x ≤ 5 by omega); omega
        have hlt_mm : min u v < max u v := by
          rcases lt_trichotomy u v with h | rfl | h
          · simpa [min_eq_left h.le, max_eq_right h.le] using h
          · exact absurd rfl huv.ne
          · simpa [min_eq_right h.le, max_eq_left h.le] using h
        have hcol_mm : P.color (min u v) ≠ P.color (max u v) := by
          rcases le_total u v with h | h
          · simpa [min_eq_left h, max_eq_right h] using hcol
          · simpa [min_eq_right h, max_eq_left h] using hcol.symm
        have := chunkId_lt_of_ne_color_of_lt hlt_mm hcol_mm
        have := hle1 (min u v); have := hle1 (max u v)
        simp only [sym2Min_mk, sym2Max_mk]; omega
    have hnest_T : ∀ e₁ ∈ T.edgeFinset, ∀ e₂ ∈ T.edgeFinset,
        (sym2Min e₁ ≤ sym2Min e₂ ∧ sym2Max e₂ ≤ sym2Max e₁) ∨
        (sym2Min e₂ ≤ sym2Min e₁ ∧ sym2Max e₁ ≤ sym2Max e₂) := by
      intro e₁ h₁ e₂ h₂
      have hadj : ∀ e ∈ T.edgeFinset, T.Adj (sym2Min e) (sym2Max e) := by
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          have huv : T.Adj u v := SimpleGraph.mem_edgeFinset.mp he
          simp only [sym2Min_mk, sym2Max_mk]
          rcases le_total u v with h | h
          · simpa [min_eq_left h, max_eq_right h] using huv
          · simpa [min_eq_right h, max_eq_left h] using huv.symm
      exact minNonCrossingST_weak_nesting hT'.2 (hadj e₁ h₁) (hadj e₂ h₂)
        (hchunk_edge e₁ h₁).1 (hchunk_edge e₂ h₂).1 (hchunk_edge e₁ h₁).2 (hchunk_edge e₂ h₂).2
    have hE'_bounds : ∀ e ∈ E', (0 : Fin 6) ≤ sym2Min e ∧ sym2Max e ≤ 4 ∧
        P.chunkId (sym2Min e) = P.chunkId 0 ∧ P.chunkId (sym2Max e) = P.chunkId 4 := by
      intro e he
      have heT := Finset.mem_of_mem_erase he
      have he_ne : e ≠ s(0, 5) := (Finset.mem_erase.mp he).1
      have h04_in : s((0 : Fin 6), (4 : Fin 6)) ∈ T.edgeFinset :=
        SimpleGraph.mem_edgeFinset.mpr h04
      have hM_le4 : sym2Max e ≤ 4 := by
        rcases hnest_T e heT s(0, 4) h04_in with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [sym2Min_mk, sym2Max_mk, min_eq_left (by decide : (0 : Fin 6) ≤ 4)] at h1 h2
          have hm0 : sym2Min e = 0 := Fin.ext (by
            have : (sym2Min e).val ≤ (0 : Fin 6).val := h1; omega)
          have hM5 : sym2Max e ≤ 5 := by omega
          rcases eq_or_lt_of_le hM5 with hM_eq | hM_lt
          · exfalso; apply he_ne
            apply sym2_eq_of_min_max
            · rw [hm0, sym2Min_mk]; rfl
            · rw [hM_eq, sym2Max_mk]; rfl
          · exact Nat.le_of_lt_succ hM_lt
        · simp only [sym2Max_mk, max_eq_right (by decide : (0 : Fin 6) ≤ 4)] at h2
          exact h2
      exact ⟨Nat.zero_le _, hM_le4, (hchunk_edge e heT).1.trans hc0.symm,
        (hchunk_edge e heT).2.trans hc4.symm⟩
    have hlb := umbrella_edges_lower_bound P 4 0 4 E' rfl (by rw [hc0, hc4]) hE'_card hE'_bounds
      (fun x hx y hy => hnest_T x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    rw [P.totalWeight_eq_sum T, ← Finset.add_sum_erase _ _ h05_in]
    have hw05 : P.edgeWeight s((0 : Fin 6), (5 : Fin 6)) = 208 := by
      rw [P.edgeWeight_of_le (by decide : (0 : Fin 6) ≤ 5)]
      norm_num [P, cexGreedyUmbrellaConfig]
    linarith [hlb.2.1, humb04, hw05]
  have hT_opt_nc_tree : IsNonCrossingSpanningTree P T_opt :=
    (isNonCrossingSpanningTree_iff P T_opt).mpr
      ⟨(isBichromaticSpanningTree_iff P T_opt).mpr ⟨hT_opt_bip, hT_opt_tree⟩, hT_opt_nc⟩
  refine ⟨P, T_opt, hbal, hc0, hc1, hc2, hc3, hc4, hc5, hw04_lt_15, hT_opt_nc_tree,
    (graphOfEdgePairs_adj es 0 5).mpr ⟨by decide, (0, 5), by simp [es], rfl⟩,
    (graphOfEdgePairs_adj es 1 5).mpr ⟨by decide, (1, 5), by simp [es], rfl⟩,
    hT_opt_w, hge623, fun T hmin h04 => ?_⟩
  have hmin' := (isMinNonCrossingSpanningTree_iff P T).mp hmin
  have h05 : T.Adj 0 5 := (umbrella_opt_contains_next P (by omega) hc5 hc1 hc4 hmin'.1).1
  have hge := hge623 T hmin'.1 h05 h04
  have hle := hmin'.2 T_opt hT_opt_nc_tree
  linarith

/-! ### Global Prefix DP Recurrence & Lower Bound -/

/-- Exact optimal non-crossing spanning tree weight on the prefix `[0, b]` (for `P.chunkId b ≥ 1`):
for `P.chunkId b = 1`, this is `umbrellaOpt P 0 b`; for `P.chunkId b = c + 1 ≥ 2`, this is
`min_{a ∈ P_c} (prefixOpt P a + umbrellaOpt P a b)`. -/
noncomputable def prefixOpt {N : ℕ} (P : CollinearBichromatic N) (b : Fin N) : ℝ :=
  if h0 : P.chunkId b = 0 then 0
  else if h1 : P.chunkId b = 1 then
    umbrellaOpt P ⟨0, lt_of_le_of_lt (Nat.zero_le _) b.isLt⟩ b
  else
    let prev : Finset (Fin N) := Finset.univ.filter fun a => P.chunkId a + 1 = P.chunkId b
    if hne : prev.Nonempty then
      (prev.attach.inf' (Finset.attach_nonempty_iff.mpr hne) fun ⟨a, ha⟩ =>
        have hlt : a.val < b.val := by
          have ha' : P.chunkId a + 1 = P.chunkId b := (Finset.mem_filter.mp ha).2
          by_contra hge
          have := P.chunkId_mono (not_lt.mp hge); omega
        prefixOpt P a + umbrellaOpt P a b)
    else 0
termination_by b.val

theorem prefixOpt_chunk_one {N : ℕ} (P : CollinearBichromatic N) {b : Fin N}
    (hb : P.chunkId b = 1) :
    prefixOpt P b = umbrellaOpt P ⟨0, lt_of_le_of_lt (Nat.zero_le _) b.isLt⟩ b := by
  rw [prefixOpt]
  simp only [hb, Nat.one_ne_zero, ↓reduceDIte]

theorem prefixOpt_le_add {N : ℕ} (P : CollinearBichromatic N) {a b : Fin N}
    (ha_pos : 1 ≤ P.chunkId a) (hab : P.chunkId b = P.chunkId a + 1) :
    prefixOpt P b ≤ prefixOpt P a + umbrellaOpt P a b := by
  rw [prefixOpt]
  have h0 : P.chunkId b ≠ 0 := by omega
  have h1 : P.chunkId b ≠ 1 := by omega
  have ha_mem : a ∈ Finset.univ.filter (fun x : Fin N => P.chunkId x + 1 = P.chunkId b) := by
    simp [hab]
  have hne : (Finset.univ.filter (fun x : Fin N => P.chunkId x + 1 = P.chunkId b)).Nonempty :=
    ⟨a, ha_mem⟩
  simp only [h0, h1, hne, ↓reduceDIte]
  exact Finset.inf'_le (f := fun x : {x // x ∈ Finset.univ.filter
    (fun y : Fin N => P.chunkId y + 1 = P.chunkId b)} => prefixOpt P x.1 + umbrellaOpt P x.1 b)
    (Finset.mem_attach _ ⟨a, ha_mem⟩)

/-- Every consecutive-chunk 1-page non-crossing spanning tree on `P` has total weight at least
`prefixOpt P ⟨N - 1, _⟩`. -/
theorem consecutiveChunkTree_weight_ge_prefixOpt {N : ℕ} {P : CollinearBichromatic N}
    (hboth : P.HasBothColors) {T : SimpleGraph (Fin N)} (hT : IsConsecutiveChunkTree P T) :
    ∀ hN : 0 < N, prefixOpt P ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ ≤ P.totalWeight T := by
  classical
  intro hN
  obtain ⟨_, s, hs0, hsm, hs_chunk, _, hs_dom⟩ := nonCrossingST_umbrella_decomp hboth hT
  let m := P.chunkId ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  have hm_pos : 1 ≤ m := (hasBothColors_pos_and_chunkId_last hboth).2
  have hT' := (isConsecutiveChunkTree_iff P T).mp hT
  have hnc_tree := (isNonCrossingSpanningTree_iff P T).mp hT'.1
  have hTree := (isBichromaticSpanningTree_iff P T).mp hnc_tree.1
  let Ec : ℕ → Finset (Sym2 (Fin N)) := fun c =>
    T.edgeFinset.filter fun e => P.chunkId (sym2Min e) = c
  have hedge_info : ∀ e ∈ T.edgeFinset, ∃ (c : ℕ) (hc : c < m),
      P.chunkId (sym2Min e) = c ∧ P.chunkId (sym2Max e) = c + 1 ∧
      s ⟨c, by omega⟩ ≤ sym2Min e ∧ sym2Max e ≤ s ⟨c + 1, by omega⟩ := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : T.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · simp only [sym2Min_mk, sym2Max_mk, min_eq_left hlt.le, max_eq_right hlt.le]
        exact hs_dom huv hlt
      · exact absurd rfl huv.ne
      · simp only [sym2Min_mk, sym2Max_mk, min_eq_right hgt.le, max_eq_left hgt.le]
        exact hs_dom huv.symm hgt
  have hpart : T.edgeFinset = (Finset.range m).biUnion Ec := by
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_range, Ec, Finset.mem_filter]
    constructor
    · intro he
      obtain ⟨c, hc, h1, _, _, _⟩ := hedge_info e he
      exact ⟨c, hc, he, h1⟩
    · rintro ⟨_, _, he, _⟩; exact he
  have hdisj : Set.PairwiseDisjoint (Finset.range m : Set ℕ) Ec := by
    intro c₁ _ c₂ _ hne
    change Disjoint (Ec c₁) (Ec c₂)
    rw [Finset.disjoint_left]
    intro e h₁ h₂
    simp only [Ec, Finset.mem_filter] at h₁ h₂
    exact hne (h₁.2.symm.trans h₂.2)
  have hcard_sum : ∑ c ∈ Finset.range m, (Ec c).card = N - 1 := by
    have h1 := (SimpleGraph.isTree_iff_connected_and_card.mp hTree.2).2
    have h2 : Nat.card T.edgeSet = T.edgeFinset.card := by
      rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [h2, Nat.card_eq_fintype_card, Fintype.card_fin] at h1
    rw [← Finset.card_biUnion hdisj, ← hpart]; omega
  have hnest_c : ∀ c, ∀ e₁ ∈ Ec c, ∀ e₂ ∈ Ec c,
      (sym2Min e₁ ≤ sym2Min e₂ ∧ sym2Max e₂ ≤ sym2Max e₁) ∨
      (sym2Min e₂ ≤ sym2Min e₁ ∧ sym2Max e₁ ≤ sym2Max e₂) := by
    intro c e₁ h₁ e₂ h₂
    have hadj : ∀ e ∈ T.edgeFinset, T.Adj (sym2Min e) (sym2Max e) := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : T.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        simp only [sym2Min_mk, sym2Max_mk]
        rcases le_total u v with h | h
        · simpa [min_eq_left h, max_eq_right h] using huv
        · simpa [min_eq_right h, max_eq_left h] using huv.symm
    have h₁T := (Finset.mem_filter.mp h₁).1
    have h₂T := (Finset.mem_filter.mp h₂).1
    obtain ⟨c₁, _, h1a, h1b, _, _⟩ := hedge_info e₁ h₁T
    obtain ⟨c₂, _, h2a, h2b, _, _⟩ := hedge_info e₂ h₂T
    have hc1 : c₁ = c := h1a.symm.trans (Finset.mem_filter.mp h₁).2
    have hc2 : c₂ = c := h2a.symm.trans (Finset.mem_filter.mp h₂).2
    exact minNonCrossingST_weak_nesting hnc_tree.2 (hadj e₁ h₁T) (hadj e₂ h₂T)
      (h1a.trans hc1) (h2a.trans hc2) (h1b.trans (by omega)) (h2b.trans (by omega))
  have hs_mono : ∀ (c : ℕ) (hc : c < m), (s ⟨c, by omega⟩).val < (s ⟨c + 1, by omega⟩).val := by
    intro c hc
    by_contra hge
    have h1 := P.chunkId_mono (show s ⟨c + 1, by omega⟩ ≤ s ⟨c, by omega⟩ from not_lt.mp hge)
    have ha := hs_chunk ⟨c, by omega⟩
    have hb := hs_chunk ⟨c + 1, by omega⟩
    dsimp only at ha hb
    omega
  have hcard_le : ∀ c ∈ Finset.range m,
      (Ec c).card ≤
        if hc : c < m then (s ⟨c + 1, by omega⟩).val - (s ⟨c, by omega⟩).val else 0 := by
    intro c hc_mem
    have hc : c < m := Finset.mem_range.mp hc_mem
    simp only [hc, ↓reduceDIte]
    let len : Sym2 (Fin N) → ℕ := fun e => (sym2Max e).val - (sym2Min e).val
    have hsub : (Ec c).image len ⊆
        Finset.Icc 1 ((s ⟨c + 1, by omega⟩).val - (s ⟨c, by omega⟩).val) := by
      intro k hk
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨c', hc', h1a, h1b, h1c, h1d⟩ := hedge_info e (Finset.mem_filter.mp he).1
      have hcc : c' = c := h1a.symm.trans (Finset.mem_filter.mp he).2
      subst hcc
      have hlt_e : (sym2Min e).val < (sym2Max e).val := by
        by_contra h; have := P.chunkId_mono (not_lt.mp h); omega
      have h1c' : (s ⟨c', by omega⟩).val ≤ (sym2Min e).val := h1c
      have h1d' : (sym2Max e).val ≤ (s ⟨c' + 1, by omega⟩).val := h1d
      rw [Finset.mem_Icc]; dsimp only [len]; omega
    have hinj : Set.InjOn len (Ec c : Set (Sym2 (Fin N))) := by
      intro e₁ h₁ e₂ h₂ heq
      obtain ⟨_, _, h1a, h1b, _, _⟩ := hedge_info e₁ (Finset.mem_filter.mp h₁).1
      obtain ⟨_, _, h2a, h2b, _, _⟩ := hedge_info e₂ (Finset.mem_filter.mp h₂).1
      have hlt1 : (sym2Min e₁).val < (sym2Max e₁).val := by
        by_contra h; have := P.chunkId_mono (not_lt.mp h); omega
      have hlt2 : (sym2Min e₂).val < (sym2Max e₂).val := by
        by_contra h; have := P.chunkId_mono (not_lt.mp h); omega
      dsimp only [len] at heq
      rcases hnest_c c e₁ h₁ e₂ h₂ with ⟨hm, hM⟩ | ⟨hm, hM⟩
      · have : (sym2Min e₁).val ≤ (sym2Min e₂).val := hm
        have : (sym2Max e₂).val ≤ (sym2Max e₁).val := hM
        exact sym2_eq_of_min_max (Fin.ext (by omega)) (Fin.ext (by omega))
      · have : (sym2Min e₂).val ≤ (sym2Min e₁).val := hm
        have : (sym2Max e₁).val ≤ (sym2Max e₂).val := hM
        exact sym2_eq_of_min_max (Fin.ext (by omega)) (Fin.ext (by omega))
    calc (Ec c).card = ((Ec c).image len).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 1 ((s ⟨c + 1, by omega⟩).val - (s ⟨c, by omega⟩).val)).card :=
        Finset.card_le_card hsub
      _ = (s ⟨c + 1, by omega⟩).val - (s ⟨c, by omega⟩).val := by rw [Nat.card_Icc]; omega
  have htelescope : ∀ (k : ℕ) (hk : k ≤ m),
      ∑ c ∈ Finset.range k,
        (if hc : c < m then (s ⟨c + 1, by omega⟩).val - (s ⟨c, by omega⟩).val else 0) =
      (s ⟨k, Nat.lt_succ_of_le hk⟩).val := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Finset.range_zero, Finset.sum_empty]
      exact (congrArg Fin.val hs0).symm
    | succ k ih =>
      intro hk
      rw [Finset.sum_range_succ, ih (Nat.le_of_lt hk)]
      have hkm : k < m := hk
      simp only [hkm, ↓reduceDIte]
      have := hs_mono k hkm
      omega
  have hsum_eq : ∑ c ∈ Finset.range m, (Ec c).card =
      ∑ c ∈ Finset.range m,
        (if hc : c < m then (s ⟨c + 1, by omega⟩).val - (s ⟨c, by omega⟩).val else 0) := by
    rw [hcard_sum, htelescope m le_rfl, hsm]
  have hcard_exact : ∀ (c : ℕ) (hc : c < m),
      (Ec c).card = (s ⟨c + 1, by omega⟩).val - (s ⟨c, by omega⟩).val := by
    intro c hc
    have h1 := (Finset.sum_eq_sum_iff_of_le hcard_le).mp hsum_eq c (Finset.mem_range.mpr hc)
    simpa [hc] using h1
  have humb_le : ∀ (c : ℕ) (hc : c < m),
      umbrellaOpt P (s ⟨c, by omega⟩) (s ⟨c + 1, by omega⟩) ≤
        ∑ e ∈ Ec c, P.edgeWeight e := by
    intro c hc
    refine (umbrella_edges_lower_bound P _ (s ⟨c, by omega⟩) (s ⟨c + 1, by omega⟩) (Ec c)
      rfl (by rw [hs_chunk, hs_chunk]) (hcard_exact c hc) ?_ (hnest_c c)).2.1
    intro e he
    obtain ⟨c', hc', h1a, h1b, h1c, h1d⟩ := hedge_info e (Finset.mem_filter.mp he).1
    have hcc : c' = c := h1a.symm.trans (Finset.mem_filter.mp he).2
    subst hcc
    exact ⟨h1c, h1d, by rw [h1a, hs_chunk], by rw [h1b, hs_chunk]⟩
  have hind : ∀ (k : ℕ) (hk : 1 ≤ k) (hkm : k ≤ m),
      prefixOpt P (s ⟨k, Nat.lt_succ_of_le hkm⟩) ≤
        ∑ c ∈ Finset.range k, ∑ e ∈ Ec c, P.edgeWeight e := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro _ hkm
      cases k with
      | zero =>
        rw [Finset.sum_range_one]
        have h1 : P.chunkId (s ⟨1, Nat.lt_succ_of_le hkm⟩) = 1 :=
          hs_chunk ⟨1, Nat.lt_succ_of_le hkm⟩
        rw [prefixOpt_chunk_one P h1]
        have h0_eq :
            (⟨0, lt_of_le_of_lt (Nat.zero_le _) (s ⟨1, Nat.lt_succ_of_le hkm⟩).isLt⟩ : Fin N) =
            s ⟨0, by omega⟩ := hs0.symm
        rw [h0_eq]
        exact humb_le 0 (by omega)
      | succ k' =>
        rw [Finset.sum_range_succ]
        have hstep := prefixOpt_le_add P
          (a := s ⟨k' + 1, by omega⟩) (b := s ⟨k' + 2, Nat.lt_succ_of_le hkm⟩)
          (by have := hs_chunk ⟨k' + 1, by omega⟩; dsimp only at this; omega)
          (by rw [hs_chunk, hs_chunk])
        linarith [ih (by omega) (by omega), humb_le (k' + 1) (by omega)]
  have hfinal := hind m hm_pos le_rfl
  rw [hsm] at hfinal
  rw [P.totalWeight_eq_sum T, hpart, Finset.sum_biUnion hdisj]
  exact hfinal


theorem umbrellaOpt_base {N : ℕ} (P : CollinearBichromatic N) {a b : Fin N}
    (hlt : a.val < b.val)
    (ha : P.chunkId ⟨a.val + 1, by omega⟩ ≠ P.chunkId a)
    (hb : P.chunkId ⟨b.val - 1, by omega⟩ ≠ P.chunkId b) :
    umbrellaOpt P a b = P.edgeWeight s(a, b) := by
  rw [umbrellaOpt]; simp only [hlt, ↓reduceDIte, ha, hb, ↓reduceIte]

theorem umbrellaOpt_stepLeft {N : ℕ} (P : CollinearBichromatic N) {a b : Fin N}
    (hlt : a.val < b.val)
    (ha : P.chunkId ⟨a.val + 1, by omega⟩ = P.chunkId a)
    (hb : P.chunkId ⟨b.val - 1, by omega⟩ ≠ P.chunkId b) :
    umbrellaOpt P a b = P.edgeWeight s(a, b) + umbrellaOpt P ⟨a.val + 1, by omega⟩ b := by
  rw [umbrellaOpt]; simp only [hlt, ↓reduceDIte, ha, hb, ↓reduceIte]

theorem umbrellaOpt_stepRight {N : ℕ} (P : CollinearBichromatic N) {a b : Fin N}
    (hlt : a.val < b.val)
    (ha : P.chunkId ⟨a.val + 1, by omega⟩ ≠ P.chunkId a)
    (hb : P.chunkId ⟨b.val - 1, by omega⟩ = P.chunkId b) :
    umbrellaOpt P a b = P.edgeWeight s(a, b) + umbrellaOpt P a ⟨b.val - 1, by omega⟩ := by
  rw [umbrellaOpt]; simp only [hlt, ↓reduceDIte, ha, hb, ↓reduceIte]

theorem umbrellaOpt_both {N : ℕ} (P : CollinearBichromatic N) {a b : Fin N}
    (hlt : a.val < b.val)
    (ha : P.chunkId ⟨a.val + 1, by omega⟩ = P.chunkId a)
    (hb : P.chunkId ⟨b.val - 1, by omega⟩ = P.chunkId b) :
    umbrellaOpt P a b =
      P.edgeWeight s(a, b) +
        min (umbrellaOpt P a ⟨b.val - 1, by omega⟩) (umbrellaOpt P ⟨a.val + 1, by omega⟩ b) := by
  rw [umbrellaOpt]; simp only [hlt, ↓reduceDIte, ha, hb, ↓reduceIte]

theorem prefixOpt_ge_of_forall {N : ℕ} (P : CollinearBichromatic N) {b : Fin N} {x : ℝ}
    (hb : 2 ≤ P.chunkId b) (hne : ∃ a : Fin N, P.chunkId a + 1 = P.chunkId b)
    (hle : ∀ a : Fin N, P.chunkId a + 1 = P.chunkId b →
      x ≤ prefixOpt P a + umbrellaOpt P a b) :
    x ≤ prefixOpt P b := by
  rw [prefixOpt]
  have h0 : P.chunkId b ≠ 0 := by omega
  have h1 : P.chunkId b ≠ 1 := by omega
  obtain ⟨a₀, ha₀⟩ := hne
  have hprev_ne : (Finset.univ.filter (fun a : Fin N => P.chunkId a + 1 = P.chunkId b)).Nonempty :=
    ⟨a₀, by simp [ha₀]⟩
  simp only [h0, h1, hprev_ne, ↓reduceDIte]
  refine Finset.le_inf' _ _ fun ⟨a, ha⟩ _ => ?_
  exact hle a (Finset.mem_filter.mp ha).2

end

end Papers.arxiv_1911_08924

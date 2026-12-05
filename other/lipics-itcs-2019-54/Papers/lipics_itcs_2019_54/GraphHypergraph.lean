module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nati Linial, Toniann Pitassi, and Adi
   Shraibman, "On the Communication Complexity of High-Dimensional Permutations",
   lipics-itcs-2019-54, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2019.54. Original paper copyright
   (c) the author(s), licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2019_54.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3.1: Graph- and Hypergraph-Theoretic Characterizations and Ruzsa–Szemerédi Graphs

This module formalizes Section 3.1 of *On the Communication Complexity of High-Dimensional
Permutations*:

- General `k`-partite `(k - 1)`-uniform hypergraphs, `barAlphaK` (`ᾱ_k(n, N)`), the greedy
  extension lemma for partial linjections, and **Theorem 15** (`α_k(n, N) ≤ ᾱ_k(n, N)` with
  equality when `N > (k - 1)(n - 1)`).
- Tripartite graphs `G ≤ K_{n,n,N}`, `barAlpha3` (`ᾱ_3(n, N)`), and **Theorem 14**
  (`α_3(n, N) ≤ ᾱ_3(n, N)` with equality when `N ≥ 2n - 1`).
- Induced matchings, Ruzsa–Szemerédi graphs, **Observation 16**, and **Lemma 17** (together with
  compiling witnesses for the odd-`n` floor and `n`-vertex vs. `2n`-vertex boundary cases).
- Section 3.1.1 shared directional multi-channels and their bidirectional translation with
  3-party NOF cylinder-intersection covers of linjections.
-/

namespace Papers.lipics_itcs_2019_54

open Cslib.Communication

/-! ### General `k`-partite `(k - 1)`-uniform hypergraphs and Theorem 15 -/

/-- A `(k - 1)`-edge in a `k`-partite `(k - 1)`-uniform hypergraph on `NOFDomain m n N`
(`k = m + 1`) specifies one omitted part `i` and one vertex in each of the remaining `m` parts. -/
public abbrev PartiteHyperedge (m n N : ℕ) : Type :=
  Σ i : Fin (m + 1), NOF.View (NOFDomain m n N) i

/-- A subset `K` of `[n]^m × [N]` meets every axis-aligned line at most once (equivalently, no
two cliques in `K` share a `(k - 1)`-hyperedge). -/
@[expose] public def MeetsLineAtMostOnce {m n N : ℕ}
    (K : Finset (∀ i : Fin (m + 1), NOFDomain m n N i)) : Prop :=
  ∀ u ∈ K, ∀ v ∈ K, ∀ i : Fin (m + 1), NOF.view i u = NOF.view i v → u = v

/-- A family `K` of `k`-cliques in a `k`-partite `(k - 1)`-uniform hypergraph `H` is valid if:
1. every `v ∈ K` has all `k` of its `(k - 1)`-faces in `H`,
2. no two cliques in `K` share a hyperedge (`MeetsLineAtMostOnce K`), and
3. the hypergraph formed by the cliques in `K` contains no additional clique. -/
@[expose] public def IsValidCliqueFamily {m n N : ℕ} (H : Finset (PartiteHyperedge m n N))
    (K : Finset (∀ i : Fin (m + 1), NOFDomain m n N i)) : Prop :=
  (∀ v ∈ K, ∀ i : Fin (m + 1), (⟨i, NOF.view i v⟩ : PartiteHyperedge m n N) ∈ H) ∧
    MeetsLineAtMostOnce K ∧
    ∀ v : ∀ i : Fin (m + 1), NOFDomain m n N i,
      (∀ i : Fin (m + 1), ∃ u ∈ K, NOF.view i u = NOF.view i v) → v ∈ K

/-- The condition that the union hypergraph of `K` has no additional cliques is literally that `K`
is a cylinder intersection. -/
public lemma no_extra_clique_iff_isCylinderIntersection {m n N : ℕ}
    (K : Finset (∀ i : Fin (m + 1), NOFDomain m n N i)) :
    (∀ v : ∀ i : Fin (m + 1), NOFDomain m n N i,
      (∀ i : Fin (m + 1), ∃ u ∈ K, NOF.view i u = NOF.view i v) → v ∈ K) ↔
      NOF.IsCylinderIntersection (K : Set (∀ i : Fin (m + 1), NOFDomain m n N i)) := by
  classical
  rw [NOF.isCylinderIntersection_iff]
  constructor
  · intro h
    refine ⟨fun i a => decide (∃ u ∈ K, NOF.view i u = a), ?_⟩
    ext v
    simp only [Finset.mem_coe, NOF.cylinderIntersection, Set.mem_ofPred_eq, decide_eq_true_eq]
    exact ⟨fun hv i => ⟨v, hv, rfl⟩, fun hv => h v hv⟩
  · rintro ⟨φ, hφ⟩ v hv
    have hvmem : v ∈ NOF.cylinderIntersection φ := by
      simp only [NOF.cylinderIntersection, Set.mem_ofPred_eq]
      intro i
      obtain ⟨u, hu, heq⟩ := hv i
      have hu_mem : u ∈ NOF.cylinderIntersection φ := hφ ▸ (Finset.mem_coe.mpr hu)
      simp only [NOF.cylinderIntersection, Set.mem_ofPred_eq] at hu_mem
      rw [← heq]
      exact hu_mem i
    exact Finset.mem_coe.mp (hφ.symm ▸ hvmem)

/-- `ᾱ_k(H)` for a `k`-partite `(k - 1)`-uniform hypergraph `H` (`k = m + 1`). -/
public noncomputable def barAlphaKHypergraph {m n N : ℕ}
    (H : Finset (PartiteHyperedge m n N)) : ℕ :=
  sSup {c : ℕ | ∃ K : Finset (∀ i : Fin (m + 1), NOFDomain m n N i),
    IsValidCliqueFamily H K ∧ K.card = c}

/-- `ᾱ_k(n, N)` (`k = m + 1`): maximum of `ᾱ_k(H)` over all `k`-partite `(k - 1)`-uniform
hypergraphs `H` on `[n]^m × [N]`. -/
public noncomputable def barAlphaK (m n N : ℕ) : ℕ :=
  sSup {r : ℕ | ∃ H : Finset (PartiteHyperedge m n N), barAlphaKHypergraph H = r}

lemma barAlphaKHypergraph_bddAbove {m n N : ℕ} (H : Finset (PartiteHyperedge m n N)) :
    BddAbove {c : ℕ | ∃ K : Finset (∀ i : Fin (m + 1), NOFDomain m n N i),
      IsValidCliqueFamily H K ∧ K.card = c} := by
  refine ⟨Fintype.card (∀ i : Fin (m + 1), NOFDomain m n N i), ?_⟩
  rintro c ⟨K, -, rfl⟩
  exact K.card_le_univ

lemma barAlphaKHypergraph_nonempty {m n N : ℕ} (H : Finset (PartiteHyperedge m n N)) :
    {c : ℕ | ∃ K : Finset (∀ i : Fin (m + 1), NOFDomain m n N i),
      IsValidCliqueFamily H K ∧ K.card = c}.Nonempty := by
  refine ⟨0, ∅, ⟨fun _ h => False.elim (Finset.notMem_empty _ h),
    fun _ h => False.elim (Finset.notMem_empty _ h), fun v hv => ?_⟩, rfl⟩
  obtain ⟨u, hu, _⟩ := hv 0
  exact False.elim (Finset.notMem_empty _ hu)

lemma barAlphaK_bddAbove (m n N : ℕ) :
    BddAbove {r : ℕ | ∃ H : Finset (PartiteHyperedge m n N), barAlphaKHypergraph H = r} := by
  refine ⟨Fintype.card (∀ i : Fin (m + 1), NOFDomain m n N i), ?_⟩
  rintro r ⟨H, rfl⟩
  exact csSup_le (barAlphaKHypergraph_nonempty H) (fun c ⟨K, _, hc⟩ => hc ▸ K.card_le_univ)

/-- Characterization from Section 3.1 (line 187): `ᾱ_k(n, N)` is the largest cardinality of a
cylinder intersection (star-free subset) of `[n]^m × [N]` that meets every line at most once. -/
public theorem barAlphaK_eq_sSup_starFree (m n N : ℕ) :
    barAlphaK m n N =
      sSup {c : ℕ | ∃ K : Finset (∀ i : Fin (m + 1), NOFDomain m n N i),
        MeetsLineAtMostOnce K ∧
          NOF.IsCylinderIntersection (K : Set (∀ i : Fin (m + 1), NOFDomain m n N i)) ∧
          K.card = c} := by
  classical
  have hneS : {c : ℕ | ∃ K : Finset (∀ i : Fin (m + 1), NOFDomain m n N i),
      MeetsLineAtMostOnce K ∧
        NOF.IsCylinderIntersection (K : Set (∀ i : Fin (m + 1), NOFDomain m n N i)) ∧
        K.card = c}.Nonempty :=
    ⟨0, ∅, fun _ h => False.elim (Finset.notMem_empty _ h),
      by simpa using (isCylinderIntersection_empty (X := NOFDomain m n N)), rfl⟩
  have hbddS : BddAbove {c : ℕ | ∃ K : Finset (∀ i : Fin (m + 1), NOFDomain m n N i),
      MeetsLineAtMostOnce K ∧
        NOF.IsCylinderIntersection (K : Set (∀ i : Fin (m + 1), NOFDomain m n N i)) ∧
        K.card = c} :=
    ⟨Fintype.card (∀ i : Fin (m + 1), NOFDomain m n N i), fun _ ⟨K, _, _, hc⟩ =>
      hc ▸ K.card_le_univ⟩
  have hneH : {r : ℕ | ∃ H : Finset (PartiteHyperedge m n N),
      barAlphaKHypergraph H = r}.Nonempty :=
    ⟨barAlphaKHypergraph ∅, ∅, rfl⟩
  apply le_antisymm
  · refine csSup_le hneH ?_
    rintro r ⟨H, rfl⟩
    refine csSup_le (barAlphaKHypergraph_nonempty H) ?_
    rintro c ⟨K, ⟨_, hline, hnoex⟩, rfl⟩
    exact le_csSup hbddS
      ⟨K, hline, (no_extra_clique_iff_isCylinderIntersection K).mp hnoex, rfl⟩
  · refine csSup_le hneS ?_
    rintro c ⟨K, hline, hcyl, rfl⟩
    let H : Finset (PartiteHyperedge m n N) := Finset.univ
    have hvalid : IsValidCliqueFamily H K :=
      ⟨fun _ _ _ => Finset.mem_univ _, hline,
        (no_extra_clique_iff_isCylinderIntersection K).mpr hcyl⟩
    have hle1 : K.card ≤ barAlphaKHypergraph H :=
      le_csSup (barAlphaKHypergraph_bddAbove H) ⟨K, hvalid, rfl⟩
    have hle2 : barAlphaKHypergraph H ≤ barAlphaK m n N :=
      le_csSup (barAlphaK_bddAbove m n N) ⟨H, rfl⟩
    exact hle1.trans hle2

/-- Greedy extension lemma: if `m * (n - 1) < N`, any partial line-injective map defined on a
subset `P ⊆ [n]^m` extends to a total line-injective map `A : [n]^m → [N]`. -/
public lemma exists_lineInjective_extension {m n N : ℕ} (hN : m * (n - 1) < N)
    (P : Finset (Fin m → Fin n)) (A₀ : (Fin m → Fin n) → Fin N)
    (hP : ∀ x ∈ P, ∀ y ∈ P, ∀ i : Fin m,
      (∀ j : Fin m, j ≠ i → x j = y j) → A₀ x = A₀ y → x = y) :
    ∃ A : (Fin m → Fin n) → Fin N, IsLineInjective A ∧ ∀ x ∈ P, A x = A₀ x := by
  classical
  have haux : ∀ k : ℕ, ∀ (Q : Finset (Fin m → Fin n)) (B : (Fin m → Fin n) → Fin N),
      (Finset.univ \ Q).card = k →
      (∀ x ∈ Q, ∀ y ∈ Q, ∀ i : Fin m,
        (∀ j : Fin m, j ≠ i → x j = y j) → B x = B y → x = y) →
      ∃ A : (Fin m → Fin n) → Fin N, IsLineInjective A ∧ ∀ x ∈ Q, A x = B x := by
    intro k
    induction k with
    | zero =>
      intro Q B hcard hQ
      have hQuniv : Q = Finset.univ := by
        rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset] at hcard
        exact Finset.Subset.antisymm (Finset.subset_univ _) hcard
      refine ⟨B, ?_, fun _ _ => rfl⟩
      intro x i a b hab
      have heq := hQ (Function.update x i a) (hQuniv ▸ Finset.mem_univ _)
        (Function.update x i b) (hQuniv ▸ Finset.mem_univ _) i
        (fun j hj => by simp [hj]) hab
      have := congrFun heq i
      simpa using this
    | succ k ih =>
      intro Q B hcard hQ
      have hne : (Finset.univ \ Q).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x₀, hx₀⟩ := hne
      have hx₀_not : x₀ ∉ Q := (Finset.mem_sdiff.mp hx₀).2
      let neighbors : Finset (Fin m → Fin n) :=
        Finset.univ.biUnion fun i : Fin m =>
          (Finset.univ.erase (x₀ i)).image (fun a => Function.update x₀ i a)
      let forbidden : Finset (Fin N) := (neighbors.filter (· ∈ Q)).image B
      have hcard_forb : forbidden.card ≤ m * (n - 1) := by
        calc forbidden.card
            ≤ (neighbors.filter (· ∈ Q)).card := Finset.card_image_le
          _ ≤ neighbors.card := Finset.card_filter_le _ _
          _ ≤ ∑ i : Fin m, ((Finset.univ.erase (x₀ i)).image
                (fun a => Function.update x₀ i a)).card := Finset.card_biUnion_le
          _ ≤ ∑ i : Fin m, (Finset.univ.erase (x₀ i)).card :=
                Finset.sum_le_sum fun i _ => Finset.card_image_le
          _ = ∑ _i : Fin m, (n - 1) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                  Fintype.card_fin]
          _ = m * (n - 1) := by simp
      have hlt : forbidden.card < (Finset.univ : Finset (Fin N)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact lt_of_le_of_lt hcard_forb hN
      obtain ⟨w₀, _, hw₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      let Q' := insert x₀ Q
      let B' := Function.update B x₀ w₀
      have hcard' : (Finset.univ \ Q').card = k := by
        have hsdiff : Finset.univ \ Q' = (Finset.univ \ Q).erase x₀ := by
          ext y; simp [Q']
        rw [hsdiff, Finset.card_erase_of_mem hx₀, hcard]
        simp
      have hQ' : ∀ x ∈ Q', ∀ y ∈ Q', ∀ i : Fin m,
          (∀ j : Fin m, j ≠ i → x j = y j) → B' x = B' y → x = y := by
        intro x hx y hy i hsame hBeq
        by_cases hx0 : x = x₀
        · by_cases hy0 : y = x₀
          · exact hx0.trans hy0.symm
          · have hyQ : y ∈ Q := (Finset.mem_insert.mp hy).resolve_left hy0
            have hyi : y i ≠ x₀ i := fun h => hy0 (funext fun j => by
              by_cases hj : j = i
              · subst hj; exact h
              · exact (hx0 ▸ hsame j hj).symm)
            have hy_mem_nb : y ∈ neighbors := by
              refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
                Finset.mem_image.mpr ⟨y i, Finset.mem_erase.mpr ⟨hyi, Finset.mem_univ _⟩, ?_⟩⟩
              funext j
              by_cases hj : j = i
              · subst hj; simp
              · simp [hj, hx0 ▸ hsame j hj]
            have hBw : B y = w₀ := by
              rw [hx0] at hBeq
              simpa [B', hy0] using hBeq.symm
            exact False.elim (hw₀ (Finset.mem_image.mpr
              ⟨y, Finset.mem_filter.mpr ⟨hy_mem_nb, hyQ⟩, hBw⟩))
        · by_cases hy0 : y = x₀
          · have hxQ : x ∈ Q := (Finset.mem_insert.mp hx).resolve_left hx0
            have hxi : x i ≠ x₀ i := fun h => hx0 (funext fun j => by
              by_cases hj : j = i
              · subst hj; exact h
              · exact hy0 ▸ hsame j hj)
            have hx_mem_nb : x ∈ neighbors := by
              refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
                Finset.mem_image.mpr ⟨x i, Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ _⟩, ?_⟩⟩
              funext j
              by_cases hj : j = i
              · subst hj; simp
              · simp [hj, (hy0 ▸ hsame j hj).symm]
            have hBw : B x = w₀ := by
              rw [hy0] at hBeq
              simpa [B', hx0] using hBeq
            exact False.elim (hw₀ (Finset.mem_image.mpr
              ⟨x, Finset.mem_filter.mpr ⟨hx_mem_nb, hxQ⟩, hBw⟩))
          · have hxQ : x ∈ Q := (Finset.mem_insert.mp hx).resolve_left hx0
            have hyQ : y ∈ Q := (Finset.mem_insert.mp hy).resolve_left hy0
            simp only [B', Function.update_of_ne hx0, Function.update_of_ne hy0] at hBeq
            exact hQ x hxQ y hyQ i hsame hBeq
      obtain ⟨A, hAinj, hAeq⟩ := ih Q' B' hcard' hQ'
      refine ⟨A, hAinj, fun x hx => ?_⟩
      have hne0 : x ≠ x₀ := fun h => hx₀_not (h ▸ hx)
      simpa [B', hne0] using hAeq x (Finset.mem_insert_of_mem hx)
  exact haux (Finset.univ \ P).card P A₀ rfl hP

/-- Theorem 15 (Part 1): For every `1 ≤ m` (`k = m + 1`) and `n ≤ N`,
`α_k(n, N) ≤ ᾱ_k(n, N)`. -/
public theorem theorem15_le {m n N : ℕ} (hm : 1 ≤ m) (hnN : n ≤ N) :
    alphaMax m n N ≤ barAlphaK m n N := by
  classical
  rw [barAlphaK_eq_sSup_starFree]
  obtain ⟨f, hf, halpha⟩ := exists_linjection_alpha_eq_alphaMax hm hnN
  obtain ⟨C, hC, hCcard⟩ := exists_card_eq_alpha f
  rw [← halpha, ← hCcard]
  have hline : MeetsLineAtMostOnce C := by
    intro u hu v hv i hview
    exact hf.2 i (NOF.view i v) u v hview rfl (hC.2 hu) (hC.2 hv)
  have hbdd : BddAbove {c : ℕ | ∃ K : Finset (∀ i : Fin (m + 1), NOFDomain m n N i),
      MeetsLineAtMostOnce K ∧
        NOF.IsCylinderIntersection (K : Set (∀ i : Fin (m + 1), NOFDomain m n N i)) ∧
        K.card = c} :=
    ⟨Fintype.card (∀ i : Fin (m + 1), NOFDomain m n N i), fun _ ⟨K, _, _, hc⟩ =>
      hc ▸ K.card_le_univ⟩
  exact le_csSup hbdd ⟨C, hline, hC.1, rfl⟩

/-- Theorem 15 (Part 2): If `1 ≤ m` and `m * (n - 1) < N` (i.e. `N > (k - 1)(n - 1)` for
`k = m + 1`), then `α_k(n, N) = ᾱ_k(n, N)`. -/
public theorem theorem15_eq {m n N : ℕ} (hm : 1 ≤ m) (hN : m * (n - 1) < N) :
    alphaMax m n N = barAlphaK m n N := by
  classical
  have hnN : n ≤ N := by
    rcases eq_or_ne n 0 with rfl | hn0
    · exact Nat.zero_le N
    · have : n - 1 ≤ m * (n - 1) := Nat.le_mul_of_pos_left _ hm
      omega
  apply le_antisymm (theorem15_le hm hnN)
  rw [barAlphaK_eq_sSup_starFree]
  have hne : {c : ℕ | ∃ K : Finset (∀ i : Fin (m + 1), NOFDomain m n N i),
      MeetsLineAtMostOnce K ∧
        NOF.IsCylinderIntersection (K : Set (∀ i : Fin (m + 1), NOFDomain m n N i)) ∧
        K.card = c}.Nonempty :=
    ⟨0, ∅, fun _ h => False.elim (Finset.notMem_empty _ h),
      by simpa using (isCylinderIntersection_empty (X := NOFDomain m n N)), rfl⟩
  refine csSup_le hne ?_
  rintro c ⟨K, hline, hcyl, rfl⟩
  have hNpos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) hN
  let P : Finset (Fin m → Fin n) := K.image nofPrefix
  let A₀ : (Fin m → Fin n) → Fin N := fun x =>
    if h : ∃ v ∈ K, nofPrefix v = x then nofLast h.choose else ⟨0, hNpos⟩
  have hA₀_eq : ∀ v ∈ K, A₀ (nofPrefix v) = nofLast v := by
    intro v hv
    have hex : ∃ u ∈ K, nofPrefix u = nofPrefix v := ⟨v, hv, rfl⟩
    simp only [A₀, hex, ↓reduceDIte]
    have huK : hex.choose ∈ K := hex.choose_spec.1
    have hpref : nofPrefix hex.choose = nofPrefix v := hex.choose_spec.2
    have hview : NOF.view (Fin.last m) hex.choose = NOF.view (Fin.last m) v :=
      view_last_eq_of_nofPrefix_eq hpref
    exact congrArg nofLast (hline hex.choose huK v hv (Fin.last m) hview)
  have hP : ∀ x ∈ P, ∀ y ∈ P, ∀ i : Fin m,
      (∀ j : Fin m, j ≠ i → x j = y j) → A₀ x = A₀ y → x = y := by
    intro x hx y hy i hsame hAeq
    obtain ⟨u, huK, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hvK, rfl⟩ := Finset.mem_image.mp hy
    rw [hA₀_eq u huK, hA₀_eq v hvK] at hAeq
    have hview : NOF.view i.castSucc u = NOF.view i.castSucc v := by
      funext ⟨j, hj⟩
      ext
      by_cases hlt : j.val < m
      · have hne' : (⟨j.val, hlt⟩ : Fin m) ≠ i := fun h =>
          hj (Fin.ext (by simpa using congrArg Fin.val h))
        have hc := hsame ⟨j.val, hlt⟩ hne'
        have hj' : (⟨j.val, hlt⟩ : Fin m).castSucc = j := Fin.ext rfl
        have := congrArg Fin.val hc
        rwa [nofPrefix_val, nofPrefix_val, hj'] at this
      · have hjlast : j = Fin.last m := Fin.ext (by have := j.isLt; simp; omega)
        subst hjlast
        have := congrArg Fin.val hAeq
        rwa [nofLast_val, nofLast_val] at this
    exact congrArg nofPrefix (hline u huK v hvK i.castSucc hview)
  obtain ⟨A, hAinj, hAext⟩ := exists_lineInjective_extension hN P A₀ hP
  have hlinj : IsLinjection (funcOfMap A) := (isLinjection_funcOfMap_iff A).mpr hAinj
  have hmono : IsOneMonoCylInter (funcOfMap A)
      (K : Set (∀ i : Fin (m + 1), NOFDomain m n N i)) := by
    refine ⟨hcyl, fun v hv => ?_⟩
    change funcOfMap A v = true
    rw [funcOfMap_eq_true_iff, hAext (nofPrefix v) (Finset.mem_image.mpr ⟨v, hv, rfl⟩),
      hA₀_eq v hv]
  exact (card_le_alpha hmono).trans (alpha_le_alphaMax hlinj)

/-! ### Case `k = 3`: Tripartite graphs `G ≤ K_{n,n,N}` and Theorem 14 -/

/-- Vertex type of a tripartite graph with parts `R = Fin n`, `C = Fin n`, `W = Fin N`. -/
public abbrev TriVertex (n N : ℕ) : Type :=
  Fin n ⊕ (Fin n ⊕ Fin N)

/-- Cardinality of `TriVertex n N`. -/
public lemma card_triVertex (n N : ℕ) : Fintype.card (TriVertex n N) = 2 * n + N := by
  simp [TriVertex]; omega

/-- Complete tripartite graph `K_{n,n,N}` on `TriVertex n N`. -/
@[expose] public def completeTripartite (n N : ℕ) : SimpleGraph (TriVertex n N) where
  Adj u v :=
    match u, v with
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inl _) => False
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inr _) => False
    | _, _ => True
  symm := ⟨fun u v h => by
    rcases u with r | c | w <;> rcases v with r' | c' | w' <;> simp at h ⊢⟩
  loopless := ⟨fun u => by
    rcases u with r | c | w <;> simp⟩

/-- A triple `(r, c, w)` forms a triangle in a tripartite graph `G` on `TriVertex n N`. -/
@[expose] public def IsTriangleIn {n N : ℕ} (G : SimpleGraph (TriVertex n N))
    (t : Fin n × Fin n × Fin N) : Prop :=
  G.Adj (Sum.inl t.1) (Sum.inr (Sum.inl t.2.1)) ∧
    G.Adj (Sum.inl t.1) (Sum.inr (Sum.inr t.2.2)) ∧
    G.Adj (Sum.inr (Sum.inl t.2.1)) (Sum.inr (Sum.inr t.2.2))

/-- A family of triangles `T` in a tripartite graph is edge-disjoint iff any two triples in `T`
agreeing in two coordinates are equal. -/
@[expose] public def IsEdgeDisjointTriFamily {n N : ℕ}
    (T : Finset (Fin n × Fin n × Fin N)) : Prop :=
  (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁.1 = t₂.1 → t₁.2.1 = t₂.2.1 → t₁ = t₂) ∧
    (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁.1 = t₂.1 → t₁.2.2 = t₂.2.2 → t₁ = t₂) ∧
    (∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁.2.1 = t₂.2.1 → t₁.2.2 = t₂.2.2 → t₁ = t₂)

/-- A family `T` of triangles is `G`-star-free iff the union of the triangles in `T` contains no
additional triangle. -/
@[expose] public def IsGStarFree {n N : ℕ} (T : Finset (Fin n × Fin n × Fin N)) : Prop :=
  ∀ (r c : Fin n) (w : Fin N),
    (∃ w' : Fin N, (r, c, w') ∈ T) →
    (∃ r' : Fin n, (r', c, w) ∈ T) →
    (∃ c' : Fin n, (r, c', w) ∈ T) →
    (r, c, w) ∈ T

/-- `ᾱ(G)` for a tripartite graph `G` on `TriVertex n N`. -/
public noncomputable def barAlpha3Graph {n N : ℕ} (G : SimpleGraph (TriVertex n N)) : ℕ :=
  sSup {c : ℕ | ∃ T : Finset (Fin n × Fin n × Fin N),
    (∀ t ∈ T, IsTriangleIn G t) ∧ IsEdgeDisjointTriFamily T ∧ IsGStarFree T ∧ T.card = c}

/-- `ᾱ_3(n, N)`: maximum of `ᾱ(G)` over all subgraphs `G ≤ K_{n,n,N}`. -/
public noncomputable def barAlpha3 (n N : ℕ) : ℕ :=
  sSup {r : ℕ | ∃ G : SimpleGraph (TriVertex n N),
    G ≤ completeTripartite n N ∧ barAlpha3Graph G = r}

/-- Canonical equivalence between triples `(r, c, w) : Fin n × Fin n × Fin N` and inputs of
`NOFDomain 2 n N`. -/
@[expose] public def triToNOF {n N : ℕ} (t : Fin n × Fin n × Fin N) :
    ∀ i : Fin 3, NOFDomain 2 n N i :=
  mkNOFInput ![t.1, t.2.1] t.2.2

/-- Inverse of `triToNOF`. -/
@[expose] public def nofToTri {n N : ℕ} (v : ∀ i : Fin 3, NOFDomain 2 n N i) :
    Fin n × Fin n × Fin N :=
  (nofPrefix v 0, nofPrefix v 1, nofLast v)

@[simp] public lemma nofPrefix_triToNOF {n N : ℕ} (t : Fin n × Fin n × Fin N) :
    nofPrefix (triToNOF t) = ![t.1, t.2.1] := by
  simp [triToNOF]

@[simp] public lemma nofLast_triToNOF {n N : ℕ} (t : Fin n × Fin n × Fin N) :
    nofLast (triToNOF t) = t.2.2 := by
  simp [triToNOF]

public lemma nofToTri_eq {n N : ℕ} (v : ∀ i : Fin 3, NOFDomain 2 n N i) :
    nofToTri v = (nofPrefix v 0, nofPrefix v 1, nofLast v) := rfl

@[simp] public lemma nofToTri_triToNOF {n N : ℕ} (t : Fin n × Fin n × Fin N) :
    nofToTri (triToNOF t) = t := by
  rcases t with ⟨r, c, w⟩
  simp [nofToTri, triToNOF]

@[simp] public lemma triToNOF_nofToTri {n N : ℕ} (v : ∀ i : Fin 3, NOFDomain 2 n N i) :
    triToNOF (nofToTri v) = v := by
  have hpref : ![nofPrefix v 0, nofPrefix v 1] = nofPrefix v := by
    funext i; fin_cases i <;> rfl
  simp [triToNOF, nofToTri, hpref]

/-- Equivalence between `Fin n × Fin n × Fin N` and `∀ i : Fin 3, NOFDomain 2 n N i`. -/
@[expose] public def triEquivNOF (n N : ℕ) :
    (Fin n × Fin n × Fin N) ≃ (∀ i : Fin 3, NOFDomain 2 n N i) where
  toFun := triToNOF
  invFun := nofToTri
  left_inv := nofToTri_triToNOF
  right_inv := triToNOF_nofToTri

public lemma view_triToNOF_iff {n N : ℕ} (t₁ t₂ : Fin n × Fin n × Fin N) :
    (NOF.view (0 : Fin 3) (triToNOF t₁) = NOF.view 0 (triToNOF t₂) ↔
      t₁.2.1 = t₂.2.1 ∧ t₁.2.2 = t₂.2.2) ∧
    (NOF.view (1 : Fin 3) (triToNOF t₁) = NOF.view 1 (triToNOF t₂) ↔
      t₁.1 = t₂.1 ∧ t₁.2.2 = t₂.2.2) ∧
    (NOF.view (2 : Fin 3) (triToNOF t₁) = NOF.view 2 (triToNOF t₂) ↔
      t₁.1 = t₂.1 ∧ t₁.2.1 = t₂.2.1) := by
  have h0 : ∀ t : Fin n × Fin n × Fin N, (triToNOF t 0).val = t.1.val := fun t => by
    simpa [triToNOF] using mkNOFInput_val_of_lt ![t.1, t.2.1] t.2.2 (j := 0) (by decide)
  have h1 : ∀ t : Fin n × Fin n × Fin N, (triToNOF t 1).val = t.2.1.val := fun t => by
    simpa [triToNOF] using mkNOFInput_val_of_lt ![t.1, t.2.1] t.2.2 (j := 1) (by decide)
  have h2 : ∀ t : Fin n × Fin n × Fin N, (triToNOF t 2).val = t.2.2.val := fun t => by
    simpa [triToNOF] using mkNOFInput_last_val ![t.1, t.2.1] t.2.2
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      have hc := congrArg Fin.val (congrFun h ⟨1, by decide⟩)
      have hw := congrArg Fin.val (congrFun h ⟨2, by decide⟩)
      exact ⟨Fin.ext (by simpa [NOF.view, h1] using hc),
        Fin.ext (by simpa [NOF.view, h2] using hw)⟩
    · rintro ⟨hc, hw⟩
      funext ⟨j, hj⟩
      fin_cases j
      · exact False.elim (hj rfl)
      · ext; simpa [NOF.view, h1] using congrArg Fin.val hc
      · ext; simpa [NOF.view, h2] using congrArg Fin.val hw
  · constructor
    · intro h
      have hr := congrArg Fin.val (congrFun h ⟨0, by decide⟩)
      have hw := congrArg Fin.val (congrFun h ⟨2, by decide⟩)
      exact ⟨Fin.ext (by simpa [NOF.view, h0] using hr),
        Fin.ext (by simpa [NOF.view, h2] using hw)⟩
    · rintro ⟨hr, hw⟩
      funext ⟨j, hj⟩
      fin_cases j
      · ext; simpa [NOF.view, h0] using congrArg Fin.val hr
      · exact False.elim (hj rfl)
      · ext; simpa [NOF.view, h2] using congrArg Fin.val hw
  · constructor
    · intro h
      have hr := congrArg Fin.val (congrFun h ⟨0, by decide⟩)
      have hc := congrArg Fin.val (congrFun h ⟨1, by decide⟩)
      exact ⟨Fin.ext (by simpa [NOF.view, h0] using hr),
        Fin.ext (by simpa [NOF.view, h1] using hc)⟩
    · rintro ⟨hr, hc⟩
      funext ⟨j, hj⟩
      fin_cases j
      · ext; simpa [NOF.view, h0] using congrArg Fin.val hr
      · ext; simpa [NOF.view, h1] using congrArg Fin.val hc
      · exact False.elim (hj rfl)

lemma barAlpha3Graph_nonempty {n N : ℕ} (G : SimpleGraph (TriVertex n N)) :
    {c : ℕ | ∃ T : Finset (Fin n × Fin n × Fin N),
      (∀ t ∈ T, IsTriangleIn G t) ∧ IsEdgeDisjointTriFamily T ∧
        IsGStarFree T ∧ T.card = c}.Nonempty := by
  refine ⟨0, ∅, fun _ h => False.elim (Finset.notMem_empty _ h),
    ⟨fun _ h => False.elim (Finset.notMem_empty _ h),
      fun _ h => False.elim (Finset.notMem_empty _ h),
      fun _ h => False.elim (Finset.notMem_empty _ h)⟩,
    fun _ _ _ ⟨_, hw⟩ _ _ => False.elim (Finset.notMem_empty _ hw), rfl⟩

lemma barAlpha3Graph_bddAbove {n N : ℕ} (G : SimpleGraph (TriVertex n N)) :
    BddAbove {c : ℕ | ∃ T : Finset (Fin n × Fin n × Fin N),
      (∀ t ∈ T, IsTriangleIn G t) ∧ IsEdgeDisjointTriFamily T ∧
        IsGStarFree T ∧ T.card = c} :=
  ⟨Fintype.card (Fin n × Fin n × Fin N), fun _ ⟨T, _, _, _, hc⟩ => hc ▸ T.card_le_univ⟩

lemma barAlpha3_bddAbove (n N : ℕ) :
    BddAbove {r : ℕ | ∃ G : SimpleGraph (TriVertex n N),
      G ≤ completeTripartite n N ∧ barAlpha3Graph G = r} := by
  refine ⟨Fintype.card (Fin n × Fin n × Fin N), ?_⟩
  rintro r ⟨G, -, rfl⟩
  exact csSup_le (barAlpha3Graph_nonempty G) (fun _ ⟨T, _, _, _, hc⟩ => hc ▸ T.card_le_univ)

/-- The tripartite graph parameter `ᾱ_3(n, N)` agrees with the `k = 3` hypergraph parameter
`ᾱ_3(n, N) = barAlphaK 2 n N`. -/
public theorem barAlpha3_eq_barAlphaK_two (n N : ℕ) :
    barAlpha3 n N = barAlphaK 2 n N := by
  classical
  rw [barAlphaK_eq_sSup_starFree]
  have hneG : {r : ℕ | ∃ G : SimpleGraph (TriVertex n N),
      G ≤ completeTripartite n N ∧ barAlpha3Graph G = r}.Nonempty :=
    ⟨barAlpha3Graph (completeTripartite n N), completeTripartite n N, le_rfl, rfl⟩
  have hneK : {c : ℕ | ∃ K : Finset (∀ i : Fin 3, NOFDomain 2 n N i),
      MeetsLineAtMostOnce K ∧
        NOF.IsCylinderIntersection (K : Set (∀ i : Fin 3, NOFDomain 2 n N i)) ∧
        K.card = c}.Nonempty :=
    ⟨0, ∅, fun _ h => False.elim (Finset.notMem_empty _ h),
      by simpa using (isCylinderIntersection_empty (X := NOFDomain 2 n N)), rfl⟩
  have hbddK : BddAbove {c : ℕ | ∃ K : Finset (∀ i : Fin 3, NOFDomain 2 n N i),
      MeetsLineAtMostOnce K ∧
        NOF.IsCylinderIntersection (K : Set (∀ i : Fin 3, NOFDomain 2 n N i)) ∧
        K.card = c} :=
    ⟨Fintype.card (∀ i : Fin 3, NOFDomain 2 n N i), fun _ ⟨K, _, _, hc⟩ => hc ▸ K.card_le_univ⟩
  apply le_antisymm
  · refine csSup_le hneG ?_
    rintro r ⟨G, _, rfl⟩
    refine csSup_le (barAlpha3Graph_nonempty G) ?_
    rintro c ⟨T, _, hdisj, hstar, rfl⟩
    let K : Finset (∀ i : Fin 3, NOFDomain 2 n N i) := T.map (triEquivNOF n N).toEmbedding
    have hline : MeetsLineAtMostOnce K := by
      intro u hu v hv i hview
      obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_map.mp hv
      have htri := view_triToNOF_iff t₁ t₂
      have heq : t₁ = t₂ := by
        fin_cases i
        · have ⟨hc, hw⟩ := htri.1.mp hview
          exact hdisj.2.2 t₁ ht₁ t₂ ht₂ hc hw
        · have ⟨hr, hw⟩ := htri.2.1.mp hview
          exact hdisj.2.1 t₁ ht₁ t₂ ht₂ hr hw
        · have ⟨hr, hc⟩ := htri.2.2.mp hview
          exact hdisj.1 t₁ ht₁ t₂ ht₂ hr hc
      exact congrArg (triEquivNOF n N) heq
    have hcyl : NOF.IsCylinderIntersection (K : Set (∀ i : Fin 3, NOFDomain 2 n N i)) := by
      rw [← no_extra_clique_iff_isCylinderIntersection]
      intro v hv
      set t := nofToTri v
      have hv_eq : v = triToNOF t := (triToNOF_nofToTri v).symm
      rw [hv_eq] at hv ⊢
      obtain ⟨u₀, hu₀K, h0⟩ := hv 0
      obtain ⟨u₁, hu₁K, h1⟩ := hv 1
      obtain ⟨u₂, hu₂K, h2⟩ := hv 2
      obtain ⟨t₀, ht₀, rfl⟩ := Finset.mem_map.mp hu₀K
      obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_map.mp hu₁K
      obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_map.mp hu₂K
      have ⟨hc0, hw0⟩ := (view_triToNOF_iff t₀ t).1.mp h0
      have ⟨hr1, hw1⟩ := (view_triToNOF_iff t₁ t).2.1.mp h1
      have ⟨hr2, hc2⟩ := (view_triToNOF_iff t₂ t).2.2.mp h2
      have ht_mem : t ∈ T := by
        rcases t with ⟨r, c, w⟩
        refine hstar r c w ⟨t₂.2.2, ?_⟩ ⟨t₀.1, ?_⟩ ⟨t₁.2.1, ?_⟩
        · rcases t₂ with ⟨r₂, c₂, w₂⟩; dsimp at hr2 hc2; subst hr2; subst hc2; exact ht₂
        · rcases t₀ with ⟨r₀, c₀, w₀⟩; dsimp at hc0 hw0; subst hc0; subst hw0; exact ht₀
        · rcases t₁ with ⟨r₁, c₁, w₁⟩; dsimp at hr1 hw1; subst hr1; subst hw1; exact ht₁
      exact Finset.mem_map.mpr ⟨t, ht_mem, rfl⟩
    exact le_csSup hbddK ⟨K, hline, hcyl, Finset.card_map _⟩
  · refine csSup_le hneK ?_
    rintro c ⟨K, hline, hcyl, rfl⟩
    let T : Finset (Fin n × Fin n × Fin N) := K.map (triEquivNOF n N).symm.toEmbedding
    have htri_in : ∀ t ∈ T, IsTriangleIn (completeTripartite n N) t := fun _ _ =>
      ⟨trivial, trivial, trivial⟩
    have hdisj : IsEdgeDisjointTriFamily T := by
      refine ⟨?_, ?_, ?_⟩
      · intro t₁ ht₁ t₂ ht₂ hr hc
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ht₁
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ht₂
        have hview : NOF.view (2 : Fin 3) u = NOF.view 2 v := by
          rw [← triToNOF_nofToTri u, ← triToNOF_nofToTri v]
          exact (view_triToNOF_iff _ _).2.2.mpr ⟨hr, hc⟩
        exact congrArg nofToTri (hline u hu v hv 2 hview)
      · intro t₁ ht₁ t₂ ht₂ hr hw
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ht₁
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ht₂
        have hview : NOF.view (1 : Fin 3) u = NOF.view 1 v := by
          rw [← triToNOF_nofToTri u, ← triToNOF_nofToTri v]
          exact (view_triToNOF_iff _ _).2.1.mpr ⟨hr, hw⟩
        exact congrArg nofToTri (hline u hu v hv 1 hview)
      · intro t₁ ht₁ t₂ ht₂ hc hw
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ht₁
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ht₂
        have hview : NOF.view (0 : Fin 3) u = NOF.view 0 v := by
          rw [← triToNOF_nofToTri u, ← triToNOF_nofToTri v]
          exact (view_triToNOF_iff _ _).1.mpr ⟨hc, hw⟩
        exact congrArg nofToTri (hline u hu v hv 0 hview)
    have hstar : IsGStarFree T := by
      intro r c w ⟨w', hw'⟩ ⟨r', hr'⟩ ⟨c', hc'⟩
      have hnoex := (no_extra_clique_iff_isCylinderIntersection K).mpr hcyl
      have hmemK : triToNOF (r, c, w) ∈ K := by
        refine hnoex (triToNOF (r, c, w)) fun i => ?_
        fin_cases i
        · obtain ⟨u, huK, hu⟩ := Finset.mem_map.mp hr'
          refine ⟨u, huK, ?_⟩
          rw [← triToNOF_nofToTri u]
          exact (view_triToNOF_iff _ _).1.mpr (by
            have := hu; dsimp [triEquivNOF] at this; rw [this]; exact ⟨rfl, rfl⟩)
        · obtain ⟨u, huK, hu⟩ := Finset.mem_map.mp hc'
          refine ⟨u, huK, ?_⟩
          rw [← triToNOF_nofToTri u]
          exact (view_triToNOF_iff _ _).2.1.mpr (by
            have := hu; dsimp [triEquivNOF] at this; rw [this]; exact ⟨rfl, rfl⟩)
        · obtain ⟨u, huK, hu⟩ := Finset.mem_map.mp hw'
          refine ⟨u, huK, ?_⟩
          rw [← triToNOF_nofToTri u]
          exact (view_triToNOF_iff _ _).2.2.mpr (by
            have := hu; dsimp [triEquivNOF] at this; rw [this]; exact ⟨rfl, rfl⟩)
      exact Finset.mem_map.mpr ⟨triToNOF (r, c, w), hmemK, nofToTri_triToNOF _⟩
    have hle1 : K.card ≤ barAlpha3Graph (completeTripartite n N) := by
      rw [← Finset.card_map (f := (triEquivNOF n N).symm.toEmbedding)]
      exact le_csSup (barAlpha3Graph_bddAbove _) ⟨T, htri_in, hdisj, hstar, rfl⟩
    exact hle1.trans (le_csSup (barAlpha3_bddAbove n N) ⟨completeTripartite n N, le_rfl, rfl⟩)

/-- Direct characterization of `barAlpha3` in terms of edge-disjoint `G`-star-free triangle
families in `K_{n,n,N}`. -/
public theorem barAlpha3_eq_sSup_triFamily (n N : ℕ) :
    barAlpha3 n N =
      sSup {c : ℕ | ∃ T : Finset (Fin n × Fin n × Fin N),
        IsEdgeDisjointTriFamily T ∧ IsGStarFree T ∧ T.card = c} := by
  have hneG : {r : ℕ | ∃ G : SimpleGraph (TriVertex n N),
      G ≤ completeTripartite n N ∧ barAlpha3Graph G = r}.Nonempty :=
    ⟨barAlpha3Graph (completeTripartite n N), completeTripartite n N, le_rfl, rfl⟩
  have hneT : {c : ℕ | ∃ T : Finset (Fin n × Fin n × Fin N),
      IsEdgeDisjointTriFamily T ∧ IsGStarFree T ∧ T.card = c}.Nonempty :=
    ⟨0, ∅, ⟨fun _ h => False.elim (Finset.notMem_empty _ h),
      fun _ h => False.elim (Finset.notMem_empty _ h),
      fun _ h => False.elim (Finset.notMem_empty _ h)⟩,
      fun _ _ _ ⟨_, hw⟩ _ _ => False.elim (Finset.notMem_empty _ hw), rfl⟩
  have hbddT : BddAbove {c : ℕ | ∃ T : Finset (Fin n × Fin n × Fin N),
      IsEdgeDisjointTriFamily T ∧ IsGStarFree T ∧ T.card = c} :=
    ⟨Fintype.card (Fin n × Fin n × Fin N), fun _ ⟨T, _, _, hc⟩ => hc ▸ T.card_le_univ⟩
  apply le_antisymm
  · refine csSup_le hneG ?_
    rintro r ⟨G, _, rfl⟩
    refine csSup_le (barAlpha3Graph_nonempty G) ?_
    rintro c ⟨T, _, hdisj, hstar, rfl⟩
    exact le_csSup hbddT ⟨T, hdisj, hstar, rfl⟩
  · refine csSup_le hneT ?_
    rintro c ⟨T, hdisj, hstar, rfl⟩
    have hle1 : T.card ≤ barAlpha3Graph (completeTripartite n N) :=
      le_csSup (barAlpha3Graph_bddAbove _)
        ⟨T, fun _ _ => ⟨trivial, trivial, trivial⟩, hdisj, hstar, rfl⟩
    exact hle1.trans (le_csSup (barAlpha3_bddAbove n N) ⟨completeTripartite n N, le_rfl, rfl⟩)

/-- Theorem 14 (Part 1): For all `n ≤ N`, `α_3(n, N) ≤ ᾱ_3(n, N)`. -/
public theorem theorem14_le {n N : ℕ} (hnN : n ≤ N) :
    alphaMax 2 n N ≤ barAlpha3 n N := by
  rw [barAlpha3_eq_barAlphaK_two]
  exact theorem15_le (by decide) hnN

/-- Theorem 14 (Part 2): For all `n ≥ 1` and `N ≥ 2n - 1`, `α_3(n, N) = ᾱ_3(n, N)`. -/
public theorem theorem14_eq {n N : ℕ} (hn : 1 ≤ n) (hN : 2 * n - 1 ≤ N) :
    alphaMax 2 n N = barAlpha3 n N := by
  rw [barAlpha3_eq_barAlphaK_two]
  exact theorem15_eq (by decide) (by omega)


end Papers.lipics_itcs_2019_54

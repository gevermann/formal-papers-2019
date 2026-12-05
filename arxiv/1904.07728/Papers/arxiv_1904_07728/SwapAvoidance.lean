module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan Anh Pham, "On restricted colorings of
   $(d,s)$-edge colorable graphs", arXiv:1904.07728v2 (2019-05-25),
   https://arxiv.org/abs/1904.07728. Original paper copyright (c) 2019 Lan Anh Pham, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_1904_07728.CycleSwaps
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Swap-Based List Avoidance from Permuted Conditions

Formalization of Lemma 2.2 from Lan Anh Pham, *"On restricted colorings of $(d,s)$-edge colorable
graphs"*, `arXiv:1904.07728v2` (2019-05-25; Section 2, lines 409–486), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1904_07728.exists_swapDisjointCycles_avoidsList` and
  `Papers.arxiv_1904_07728.lemma2`: iterative greedy construction of a family $P$ of pairwise
  edge-disjoint allowed $2$-colored $4$-cycles covering every conflict edge of $h' = h \circ \rho$,
  yielding a list-avoiding proper $d$-edge coloring `swapDisjointCycles (h.compRight ρ) P`.
* `Papers.arxiv_1904_07728.lemma2_of_literal`: direct corollary from
  `SatisfiesPermutedConditionsLiteral` via `.toSatisfiesPermutedConditions`.

## Source correspondence

* Section 2 (`main.tex`, lines 409–486): Lemma 2.2.

## Formalization notes

Two proof-level adjustments relative to the literal inequality `(2)` in Lemma 2.2
($s - \tau s - 9\gamma s - 3\varepsilon s - (20\gamma / \varepsilon)d - 3 > 0$) are incorporated:
1. Lemma 2.1 yields `SatisfiesPermutedConditions` (`(1 - \tau)s - 1 < |\mathcal{A}(e)|`),
   reflecting the total of $s - 1$ $2$-colored $4$-cycles per edge.
2. On general non-bipartite graphs, an opposite edge $zt$ of a $2$-colored $4$-cycle containing
   $e = uv$ can lie in up to $2$ $2$-colored $4$-cycles containing $e$ (e.g. on $K_4$), and
   non-integer $\varepsilon s$ gives $< \varepsilon s + 2$ used edges before cancellation; since
   the uncovered conflict edge $e \notin \bigcup P$ occupies one conflict slot at $u$, at $v$, and
   in $M_{h(e)} \cap W_6(e)$, the $-2$ from $e \notin \bigcup P$ cancels $+2$, yielding
   $< 2\gamma s + \varepsilon s$ used edges and total eliminated choices
   $< (20\gamma / \varepsilon)d + 12\gamma s + 4\varepsilon s - 4 < (1 - \tau)s - 1$ whenever
   $s - \tau s - 12\gamma s - 4\varepsilon s - (20\gamma / \varepsilon)d > 0$ (which still holds
   for all $s \ge 11$ under the Theorem 1.1 parameters).
-/

public section

namespace Papers.arxiv_1904_07728

open SimpleGraph

section SwapAvoidance

/-! ### 1. Distance, Neighborhood, and 4-Cycle Geometry -/

private lemma edist_le_one_of_mem_edge {V : Type*} {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ G.edgeSet) {a b : V} (ha : a ∈ e) (hb : b ∈ e) : G.edist a b ≤ 1 := by
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : G.Adj x y := by simpa using he
    simp only [Sym2.mem_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp
    · exact (SimpleGraph.edist_eq_one_iff_adj.mpr hxy).le
    · exact (SimpleGraph.edist_eq_one_iff_adj.mpr hxy.symm).le
    · simp

private lemma edist_le_one_of_mem_twoColoredFourCycle {V K : Type*} {G : SimpleGraph V}
    {φ : G.EdgeLabeling K} {e : G.edgeSet} {C : Set (Sym2 V)}
    (hC : C ∈ twoColoredFourCyclesContaining G φ e) {e' : Sym2 V} (he' : e' ∈ C)
    {w : V} (hw : w ∈ e') : ∃ x ∈ (e : Sym2 V), G.edist x w ≤ 1 := by
  obtain ⟨hC_cyc, hC_mem⟩ := mem_twoColoredFourCyclesContaining_iff.mp hC
  obtain ⟨e_val, he⟩ := e
  induction e_val using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := by simpa using he
    rcases hC_cyc.exists_rooted_of_mem huv hC_mem with
      ⟨z, t, -, -, -, -, -, -, hvz, -, htu, rfl, -, -, -⟩
    rcases he' with rfl | rfl | rfl | rfl
    · rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact ⟨w, Sym2.mem_mk_left _ _, by simp⟩
      · exact ⟨w, Sym2.mem_mk_right _ _, by simp⟩
    · rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact ⟨w, Sym2.mem_mk_right _ _, by simp⟩
      · exact ⟨v, Sym2.mem_mk_right _ _, (SimpleGraph.edist_eq_one_iff_adj.mpr hvz).le⟩
    · rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact ⟨v, Sym2.mem_mk_right _ _, (SimpleGraph.edist_eq_one_iff_adj.mpr hvz).le⟩
      · exact ⟨u, Sym2.mem_mk_left _ _, (SimpleGraph.edist_eq_one_iff_adj.mpr htu.symm).le⟩
    · rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact ⟨u, Sym2.mem_mk_left _ _, (SimpleGraph.edist_eq_one_iff_adj.mpr htu.symm).le⟩
      · exact ⟨w, Sym2.mem_mk_left _ _, by simp⟩

private lemma mem_edgeSet_edgeNeighborhood_six_of_mem_five {V K : Type*} {G : SimpleGraph V}
    {φ : G.EdgeLabeling K} {e₀ eC : G.edgeSet} {C : Set (Sym2 V)}
    (hC : C ∈ twoColoredFourCyclesContaining G φ eC) {f : Sym2 V} (hfC : f ∈ C)
    (hfW : f ∈ (edgeNeighborhood G 5 e₀).edgeSet) :
    (eC : Sym2 V) ∈ (edgeNeighborhood G 6 e₀).edgeSet := by
  have hf_dist : edgeEdist G (e₀ : Sym2 V) f ≤ 5 :=
    ((mem_edgeSet_edgeNeighborhood_iff G).mp hfW).2
  obtain ⟨a, ha, w, hw, haw⟩ := (edgeEdist_le_iff G).mp hf_dist
  obtain ⟨x, hx, hxw⟩ := edist_le_one_of_mem_twoColoredFourCycle hC hfC hw
  have hwx : G.edist w x ≤ 1 := by rwa [SimpleGraph.edist_comm]
  have hax : G.edist a x ≤ 6 := calc
    G.edist a x ≤ G.edist a w + G.edist w x := SimpleGraph.edist_triangle
    _ ≤ 5 + 1 := add_le_add haw hwx
    _ = 6 := by decide
  rw [mem_edgeSet_edgeNeighborhood_iff]
  exact ⟨eC.2, (edgeEdist_le_iff G).mpr ⟨a, ha, x, hx, hax⟩⟩

private lemma mem_edgeSet_edgeNeighborhood_six_of_mem_one {V K : Type*} {G : SimpleGraph V}
    {φ : G.EdgeLabeling K} {e₀ eC : G.edgeSet} {C : Set (Sym2 V)}
    (hC : C ∈ twoColoredFourCyclesContaining G φ eC) {f : Sym2 V} (hfC : f ∈ C)
    (hfW : f ∈ (edgeNeighborhood G 1 e₀).edgeSet) :
    (eC : Sym2 V) ∈ (edgeNeighborhood G 6 e₀).edgeSet := by
  apply mem_edgeSet_edgeNeighborhood_six_of_mem_five hC hfC
  rw [mem_edgeSet_edgeNeighborhood_iff] at hfW ⊢
  exact ⟨hfW.1, hfW.2.trans (by decide)⟩

private lemma mem_edgeSet_edgeNeighborhood_five_of_incident_verts_four {V : Type*}
    {G : SimpleGraph V} {e₀ : G.edgeSet} {w : V} (hw : w ∈ (edgeNeighborhood G 4 e₀).verts)
    {f : G.edgeSet} (hwf : w ∈ (f : Sym2 V)) :
    (f : Sym2 V) ∈ (edgeNeighborhood G 5 e₀).edgeSet := by
  obtain ⟨e', he', hed, hwe'⟩ := (mem_edgeNeighborhood_verts_iff G).mp hw
  obtain ⟨a, ha, b, hb, hab⟩ := (edgeEdist_le_iff G).mp hed
  have hbw : G.edist b w ≤ 1 := edist_le_one_of_mem_edge he' hb hwe'
  have haw : G.edist a w ≤ 5 := calc
    G.edist a w ≤ G.edist a b + G.edist b w := SimpleGraph.edist_triangle
    _ ≤ 4 + 1 := add_le_add hab hbw
    _ = 5 := by decide
  rw [mem_edgeSet_edgeNeighborhood_iff]
  exact ⟨f.2, (edgeEdist_le_iff G).mpr ⟨a, ha, w, hwf, haw⟩⟩

private lemma edgeNeighborhood_one_subset_four_of_share {V : Type*} {G : SimpleGraph V}
    {d : ℕ} {h : G.EdgeLabeling (Fin d)} {ρ : Equiv.Perm (Fin d)} {C : Set (Sym2 V)}
    {eLast e : G.edgeSet} (hC : C ∈ twoColoredFourCyclesContaining G (h.compRight ρ) eLast)
    {f₀ : G.edgeSet} (hf₀C : (f₀ : Sym2 V) ∈ C) (hf₀_ne : h f₀ ≠ h eLast)
    (hf₀_W1 : (f₀ : Sym2 V) ∈ (edgeNeighborhood G 1 e).edgeSet) :
    (edgeNeighborhood G 1 e).edgeSet ⊆ (edgeNeighborhood G 4 eLast).edgeSet := by
  have hy_ex : ∃ y : V, y ∈ (eLast : Sym2 V) ∧ y ∈ (f₀ : Sym2 V) := by
    have hC' := mem_twoColoredFourCyclesContaining_iff.mp hC
    obtain ⟨eLast_val, heLast⟩ := eLast
    induction eLast_val using Sym2.ind with
    | _ u' v' =>
      have hu'v' : G.Adj u' v' := by simpa using heLast
      rcases hC'.1.exists_rooted_of_mem hu'v' hC'.2 with
        ⟨z, t, -, -, -, -, -, -, -, hzt, -, rfl, hc1, -, -⟩
      rcases hf₀C with hEq | hEq | hEq | hEq
      · exact False.elim (hf₀_ne (congrArg h (Subtype.ext hEq)))
      · exact ⟨v', Sym2.mem_mk_right _ _, by rw [hEq]; exact Sym2.mem_mk_left _ _⟩
      · exfalso; apply hf₀_ne; apply ρ.injective
        have hf_eq : f₀ = ⟨s(z, t), hzt⟩ := Subtype.ext hEq
        change (h.compRight ρ) f₀ = (h.compRight ρ) ⟨s(u', v'), hu'v'⟩
        rw [hf_eq, ← EdgeLabeling.get_eq (h.compRight ρ) z t hzt,
          ← EdgeLabeling.get_eq (h.compRight ρ) u' v' hu'v', hc1]
      · exact ⟨u', Sym2.mem_mk_left _ _, by rw [hEq]; exact Sym2.mem_mk_right _ _⟩
  obtain ⟨y, hy_last, hy_f₀⟩ := hy_ex
  have hf₀_dist : edgeEdist G (e : Sym2 V) (f₀ : Sym2 V) ≤ 1 :=
    ((mem_edgeSet_edgeNeighborhood_iff G).mp hf₀_W1).2
  obtain ⟨a₁, ha₁, b₁, hb₁, ha₁b₁⟩ := (edgeEdist_le_iff G).mp hf₀_dist
  have hyb₁ : G.edist y b₁ ≤ 1 := edist_le_one_of_mem_edge f₀.2 hy_f₀ hb₁
  have hb₁a₁ : G.edist b₁ a₁ ≤ 1 := by rwa [SimpleGraph.edist_comm]
  intro g hg
  obtain ⟨hg_edge, hg_dist⟩ := (mem_edgeSet_edgeNeighborhood_iff G).mp hg
  obtain ⟨a₂, ha₂, b₂, hb₂, ha₂b₂⟩ := (edgeEdist_le_iff G).mp hg_dist
  have ha₁a₂ : G.edist a₁ a₂ ≤ 1 := edist_le_one_of_mem_edge e.2 ha₁ ha₂
  have ha₁b₂ : G.edist a₁ b₂ ≤ 2 :=
    (SimpleGraph.edist_triangle.trans (add_le_add ha₁a₂ ha₂b₂)).trans_eq (by decide)
  have hb₁b₂ : G.edist b₁ b₂ ≤ 3 :=
    (SimpleGraph.edist_triangle.trans (add_le_add hb₁a₁ ha₁b₂)).trans_eq (by decide)
  have hyb₂ : G.edist y b₂ ≤ 4 :=
    (SimpleGraph.edist_triangle.trans (add_le_add hyb₁ hb₁b₂)).trans_eq (by decide)
  rw [mem_edgeSet_edgeNeighborhood_iff]
  exact ⟨hg_edge, (edgeEdist_le_iff G).mpr ⟨y, hy_last, b₂, hb₂, hyb₂⟩⟩

private lemma ncard_edgeSet_subset_pair_le_two {V : Type*} [Finite V] {G : SimpleGraph V}
    {S : Set G.edgeSet} (p q : Sym2 V)
    (hS : ∀ f ∈ S, (f : Sym2 V) = p ∨ (f : Sym2 V) = q) : S.ncard ≤ 2 := by
  have hle : S.ncard ≤ ({p, q} : Set (Sym2 V)).ncard :=
    Set.ncard_le_ncard_of_injOn Subtype.val (fun f hf ↦ by simpa using hS f hf)
      (fun _ _ _ _ hEq ↦ Subtype.ext hEq) (Set.toFinite _)
  exact hle.trans ((Set.ncard_insert_le p {q}).trans (by simp))

private lemma ncard_fourCycle_incident_le_two {V K : Type*} [Finite V] {G : SimpleGraph V}
    {φ : G.EdgeLabeling K} {C : Set (Sym2 V)} (hC : IsTwoColoredFourCycle G φ C) (w : V) :
    ({f : G.edgeSet | w ∈ (f : Sym2 V) ∧ (f : Sym2 V) ∈ C}).ncard ≤ 2 := by
  rcases isTwoColoredFourCycle_iff.mp hC with
    ⟨u, v, z, t, huv_ne, huz_ne, hut_ne, hvz_ne, hvt_ne, hzt_ne, -, -, -, -, rfl, -, -, -⟩
  have hnot : ∀ {a b : V}, w ≠ a → w ≠ b → w ∉ s(a, b) := fun ha hb h ↦
    (Sym2.mem_iff.mp h).elim ha hb
  by_cases hwu : w = u
  · refine ncard_edgeSet_subset_pair_le_two s(u, v) s(t, u) fun f ⟨hwf, hfC⟩ ↦ ?_
    rcases hfC with h | h | h | h
    · exact Or.inl h
    · exact absurd (h ▸ hwf) (hnot (hwu.symm ▸ huv_ne) (hwu.symm ▸ huz_ne))
    · exact absurd (h ▸ hwf) (hnot (hwu.symm ▸ huz_ne) (hwu.symm ▸ hut_ne))
    · exact Or.inr h
  · by_cases hwv : w = v
    · refine ncard_edgeSet_subset_pair_le_two s(u, v) s(v, z) fun f ⟨hwf, hfC⟩ ↦ ?_
      rcases hfC with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (h ▸ hwf) (hnot (hwv.symm ▸ hvz_ne) (hwv.symm ▸ hvt_ne))
      · exact absurd (h ▸ hwf) (hnot (hwv.symm ▸ hvt_ne) (hwv.symm ▸ huv_ne.symm))
    · by_cases hwz : w = z
      · refine ncard_edgeSet_subset_pair_le_two s(v, z) s(z, t) fun f ⟨hwf, hfC⟩ ↦ ?_
        rcases hfC with h | h | h | h
        · exact absurd (h ▸ hwf) (hnot (hwz.symm ▸ huz_ne.symm) (hwz.symm ▸ hvz_ne.symm))
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd (h ▸ hwf) (hnot (hwz.symm ▸ hzt_ne) (hwz.symm ▸ huz_ne.symm))
      · by_cases hwt : w = t
        · refine ncard_edgeSet_subset_pair_le_two s(z, t) s(t, u) fun f ⟨hwf, hfC⟩ ↦ ?_
          rcases hfC with h | h | h | h
          · exact absurd (h ▸ hwf) (hnot (hwt.symm ▸ hut_ne.symm) (hwt.symm ▸ hvt_ne.symm))
          · exact absurd (h ▸ hwf) (hnot (hwt.symm ▸ hvt_ne.symm) (hwt.symm ▸ hzt_ne.symm))
          · exact Or.inl h
          · exact Or.inr h
        · have hemp : {f : G.edgeSet | w ∈ (f : Sym2 V) ∧
              (f : Sym2 V) ∈ ({s(u, v), s(v, z), s(z, t), s(t, u)} : Set (Sym2 V))} = ∅ :=
            Set.eq_empty_of_forall_notMem fun f ⟨hwf, hfC⟩ ↦ by
              rcases hfC with h | h | h | h
              · exact hnot hwu hwv (h ▸ hwf)
              · exact hnot hwv hwz (h ▸ hwf)
              · exact hnot hwz hwt (h ▸ hwf)
              · exact hnot hwt hwu (h ▸ hwf)
          rw [hemp, Set.ncard_empty]; exact Nat.zero_le 2

private lemma ncard_fourCycle_color_eq_le_two {V : Type*} [Finite V] {G : SimpleGraph V}
    {d : ℕ} {h : G.EdgeLabeling (Fin d)} {ρ : Equiv.Perm (Fin d)} {C : Set (Sym2 V)}
    (hC : IsTwoColoredFourCycle G (h.compRight ρ) C) (c : Fin d) :
    ({f : G.edgeSet | h f = c ∧ (f : Sym2 V) ∈ C}).ncard ≤ 2 := by
  rcases isTwoColoredFourCycle_iff.mp hC with
    ⟨u, v, z, t, -, -, -, -, -, -, huv, hvz, hzt, htu, rfl, hc1, hc2, hne⟩
  have h1 : h ⟨s(u, v), huv⟩ = h ⟨s(z, t), hzt⟩ :=
    ρ.injective (by simpa [EdgeLabeling.get_eq] using hc1)
  have h2 : h ⟨s(v, z), hvz⟩ = h ⟨s(t, u), htu⟩ :=
    ρ.injective (by simpa [EdgeLabeling.get_eq] using hc2)
  have hne_h : h ⟨s(u, v), huv⟩ ≠ h ⟨s(v, z), hvz⟩ := fun heq ↦ hne (by
    have hEq' : (h.compRight ρ) ⟨s(u, v), huv⟩ = (h.compRight ρ) ⟨s(v, z), hvz⟩ := by
      simp [heq]
    simpa [EdgeLabeling.get_eq] using hEq')
  by_cases hc_a : c = h ⟨s(u, v), huv⟩
  · subst hc_a; refine ncard_edgeSet_subset_pair_le_two s(u, v) s(z, t) fun f ⟨hfc, hfC⟩ ↦ ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hfC
    rcases hfC with hEq | hEq | hEq | hEq
    · exact Or.inl hEq
    · exfalso; apply hne_h; rw [← hfc]; exact congrArg h (Subtype.ext hEq)
    · exact Or.inr hEq
    · exfalso; apply hne_h; rw [← hfc, h2]; exact congrArg h (Subtype.ext hEq)
  · by_cases hc_b : c = h ⟨s(v, z), hvz⟩
    · subst hc_b; refine ncard_edgeSet_subset_pair_le_two s(v, z) s(t, u) fun f ⟨hfc, hfC⟩ ↦ ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hfC
      rcases hfC with hEq | hEq | hEq | hEq
      · exfalso; apply hne_h; rw [← hfc]; exact (congrArg h (Subtype.ext hEq)).symm
      · exact Or.inl hEq
      · exfalso; apply hne_h; rw [h1, ← hfc]; exact (congrArg h (Subtype.ext hEq)).symm
      · exact Or.inr hEq
    · suffices hemp : {f : G.edgeSet | h f = c ∧
          (f : Sym2 V) ∈ ({s(u, v), s(v, z), s(z, t), s(t, u)} : Set (Sym2 V))} = ∅ by
        rw [hemp, Set.ncard_empty]; exact Nat.zero_le 2
      refine Set.eq_empty_of_forall_notMem fun f ⟨hfc, hfC⟩ ↦ ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hfC
      rcases hfC with hEq | hEq | hEq | hEq
      · exact hc_a (hfc.symm.trans (congrArg h (Subtype.ext hEq)))
      · exact hc_b (hfc.symm.trans (congrArg h (Subtype.ext hEq)))
      · exact hc_a (hfc.symm.trans ((congrArg h (Subtype.ext hEq)).trans h1.symm))
      · exact hc_b (hfc.symm.trans ((congrArg h (Subtype.ext hEq)).trans h2.symm))

private lemma ncard_allowedCyclesContaining_opposite_le_two {V : Type*} [Finite V]
    {G : SimpleGraph V} {d : ℕ} {h : G.EdgeLabeling (Fin d)} {ρ : Equiv.Perm (Fin d)}
    {L : G.edgeSet → Finset (Fin d)} (hprop : G.IsProperEdgeColoring (h.compRight ρ))
    {e f : G.edgeSet} (hf_ne : (f : Sym2 V) ≠ (e : Sym2 V)) (hf_col : h f = h e) :
    ({C ∈ allowedCyclesContaining G L (h.compRight ρ) e | (f : Sym2 V) ∈ C}).ncard ≤ 2 := by
  classical
  let h' := h.compRight ρ
  obtain ⟨e_val, he⟩ := e
  induction e_val using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := by simpa using he
    let e₀ : G.edgeSet := ⟨s(u, v), huv⟩
    change ({C ∈ allowedCyclesContaining G L h' e₀ | (f : Sym2 V) ∈ C}).ncard ≤ 2
    have hcol' : h' f = h' e₀ := congrArg ρ hf_col
    have hprop_z : ∀ C ∈ allowedCyclesContaining G L h' e₀, (f : Sym2 V) ∈ C →
        ∃ z : V, z ∈ (f : Sym2 V) ∧ z ≠ u ∧ s(v, z) ∈ C := by
      intro C hC hfC
      have hC_two := mem_twoColoredFourCyclesContaining_iff.mp
        (allowedCyclesContaining_subset_twoColoredFourCyclesContaining G L h' e₀ hC)
      rcases hC_two.1.exists_rooted_of_mem huv hC_two.2 with
        ⟨z, t, -, huz, -, -, -, -, hvz, _, htu, rfl, -, hc2, hne⟩
      rcases hfC with hEq | hEq | hEq | hEq
      · exact False.elim (hf_ne hEq)
      · exfalso; apply hne
        have hEqf : f = ⟨s(v, z), hvz⟩ := Subtype.ext hEq
        rw [EdgeLabeling.get_eq h' u v huv, EdgeLabeling.get_eq h' v z hvz, ← hEqf]
        exact hcol'.symm
      · exact ⟨z, hEq ▸ Sym2.mem_mk_left _ _, huz.symm, Or.inr (Or.inl rfl)⟩
      · exfalso; apply hne
        have hEqf : f = ⟨s(t, u), htu⟩ := Subtype.ext hEq
        rw [EdgeLabeling.get_eq h' u v huv, hc2, EdgeLabeling.get_eq h' t u htu, ← hEqf]
        exact hcol'.symm
    let pickZ : Set (Sym2 V) → V := fun C ↦
      if hCS : C ∈ allowedCyclesContaining G L h' e₀ ∧ (f : Sym2 V) ∈ C then
        Classical.choose (hprop_z C hCS.1 hCS.2)
      else u
    have hmaps : ∀ C ∈ ({C ∈ allowedCyclesContaining G L h' e₀ | (f : Sym2 V) ∈ C}),
        pickZ C ∈ {w : V | w ∈ (f : Sym2 V)} := by
      intro C hCS
      simp only [Set.mem_ofPred_eq] at hCS
      dsimp [pickZ]; split_ifs
      exact (Classical.choose_spec (hprop_z C hCS.1 hCS.2)).1
    have hinj : Set.InjOn pickZ
        {C ∈ allowedCyclesContaining G L h' e₀ | (f : Sym2 V) ∈ C} := by
      intro C₁ hC₁ C₂ hC₂ hEqZ
      simp only [Set.mem_ofPred_eq] at hC₁ hC₂
      dsimp [pickZ] at hEqZ
      split_ifs at hEqZ
      set z₁ := Classical.choose (hprop_z C₁ hC₁.1 hC₁.2)
      have hz₁ := Classical.choose_spec (hprop_z C₁ hC₁.1 hC₁.2)
      have hz₂ := Classical.choose_spec (hprop_z C₂ hC₂.1 hC₂.2)
      have hC₁_two := allowedCyclesContaining_subset_twoColoredFourCyclesContaining G L h' e₀ hC₁.1
      have hC₂_two := allowedCyclesContaining_subset_twoColoredFourCyclesContaining G L h' e₀ hC₂.1
      have hne_edge : s(v, z₁) ≠ (e₀ : Sym2 V) := by
        intro heq
        have hmem : u ∈ s(v, z₁) := heq ▸ Sym2.mem_mk_left _ _
        rcases Sym2.mem_iff.mp hmem with hvu | hzu
        · exact huv.ne hvu
        · exact hz₁.2.1 hzu.symm
      exact eq_of_mem_twoColoredFourCyclesContaining_of_incident hprop hne_edge
        (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _) hC₁_two hC₂_two hz₁.2.2
        (hEqZ ▸ hz₂.2.2)
    refine (Set.ncard_le_ncard_of_injOn pickZ hmaps hinj (Set.toFinite _)).trans ?_
    obtain ⟨f_val, _⟩ := f
    induction f_val using Sym2.ind with
    | _ a b =>
      rw [show {w : V | w ∈ s(a, b)} = ({a, b} : Set V) by ext w; simp [Sym2.mem_iff]]
      exact (Set.ncard_insert_le a {b}).trans (by simp)

/-! ### 2. Inductive Cycle-List Invariant and Splitting Helpers -/

private def usedEdges {V : Type*} {G : SimpleGraph V}
    (P_list : List (Set (Sym2 V) × G.edgeSet)) : Set (Sym2 V) :=
  {f | ∃ p ∈ P_list, f ∈ p.1}

private lemma mem_usedEdges_append {V : Type*} {G : SimpleGraph V}
    {P₁ P₂ : List (Set (Sym2 V) × G.edgeSet)} {f : Sym2 V} :
    f ∈ usedEdges (P₁ ++ P₂) ↔ f ∈ usedEdges P₁ ∨ f ∈ usedEdges P₂ := by
  simp only [usedEdges, Set.mem_ofPred_eq, List.mem_append]
  exact ⟨fun ⟨p, h, hp⟩ ↦ h.elim (fun h1 ↦ Or.inl ⟨p, h1, hp⟩) (fun h2 ↦ Or.inr ⟨p, h2, hp⟩),
    fun h ↦ h.elim (fun ⟨p, h1, hp⟩ ↦ ⟨p, Or.inl h1, hp⟩)
      (fun ⟨p, h2, hp⟩ ↦ ⟨p, Or.inr h2, hp⟩)⟩

private lemma mem_usedEdges_cons {V : Type*} {G : SimpleGraph V}
    {p : Set (Sym2 V) × G.edgeSet} {P₀ : List (Set (Sym2 V) × G.edgeSet)} {f : Sym2 V} :
    f ∈ usedEdges (p :: P₀) ↔ f ∈ p.1 ∨ f ∈ usedEdges P₀ := by
  simp [usedEdges]

private def usedIncidentEdges {V : Type*} (G : SimpleGraph V)
    (P_list : List (Set (Sym2 V) × G.edgeSet)) (w : V) : Set G.edgeSet :=
  {f : G.edgeSet | w ∈ (f : Sym2 V) ∧ (f : Sym2 V) ∈ usedEdges P_list}

private def usedMatchingInW {V : Type*} (G : SimpleGraph V)
    (P_list : List (Set (Sym2 V) × G.edgeSet)) {d : ℕ} (h : G.EdgeLabeling (Fin d))
    (t : ℕ) (e₀ : G.edgeSet) (c : Fin d) : Set G.edgeSet :=
  {f : G.edgeSet | (f : Sym2 V) ∈ standardMatching h c ∩ (edgeNeighborhood G t e₀).edgeSet ∧
    (f : Sym2 V) ∈ usedEdges P_list}

private def ValidStep {V : Type*} (G : SimpleGraph V) {d : ℕ} (s : ℕ)
    (h : G.EdgeLabeling (Fin d)) (L : G.edgeSet → Finset (Fin d))
    (h' : G.EdgeLabeling (Fin d)) (ε : ℝ)
    (P₀ : List (Set (Sym2 V) × G.edgeSet)) (C : Set (Sym2 V)) (e : G.edgeSet) : Prop :=
  IsAllowedCycle G L h' C ∧
    (e : Sym2 V) ∈ C ∧
    IsConflictEdge L h' e ∧
    (e : Sym2 V) ∉ usedEdges P₀ ∧
    (∀ w : V, (∃ f ∈ C, w ∈ f) → w ∉ (e : Sym2 V) →
      ((usedIncidentEdges G P₀ w).ncard : ℝ) < ε * s) ∧
    (∀ f : G.edgeSet, (f : Sym2 V) ∈ C → h f ≠ h e →
      ((usedMatchingInW G P₀ h 4 e (h f)).ncard : ℝ) < ε * s) ∧
    (∀ f : G.edgeSet, (f : Sym2 V) ∈ C → (f : Sym2 V) ≠ (e : Sym2 V) →
      ¬ IsConflictEdge L h' f ∧ (f : Sym2 V) ∉ usedEdges P₀)

private def ValidList {V : Type*} (G : SimpleGraph V) {d : ℕ} (s : ℕ)
    (h : G.EdgeLabeling (Fin d)) (L : G.edgeSet → Finset (Fin d))
    (h' : G.EdgeLabeling (Fin d)) (ε : ℝ) :
    List (Set (Sym2 V) × G.edgeSet) → Prop
  | [] => True
  | (C, e) :: P₀ => ValidList G s h L h' ε P₀ ∧ ValidStep G s h L h' ε P₀ C e

private lemma validList_mem_valid {V : Type*} {G : SimpleGraph V} {d s : ℕ}
    {h : G.EdgeLabeling (Fin d)} {L : G.edgeSet → Finset (Fin d)}
    {h' : G.EdgeLabeling (Fin d)} {ε : ℝ} :
    ∀ {P_list : List (Set (Sym2 V) × G.edgeSet)}, ValidList G s h L h' ε P_list →
      ∀ p ∈ P_list, IsAllowedCycle G L h' p.1 ∧ (p.2 : Sym2 V) ∈ p.1 ∧ IsConflictEdge L h' p.2
  | [], _, _, hp => by simp at hp
  | (_, _) :: _, hP, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp₀
    · exact ⟨hP.2.1, hP.2.2.1, hP.2.2.2.1⟩
    · exact validList_mem_valid hP.1 p hp₀

private lemma validStep_disjoint_mem {V : Type*} {G : SimpleGraph V} {d s : ℕ}
    {h : G.EdgeLabeling (Fin d)} {L : G.edgeSet → Finset (Fin d)}
    {h' : G.EdgeLabeling (Fin d)} {ε : ℝ} {P₀ : List (Set (Sym2 V) × G.edgeSet)}
    {C : Set (Sym2 V)} {e : G.edgeSet} (hstep : ValidStep G s h L h' ε P₀ C e)
    {C' : Set (Sym2 V)} {e' : G.edgeSet} (hmem : (C', e') ∈ P₀) : Disjoint C C' := by
  rw [Set.disjoint_left]
  intro x hxC hxC'
  have hx_edge : x ∈ G.edgeSet := (isAllowedCycle_iff.mp hstep.1).1.subset_edgeSet hxC
  have hx_used : x ∈ usedEdges P₀ := ⟨(C', e'), hmem, hxC'⟩
  by_cases hxe : x = (e : Sym2 V)
  · exact hstep.2.2.2.1 (hxe ▸ hx_used)
  · exact (hstep.2.2.2.2.2.2 ⟨x, hx_edge⟩ hxC hxe).2 hx_used

private lemma validList_pairwise_disjoint {V : Type*} {G : SimpleGraph V} {d s : ℕ}
    {h : G.EdgeLabeling (Fin d)} {L : G.edgeSet → Finset (Fin d)}
    {h' : G.EdgeLabeling (Fin d)} {ε : ℝ} :
    ∀ {P_list : List (Set (Sym2 V) × G.edgeSet)}, ValidList G s h L h' ε P_list →
      (P_list.map Prod.fst).Pairwise Disjoint
  | [], _ => List.Pairwise.nil
  | (_, _) :: _, hP => by
    refine List.pairwise_cons.mpr ⟨?_, validList_pairwise_disjoint hP.1⟩
    intro C' hC'
    rcases List.mem_map.mp hC' with ⟨⟨C', e'⟩, hmem, rfl⟩
    exact validStep_disjoint_mem hP.2 hmem

private lemma validList_nodup_snd {V : Type*} {G : SimpleGraph V} {d s : ℕ}
    {h : G.EdgeLabeling (Fin d)} {L : G.edgeSet → Finset (Fin d)}
    {h' : G.EdgeLabeling (Fin d)} {ε : ℝ} :
    ∀ {P_list : List (Set (Sym2 V) × G.edgeSet)}, ValidList G s h L h' ε P_list →
      (P_list.map Prod.snd).Nodup
  | [], _ => List.nodup_nil
  | (_, _) :: _, hP => by
    refine List.nodup_cons.mpr ⟨?_, validList_nodup_snd hP.1⟩
    intro he_mem
    rcases List.mem_map.mp he_mem with ⟨⟨C', e'⟩, hmem, rfl⟩
    rcases hP.2 with ⟨_, _, _, heUnused, _⟩
    exact heUnused ⟨(C', e'), hmem, (validList_mem_valid hP.1 (C', e') hmem).2.1⟩

private lemma exists_first_split {α : Type*} (Q : α → Prop) :
    ∀ l : List α, (∃ x ∈ l, Q x) →
      ∃ pref x suff, l = pref ++ x :: suff ∧ (∀ y ∈ pref, ¬ Q y) ∧ Q x
  | [], ⟨_, h, _⟩ => by simp at h
  | a :: t, hex => by
    classical
    by_cases hQa : Q a
    · exact ⟨[], a, t, rfl, fun _ hy ↦ by simp at hy, hQa⟩
    · have hex_t : ∃ x ∈ t, Q x := by
        rcases hex with ⟨x, hx, hQx⟩
        rcases List.mem_cons.mp hx with rfl | hxt
        · exact False.elim (hQa hQx)
        · exact ⟨x, hxt, hQx⟩
      obtain ⟨pref, x, suff, ht_eq, hpref, hQx⟩ := exists_first_split Q t hex_t
      refine ⟨a :: pref, x, suff, by rw [ht_eq]; rfl, ?_, hQx⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hyp
      · exact hQa
      · exact hpref y hyp

private lemma validList_append_cons {V : Type*} {G : SimpleGraph V} {d s : ℕ}
    {h : G.EdgeLabeling (Fin d)} {L : G.edgeSet → Finset (Fin d)}
    {h' : G.EdgeLabeling (Fin d)} {ε : ℝ} :
    ∀ (pref : List (Set (Sym2 V) × G.edgeSet)) {C : Set (Sym2 V)} {e : G.edgeSet}
      {suff : List (Set (Sym2 V) × G.edgeSet)},
      ValidList G s h L h' ε (pref ++ (C, e) :: suff) →
      ValidList G s h L h' ε suff ∧ ValidStep G s h L h' ε suff C e
  | [], _, _, _, hP => hP
  | (_, _) :: pref, _, _, _, hP => validList_append_cons pref hP.1

private lemma ncard_fiber_list_le {V : Type*} [Finite V] {G : SimpleGraph V}
    (A : Set (Sym2 V) → Set G.edgeSet) (k : ℕ) :
    ∀ l : List (Set (Sym2 V) × G.edgeSet),
      (∀ p ∈ l, (A p.1).ncard ≤ k) →
      ({f : G.edgeSet | ∃ p ∈ l, f ∈ A p.1}).ncard ≤ k * l.length
  | [], _ => by simp
  | p :: l', hk => by
    have hEq : {f : G.edgeSet | ∃ q ∈ p :: l', f ∈ A q.1} =
        A p.1 ∪ {f : G.edgeSet | ∃ q ∈ l', f ∈ A q.1} := by ext f; simp
    rw [hEq]
    have h1 := Set.ncard_union_le (A p.1) {f : G.edgeSet | ∃ q ∈ l', f ∈ A q.1}
    have hp := hk p List.mem_cons_self
    have hl' := ncard_fiber_list_le A k l' (fun q hq ↦ hk q (List.mem_cons_of_mem _ hq))
    rw [List.length_cons, Nat.mul_add, mul_one, add_comm]
    exact h1.trans (add_le_add hp hl')

private lemma length_snd_le_ncard {α β : Type*} [Finite β] {l : List (α × β)}
    (hnodup : (l.map Prod.snd).Nodup) {T : Set β} (hsub : ∀ p ∈ l, p.2 ∈ T) :
    l.length ≤ T.ncard := by
  classical
  let F : Finset β := (l.map Prod.snd).toFinset
  have hsubF : (F : Set β) ⊆ T := fun b hb ↦ by
    rcases List.mem_map.mp (List.mem_toFinset.mp hb) with ⟨p, hp, rfl⟩; exact hsub p hp
  rw [← List.length_map Prod.snd, ← List.toFinset_card_of_nodup hnodup, ← Set.ncard_coe_finset F]
  exact Set.ncard_le_ncard hsubF (Set.toFinite _)

private lemma ncard_sdiff_singleton_le {α : Type*} [Finite α] {S : Set α} {a : α}
    {bound : ℝ} (hS : (S.ncard : ℝ) ≤ bound) (ha : a ∈ S) :
    ((S \ {a}).ncard : ℝ) ≤ bound - 1 := by
  have hdiff := Set.ncard_sdiff_singleton_of_mem ha
  have hpos : 1 ≤ S.ncard := (Set.ncard_pos).mpr ⟨a, ha⟩
  have hreal : ((S \ {a}).ncard : ℝ) = (S.ncard : ℝ) - 1 := by
    rw [hdiff, Nat.cast_sub hpos, Nat.cast_one]
  linarith

private lemma ncard_split_used_le {V : Type*} [Finite V] {G : SimpleGraph V}
    {pref suff P_list : List (Set (Sym2 V) × G.edgeSet)} {p : Set (Sym2 V) × G.edgeSet}
    (hEq : P_list = pref ++ p :: suff) (A B : G.edgeSet → Prop) (hAB : ∀ f, A f → B f) :
    (({f : G.edgeSet | A f ∧ (f : Sym2 V) ∈ usedEdges P_list}).ncard : ℝ) ≤
      (({f : G.edgeSet | A f ∧ (f : Sym2 V) ∈ usedEdges pref}).ncard : ℝ) +
      (({f : G.edgeSet | B f ∧ (f : Sym2 V) ∈ p.1}).ncard : ℝ) +
      (({f : G.edgeSet | A f ∧ (f : Sym2 V) ∈ usedEdges suff}).ncard : ℝ) := by
  have hcov : {f : G.edgeSet | A f ∧ (f : Sym2 V) ∈ usedEdges P_list} ⊆
      {f : G.edgeSet | A f ∧ (f : Sym2 V) ∈ usedEdges pref} ∪
        ({f : G.edgeSet | B f ∧ (f : Sym2 V) ∈ p.1} ∪
          {f : G.edgeSet | A f ∧ (f : Sym2 V) ∈ usedEdges suff}) := by
    rintro f ⟨hfA, hf_used⟩
    rw [hEq, mem_usedEdges_append, mem_usedEdges_cons] at hf_used
    rcases hf_used with hp | hc | hs
    · exact Or.inl ⟨hfA, hp⟩
    · exact Or.inr (Or.inl ⟨hAB f hfA, hc⟩)
    · exact Or.inr (Or.inr ⟨hfA, hs⟩)
  have h1 := (Set.ncard_le_ncard hcov (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  have h2 := Set.ncard_union_le
    {f : G.edgeSet | B f ∧ (f : Sym2 V) ∈ p.1}
    {f : G.edgeSet | A f ∧ (f : Sym2 V) ∈ usedEdges suff}
  exact_mod_cast h1.trans (Nat.add_le_add_left h2 _) |>.trans_eq (add_assoc _ _ _).symm

/-! ### 3. Cardinality Bounds on Valid Cycle Lists -/

private lemma used_W5 {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {d s : ℕ}
    {h : G.EdgeLabeling (Fin d)} (hG : IsStandardColoring G d s h)
    {ρ : Equiv.Perm (Fin d)} {γ τ ε : ℝ} {L : G.edgeSet → Finset (Fin d)}
    (hcond : SatisfiesPermutedConditions G s h γ τ L (h.compRight ρ))
    {P_list : List (Set (Sym2 V) × G.edgeSet)}
    (hP : ValidList G s h L (h.compRight ρ) ε P_list) (e₀ : G.edgeSet) :
    (({f : G.edgeSet | (f : Sym2 V) ∈ usedEdges P_list ∩
      (edgeNeighborhood G 5 e₀).edgeSet}).ncard : ℝ) ≤ 4 * γ * d * s := by
  classical
  let h' := h.compRight ρ
  rcases isStandardColoring_iff.mp hG with ⟨hreg, _, hprop_h, _⟩
  have hcond' := satisfiesPermutedConditions_iff.mp hcond
  let activePairs :=
    P_list.filter (fun p ↦ decide ((p.2 : Sym2 V) ∈ (edgeNeighborhood G 6 e₀).edgeSet))
  let S_used := {f : G.edgeSet |
    (f : Sym2 V) ∈ usedEdges P_list ∩ (edgeNeighborhood G 5 e₀).edgeSet}
  let S_conf6 := {e : G.edgeSet |
    (e : Sym2 V) ∈ (edgeNeighborhood G 6 e₀).edgeSet ∧ IsConflictEdge L h' e}
  have hS_sub : S_used ⊆ {f : G.edgeSet | ∃ p ∈ activePairs, (f : Sym2 V) ∈ p.1} := by
    rintro f ⟨⟨p, hp_mem, hfp⟩, hfW5⟩
    refine ⟨p, List.mem_filter.mpr ⟨hp_mem, decide_eq_true ?_⟩, hfp⟩
    have hpv := validList_mem_valid hP p hp_mem
    have hpC : p.1 ∈ twoColoredFourCyclesContaining G h' p.2 :=
      mem_twoColoredFourCyclesContaining_iff.mpr ⟨(isAllowedCycle_iff.mp hpv.1).1, hpv.2.1⟩
    exact mem_edgeSet_edgeNeighborhood_six_of_mem_five hpC hfp hfW5
  have hcard1 : S_used.ncard ≤ 4 * activePairs.length := by
    refine (Set.ncard_le_ncard hS_sub (Set.toFinite _)).trans ?_
    refine ncard_fiber_list_le (fun C ↦ {f : G.edgeSet | (f : Sym2 V) ∈ C}) 4 activePairs ?_
    intro p hp
    have hp_cyc := (isAllowedCycle_iff.mp (validList_mem_valid hP p
      (List.mem_filter.mp hp).1).1).1
    have hle : ({f : G.edgeSet | (f : Sym2 V) ∈ p.1}).ncard ≤ p.1.ncard :=
      Set.ncard_le_ncard_of_injOn Subtype.val (fun _ hf ↦ hf)
        (fun _ _ _ _ hEq ↦ Subtype.ext hEq) (Set.toFinite _)
    exact hle.trans_eq hp_cyc.ncard_eq_four
  have hcard2 : activePairs.length ≤ S_conf6.ncard := by
    refine length_snd_le_ncard
      ((validList_nodup_snd hP).sublist ((List.filter_sublist).map Prod.snd)) fun p hp ↦ ?_
    have hpm := List.mem_filter.mp hp
    exact ⟨of_decide_eq_true hpm.2, (validList_mem_valid hP p hpm.1).2.2⟩
  have hS_conf6_le : (S_conf6.ncard : ℝ) ≤ d * (γ * s) := by
    let fiber : Fin d → Set G.edgeSet := fun c ↦
      {e : G.edgeSet | (e : Sym2 V) ∈ standardMatching h c ∩ (edgeNeighborhood G 6 e₀).edgeSet ∧
        IsConflictEdge L h' e}
    let S_fin : Finset G.edgeSet := (Set.toFinite S_conf6).toFinset
    let fibFin : Fin d → Finset G.edgeSet := fun c ↦ (Set.toFinite (fiber c)).toFinset
    have hcov : S_fin ⊆ Finset.univ.biUnion fibFin := fun e he ↦ by
      have he' := (Set.Finite.mem_toFinset _).mp he
      exact Finset.mem_biUnion.mpr ⟨h e, Finset.mem_univ _,
        (Set.Finite.mem_toFinset _).mpr ⟨⟨(mem_standardMatching_iff).mpr ⟨e.2, rfl⟩, he'.1⟩,
          he'.2⟩⟩
    have h1 : S_conf6.ncard = S_fin.card := by
      rw [← Set.ncard_coe_finset S_fin, Set.Finite.coe_toFinset]
    have h3 : ∑ c : Fin d, (fibFin c).card = ∑ c : Fin d, (fiber c).ncard :=
      Finset.sum_congr rfl fun c _ ↦ by
        rw [← Set.ncard_coe_finset (fibFin c), Set.Finite.coe_toFinset]
    have hsum_nat : S_conf6.ncard ≤ ∑ c : Fin d, (fiber c).ncard :=
      (h1.trans_le ((Finset.card_le_card hcov).trans Finset.card_biUnion_le)).trans_eq h3
    have hsum_real : (S_conf6.ncard : ℝ) ≤ ∑ _c : Fin d, (γ * s) := by
      refine (Nat.cast_le.mpr hsum_nat).trans ?_
      rw [Nat.cast_sum]
      refine Finset.sum_le_sum fun c _ ↦ hcond'.2.1 e₀ (standardMatching h c) ?_
      exact (isStandardMatching_iff_exists_eq hreg hprop_h).mpr ⟨c, rfl⟩
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum_real
    exact hsum_real
  have hle_real : (S_used.ncard : ℝ) ≤ 4 * (S_conf6.ncard : ℝ) := by
    exact_mod_cast hcard1.trans (Nat.mul_le_mul_left 4 hcard2)
  nlinarith

private lemma pos_s_of_ineq {d s : ℕ} {γ τ ε : ℝ} (hγ_pos : 0 < γ) (hε_pos : 0 < ε)
    (hineq : (s : ℝ) - τ * s - 12 * γ * s - 4 * ε * s - (20 * γ / ε) * d > 0) :
    0 < s := by
  by_contra! hs0
  have hs_eq : s = 0 := Nat.eq_zero_of_le_zero hs0
  subst hs_eq
  have hnonneg : 0 ≤ (20 * γ / ε) * (d : ℝ) := by positivity
  linarith

private lemma overloaded_verts_W4 {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {d s : ℕ} {h : G.EdgeLabeling (Fin d)} (hG : IsStandardColoring G d s h)
    {ρ : Equiv.Perm (Fin d)} {γ τ ε : ℝ} (hγ_pos : 0 < γ) (hε_pos : 0 < ε)
    {L : G.edgeSet → Finset (Fin d)}
    (hcond : SatisfiesPermutedConditions G s h γ τ L (h.compRight ρ))
    (hineq : (s : ℝ) - τ * s - 12 * γ * s - 4 * ε * s - (20 * γ / ε) * d > 0)
    {P_list : List (Set (Sym2 V) × G.edgeSet)}
    (hP : ValidList G s h L (h.compRight ρ) ε P_list) (e₀ : G.edgeSet) :
    (({w : V | w ∈ (edgeNeighborhood G 4 e₀).verts ∧
      ε * s ≤ ((usedIncidentEdges G P_list w).ncard : ℝ)}).ncard : ℝ) ≤
      (8 * γ / ε) * d := by
  classical
  cases nonempty_fintype V
  let O_V : Finset V := Finset.univ.filter fun w ↦
    w ∈ (edgeNeighborhood G 4 e₀).verts ∧ ε * s ≤ ((usedIncidentEdges G P_list w).ncard : ℝ)
  let usedW5 : Finset G.edgeSet := Finset.univ.filter fun f ↦
    (f : Sym2 V) ∈ usedEdges P_list ∩ (edgeNeighborhood G 5 e₀).edgeSet
  have hO_V_coe : (O_V : Set V) = {w : V | w ∈ (edgeNeighborhood G 4 e₀).verts ∧
      ε * s ≤ ((usedIncidentEdges G P_list w).ncard : ℝ)} := by ext w; simp [O_V]
  have husedW5_coe : (usedW5 : Set G.edgeSet) = {f : G.edgeSet |
      (f : Sym2 V) ∈ usedEdges P_list ∩ (edgeNeighborhood G 5 e₀).edgeSet} := by
    ext f; simp [usedW5]
  have hlower : (O_V.card : ℝ) * (ε * s) ≤
      ((∑ w ∈ O_V, ∑ f ∈ usedW5, if w ∈ (f : Sym2 V) then (1 : ℕ) else 0 : ℕ) : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Nat.cast_sum]
    refine Finset.sum_le_sum fun w hw ↦ ?_
    have hw_mem := (Finset.mem_filter.mp hw).2
    have hsub : (usedW5.filter (fun f : G.edgeSet ↦ w ∈ (f : Sym2 V)) : Set G.edgeSet) =
        usedIncidentEdges G P_list w := by
      ext f
      rw [Finset.mem_coe, Finset.mem_filter]
      dsimp only [usedW5]; rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, usedIncidentEdges, Set.mem_ofPred_eq,
        Set.mem_inter_iff]
      exact ⟨fun ⟨⟨hfu, _⟩, hwf⟩ ↦ ⟨hwf, hfu⟩,
        fun ⟨hwf, hfu⟩ ↦ ⟨⟨hfu, mem_edgeSet_edgeNeighborhood_five_of_incident_verts_four
          hw_mem.1 hwf⟩, hwf⟩⟩
    have hdeg_eq : (usedIncidentEdges G P_list w).ncard =
        ∑ f ∈ usedW5, if w ∈ (f : Sym2 V) then 1 else 0 := by
      rw [← hsub, Set.ncard_coe_finset, Finset.card_filter]
    rw [Nat.cast_one, one_mul, ← hdeg_eq]
    exact hw_mem.2
  have hupper_nat :
      (∑ w ∈ O_V, ∑ f ∈ usedW5, if w ∈ (f : Sym2 V) then (1 : ℕ) else 0) ≤
        2 * usedW5.card := by
    rw [Finset.sum_comm]
    calc
      ∑ f ∈ usedW5, ∑ w ∈ O_V, (if w ∈ (f : Sym2 V) then (1 : ℕ) else 0)
        ≤ ∑ _f ∈ usedW5, 2 := Finset.sum_le_sum fun f _ ↦ by
          rw [← Finset.card_filter]
          obtain ⟨f_val, _⟩ := f
          induction f_val using Sym2.ind with
          | _ a b =>
            have hsub : O_V.filter (fun w ↦ w ∈ s(a, b)) ⊆ ({a, b} : Finset V) := fun w hw ↦ by
              simpa [Sym2.mem_iff] using (Finset.mem_filter.mp hw).2
            exact (Finset.card_le_card hsub).trans Finset.card_le_two
      _ = 2 * usedW5.card := by simp [mul_comm]
  have hW5 := used_W5 hG hcond hP e₀
  have hupper : ((∑ w ∈ O_V, ∑ f ∈ usedW5, if w ∈ (f : Sym2 V) then (1 : ℕ) else 0 : ℕ) : ℝ) ≤
      8 * γ * d * s := by
    have h1 : ((∑ w ∈ O_V, ∑ f ∈ usedW5, if w ∈ (f : Sym2 V) then (1 : ℕ) else 0 : ℕ) : ℝ) ≤
        2 * (usedW5.card : ℝ) := by exact_mod_cast hupper_nat
    rw [← Set.ncard_coe_finset usedW5, husedW5_coe] at h1
    linarith
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast pos_s_of_ineq hγ_pos hε_pos hineq
  rw [← hO_V_coe, Set.ncard_coe_finset,
    show (8 * γ / ε) * (d : ℝ) = (8 * γ * d * s) / (ε * s) by field_simp]
  exact (le_div_iff₀ (mul_pos hε_pos hs_pos)).mpr (hlower.trans hupper)

private lemma overloaded_colors_W4 {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {d s : ℕ} {h : G.EdgeLabeling (Fin d)} (hG : IsStandardColoring G d s h)
    {ρ : Equiv.Perm (Fin d)} {γ τ ε : ℝ} (hγ_pos : 0 < γ) (hε_pos : 0 < ε)
    {L : G.edgeSet → Finset (Fin d)}
    (hcond : SatisfiesPermutedConditions G s h γ τ L (h.compRight ρ))
    (hineq : (s : ℝ) - τ * s - 12 * γ * s - 4 * ε * s - (20 * γ / ε) * d > 0)
    {P_list : List (Set (Sym2 V) × G.edgeSet)}
    (hP : ValidList G s h L (h.compRight ρ) ε P_list) (e₀ : G.edgeSet) :
    (({c : Fin d | ε * s ≤ ((usedMatchingInW G P_list h 4 e₀ c).ncard : ℝ)}).ncard : ℝ) ≤
      (4 * γ / ε) * d := by
  classical
  cases nonempty_fintype V
  let O_C : Finset (Fin d) := Finset.univ.filter fun c ↦
    ε * s ≤ ((usedMatchingInW G P_list h 4 e₀ c).ncard : ℝ)
  let usedW4 : Finset G.edgeSet := Finset.univ.filter fun f ↦
    (f : Sym2 V) ∈ usedEdges P_list ∩ (edgeNeighborhood G 4 e₀).edgeSet
  let usedW5 : Finset G.edgeSet := Finset.univ.filter fun f ↦
    (f : Sym2 V) ∈ usedEdges P_list ∩ (edgeNeighborhood G 5 e₀).edgeSet
  have hO_C_coe : (O_C : Set (Fin d)) =
      {c : Fin d | ε * s ≤ ((usedMatchingInW G P_list h 4 e₀ c).ncard : ℝ)} := by ext c; simp [O_C]
  have husedW5_coe : (usedW5 : Set G.edgeSet) = {f : G.edgeSet |
      (f : Sym2 V) ∈ usedEdges P_list ∩ (edgeNeighborhood G 5 e₀).edgeSet} := by
    ext f; simp [usedW5]
  have hsubW : usedW4 ⊆ usedW5 := fun f hf ↦ by
    rw [Finset.mem_filter] at hf ⊢
    refine ⟨hf.1, hf.2.1, ?_⟩
    have hf4 := hf.2.2
    rw [mem_edgeSet_edgeNeighborhood_iff] at hf4 ⊢
    exact ⟨hf4.1, hf4.2.trans (by decide)⟩
  have hfiber_sum : ∑ c ∈ O_C, (usedMatchingInW G P_list h 4 e₀ c).ncard ≤ usedW5.card := by
    have hcard_eq : ∀ c : Fin d,
        (usedMatchingInW G P_list h 4 e₀ c).ncard = ({f ∈ usedW4 | h f = c}).card := by
      intro c
      let mFin : Finset G.edgeSet := Finset.univ.filter fun f ↦
        f ∈ usedMatchingInW G P_list h 4 e₀ c
      have hm_coe : (mFin : Set G.edgeSet) = usedMatchingInW G P_list h 4 e₀ c := by
        ext f; simp [mFin]
      have hto : mFin = {f ∈ usedW4 | h f = c} := by
        ext f
        simp only [mFin, usedW4, Finset.mem_filter, Finset.mem_univ, true_and,
          usedMatchingInW, Set.mem_ofPred_eq, Set.mem_inter_iff, mem_standardMatching_iff]
        exact ⟨fun ⟨⟨⟨_, hfc⟩, hf4⟩, hfu⟩ ↦ ⟨⟨hfu, hf4⟩, hfc⟩,
          fun ⟨⟨hfu, hf4⟩, hfc⟩ ↦ ⟨⟨⟨f.2, hfc⟩, hf4⟩, hfu⟩⟩
      rw [← hm_coe, Set.ncard_coe_finset, hto]
    simp_rw [hcard_eq]
    have hle_univ := Finset.sum_le_sum_of_subset (f := fun c ↦ ({f ∈ usedW4 | h f = c}).card)
      (Finset.subset_univ O_C)
    have hfib := Finset.card_eq_sum_card_fiberwise (f := h) (s := usedW4) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
    exact hle_univ.trans (by convert hfib.symm.le.trans (Finset.card_le_card hsubW))
  have hlower : (O_C.card : ℝ) * (ε * s) ≤
      ((∑ c ∈ O_C, (usedMatchingInW G P_list h 4 e₀ c).ncard : ℕ) : ℝ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Nat.cast_sum]
    refine Finset.sum_le_sum fun c hc ↦ ?_
    rw [Nat.cast_one, one_mul]; exact (Finset.mem_filter.mp hc).2
  have hW5 := used_W5 hG hcond hP e₀
  have hupper : ((∑ c ∈ O_C, (usedMatchingInW G P_list h 4 e₀ c).ncard : ℕ) : ℝ) ≤
      4 * γ * d * s := by
    have h1 : ((∑ c ∈ O_C, (usedMatchingInW G P_list h 4 e₀ c).ncard : ℕ) : ℝ) ≤
        (usedW5.card : ℝ) := by exact_mod_cast hfiber_sum
    rw [← Set.ncard_coe_finset usedW5, husedW5_coe] at h1
    exact h1.trans hW5
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast pos_s_of_ineq hγ_pos hε_pos hineq
  rw [← hO_C_coe, Set.ncard_coe_finset,
    show (4 * γ / ε) * (d : ℝ) = (4 * γ * d * s) / (ε * s) by field_simp]
  exact (le_div_iff₀ (mul_pos hε_pos hs_pos)).mpr (hlower.trans hupper)

private lemma used_deg_lt {V : Type*} [Finite V] {G : SimpleGraph V} {d s : ℕ}
    {h : G.EdgeLabeling (Fin d)} {ρ : Equiv.Perm (Fin d)} {γ τ ε : ℝ}
    (hγ_pos : 0 < γ) (hε_pos : 0 < ε)
    {L : G.edgeSet → Finset (Fin d)}
    (hcond : SatisfiesPermutedConditions G s h γ τ L (h.compRight ρ))
    (hineq : (s : ℝ) - τ * s - 12 * γ * s - 4 * ε * s - (20 * γ / ε) * d > 0)
    {P_list : List (Set (Sym2 V) × G.edgeSet)}
    (hP : ValidList G s h L (h.compRight ρ) ε P_list)
    {e : G.edgeSet} (he_conf : IsConflictEdge L (h.compRight ρ) e)
    (he_unused : (e : Sym2 V) ∉ usedEdges P_list)
    {w : V} (hwe : w ∈ (e : Sym2 V)) :
    ((usedIncidentEdges G P_list w).ncard : ℝ) < 2 * γ * s + ε * s := by
  classical
  let h' := h.compRight ρ
  have hcond' := satisfiesPermutedConditions_iff.mp hcond
  let S_conf_w := {g : G.edgeSet | w ∈ (g : Sym2 V) ∧ IsConflictEdge L h' g}
  have hconf_diff : ((S_conf_w \ {e}).ncard : ℝ) ≤ γ * s - 1 :=
    ncard_sdiff_singleton_le (hcond'.2.2.1 w) ⟨hwe, he_conf⟩
  have hlist_bound : ∀ (l : List (Set (Sym2 V) × G.edgeSet)),
      l.Sublist P_list →
      (∀ p ∈ l, (∃ f ∈ p.1, w ∈ f) → w ∈ (p.2 : Sym2 V)) →
      ((usedIncidentEdges G l w).ncard : ℝ) ≤ 2 * γ * s - 2 := by
    intro l hl_sub hl_kindA
    let l' := l.filter (fun p ↦ decide (w ∈ (p.2 : Sym2 V)))
    have hsub_u : usedIncidentEdges G l w ⊆
        {f : G.edgeSet | ∃ p ∈ l', w ∈ (f : Sym2 V) ∧ (f : Sym2 V) ∈ p.1} := by
      rintro f ⟨hwf, p, hp_mem, hfp⟩
      exact ⟨p, List.mem_filter.mpr ⟨hp_mem, decide_eq_true (hl_kindA p hp_mem ⟨_, hfp, hwf⟩)⟩,
        hwf, hfp⟩
    have hcard_l : (usedIncidentEdges G l w).ncard ≤ 2 * l'.length := by
      refine (Set.ncard_le_ncard hsub_u (Set.toFinite _)).trans ?_
      refine ncard_fiber_list_le (fun C ↦ {f : G.edgeSet | w ∈ (f : Sym2 V) ∧ (f : Sym2 V) ∈ C})
        2 l' fun p hp ↦ ncard_fourCycle_incident_le_two
          (isAllowedCycle_iff.mp (validList_mem_valid hP p
            (hl_sub.subset (List.mem_filter.mp hp).1)).1).1 w
    have hl'_sub_conf : l'.length ≤ (S_conf_w \ {e}).ncard := by
      refine length_snd_le_ncard
        ((validList_nodup_snd hP).sublist (((List.filter_sublist).trans hl_sub).map Prod.snd))
        fun p hp ↦ ?_
      have hpm := List.mem_filter.mp hp
      have hp_P := hl_sub.subset hpm.1
      have hpv := validList_mem_valid hP p hp_P
      exact ⟨⟨of_decide_eq_true hpm.2, hpv.2.2⟩,
        fun hEq ↦ he_unused ⟨p, hp_P, hEq ▸ hpv.2.1⟩⟩
    linarith [show ((usedIncidentEdges G l w).ncard : ℝ) ≤ 2 * (l'.length : ℝ) from by
        exact_mod_cast hcard_l,
      show (l'.length : ℝ) ≤ ((S_conf_w \ {e}).ncard : ℝ) from by exact_mod_cast hl'_sub_conf]
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast pos_s_of_ineq hγ_pos hε_pos hineq
  have hεs_pos : 0 < ε * s := mul_pos hε_pos hs_pos
  by_cases hex : ∃ p ∈ P_list, (∃ f ∈ p.1, w ∈ f) ∧ w ∉ (p.2 : Sym2 V)
  · obtain ⟨pref, ⟨C_last, e_last⟩, suff, hEq, hpref, hQ⟩ := exists_first_split
      (fun p : Set (Sym2 V) × G.edgeSet ↦ (∃ f ∈ p.1, w ∈ f) ∧ w ∉ (p.2 : Sym2 V)) P_list hex
    have hP_eq : ValidList G s h L h' ε (pref ++ (C_last, e_last) :: suff) := hEq ▸ hP
    have hsplit := validList_append_cons pref hP_eq
    rcases hsplit.2 with ⟨hAllow, -, -, -, hDeg, -, -⟩
    have h_suff_lt : ((usedIncidentEdges G suff w).ncard : ℝ) < ε * s := hDeg w hQ.1 hQ.2
    have h_pref_le : ((usedIncidentEdges G pref w).ncard : ℝ) ≤ 2 * γ * s - 2 :=
      hlist_bound pref (hEq ▸ List.sublist_append_left pref ((C_last, e_last) :: suff))
        fun p hp hf ↦ by_contra fun hnw ↦ hpref p hp ⟨hf, hnw⟩
    have h_C_le : (({f : G.edgeSet | w ∈ (f : Sym2 V) ∧
        (f : Sym2 V) ∈ C_last}).ncard : ℝ) ≤ 2 := by
      exact_mod_cast ncard_fourCycle_incident_le_two (isAllowedCycle_iff.mp hAllow).1 w
    have hsplit_le := ncard_split_used_le hEq (fun f ↦ w ∈ (f : Sym2 V))
      (fun f ↦ w ∈ (f : Sym2 V)) (fun _ h ↦ h)
    change ((usedIncidentEdges G P_list w).ncard : ℝ) ≤
      ((usedIncidentEdges G pref w).ncard : ℝ) +
      (({f : G.edgeSet | w ∈ (f : Sym2 V) ∧ (f : Sym2 V) ∈ C_last}).ncard : ℝ) +
      ((usedIncidentEdges G suff w).ncard : ℝ) at hsplit_le
    linarith
  · have h_all : ((usedIncidentEdges G P_list w).ncard : ℝ) ≤ 2 * γ * s - 2 :=
      hlist_bound P_list (List.Sublist.refl P_list)
        fun p hp hf ↦ by_contra fun hnw ↦ hex ⟨p, hp, hf, hnw⟩
    linarith

private lemma used_matching_W1_lt {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {d s : ℕ} {h : G.EdgeLabeling (Fin d)} (hG : IsStandardColoring G d s h)
    {ρ : Equiv.Perm (Fin d)} {γ τ ε : ℝ} (hγ_pos : 0 < γ) (hε_pos : 0 < ε)
    {L : G.edgeSet → Finset (Fin d)}
    (hcond : SatisfiesPermutedConditions G s h γ τ L (h.compRight ρ))
    (hineq : (s : ℝ) - τ * s - 12 * γ * s - 4 * ε * s - (20 * γ / ε) * d > 0)
    {P_list : List (Set (Sym2 V) × G.edgeSet)}
    (hP : ValidList G s h L (h.compRight ρ) ε P_list)
    {e : G.edgeSet} (he_conf : IsConflictEdge L (h.compRight ρ) e)
    (he_unused : (e : Sym2 V) ∉ usedEdges P_list) :
    ((usedMatchingInW G P_list h 1 e (h e)).ncard : ℝ) < 2 * γ * s + ε * s := by
  classical
  let h' := h.compRight ρ
  let c := h e
  rcases isStandardColoring_iff.mp hG with ⟨hreg, _, hprop_h, _⟩
  have hcond' := satisfiesPermutedConditions_iff.mp hcond
  let S_conf_W6 := {g : G.edgeSet |
    (g : Sym2 V) ∈ standardMatching h c ∩ (edgeNeighborhood G 6 e).edgeSet ∧
      IsConflictEdge L h' g}
  have he_in : e ∈ S_conf_W6 :=
    ⟨⟨(mem_standardMatching_iff).mpr ⟨e.2, rfl⟩,
      self_mem_edgeSet_edgeNeighborhood G 6 e⟩, he_conf⟩
  have hM : IsStandardMatching h (standardMatching h c) :=
    (isStandardMatching_iff_exists_eq hreg hprop_h).mpr ⟨c, rfl⟩
  have hconf_diff : ((S_conf_W6 \ {e}).ncard : ℝ) ≤ γ * s - 1 :=
    ncard_sdiff_singleton_le (hcond'.2.1 e (standardMatching h c) hM) he_in
  let Q : Set (Sym2 V) × G.edgeSet → Prop := fun p ↦
    (∃ f : G.edgeSet, (f : Sym2 V) ∈ p.1 ∧ h f = c ∧
      (f : Sym2 V) ∈ (edgeNeighborhood G 1 e).edgeSet) ∧ h p.2 ≠ c
  have hlist_bound : ∀ (l : List (Set (Sym2 V) × G.edgeSet)),
      l.Sublist P_list → (∀ p ∈ l, ¬ Q p) →
      ((usedMatchingInW G l h 1 e c).ncard : ℝ) ≤ 2 * γ * s - 2 := by
    intro l hl_sub hl_kindA
    let l' := l.filter (fun p ↦
      decide (h p.2 = c ∧ (p.2 : Sym2 V) ∈ (edgeNeighborhood G 6 e).edgeSet))
    have hsub_u : usedMatchingInW G l h 1 e c ⊆
        {f : G.edgeSet | ∃ p ∈ l', h f = c ∧ (f : Sym2 V) ∈ p.1} := by
      rintro f ⟨⟨hfM, hfW1⟩, p, hp_mem, hfp⟩
      have hfc : h f = c := (mem_standardMatching_iff.mp hfM).2
      have hp_col : h p.2 = c := by
        by_contra hne
        exact hl_kindA p hp_mem ⟨⟨f, hfp, hfc, hfW1⟩, hne⟩
      have hpv := validList_mem_valid hP p (hl_sub.subset hp_mem)
      have hpC : p.1 ∈ twoColoredFourCyclesContaining G h' p.2 :=
        mem_twoColoredFourCyclesContaining_iff.mpr ⟨(isAllowedCycle_iff.mp hpv.1).1, hpv.2.1⟩
      have hpW6 := mem_edgeSet_edgeNeighborhood_six_of_mem_one hpC hfp hfW1
      exact ⟨p, List.mem_filter.mpr ⟨hp_mem, decide_eq_true ⟨hp_col, hpW6⟩⟩, hfc, hfp⟩
    have hcard_l : (usedMatchingInW G l h 1 e c).ncard ≤ 2 * l'.length := by
      refine (Set.ncard_le_ncard hsub_u (Set.toFinite _)).trans ?_
      refine ncard_fiber_list_le (fun C ↦ {f : G.edgeSet | h f = c ∧ (f : Sym2 V) ∈ C}) 2 l'
        fun p hp ↦ ncard_fourCycle_color_eq_le_two
          (isAllowedCycle_iff.mp (validList_mem_valid hP p
            (hl_sub.subset (List.mem_filter.mp hp).1)).1).1 c
    have hl'_sub_conf : l'.length ≤ (S_conf_W6 \ {e}).ncard := by
      refine length_snd_le_ncard
        ((validList_nodup_snd hP).sublist (((List.filter_sublist).trans hl_sub).map Prod.snd))
        fun p hp ↦ ?_
      have hpm := List.mem_filter.mp hp
      have hdec := of_decide_eq_true hpm.2
      have hp_P := hl_sub.subset hpm.1
      have hpv := validList_mem_valid hP p hp_P
      exact ⟨⟨⟨(mem_standardMatching_iff).mpr ⟨p.2.2, hdec.1⟩, hdec.2⟩, hpv.2.2⟩,
        fun hEq ↦ he_unused ⟨p, hp_P, hEq ▸ hpv.2.1⟩⟩
    linarith [show ((usedMatchingInW G l h 1 e c).ncard : ℝ) ≤ 2 * (l'.length : ℝ) from by
        exact_mod_cast hcard_l,
      show (l'.length : ℝ) ≤ ((S_conf_W6 \ {e}).ncard : ℝ) from by exact_mod_cast hl'_sub_conf]
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast pos_s_of_ineq hγ_pos hε_pos hineq
  have hεs_pos : 0 < ε * s := mul_pos hε_pos hs_pos
  by_cases hex : ∃ p ∈ P_list, Q p
  · obtain ⟨pref, ⟨C_last, e_last⟩, suff, hEq, hpref, hQ⟩ := exists_first_split Q P_list hex
    have hP_eq : ValidList G s h L h' ε (pref ++ (C_last, e_last) :: suff) := hEq ▸ hP
    have hsplit := validList_append_cons pref hP_eq
    rcases hsplit.2 with ⟨hAllow, heLastC, -, -, -, hMatch, -⟩
    obtain ⟨⟨f₀, hf₀C, hf₀_col, hf₀_W1⟩, heLast_ne⟩ := hQ
    have hC_last_two : C_last ∈ twoColoredFourCyclesContaining G h' e_last :=
      mem_twoColoredFourCyclesContaining_iff.mpr ⟨(isAllowedCycle_iff.mp hAllow).1, heLastC⟩
    have hne_f₀ : h f₀ ≠ h e_last := by rw [hf₀_col]; exact heLast_ne.symm
    have hW1_sub_W4 := edgeNeighborhood_one_subset_four_of_share hC_last_two hf₀C hne_f₀ hf₀_W1
    have h_suff_sub : usedMatchingInW G suff h 1 e c ⊆
        usedMatchingInW G suff h 4 e_last (h f₀) := by
      rintro f ⟨⟨hfM, hf1⟩, hfu⟩
      rw [hf₀_col]
      exact ⟨⟨hfM, hW1_sub_W4 hf1⟩, hfu⟩
    have h_suff_lt : ((usedMatchingInW G suff h 1 e c).ncard : ℝ) < ε * s := by
      have hle : ((usedMatchingInW G suff h 1 e c).ncard : ℝ) ≤
          ((usedMatchingInW G suff h 4 e_last (h f₀)).ncard : ℝ) := by
        exact_mod_cast Set.ncard_le_ncard h_suff_sub (Set.toFinite _)
      exact hle.trans_lt (hMatch f₀ hf₀C hne_f₀)
    have h_pref_le : ((usedMatchingInW G pref h 1 e c).ncard : ℝ) ≤ 2 * γ * s - 2 :=
      hlist_bound pref (hEq ▸ List.sublist_append_left pref ((C_last, e_last) :: suff)) hpref
    have h_C_le : (({f : G.edgeSet | h f = c ∧
        (f : Sym2 V) ∈ C_last}).ncard : ℝ) ≤ 2 := by
      exact_mod_cast ncard_fourCycle_color_eq_le_two (isAllowedCycle_iff.mp hAllow).1 c
    have hsplit_le := ncard_split_used_le hEq
      (fun f ↦ (f : Sym2 V) ∈ standardMatching h c ∩ (edgeNeighborhood G 1 e).edgeSet)
      (fun f ↦ h f = c) (fun f hf ↦ (mem_standardMatching_iff.mp hf.1).2)
    change ((usedMatchingInW G P_list h 1 e c).ncard : ℝ) ≤
      ((usedMatchingInW G pref h 1 e c).ncard : ℝ) +
      (({f : G.edgeSet | h f = c ∧ (f : Sym2 V) ∈ C_last}).ncard : ℝ) +
      ((usedMatchingInW G suff h 1 e c).ncard : ℝ) at hsplit_le
    linarith
  · have h_all : ((usedMatchingInW G P_list h 1 e c).ncard : ℝ) ≤ 2 * γ * s - 2 :=
      hlist_bound P_list (List.Sublist.refl P_list) fun p hp hQ ↦ hex ⟨p, hp, hQ⟩
    linarith

/-! ### 4. Step Existence and Iterative Construction -/

private lemma ncard_le_ncard_of_exists_edge {V : Type*} [Finite V] {G : SimpleGraph V}
    {B : Set (Set (Sym2 V))} {T : Set G.edgeSet} (edgeOf : Set (Sym2 V) → Sym2 V)
    (hinj : ∀ C₁ ∈ B, ∀ C₂ ∈ B, edgeOf C₁ = edgeOf C₂ → C₁ = C₂)
    (hex : ∀ C ∈ B, ∃ g ∈ T, (g : Sym2 V) = edgeOf C) :
    B.ncard ≤ T.ncard := by
  classical
  cases isEmpty_or_nonempty G.edgeSet with
  | inl hemp =>
    have hB0 : B = ∅ := Set.eq_empty_of_forall_notMem fun C hC ↦
      let ⟨g, _⟩ := hex C hC; hemp.false g
    simp [hB0]
  | inr _ =>
    let gOf : Set (Sym2 V) → G.edgeSet := fun C ↦
      if hC : C ∈ B then Classical.choose (hex C hC) else Classical.arbitrary G.edgeSet
    refine Set.ncard_le_ncard_of_injOn gOf (fun C hC ↦ ?_) (fun C₁ hC₁ C₂ hC₂ hEq ↦ ?_)
      (Set.toFinite _)
    · dsimp [gOf]; split_ifs
      exact (Classical.choose_spec (hex C hC)).1
    · dsimp [gOf] at hEq
      split_ifs at hEq
      have h1 := (Classical.choose_spec (hex C₁ hC₁)).2
      have h2 := (Classical.choose_spec (hex C₂ hC₂)).2
      exact hinj C₁ hC₁ C₂ hC₂ (h1.symm.trans ((congrArg Subtype.val hEq).trans h2))

private lemma exists_validStep {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {d s : ℕ} {h : G.EdgeLabeling (Fin d)} (hG : IsStandardColoring G d s h)
    {ρ : Equiv.Perm (Fin d)} {γ τ ε : ℝ} (hγ_pos : 0 < γ) (hε_pos : 0 < ε)
    {L : G.edgeSet → Finset (Fin d)}
    (hcond : SatisfiesPermutedConditions G s h γ τ L (h.compRight ρ))
    (hineq : (s : ℝ) - τ * s - 12 * γ * s - 4 * ε * s - (20 * γ / ε) * d > 0)
    {P_list : List (Set (Sym2 V) × G.edgeSet)}
    (hP : ValidList G s h L (h.compRight ρ) ε P_list)
    {e : G.edgeSet} (he_conf : IsConflictEdge L (h.compRight ρ) e)
    (he_unused : (e : Sym2 V) ∉ usedEdges P_list) :
    ∃ C : Set (Sym2 V), ValidStep G s h L (h.compRight ρ) ε P_list C e := by
  classical
  cases nonempty_fintype V
  let h' := h.compRight ρ
  rcases isStandardColoring_iff.mp hG with ⟨hreg, _, hprop_h, _⟩
  have hcond' := satisfiesPermutedConditions_iff.mp hcond
  have hprop : G.IsProperEdgeColoring h' := hcond'.1
  obtain ⟨e_val, he⟩ := e
  induction e_val using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := by simpa using he
    let e₀ : G.edgeSet := ⟨s(u, v), huv⟩
    change ∃ C : Set (Sym2 V), ValidStep G s h L h' ε P_list C e₀
    have he₀_conf : IsConflictEdge L h' e₀ := he_conf
    have he₀_unused : (e₀ : Sym2 V) ∉ usedEdges P_list := he_unused
    let total := allowedCyclesContaining G L h' e₀
    have htotal_fin : total.Finite :=
      (finite_twoColoredFourCyclesContaining hprop e₀).subset
        (allowedCyclesContaining_subset_twoColoredFourCyclesContaining G L h' e₀)
    have hroot : ∀ C ∈ total, ∃ p : V × V,
        u ≠ v ∧ u ≠ p.1 ∧ u ≠ p.2 ∧ v ≠ p.1 ∧ v ≠ p.2 ∧ p.1 ≠ p.2 ∧
        ∃ (hvz : G.Adj v p.1) (hzt : G.Adj p.1 p.2) (htu : G.Adj p.2 u),
          C = {s(u, v), s(v, p.1), s(p.1, p.2), s(p.2, u)} ∧
          h'.get u v huv = h'.get p.1 p.2 hzt ∧
          h'.get v p.1 hvz = h'.get p.2 u htu ∧
          h'.get u v huv ≠ h'.get v p.1 hvz := by
      intro C hC
      have hC' := mem_twoColoredFourCyclesContaining_iff.mp
        (allowedCyclesContaining_subset_twoColoredFourCyclesContaining G L h' e₀ hC)
      obtain ⟨z, t, rest⟩ := hC'.1.exists_rooted_of_mem huv hC'.2
      exact ⟨(z, t), rest⟩
    let ztOf : Set (Sym2 V) → V × V := fun C ↦
      if hC : C ∈ total then Classical.choose (hroot C hC) else (u, v)
    let zOf : Set (Sym2 V) → V := fun C ↦ (ztOf C).1
    let tOf : Set (Sym2 V) → V := fun C ↦ (ztOf C).2
    have hzt_spec : ∀ C ∈ total,
        u ≠ v ∧ u ≠ zOf C ∧ u ≠ tOf C ∧ v ≠ zOf C ∧ v ≠ tOf C ∧ zOf C ≠ tOf C ∧
        ∃ (hvz : G.Adj v (zOf C)) (hzt : G.Adj (zOf C) (tOf C)) (htu : G.Adj (tOf C) u),
          C = {s(u, v), s(v, zOf C), s(zOf C, tOf C), s(tOf C, u)} ∧
          h'.get u v huv = h'.get (zOf C) (tOf C) hzt ∧
          h'.get v (zOf C) hvz = h'.get (tOf C) u htu ∧
          h'.get u v huv ≠ h'.get v (zOf C) hvz := by
      intro C hC
      have hzt_eq : ztOf C = Classical.choose (hroot C hC) := by dsimp [ztOf]; split_ifs; rfl
      dsimp only [zOf, tOf]
      rw [hzt_eq]
      exact Classical.choose_spec (hroot C hC)
    have hmem_of_C : ∀ {C : Set (Sym2 V)}, C ∈ total →
        s(v, zOf C) ∈ C ∧ s(zOf C, tOf C) ∈ C ∧ s(tOf C, u) ∈ C := by
      intro C hC
      rcases hzt_spec C hC with ⟨-, -, -, -, -, -, -, -, -, hC_eq, -, -, -⟩
      exact ⟨(congrArg (s(v, zOf C) ∈ ·) hC_eq).mpr (by simp),
        (congrArg (s(zOf C, tOf C) ∈ ·) hC_eq).mpr (by simp),
        (congrArg (s(tOf C, u) ∈ ·) hC_eq).mpr (by simp)⟩
    have hne_vz : ∀ C ∈ total, s(v, zOf C) ≠ (e₀ : Sym2 V) := by
      intro C hC hEqe
      rcases hzt_spec C hC with ⟨-, huz, -, -, -, -, -, -, -, -, -, -, -⟩
      rcases Sym2.eq_iff.mp (show s(v, zOf C) = s(u, v) from hEqe) with ⟨hvu, _⟩ | ⟨_, hzu⟩
      · exact huv.ne hvu.symm
      · exact huz hzu.symm
    have hne_tu : ∀ C ∈ total, s(tOf C, u) ≠ (e₀ : Sym2 V) := by
      intro C hC hEqe
      rcases hzt_spec C hC with ⟨-, -, -, -, hvt, -, -, -, -, -, -, -, -⟩
      rcases Sym2.eq_iff.mp (show s(tOf C, u) = s(u, v) from hEqe) with ⟨_, huv'⟩ | ⟨htv, _⟩
      · exact huv.ne huv'
      · exact hvt htv.symm
    have hne_zt : ∀ C ∈ total, s(zOf C, tOf C) ≠ (e₀ : Sym2 V) := by
      intro C hC hEqe
      rcases hzt_spec C hC with ⟨-, -, -, hvz_ne, hvt, -, -, -, -, -, -, -, -⟩
      rcases Sym2.eq_iff.mp (show s(zOf C, tOf C) = s(u, v) from hEqe) with
          ⟨_, htv⟩ | ⟨hzv, _⟩
      · exact hvt htv.symm
      · exact hvz_ne hzv.symm
    let O_V := {w : V | w ∈ (edgeNeighborhood G 4 e₀).verts ∧
      ε * s ≤ ((usedIncidentEdges G P_list w).ncard : ℝ)}
    let O_C := {c : Fin d | ε * s ≤ ((usedMatchingInW G P_list h 4 e₀ c).ncard : ℝ)}
    let B1z := {C ∈ total | ε * s ≤ ((usedIncidentEdges G P_list (zOf C)).ncard : ℝ)}
    let B1t := {C ∈ total | ε * s ≤ ((usedIncidentEdges G P_list (tOf C)).ncard : ℝ)}
    let B1c := {C ∈ total | ∃ hvz : G.Adj v (zOf C),
      ε * s ≤ ((usedMatchingInW G P_list h 4 e₀ (h ⟨s(v, zOf C), hvz⟩)).ncard : ℝ)}
    let B2vz_conf := {C ∈ total | ∃ hvz : G.Adj v (zOf C),
      IsConflictEdge L h' ⟨s(v, zOf C), hvz⟩}
    let B2vz_used := {C ∈ total | s(v, zOf C) ∈ usedEdges P_list}
    let B2tu_conf := {C ∈ total | ∃ htu : G.Adj (tOf C) u,
      IsConflictEdge L h' ⟨s(tOf C, u), htu⟩}
    let B2tu_used := {C ∈ total | s(tOf C, u) ∈ usedEdges P_list}
    let B2zt_conf := {C ∈ total | ∃ hzt : G.Adj (zOf C) (tOf C),
      IsConflictEdge L h' ⟨s(zOf C, tOf C), hzt⟩}
    let B2zt_used := {C ∈ total | s(zOf C, tOf C) ∈ usedEdges P_list}
    have hinj_vz : ∀ C₁ ∈ total, ∀ C₂ ∈ total, s(v, zOf C₁) = s(v, zOf C₂) → C₁ = C₂ := by
      intro C₁ hC₁ C₂ hC₂ hEq
      have hC₁_two := allowedCyclesContaining_subset_twoColoredFourCyclesContaining G L h' e₀ hC₁
      have hC₂_two := allowedCyclesContaining_subset_twoColoredFourCyclesContaining G L h' e₀ hC₂
      exact eq_of_mem_twoColoredFourCyclesContaining_of_incident hprop (hne_vz C₁ hC₁)
        (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _) hC₁_two hC₂_two
        (hmem_of_C hC₁).1 ((congrArg (· ∈ C₂) hEq).mpr (hmem_of_C hC₂).1)
    have hinj_tu : ∀ C₁ ∈ total, ∀ C₂ ∈ total, s(tOf C₁, u) = s(tOf C₂, u) → C₁ = C₂ := by
      intro C₁ hC₁ C₂ hC₂ hEq
      have hC₁_two := allowedCyclesContaining_subset_twoColoredFourCyclesContaining G L h' e₀ hC₁
      have hC₂_two := allowedCyclesContaining_subset_twoColoredFourCyclesContaining G L h' e₀ hC₂
      exact eq_of_mem_twoColoredFourCyclesContaining_of_incident hprop (hne_tu C₁ hC₁)
        (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _) hC₁_two hC₂_two
        (hmem_of_C hC₁).2.2 ((congrArg (· ∈ C₂) hEq).mpr (hmem_of_C hC₂).2.2)
    have hB1z : (B1z.ncard : ℝ) ≤ (8 * γ / ε) * d := by
      have hmaps : ∀ C ∈ B1z, zOf C ∈ O_V := by
        rintro C ⟨hC, hdeg⟩
        rcases hzt_spec C hC with ⟨-, -, -, -, -, -, hvz, -, -, -, -, -, -⟩
        refine ⟨(mem_edgeNeighborhood_verts_iff G).mpr
          ⟨s(v, zOf C), hvz, ?_, Sym2.mem_mk_right _ _⟩, hdeg⟩
        exact (edgeEdist_le_iff G).mpr
          ⟨v, Sym2.mem_mk_right _ _, v, Sym2.mem_mk_left _ _, by simp⟩
      have hinj : Set.InjOn zOf B1z :=
        fun C₁ hC₁ C₂ hC₂ hEq ↦ hinj_vz C₁ hC₁.1 C₂ hC₂.1 (by rw [hEq])
      exact (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn zOf hmaps hinj (Set.toFinite _))).trans
        (overloaded_verts_W4 hG hγ_pos hε_pos hcond hineq hP e₀)
    have hB1t : (B1t.ncard : ℝ) ≤ (8 * γ / ε) * d := by
      have hmaps : ∀ C ∈ B1t, tOf C ∈ O_V := by
        rintro C ⟨hC, hdeg⟩
        rcases hzt_spec C hC with ⟨-, -, -, -, -, -, -, -, htu, -, -, -, -⟩
        refine ⟨(mem_edgeNeighborhood_verts_iff G).mpr
          ⟨s(tOf C, u), htu, ?_, Sym2.mem_mk_left _ _⟩, hdeg⟩
        exact (edgeEdist_le_iff G).mpr
          ⟨u, Sym2.mem_mk_left _ _, u, Sym2.mem_mk_right _ _, by simp⟩
      have hinj : Set.InjOn tOf B1t :=
        fun C₁ hC₁ C₂ hC₂ hEq ↦ hinj_tu C₁ hC₁.1 C₂ hC₂.1 (by rw [hEq])
      exact (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn tOf hmaps hinj (Set.toFinite _))).trans
        (overloaded_verts_W4 hG hγ_pos hε_pos hcond hineq hP e₀)
    have hB1c : (B1c.ncard : ℝ) ≤ (4 * γ / ε) * d := by
      have hd_pos : 0 < d := lt_of_lt_of_le (pos_s_of_ineq hγ_pos hε_pos hineq) hG.le_degree
      have hcol_ex : ∀ C ∈ B1c, ∃ c : Fin d, c ∈ O_C ∧
          ∃ hvz : G.Adj v (zOf C), h ⟨s(v, zOf C), hvz⟩ = c := by
        rintro C ⟨_, hvz, hcol⟩
        exact ⟨h ⟨s(v, zOf C), hvz⟩, hcol, hvz, rfl⟩
      let colOf : Set (Sym2 V) → Fin d := fun C ↦
        if hC : C ∈ B1c then Classical.choose (hcol_ex C hC) else ⟨0, hd_pos⟩
      have hmaps : ∀ C ∈ B1c, colOf C ∈ O_C := fun C hC ↦ by
        dsimp [colOf]; split_ifs; exact (Classical.choose_spec (hcol_ex C hC)).1
      have hinj : Set.InjOn colOf B1c := fun C₁ hC₁ C₂ hC₂ hEq ↦ by
        dsimp [colOf] at hEq; split_ifs at hEq
        obtain ⟨_, hvz₁', hEq₁⟩ := Classical.choose_spec (hcol_ex C₁ hC₁)
        obtain ⟨_, hvz₂', hEq₂⟩ := Classical.choose_spec (hcol_ex C₂ hC₂)
        have hc_eq : h ⟨s(v, zOf C₁), hvz₁'⟩ = h ⟨s(v, zOf C₂), hvz₂'⟩ :=
          hEq₁.trans (hEq.trans hEq₂.symm)
        rcases hzt_spec C₁ hC₁.1 with ⟨-, -, -, -, -, -, hvz₁, _, htu₁, hC₁_eq, -, hc2₁, -⟩
        rcases hzt_spec C₂ hC₂.1 with ⟨-, -, -, -, -, -, hvz₂, _, htu₂, hC₂_eq, -, hc2₂, -⟩
        have h'eq : h'.get v (zOf C₁) hvz₁ = h'.get v (zOf C₂) hvz₂ := by
          rw [EdgeLabeling.get_eq, EdgeLabeling.get_eq]
          exact congrArg ρ hc_eq
        exact hC₁_eq.trans
          ((eq_of_isTwoColoredFourCycle_of_second_color_eq hprop hc2₁ hc2₂ h'eq).trans hC₂_eq.symm)
      exact (Nat.cast_le.mpr (Set.ncard_le_ncard_of_injOn colOf hmaps hinj (Set.toFinite _))).trans
        (overloaded_colors_W4 hG hγ_pos hε_pos hcond hineq hP e₀)
    have hconf_vert_bound : ∀ (w : V), w ∈ (e₀ : Sym2 V) →
        (({g : G.edgeSet | w ∈ (g : Sym2 V) ∧ IsConflictEdge L h' g} \ {e₀}).ncard : ℝ) ≤
          γ * s - 1 := fun w hwe ↦
      ncard_sdiff_singleton_le (hcond'.2.2.1 w) ⟨hwe, he₀_conf⟩
    have hB2vz_conf : (B2vz_conf.ncard : ℝ) ≤ γ * s - 1 := by
      have hcard : B2vz_conf.ncard ≤
          ({g : G.edgeSet | v ∈ (g : Sym2 V) ∧ IsConflictEdge L h' g} \ {e₀}).ncard := by
        refine ncard_le_ncard_of_exists_edge (fun C ↦ s(v, zOf C))
          (fun C₁ hC₁ C₂ hC₂ ↦ hinj_vz C₁ hC₁.1 C₂ hC₂.1) ?_
        rintro C ⟨hC, hvz, hconf⟩
        exact ⟨⟨s(v, zOf C), hvz⟩, ⟨⟨Sym2.mem_mk_left _ _, hconf⟩,
          fun hEq ↦ hne_vz C hC (congrArg Subtype.val hEq)⟩, rfl⟩
      exact (Nat.cast_le.mpr hcard).trans (hconf_vert_bound v (Sym2.mem_mk_right _ _))
    have hB2vz_used : (B2vz_used.ncard : ℝ) < 2 * γ * s + ε * s := by
      have hcard : B2vz_used.ncard ≤ (usedIncidentEdges G P_list v).ncard := by
        refine ncard_le_ncard_of_exists_edge (fun C ↦ s(v, zOf C))
          (fun C₁ hC₁ C₂ hC₂ ↦ hinj_vz C₁ hC₁.1 C₂ hC₂.1) ?_
        rintro C ⟨hC, hused⟩
        rcases hzt_spec C hC with ⟨-, -, -, -, -, -, hvz, _, _, -, -, -, -⟩
        exact ⟨⟨s(v, zOf C), hvz⟩, ⟨Sym2.mem_mk_left _ _, hused⟩, rfl⟩
      exact (Nat.cast_le.mpr hcard).trans_lt
        (used_deg_lt hγ_pos hε_pos hcond hineq hP he₀_conf he₀_unused (Sym2.mem_mk_right _ _))
    have hB2tu_conf : (B2tu_conf.ncard : ℝ) ≤ γ * s - 1 := by
      have hcard : B2tu_conf.ncard ≤
          ({g : G.edgeSet | u ∈ (g : Sym2 V) ∧ IsConflictEdge L h' g} \ {e₀}).ncard := by
        refine ncard_le_ncard_of_exists_edge (fun C ↦ s(tOf C, u))
          (fun C₁ hC₁ C₂ hC₂ ↦ hinj_tu C₁ hC₁.1 C₂ hC₂.1) ?_
        rintro C ⟨hC, htu, hconf⟩
        exact ⟨⟨s(tOf C, u), htu⟩, ⟨⟨Sym2.mem_mk_right _ _, hconf⟩,
          fun hEq ↦ hne_tu C hC (congrArg Subtype.val hEq)⟩, rfl⟩
      exact (Nat.cast_le.mpr hcard).trans (hconf_vert_bound u (Sym2.mem_mk_left _ _))
    have hB2tu_used : (B2tu_used.ncard : ℝ) < 2 * γ * s + ε * s := by
      have hcard : B2tu_used.ncard ≤ (usedIncidentEdges G P_list u).ncard := by
        refine ncard_le_ncard_of_exists_edge (fun C ↦ s(tOf C, u))
          (fun C₁ hC₁ C₂ hC₂ ↦ hinj_tu C₁ hC₁.1 C₂ hC₂.1) ?_
        rintro C ⟨hC, hused⟩
        rcases hzt_spec C hC with ⟨-, -, -, -, -, -, _, _, htu, -, -, -, -⟩
        exact ⟨⟨s(tOf C, u), htu⟩, ⟨Sym2.mem_mk_right _ _, hused⟩, rfl⟩
      exact (Nat.cast_le.mpr hcard).trans_lt
        (used_deg_lt hγ_pos hε_pos hcond hineq hP he₀_conf he₀_unused (Sym2.mem_mk_left _ _))
    have hbiUnion_le : ∀ F : Finset G.edgeSet,
        (∀ f ∈ F, (f : Sym2 V) ≠ (e₀ : Sym2 V) ∧ h f = h e₀) →
        ({C ∈ total | ∃ f ∈ F, (f : Sym2 V) ∈ C}).ncard ≤ 2 * F.card := by
      intro F hF
      let T_fin := htotal_fin.toFinset
      let fiber : G.edgeSet → Finset (Set (Sym2 V)) :=
        fun f ↦ T_fin.filter fun C ↦ (f : Sym2 V) ∈ C
      let S_all := F.biUnion fiber
      have hsub : {C ∈ total | ∃ f ∈ F, (f : Sym2 V) ∈ C} ⊆ (S_all : Set (Set (Sym2 V))) := by
        rintro C ⟨hC, f, hfF, hfC⟩
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
          ⟨f, hfF, Finset.mem_filter.mpr ⟨htotal_fin.mem_toFinset.mpr hC, hfC⟩⟩)
      have hnc : ({C ∈ total | ∃ f ∈ F, (f : Sym2 V) ∈ C}).ncard ≤ S_all.card :=
        (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq (Set.ncard_coe_finset S_all)
      have hsum : S_all.card ≤ ∑ f ∈ F, (fiber f).card := Finset.card_biUnion_le
      have hfib : ∑ f ∈ F, (fiber f).card ≤ ∑ _f ∈ F, 2 := by
        refine Finset.sum_le_sum fun f hf ↦ ?_
        have hcoe : (fiber f : Set (Set (Sym2 V))) = {C ∈ total | (f : Sym2 V) ∈ C} := by
          ext C
          simp only [fiber, T_fin, Finset.mem_coe, Finset.mem_filter,
            htotal_fin.mem_toFinset, Set.mem_ofPred_eq]
        rw [← Set.ncard_coe_finset (fiber f), hcoe]
        exact ncard_allowedCyclesContaining_opposite_le_two hprop (hF f hf).1 (hF f hf).2
      exact hnc.trans (hsum.trans (hfib.trans_eq (by simp [mul_comm])))
    have hcol_zt_eq : ∀ {C : Set (Sym2 V)} (hC : C ∈ total) (hzt : G.Adj (zOf C) (tOf C)),
        h ⟨s(zOf C, tOf C), hzt⟩ = h e₀ := by
      intro C hC hzt
      rcases hzt_spec C hC with ⟨-, -, -, -, -, -, _, hzt', _, -, hc1, -, -⟩
      apply ρ.injective
      change h' ⟨s(zOf C, tOf C), hzt⟩ = h' e₀
      rw [← EdgeLabeling.get_eq h' (zOf C) (tOf C) hzt,
        ← EdgeLabeling.get_eq h' u v huv, hc1]
    have hB2zt_conf : (B2zt_conf.ncard : ℝ) ≤ 2 * (γ * s - 1) := by
      let S := {f : G.edgeSet |
        (f : Sym2 V) ∈ standardMatching h (h e₀) ∩ (edgeNeighborhood G 6 e₀).edgeSet ∧
          IsConflictEdge L h' f}
      let F : Finset G.edgeSet := Finset.univ.filter fun f ↦ f ∈ S \ {e₀}
      have hF_coe : (F : Set G.edgeSet) = S \ {e₀} := by ext f; simp [F]
      have hF_prop : ∀ f ∈ F, (f : Sym2 V) ≠ (e₀ : Sym2 V) ∧ h f = h e₀ := fun f hf ↦ by
        have hfm := (Finset.mem_filter.mp hf).2
        exact ⟨fun hEq ↦ hfm.2 (Subtype.ext hEq), (mem_standardMatching_iff.mp hfm.1.1.1).2⟩
      have hBsub : B2zt_conf ⊆ {C ∈ total | ∃ f ∈ F, (f : Sym2 V) ∈ C} := by
        rintro C ⟨hC, hzt, hconf⟩
        have hW6_zt : s(zOf C, tOf C) ∈ (edgeNeighborhood G 6 e₀).edgeSet := by
          have hC_two := allowedCyclesContaining_subset_twoColoredFourCyclesContaining G L h' e₀ hC
          obtain ⟨x, hx, hxz⟩ := edist_le_one_of_mem_twoColoredFourCycle hC_two
            (hmem_of_C hC).2.1 (Sym2.mem_mk_left _ _)
          have hed : edgeEdist G (e₀ : Sym2 V) s(zOf C, tOf C) ≤ 1 :=
            (edgeEdist_le_iff G).mpr ⟨x, hx, zOf C, Sym2.mem_mk_left _ _, hxz⟩
          exact (mem_edgeSet_edgeNeighborhood_iff G).mpr ⟨hzt, hed.trans (by decide)⟩
        have hfF : ⟨s(zOf C, tOf C), hzt⟩ ∈ F := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, ⟨⟨(mem_standardMatching_iff).mpr ⟨hzt, hcol_zt_eq hC hzt⟩,
            hW6_zt⟩, hconf⟩, fun hEq ↦ hne_zt C hC (congrArg Subtype.val hEq)⟩
        exact ⟨hC, ⟨s(zOf C, tOf C), hzt⟩, hfF, (hmem_of_C hC).2.1⟩
      have hcard_B : B2zt_conf.ncard ≤ 2 * F.card :=
        (Set.ncard_le_ncard hBsub (Set.toFinite _)).trans (hbiUnion_le F hF_prop)
      have he_in : e₀ ∈ S :=
        ⟨⟨(mem_standardMatching_iff).mpr ⟨e₀.2, rfl⟩,
          self_mem_edgeSet_edgeNeighborhood G 6 e₀⟩, he₀_conf⟩
      have hM : IsStandardMatching h (standardMatching h (h e₀)) :=
        (isStandardMatching_iff_exists_eq hreg hprop_h).mpr ⟨h e₀, rfl⟩
      have hF_bound : (F.card : ℝ) ≤ γ * s - 1 := by
        rw [← Set.ncard_coe_finset F, hF_coe]
        exact ncard_sdiff_singleton_le (hcond'.2.1 e₀ (standardMatching h (h e₀)) hM) he_in
      have hcard_real : (B2zt_conf.ncard : ℝ) ≤ 2 * (F.card : ℝ) := by exact_mod_cast hcard_B
      linarith
    have hB2zt_used : (B2zt_used.ncard : ℝ) < 2 * (2 * γ * s + ε * s) := by
      let F : Finset G.edgeSet := Finset.univ.filter fun f ↦
        f ∈ usedMatchingInW G P_list h 1 e₀ (h e₀)
      have hF_coe : (F : Set G.edgeSet) = usedMatchingInW G P_list h 1 e₀ (h e₀) := by
        ext f; simp [F]
      have hF_prop : ∀ f ∈ F, (f : Sym2 V) ≠ (e₀ : Sym2 V) ∧ h f = h e₀ := fun f hf ↦ by
        have hfm := (Finset.mem_filter.mp hf).2
        exact ⟨fun hEq ↦ he₀_unused (hEq ▸ hfm.2), (mem_standardMatching_iff.mp hfm.1.1).2⟩
      have hBsub : B2zt_used ⊆ {C ∈ total | ∃ f ∈ F, (f : Sym2 V) ∈ C} := by
        rintro C ⟨hC, hused⟩
        rcases hzt_spec C hC with ⟨-, -, -, -, -, -, _, hzt, _, -, -, -, -⟩
        have hW1_zt : s(zOf C, tOf C) ∈ (edgeNeighborhood G 1 e₀).edgeSet := by
          have hC_two := allowedCyclesContaining_subset_twoColoredFourCyclesContaining G L h' e₀ hC
          obtain ⟨x, hx, hxz⟩ := edist_le_one_of_mem_twoColoredFourCycle hC_two
            (hmem_of_C hC).2.1 (Sym2.mem_mk_left _ _)
          exact (mem_edgeSet_edgeNeighborhood_iff G).mpr
            ⟨hzt, (edgeEdist_le_iff G).mpr ⟨x, hx, zOf C, Sym2.mem_mk_left _ _, hxz⟩⟩
        have hfF : ⟨s(zOf C, tOf C), hzt⟩ ∈ F := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, ⟨(mem_standardMatching_iff).mpr ⟨hzt, hcol_zt_eq hC hzt⟩,
            hW1_zt⟩, hused⟩
        exact ⟨hC, ⟨s(zOf C, tOf C), hzt⟩, hfF, (hmem_of_C hC).2.1⟩
      have hcard_B : B2zt_used.ncard ≤ 2 * F.card :=
        (Set.ncard_le_ncard hBsub (Set.toFinite _)).trans (hbiUnion_le F hF_prop)
      have hF_lt := used_matching_W1_lt hG hγ_pos hε_pos hcond hineq hP he₀_conf he₀_unused
      have hcard_real : (B2zt_used.ncard : ℝ) ≤ 2 * (F.card : ℝ) := by exact_mod_cast hcard_B
      rw [← Set.ncard_coe_finset F, hF_coe] at hcard_real
      linarith
    let B1 := B1z ∪ (B1t ∪ B1c)
    let B2v := B2vz_conf ∪ B2vz_used
    let B2t := B2tu_conf ∪ B2tu_used
    let B2z := B2zt_conf ∪ B2zt_used
    let B_all := B1 ∪ (B2v ∪ (B2t ∪ B2z))
    have hB_all_nat : B_all.ncard ≤
        B1z.ncard + B1t.ncard + B1c.ncard + B2vz_conf.ncard + B2vz_used.ncard +
          B2tu_conf.ncard + B2tu_used.ncard + B2zt_conf.ncard + B2zt_used.ncard := by
      have u1 := Set.ncard_union_le B1 (B2v ∪ (B2t ∪ B2z))
      have u2 := Set.ncard_union_le B1z (B1t ∪ B1c); have u3 := Set.ncard_union_le B1t B1c
      have u4 := Set.ncard_union_le B2v (B2t ∪ B2z); have u5 := Set.ncard_union_le B2t B2z
      have u6 := Set.ncard_union_le B2vz_conf B2vz_used
      have u7 := Set.ncard_union_le B2tu_conf B2tu_used
      have u8 := Set.ncard_union_le B2zt_conf B2zt_used
      dsimp only [B_all, B1, B2v, B2t, B2z] at u1 u2 u3 u4 u5 u6 u7 u8 ⊢
      omega
    have hB_all_real : (B_all.ncard : ℝ) <
        (20 * γ / ε) * d + 12 * γ * s + 4 * ε * s - 4 := by
      have hcast : (B_all.ncard : ℝ) ≤
          (B1z.ncard : ℝ) + (B1t.ncard : ℝ) + (B1c.ncard : ℝ) +
          (B2vz_conf.ncard : ℝ) + (B2vz_used.ncard : ℝ) +
          (B2tu_conf.ncard : ℝ) + (B2tu_used.ncard : ℝ) +
          (B2zt_conf.ncard : ℝ) + (B2zt_used.ncard : ℝ) := by exact_mod_cast hB_all_nat
      have hdiv : (8 * γ / ε) * d + (8 * γ / ε) * d + (4 * γ / ε) * d = (20 * γ / ε) * d := by
        ring
      linarith
    have htotal_gt : (B_all.ncard : ℝ) < (total.ncard : ℝ) := by
      have hc := hcond'.2.2.2 e₀
      change (1 - τ) * (s : ℝ) - 1 < (total.ncard : ℝ) at hc
      have hdist : (1 - τ) * (s : ℝ) = s - τ * s := by ring
      linarith
    have htotal_nat : B_all.ncard < total.ncard := by exact_mod_cast htotal_gt
    obtain ⟨C, hC_total, hC_not_bad⟩ :=
      Set.exists_mem_notMem_of_ncard_lt_ncard htotal_nat (Set.toFinite _)
    simp only [B_all, B1, B2v, B2t, B2z, Set.mem_union, not_or] at hC_not_bad
    rcases hC_not_bad with
      ⟨⟨hn1z, hn1t, hn1c⟩, ⟨hn2vzc, hn2vzu⟩, ⟨hn2tuc, hn2tuu⟩, ⟨hn2ztc, hn2ztu⟩⟩
    rcases hzt_spec C hC_total with
      ⟨_, _, _, _, _, _, hvz, hzt, htu, hC_eq, hc1, hc2, _⟩
    refine ⟨C, (mem_allowedCyclesContaining_iff.mp hC_total).1,
      (mem_allowedCyclesContaining_iff.mp hC_total).2, he₀_conf, he₀_unused, ?_, ?_, ?_⟩
    · intro w ⟨f, hfC, hwf⟩ hw_ne
      rw [hC_eq] at hfC
      rcases hfC with rfl | rfl | rfl | rfl
      · exact False.elim (hw_ne hwf)
      · rcases Sym2.mem_iff.mp hwf with rfl | rfl
        · exact False.elim (hw_ne (Sym2.mem_mk_right _ _))
        · exact lt_of_not_ge fun hle ↦ hn1z ⟨hC_total, hle⟩
      · rcases Sym2.mem_iff.mp hwf with rfl | rfl
        · exact lt_of_not_ge fun hle ↦ hn1z ⟨hC_total, hle⟩
        · exact lt_of_not_ge fun hle ↦ hn1t ⟨hC_total, hle⟩
      · rcases Sym2.mem_iff.mp hwf with rfl | rfl
        · exact lt_of_not_ge fun hle ↦ hn1t ⟨hC_total, hle⟩
        · exact False.elim (hw_ne (Sym2.mem_mk_left _ _))
    · intro f hfC hfc_ne
      rw [hC_eq] at hfC
      rcases hfC with hEq | hEq | hEq | hEq
      · exact False.elim (hfc_ne (congrArg h (Subtype.ext hEq)))
      · have hf_eq : f = ⟨s(v, zOf C), hvz⟩ := Subtype.ext hEq
        rw [hf_eq]; exact lt_of_not_ge fun hle ↦ hn1c ⟨hC_total, hvz, hle⟩
      · exfalso; apply hfc_ne; apply ρ.injective
        change h' f = h' e₀
        have hf_eq : f = ⟨s(zOf C, tOf C), hzt⟩ := Subtype.ext hEq
        rw [hf_eq, ← EdgeLabeling.get_eq h' (zOf C) (tOf C) hzt,
          ← EdgeLabeling.get_eq h' u v huv, hc1]
      · have hcol_eq : h f = h ⟨s(v, zOf C), hvz⟩ := by
          apply ρ.injective
          change h' f = h' ⟨s(v, zOf C), hvz⟩
          have hf_eq : f = ⟨s(tOf C, u), htu⟩ := Subtype.ext hEq
          rw [hf_eq, ← EdgeLabeling.get_eq h' (tOf C) u htu,
            ← EdgeLabeling.get_eq h' v (zOf C) hvz, hc2]
        rw [hcol_eq]; exact lt_of_not_ge fun hle ↦ hn1c ⟨hC_total, hvz, hle⟩
    · intro f hfC hfe_ne
      rw [hC_eq] at hfC
      rcases hfC with hEq | hEq | hEq | hEq
      · exact False.elim (hfe_ne hEq)
      · have hf_eq : f = ⟨s(v, zOf C), hvz⟩ := Subtype.ext hEq
        exact ⟨fun hc ↦ hn2vzc ⟨hC_total, hvz, hf_eq ▸ hc⟩,
          fun hu ↦ hn2vzu ⟨hC_total, hEq ▸ hu⟩⟩
      · have hf_eq : f = ⟨s(zOf C, tOf C), hzt⟩ := Subtype.ext hEq
        exact ⟨fun hc ↦ hn2ztc ⟨hC_total, hzt, hf_eq ▸ hc⟩,
          fun hu ↦ hn2ztu ⟨hC_total, hEq ▸ hu⟩⟩
      · have hf_eq : f = ⟨s(tOf C, u), htu⟩ := Subtype.ext hEq
        exact ⟨fun hc ↦ hn2tuc ⟨hC_total, htu, hf_eq ▸ hc⟩,
          fun hu ↦ hn2tuu ⟨hC_total, hEq ▸ hu⟩⟩

private lemma exists_covering_validList {V : Type*} [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] {d s : ℕ} {h : G.EdgeLabeling (Fin d)}
    (hG : IsStandardColoring G d s h) {ρ : Equiv.Perm (Fin d)} {γ τ ε : ℝ}
    (hγ_pos : 0 < γ) (hε_pos : 0 < ε) {L : G.edgeSet → Finset (Fin d)}
    (hcond : SatisfiesPermutedConditions G s h γ τ L (h.compRight ρ))
    (hineq : (s : ℝ) - τ * s - 12 * γ * s - 4 * ε * s - (20 * γ / ε) * d > 0) :
    ∀ k : ℕ, ∀ P_list : List (Set (Sym2 V) × G.edgeSet),
      ValidList G s h L (h.compRight ρ) ε P_list →
      Nat.card G.edgeSet - P_list.length ≤ k →
      ∃ P_fin : List (Set (Sym2 V) × G.edgeSet),
        ValidList G s h L (h.compRight ρ) ε P_fin ∧
        ∀ e : G.edgeSet, IsConflictEdge L (h.compRight ρ) e → (e : Sym2 V) ∈ usedEdges P_fin := by
  classical
  cases nonempty_fintype V
  have hstep_len : ∀ P_list : List (Set (Sym2 V) × G.edgeSet),
      ValidList G s h L (h.compRight ρ) ε P_list →
      ∀ e : G.edgeSet, IsConflictEdge L (h.compRight ρ) e → (e : Sym2 V) ∉ usedEdges P_list →
      ∃ C : Set (Sym2 V), ValidList G s h L (h.compRight ρ) ε ((C, e) :: P_list) ∧
        P_list.length + 1 ≤ Nat.card G.edgeSet := by
    intro P_list hP e he_conf he_unused
    obtain ⟨C, hstep⟩ := exists_validStep hG hγ_pos hε_pos hcond hineq hP he_conf he_unused
    have hP' : ValidList G s h L (h.compRight ρ) ε ((C, e) :: P_list) := ⟨hP, hstep⟩
    have hlen : (((C, e) :: P_list).map Prod.snd).length ≤ Nat.card G.edgeSet := by
      rw [Nat.card_eq_fintype_card]; exact (validList_nodup_snd hP').length_le_card
    simp only [List.length_map, List.length_cons] at hlen
    exact ⟨C, hP', hlen⟩
  intro k
  induction k with
  | zero =>
    intro P_list hP hk
    by_cases hcov : ∀ e : G.edgeSet,
        IsConflictEdge L (h.compRight ρ) e → (e : Sym2 V) ∈ usedEdges P_list
    · exact ⟨P_list, hP, hcov⟩
    · exfalso; push Not at hcov
      obtain ⟨e, he_conf, he_unused⟩ := hcov
      obtain ⟨_, _, hlen⟩ := hstep_len P_list hP e he_conf he_unused; omega
  | succ k ih =>
    intro P_list hP hk
    by_cases hcov : ∀ e : G.edgeSet,
        IsConflictEdge L (h.compRight ρ) e → (e : Sym2 V) ∈ usedEdges P_list
    · exact ⟨P_list, hP, hcov⟩
    · push Not at hcov
      obtain ⟨e, he_conf, he_unused⟩ := hcov
      obtain ⟨C, hP', _⟩ := hstep_len P_list hP e he_conf he_unused
      exact ih ((C, e) :: P_list) hP' (by simp only [List.length_cons]; omega)

/-! ### 5. Main Theorems: Lemma 2.2 -/

/-- **Lemma 2.2**, Mathlib-style existence statement: given a standard
$(d, s)$-edge coloring $h$, a color permutation $\rho$, and parameters $0 < \gamma, \tau,
\varepsilon < 1$ satisfying `SatisfiesPermutedConditions G s h γ τ L (h.compRight ρ)` and the
repaired step inequality $s - \tau s - 12\gamma s - 4\varepsilon s - (20\gamma / \varepsilon)d >
0$, there exists a pairwise edge-disjoint family $P$ of allowed $2$-colored $4$-cycles under
`h.compRight ρ` whose simultaneous swap avoids $L$. -/
theorem exists_swapDisjointCycles_avoidsList {V : Type*} [Finite V] {G : SimpleGraph V}
    [G.LocallyFinite] {d s : ℕ} {h : G.EdgeLabeling (Fin d)}
    (hG : IsStandardColoring G d s h) {ρ : Equiv.Perm (Fin d)} {γ τ ε : ℝ}
    (hγ_pos : 0 < γ) (_hγ_lt : γ < 1) (_hτ_pos : 0 < τ) (_hτ_lt : τ < 1)
    (hε_pos : 0 < ε) (_hε_lt : ε < 1)
    {L : G.edgeSet → Finset (Fin d)}
    (hcond : SatisfiesPermutedConditions G s h γ τ L (h.compRight ρ))
    (hineq : (s : ℝ) - τ * s - 12 * γ * s - 4 * ε * s - (20 * γ / ε) * d > 0) :
    ∃ P : Set (Set (Sym2 V)), P.PairwiseDisjoint id ∧
      (∀ C ∈ P, IsAllowedCycle G L (h.compRight ρ) C) ∧
      AvoidsList G L (swapDisjointCycles (h.compRight ρ) P) := by
  classical
  let h' := h.compRight ρ
  have hprop : G.IsProperEdgeColoring h' := (satisfiesPermutedConditions_iff.mp hcond).1
  by_cases hgs : γ * s < 1
  · refine ⟨∅, Set.pairwiseDisjoint_empty, fun _ hC ↦ False.elim hC, ?_⟩
    refine avoidsList_swapDisjointCycles hprop Set.pairwiseDisjoint_empty
      (fun _ hC ↦ False.elim hC) fun e he_conf ↦ ?_
    exfalso; obtain ⟨e_val, he⟩ := e
    induction e_val using Sym2.ind with
    | _ u v =>
      let e₀ : G.edgeSet := ⟨s(u, v), he⟩
      let S := {g : G.edgeSet | u ∈ (g : Sym2 V) ∧ IsConflictEdge L h' g}
      have hpos : 1 ≤ S.ncard := (Set.ncard_pos).mpr ⟨e₀, Sym2.mem_mk_left _ _, he_conf⟩
      have hpos_real : (1 : ℝ) ≤ (S.ncard : ℝ) := by exact_mod_cast hpos
      linarith [(satisfiesPermutedConditions_iff.mp hcond).2.2.1 u]
  · obtain ⟨P_fin, hP_valid, hP_cover⟩ :=
      exists_covering_validList hG hγ_pos hε_pos hcond hineq (Nat.card G.edgeSet) [] trivial le_rfl
    let P : Set (Set (Sym2 V)) := {C | C ∈ P_fin.map Prod.fst}
    have hdisj : P.PairwiseDisjoint id := fun C₁ hC₁ C₂ hC₂ hne ↦ by
      have hp := List.pairwise_iff_getElem.mp (validList_pairwise_disjoint hP_valid)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hC₁
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hC₂
      rcases Nat.lt_trichotomy i j with hij | rfl | hji
      · exact hp i j hi hj hij
      · exact False.elim (hne rfl)
      · exact (hp j i hj hi hji).symm
    have hallowed : ∀ C ∈ P, IsAllowedCycle G L h' C := fun C hC ↦ by
      rcases List.mem_map.mp hC with ⟨p, hp, rfl⟩; exact (validList_mem_valid hP_valid p hp).1
    have hcover : ∀ e : G.edgeSet, IsConflictEdge L h' e → ∃ C ∈ P, (e : Sym2 V) ∈ C :=
      fun e he ↦ let ⟨p, hp, hep⟩ := hP_cover e he; ⟨p.1, List.mem_map.mpr ⟨p, hp, rfl⟩, hep⟩
    exact ⟨P, hdisj, hallowed, avoidsList_swapDisjointCycles hprop hdisj hallowed hcover⟩

/-- **Lemma 2.2**: by iteratively swapping on pairwise edge-disjoint allowed
$2$-colored $4$-cycles covering every conflict edge of `h.compRight ρ`, we obtain a proper
$d$-edge coloring `swapDisjointCycles (h.compRight ρ) P` that avoids $L$. -/
theorem lemma2 {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {d s : ℕ} {h : G.EdgeLabeling (Fin d)} (hG : IsStandardColoring G d s h)
    {ρ : Equiv.Perm (Fin d)} {γ τ ε : ℝ}
    (hγ_pos : 0 < γ) (hγ_lt : γ < 1) (hτ_pos : 0 < τ) (hτ_lt : τ < 1)
    (hε_pos : 0 < ε) (hε_lt : ε < 1)
    {L : G.edgeSet → Finset (Fin d)}
    (hcond : SatisfiesPermutedConditions G s h γ τ L (h.compRight ρ))
    (hineq : (s : ℝ) - τ * s - 12 * γ * s - 4 * ε * s - (20 * γ / ε) * d > 0) :
    ∃ P : Set (Set (Sym2 V)), P.PairwiseDisjoint id ∧
      (∀ C ∈ P, IsAllowedCycle G L (h.compRight ρ) C) ∧
      AvoidsList G L (swapDisjointCycles (h.compRight ρ) P) :=
  exists_swapDisjointCycles_avoidsList hG hγ_pos hγ_lt hτ_pos hτ_lt hε_pos hε_lt hcond hineq

/-- **Lemma 2.2** under `SatisfiesPermutedConditionsLiteral` directly via
`.toSatisfiesPermutedConditions`. -/
theorem lemma2_of_literal {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite]
    {d s : ℕ} {h : G.EdgeLabeling (Fin d)} (hG : IsStandardColoring G d s h)
    {ρ : Equiv.Perm (Fin d)} {γ τ ε : ℝ}
    (hγ_pos : 0 < γ) (hγ_lt : γ < 1) (hτ_pos : 0 < τ) (hτ_lt : τ < 1)
    (hε_pos : 0 < ε) (hε_lt : ε < 1)
    {L : G.edgeSet → Finset (Fin d)}
    (hcond : SatisfiesPermutedConditionsLiteral G s h γ τ L (h.compRight ρ))
    (hineq : (s : ℝ) - τ * s - 12 * γ * s - 4 * ε * s - (20 * γ / ε) * d > 0) :
    ∃ P : Set (Set (Sym2 V)), P.PairwiseDisjoint id ∧
      (∀ C ∈ P, IsAllowedCycle G L (h.compRight ρ) C) ∧
      AvoidsList G L (swapDisjointCycles (h.compRight ρ) P) :=
  lemma2 hG hγ_pos hγ_lt hτ_pos hτ_lt hε_pos hε_lt
    hcond.toSatisfiesPermutedConditions hineq

end SwapAvoidance

end Papers.arxiv_1904_07728

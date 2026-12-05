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

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Papers.arxiv_1907_06857.Defs
public import Papers.arxiv_1907_06857.GeneralLabeling
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.1: Planar Cycle Lower Bounds for $\ell_\infty$ Embeddings (Theorem 5.1)

Formalizes Theorem 5.1 of `arXiv:1907.06857`:
1. Every unweighted cycle graph `SimpleGraph.cycleGraph m` is topologically planar
   (`SimpleGraph.IsTopologicallyPlanar`), verified via an explicit parabola straight-line drawing.
2. Exact shortest-path distance on `SimpleGraph.cycleGraph m` (`m ≥ 1`).
3. Every isometric embedding of `C_{2n}` into finite-dimensional $\ell_\infty^D$ requires at least
   `n` coordinates (`thm_planar_embedding_lb_dim`).
4. No function `α : ℕ → ℕ` allows the family of unweighted cycle graphs `{C_m}` (and hence the
   family of connected unweighted planar graphs) to be isometrically embedded into $\ell_\infty$
   (either `LinfSeq` or finite-dimensional `LinfSpace D`) with prioritized dimension `α`
   (`thm_planar_embedding_no_priority`, `thm_planar_embedding_no_priority_fin`).

## Main definitions

* `Papers.arxiv_1907_06857.cycDist`: modular shortest-path distance on `Fin m`.

## Main results

* `Papers.arxiv_1907_06857.isTopologicallyPlanar_cycleGraph`: every `SimpleGraph.cycleGraph m`
  is topologically planar (`SimpleGraph.IsTopologicallyPlanar`).
* `Papers.arxiv_1907_06857.cycleGraph_connected`: `SimpleGraph.cycleGraph m` is connected for
  every `m ≥ 1`.
* `Papers.arxiv_1907_06857.cycleGraph_dist_eq`: exact shortest-path distance formula for
  `SimpleGraph.cycleGraph m`.
* `Papers.arxiv_1907_06857.thm_planar_embedding_lb_dim`: Theorem 5.1 (Part 1).
* `thm_planar_embedding_no_priority`: Theorem 5.1 (Part 2, sequence-space $\ell_\infty$).
* `Papers.arxiv_1907_06857.thm_planar_embedding_no_priority_fin`: Theorem 5.1 (Part 2,
  finite-dimensional $\ell_\infty^D$).
-/

public section

namespace Papers.arxiv_1907_06857

/-! ### 1. Topological planarity of `SimpleGraph.cycleGraph m` -/

private lemma segment_re_im (a b : ℂ) (t : unitInterval) :
    (_root_.Path.segment a b t).re = (1 - (t : ℝ)) * a.re + (t : ℝ) * b.re ∧
    (_root_.Path.segment a b t).im = (1 - (t : ℝ)) * a.im + (t : ℝ) * b.im := by
  have h : _root_.Path.segment a b t = (1 - (t : ℝ)) • a + (t : ℝ) • b := by
    simp [_root_.Path.segment, AffineMap.lineMap_apply_module]
  rw [h]
  simp [Complex.add_re, Complex.add_im, Complex.real_smul]

private lemma parabola_havoid {m : ℕ} (ν : Fin m → ℂ)
    (hν_def : ∀ k : Fin m, ν k = ⟨(k.val : ℝ), (k.val : ℝ) ^ 2⟩)
    {u v : Fin m} (hne : u ≠ v) (w : Fin m) :
    ν w ∉ _root_.Path.segment (ν u) (ν v) '' Set.Ioo (0 : unitInterval) 1 := by
  rintro ⟨t, ht, htw⟩
  have ht0 : 0 < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  have hri := segment_re_im (ν u) (ν v) t
  have hre : (w.val : ℝ) = (1 - (t : ℝ)) * (u.val : ℝ) + (t : ℝ) * (v.val : ℝ) := by
    have h1 := congrArg Complex.re htw
    rw [hri.1, hν_def w, hν_def u, hν_def v] at h1
    exact h1.symm
  have him : (w.val : ℝ) ^ 2 =
      (1 - (t : ℝ)) * (u.val : ℝ) ^ 2 + (t : ℝ) * (v.val : ℝ) ^ 2 := by
    have h2 := congrArg Complex.im htw
    rw [hri.2, hν_def w, hν_def u, hν_def v] at h2
    exact h2.symm
  have huv_ne : (u.val : ℝ) ≠ (v.val : ℝ) := fun heq ↦ hne (Fin.ext (Nat.cast_injective heq))
  have hsq : 0 < ((u.val : ℝ) - (v.val : ℝ)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr huv_ne)
  have hprod : 0 < (t : ℝ) * (1 - (t : ℝ)) * ((u.val : ℝ) - (v.val : ℝ)) ^ 2 := by positivity
  have hid : (1 - (t : ℝ)) * (u.val : ℝ) ^ 2 + (t : ℝ) * (v.val : ℝ) ^ 2 -
      ((1 - (t : ℝ)) * (u.val : ℝ) + (t : ℝ) * (v.val : ℝ)) ^ 2 =
      (t : ℝ) * (1 - (t : ℝ)) * ((u.val : ℝ) - (v.val : ℝ)) ^ 2 := by ring
  nlinarith

/-- Every cycle graph `SimpleGraph.cycleGraph m` is topologically planar, realized by a
straight-line drawing placing vertex `k : Fin m` at `(k, k^2)` on the parabola in `ℂ`. -/
theorem isTopologicallyPlanar_cycleGraph (m : ℕ) :
    (SimpleGraph.cycleGraph m).IsTopologicallyPlanar := by
  match m with
  | 0 =>
    let ν : Fin 0 → ℂ := fun k ↦ k.elim0
    exact SimpleGraph.IsPlanarDrawing.of_unsymmetrized (ν := ν) (fun a ↦ a.elim0)
      (fun u _ _ ↦ u.elim0) (fun u _ _ ↦ u.elim0) (fun u _ _ _ ↦ u.elim0)
      (fun u _ _ _ _ _ _ ↦ u.elim0)
  | 1 =>
    let ν : Fin 1 → ℂ := fun _ ↦ 0
    exact SimpleGraph.IsPlanarDrawing.of_unsymmetrized (ν := ν)
      (fun a b _ ↦ Subsingleton.elim a b)
      (fun _ _ h ↦ False.elim (SimpleGraph.cycleGraph_one_adj h))
      (fun _ _ h ↦ False.elim (SimpleGraph.cycleGraph_one_adj h))
      (fun _ _ h _ ↦ False.elim (SimpleGraph.cycleGraph_one_adj h))
      (fun _ _ _ _ h _ _ ↦ False.elim (SimpleGraph.cycleGraph_one_adj h))
  | 2 =>
    let ν : Fin 2 → ℂ := fun k ↦ ⟨(k.val : ℝ), (k.val : ℝ) ^ 2⟩
    have hν : Function.Injective ν := fun a b hab ↦
      Fin.ext (Nat.cast_injective (congrArg Complex.re hab))
    refine SimpleGraph.IsPlanarDrawing.of_unsymmetrized hν
      (fun u v _ ↦ _root_.Path.segment (ν u) (ν v))
      (fun _ _ hadj ↦ _root_.Path.segment_injective_of_ne (hν.ne hadj.ne))
      (fun _ _ hadj w ↦ parabola_havoid ν (fun _ ↦ rfl) hadj.ne w) ?_
    intro u v u' v' hadj hadj' hne
    exfalso
    have hu := u.isLt
    have hv := v.isLt
    have hu' := u'.isLt
    have hv' := v'.isLt
    have h1 : u.val ≠ v.val := fun h ↦ hadj.ne (Fin.ext h)
    have h2 : u'.val ≠ v'.val := fun h ↦ hadj'.ne (Fin.ext h)
    apply hne
    rcases (show (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) by omega) with
        ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      rcases (show (u'.val = 0 ∧ v'.val = 1) ∨ (u'.val = 1 ∧ v'.val = 0) by omega) with
        ⟨hc, hd⟩ | ⟨hc, hd⟩
    · rw [Fin.ext (ha.trans hc.symm), Fin.ext (hb.trans hd.symm)]
    · rw [Fin.ext (ha.trans hd.symm), Fin.ext (hb.trans hc.symm), Sym2.eq_swap]
    · rw [Fin.ext (ha.trans hd.symm), Fin.ext (hb.trans hc.symm), Sym2.eq_swap]
    · rw [Fin.ext (ha.trans hc.symm), Fin.ext (hb.trans hd.symm)]
  | m' + 3 =>
    let ν : Fin (m' + 3) → ℂ := fun k ↦ ⟨(k.val : ℝ), (k.val : ℝ) ^ 2⟩
    have hν : Function.Injective ν := fun a b hab ↦
      Fin.ext (Nat.cast_injective (congrArg Complex.re hab))
    refine SimpleGraph.IsPlanarDrawing.of_unsymmetrized hν
      (fun u v _ ↦ _root_.Path.segment (ν u) (ν v))
      (fun _ _ hadj ↦ _root_.Path.segment_injective_of_ne (hν.ne hadj.ne))
      (fun _ _ hadj w ↦ parabola_havoid ν (fun _ ↦ rfl) hadj.ne w) ?_
    intro u v u' v' hadj hadj' hne
    rw [Set.disjoint_left]
    rintro z ⟨t, ht, rfl⟩ ⟨t', ht', hz'⟩
    have hedge_norm : ∀ {a b : Fin (m' + 3)} (h : (SimpleGraph.cycleGraph (m' + 3)).Adj a b)
        (s : unitInterval) (_hs : s ∈ Set.Ioo (0 : unitInterval) 1),
        let p := _root_.Path.segment (ν a) (ν b) s
        (∃ k : ℕ, k + 1 < m' + 3 ∧
            s(a.val, b.val) = s(k, k + 1) ∧
            (k : ℝ) < p.re ∧ p.re < ((k + 1 : ℕ) : ℝ) ∧
            p.im = (2 * (k : ℝ) + 1) * p.re - (k : ℝ) * ((k : ℝ) + 1)) ∨
        (s(a.val, b.val) = s(0, m' + 2) ∧
            (0 : ℝ) < p.re ∧ p.re < ((m' + 2 : ℕ) : ℝ) ∧
            p.im = ((m' + 2 : ℕ) : ℝ) * p.re) := by
      intro a b h s hs
      have hs0 : 0 < (s : ℝ) := hs.1
      have hs1 : (s : ℝ) < 1 := hs.2
      have hri := segment_re_im (ν a) (ν b) s
      have hre : (_root_.Path.segment (ν a) (ν b) s).re =
          (1 - (s : ℝ)) * (a.val : ℝ) + (s : ℝ) * (b.val : ℝ) := by
        simpa [ν] using hri.1
      have him : (_root_.Path.segment (ν a) (ν b) s).im =
          (1 - (s : ℝ)) * (a.val : ℝ) ^ 2 + (s : ℝ) * (b.val : ℝ) ^ 2 := by
        simpa [ν] using hri.2
      have hcases : (a.val + 1 = b.val) ∨ (b.val + 1 = a.val) ∨
          (a.val = 0 ∧ b.val = m' + 2) ∨ (a.val = m' + 2 ∧ b.val = 0) := by
        rw [SimpleGraph.cycleGraph_adj'] at h
        have ha := a.isLt
        have hb := b.isLt
        rcases h with h1 | h2
        · rw [Fin.val_sub] at h1
          have hmod : (m' + 3 - b.val + a.val) % (m' + 3) = 1 := h1
          by_cases hle : b.val ≤ a.val
          · have : m' + 3 - b.val + a.val = (m' + 3) + (a.val - b.val) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmod
            omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hmod
            omega
        · rw [Fin.val_sub] at h2
          have hmod : (m' + 3 - a.val + b.val) % (m' + 3) = 1 := h2
          by_cases hle : a.val ≤ b.val
          · have : m' + 3 - a.val + b.val = (m' + 3) + (b.val - a.val) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hmod
            omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hmod
            omega
      rcases hcases with hab | hba | ⟨ha0, hbM⟩ | ⟨haM, hb0⟩
      · refine Or.inl ⟨a.val, by omega, by rw [← hab], ?_, ?_, ?_⟩
        · rw [hre, ← hab, Nat.cast_add, Nat.cast_one]; nlinarith
        · rw [hre, ← hab, Nat.cast_add, Nat.cast_one]; nlinarith
        · rw [hre, him, ← hab, Nat.cast_add, Nat.cast_one]; ring
      · refine Or.inl ⟨b.val, by omega, by rw [← hba, Sym2.eq_swap], ?_, ?_, ?_⟩
        · rw [hre, ← hba, Nat.cast_add, Nat.cast_one]; nlinarith
        · rw [hre, ← hba, Nat.cast_add, Nat.cast_one]; nlinarith
        · rw [hre, him, ← hba, Nat.cast_add, Nat.cast_one]; ring
      · refine Or.inr ⟨by rw [ha0, hbM], ?_, ?_, ?_⟩
        · rw [hre, ha0, hbM]; simp only [Nat.cast_zero, mul_zero, zero_add]; positivity
        · rw [hre, ha0, hbM]; simp only [Nat.cast_zero, mul_zero, zero_add]
          have hpos : (0 : ℝ) < ((m' + 2 : ℕ) : ℝ) := by positivity
          nlinarith
        · rw [hre, him, ha0, hbM]; simp only [Nat.cast_zero, mul_zero, zero_add, sq]; ring
      · refine Or.inr ⟨by rw [haM, hb0, Sym2.eq_swap], ?_, ?_, ?_⟩
        · rw [hre, haM, hb0]; simp only [Nat.cast_zero, mul_zero, add_zero]
          have hpos : (0 : ℝ) < ((m' + 2 : ℕ) : ℝ) := by positivity
          nlinarith
        · rw [hre, haM, hb0]; simp only [Nat.cast_zero, mul_zero, add_zero]
          have hpos : (0 : ℝ) < ((m' + 2 : ℕ) : ℝ) := by positivity
          nlinarith
        · rw [hre, him, haM, hb0]; simp only [Nat.cast_zero, mul_zero, add_zero, sq]; ring
    have hne_val : s(u.val, v.val) ≠ s(u'.val, v'.val) := by
      intro heq
      apply hne
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Fin.ext h1, Fin.ext h2]
      · rw [Fin.ext h1, Fin.ext h2, Sym2.eq_swap]
    have hc1 := hedge_norm hadj t ht
    have hc2 := hedge_norm hadj' t' ht'
    rw [hz'] at hc2
    have hstrict_above : ∀ (k : ℕ) (_hk : k + 1 < m' + 3) (x : ℝ),
        (k : ℝ) < x → x < ((k + 1 : ℕ) : ℝ) →
        (2 * (k : ℝ) + 1) * x - (k : ℝ) * ((k : ℝ) + 1) < ((m' + 2 : ℕ) : ℝ) * x := by
      intro k hk x hkx hx1
      have hM : (k : ℝ) + 1 ≤ ((m' + 2 : ℕ) : ℝ) := by
        exact_mod_cast (show k + 1 ≤ m' + 2 by omega)
      have hdiff : ((m' + 2 : ℕ) : ℝ) * x -
          ((2 * (k : ℝ) + 1) * x - (k : ℝ) * ((k : ℝ) + 1)) =
          (((k : ℝ) + 1) - x) * (k : ℝ) * (((m' + 2 : ℕ) : ℝ) - (k : ℝ)) +
          (x - (k : ℝ)) * ((k : ℝ) + 1) * (((m' + 2 : ℕ) : ℝ) - ((k : ℝ) + 1)) := by ring
      have hlt1 : x < (k : ℝ) + 1 := by exact_mod_cast hx1
      have hA : 0 ≤ (((k : ℝ) + 1) - x) * (k : ℝ) * (((m' + 2 : ℕ) : ℝ) - (k : ℝ)) := by
        have hk0 : (0 : ℝ) ≤ (k : ℝ) := by positivity
        have hMk : (0 : ℝ) ≤ ((m' + 2 : ℕ) : ℝ) - (k : ℝ) := by linarith
        have h1x : 0 ≤ ((k : ℝ) + 1) - x := by linarith
        positivity
      have hB : 0 ≤ (x - (k : ℝ)) * ((k : ℝ) + 1) * (((m' + 2 : ℕ) : ℝ) - ((k : ℝ) + 1)) := by
        have hxk : 0 ≤ x - (k : ℝ) := by linarith
        have hMk1 : (0 : ℝ) ≤ ((m' + 2 : ℕ) : ℝ) - ((k : ℝ) + 1) := by linarith
        positivity
      by_cases hk0 : k = 0
      · have hMk1_pos : (0 : ℝ) < ((m' + 2 : ℕ) : ℝ) - ((k : ℝ) + 1) := by
          subst hk0; push_cast; linarith
        have hB_pos : 0 < (x - (k : ℝ)) * ((k : ℝ) + 1) * (((m' + 2 : ℕ) : ℝ) - ((k : ℝ) + 1)) := by
          have hxk : 0 < x - (k : ℝ) := by linarith
          positivity
        linarith
      · have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        have hMk_pos : (0 : ℝ) < ((m' + 2 : ℕ) : ℝ) - (k : ℝ) := by linarith
        have h1x_pos : 0 < ((k : ℝ) + 1) - x := by linarith
        have hA_pos : 0 < (((k : ℝ) + 1) - x) * (k : ℝ) * (((m' + 2 : ℕ) : ℝ) - (k : ℝ)) := by
          positivity
        linarith
    rcases hc1 with ⟨k1, hk1, he1, hlo1, hhi1, him1⟩ | ⟨he1, _, _, him1⟩
    · rcases hc2 with ⟨k2, hk2, he2, hlo2, hhi2, _⟩ | ⟨_, _, _, him2⟩
      · have hk_ne : k1 ≠ k2 := fun h ↦ hne_val (by rw [he1, he2, h])
        rcases lt_or_gt_of_ne hk_ne with hlt | hgt
        · have : ((k1 + 1 : ℕ) : ℝ) ≤ (k2 : ℝ) := by exact_mod_cast hlt
          linarith
        · have : ((k2 + 1 : ℕ) : ℝ) ≤ (k1 : ℝ) := by exact_mod_cast hgt
          linarith
      · linarith [hstrict_above k1 hk1 (_root_.Path.segment (ν u) (ν v) t).re hlo1 hhi1]
    · rcases hc2 with ⟨k2, hk2, _, hlo2, hhi2, him2⟩ | ⟨he2, _, _, _⟩
      · linarith [hstrict_above k2 hk2 (_root_.Path.segment (ν u) (ν v) t).re hlo2 hhi2]
      · exact hne_val (he1.trans he2.symm)

/-! ### 2. Exact shortest-path distance on `SimpleGraph.cycleGraph m` -/

/-- Modular shortest-path distance on `Fin m`: `min (u - v).val (v - u).val`. -/
@[expose] def cycDist {m : ℕ} (u v : Fin m) : ℕ :=
  min (u - v).val (v - u).val

private lemma fin_one_val {m' : ℕ} : (1 : Fin (m' + 2)).val = 1 := by
  change 1 % (m' + 2) = 1
  exact Nat.mod_eq_of_lt (by omega)

private lemma cycDist_step_le {m' : ℕ} (x : Fin (m' + 2)) :
    min (x + 1).val (-(x + 1)).val ≤ min x.val (-x).val + 1 := by
  have hx := x.isLt
  have hneg : ∀ y : Fin (m' + 2), (-y).val = if y.val = 0 then 0 else m' + 2 - y.val := by
    intro y
    rw [Fin.val_neg]
    by_cases hy : y.val = 0
    · have hy0 : y = 0 := Fin.ext hy
      simp [hy0]
    · have hy0 : y ≠ 0 := fun h ↦ hy (congrArg Fin.val h)
      simp [hy, hy0]
  have hadd : (x + 1).val = if x.val + 1 = m' + 2 then 0 else x.val + 1 := by
    rw [Fin.val_add, fin_one_val]
    by_cases h : x.val + 1 = m' + 2
    · simp [h]
    · simp only [h, ↓reduceIte]
      exact Nat.mod_eq_of_lt (by omega)
  rw [hneg (x + 1), hneg x, hadd]
  split_ifs <;> omega

private lemma cycDist_le_succ_of_adj {m' : ℕ} {u v w : Fin (m' + 2)}
    (h : (SimpleGraph.cycleGraph (m' + 2)).Adj u v) :
    cycDist u w ≤ cycDist v w + 1 := by
  unfold cycDist
  rw [SimpleGraph.cycleGraph_adj] at h
  rcases h with h1 | h2
  · have hu : u - w = (v - w) + 1 := by
      calc u - w = (u - v) + (v - w) := by abel
        _ = 1 + (v - w) := by rw [h1]
        _ = (v - w) + 1 := add_comm _ _
    have hw : w - u = -((v - w) + 1) := by rw [← hu, neg_sub]
    have hwv : w - v = -(v - w) := (neg_sub v w).symm
    rw [hu, hw, hwv]
    exact cycDist_step_le (v - w)
  · have hw : w - u = (w - v) + 1 := by
      calc w - u = (w - v) + (v - u) := by abel
        _ = (w - v) + 1 := by rw [h2]
    have hu : u - w = -((w - v) + 1) := by rw [← hw, neg_sub]
    have hvw : v - w = -(w - v) := (neg_sub w v).symm
    rw [hu, hw, hvw, min_comm (-((w - v) + 1)).val, min_comm (-(w - v)).val]
    exact cycDist_step_le (w - v)

private lemma cycDist_le_walk_length {m' : ℕ} {u v : Fin (m' + 2)}
    (p : (SimpleGraph.cycleGraph (m' + 2)).Walk u v) :
    cycDist u v ≤ p.length := by
  induction p with
  | nil => simp [cycDist]
  | @cons a b d hadj rest ih =>
    have hstep := cycDist_le_succ_of_adj (w := d) hadj
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma cycleGraph_exists_walk_of_sub {m' : ℕ} :
    ∀ (k : ℕ) (u v : Fin (m' + 2)), (v - u).val = k →
      ∃ p : (SimpleGraph.cycleGraph (m' + 2)).Walk u v, p.length = k := by
  intro k
  induction k with
  | zero =>
    intro u v h0
    have huv : u = v := (sub_eq_zero.mp (Fin.ext h0)).symm
    subst huv
    exact ⟨.nil, rfl⟩
  | succ k ih =>
    intro u v hsucc
    let w : Fin (m' + 2) := u + 1
    have hadj : (SimpleGraph.cycleGraph (m' + 2)).Adj u w := by
      rw [SimpleGraph.cycleGraph_adj]
      right
      simp [w]
    have hvw : (v - w).val = k := by
      have heq : v - w = (v - u) - 1 := by simp only [w]; abel
      rw [heq, Fin.val_sub, fin_one_val, hsucc]
      have hlt : k + 1 < m' + 2 := hsucc ▸ (v - u).isLt
      have hrew : m' + 2 - 1 + (k + 1) = (m' + 2) + k := by omega
      rw [hrew, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨q, hq⟩ := ih w v hvw
    exact ⟨SimpleGraph.Walk.cons hadj q, by simp [hq]⟩

/-- For every `m ≥ 1`, `SimpleGraph.cycleGraph m` is connected. -/
theorem cycleGraph_connected {m : ℕ} (hm : 1 ≤ m) :
    (SimpleGraph.cycleGraph m).Connected := by
  match m with
  | 0 => omega
  | 1 =>
    have : Nonempty (Fin 1) := ⟨0⟩
    exact SimpleGraph.Connected.mk fun u v ↦ by
      rw [Subsingleton.elim u v]
  | m' + 2 =>
    have : Nonempty (Fin (m' + 2)) := ⟨0⟩
    refine SimpleGraph.Connected.mk fun u v ↦ ?_
    obtain ⟨p, _⟩ := cycleGraph_exists_walk_of_sub (v - u).val u v rfl
    exact ⟨p⟩

/-- Exact shortest-path distance in `SimpleGraph.cycleGraph m` for `m ≥ 1`. -/
theorem cycleGraph_dist_eq {m : ℕ} (hm : 1 ≤ m) (u v : Fin m) :
    (SimpleGraph.cycleGraph m).dist u v = cycDist u v := by
  match m with
  | 0 => omega
  | 1 =>
    have huv : u = v := Subsingleton.elim u v
    subst huv
    simp [cycDist]
  | m' + 2 =>
    apply le_antisymm
    · obtain ⟨p1, hp1⟩ := cycleGraph_exists_walk_of_sub (v - u).val u v rfl
      obtain ⟨p2, hp2⟩ := cycleGraph_exists_walk_of_sub (u - v).val v u rfl
      have h1 : (SimpleGraph.cycleGraph (m' + 2)).dist u v ≤ (v - u).val :=
        hp1 ▸ SimpleGraph.dist_le p1
      have h2 : (SimpleGraph.cycleGraph (m' + 2)).dist u v ≤ (u - v).val := by
        rw [SimpleGraph.dist_comm]
        exact hp2 ▸ SimpleGraph.dist_le p2
      exact le_min h2 h1
    · obtain ⟨p, hp⟩ := (cycleGraph_connected hm u v).exists_walk_length_eq_dist
      rw [← hp]
      exact cycDist_le_walk_length p

/-! ### 3. Antipodal distances on `C_{2n}` and Theorem 5.1 -/

private lemma cycDist_even_eq {n : ℕ} (a b : Fin (2 * n)) :
    cycDist a b = min (if a.val ≤ b.val then b.val - a.val else 2 * n - (a.val - b.val))
      (if b.val ≤ a.val then a.val - b.val else 2 * n - (b.val - a.val)) := by
  unfold cycDist
  have hsub : ∀ x y : Fin (2 * n),
      (x - y).val = if y.val ≤ x.val then x.val - y.val else 2 * n - (y.val - x.val) := by
    intro x y
    rw [Fin.val_sub]
    have hx := x.isLt
    have hy := y.isLt
    by_cases h : y.val ≤ x.val
    · simp only [h, ↓reduceIte]
      have : 2 * n - y.val + x.val = 2 * n + (x.val - y.val) := by omega
      rw [this, Nat.add_mod_left]
      exact Nat.mod_eq_of_lt (by omega)
    · simp only [h, ↓reduceIte]
      have : 2 * n - y.val + x.val = 2 * n - (y.val - x.val) := by omega
      rw [this]
      exact Nat.mod_eq_of_lt (by omega)
  rw [hsub a b, hsub b a, min_comm]

private lemma cycleGraph_even_antipodal_dist {n : ℕ} (hn : 1 ≤ n) (i : Fin n) :
    (SimpleGraph.cycleGraph (2 * n)).dist ⟨i.val, by omega⟩ ⟨n + i.val, by omega⟩ = n := by
  rw [cycleGraph_dist_eq (by omega), cycDist_even_eq]
  dsimp only
  have hi := i.isLt
  split_ifs <;> omega

private lemma cycleGraph_even_cross_lt {n : ℕ} (hn : 1 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    (SimpleGraph.cycleGraph (2 * n)).dist ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ < n ∧
    (SimpleGraph.cycleGraph (2 * n)).dist ⟨i.val, by omega⟩ ⟨n + j.val, by omega⟩ < n ∧
    (SimpleGraph.cycleGraph (2 * n)).dist ⟨n + i.val, by omega⟩ ⟨j.val, by omega⟩ < n ∧
    (SimpleGraph.cycleGraph (2 * n)).dist ⟨n + i.val, by omega⟩ ⟨n + j.val, by omega⟩ < n := by
  have hi := i.isLt
  have hj := j.isLt
  have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [cycleGraph_dist_eq (by omega), cycDist_even_eq]
    dsimp only
    split_ifs <;> omega

/-- **Theorem 5.1 (Part 1, `thm:PlanarEmbeddingLB`)**: for every `n ≥ 1`, every isometric
embedding of the unweighted cycle graph `C_{2n}` (a connected topologically planar graph) into
finite-dimensional $\ell_\infty^D$ requires at least `n` coordinates (`n ≤ D`). -/
theorem thm_planar_embedding_lb_dim {n D : ℕ} (hn : 1 ≤ n)
    (f : Fin (2 * n) → LinfSpace D)
    (hiso : @IsMetricIsometry (Fin (2 * n)) (LinfSpace D)
      (simpleGraphMetricSpace (SimpleGraph.cycleGraph (2 * n))
        (cycleGraph_connected (by omega))).toPseudoMetricSpace _ f) :
    n ≤ D := by
  have hiso' := (@isMetricIsometry_iff (Fin (2 * n)) (LinfSpace D)
    (simpleGraphMetricSpace (SimpleGraph.cycleGraph (2 * n))
      (cycleGraph_connected (by omega))).toPseudoMetricSpace _ f).mp hiso
  have hD : 0 < D := by
    by_contra h0
    have hD0 : D = 0 := Nat.eq_zero_of_not_pos h0
    subst hD0
    have h := hiso' ⟨0, by omega⟩ ⟨n, by omega⟩
    rw [simpleGraphMetricSpace_dist] at h
    have hant : (SimpleGraph.cycleGraph (2 * n)).dist ⟨0, by omega⟩ ⟨n, by omega⟩ = n := by
      simpa using cycleGraph_even_antipodal_dist hn ⟨0, by omega⟩
    rw [hant] at h
    have hzero : dist (f ⟨0, by omega⟩) (f ⟨n, by omega⟩) = 0 := by
      rw [dist_linfSpace_eq_sup]; simp
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    linarith
  have hex : ∀ i : Fin n,
      ∃ c : Fin D, |f ⟨i.val, by omega⟩ c - f ⟨n + i.val, by omega⟩ c| = (n : ℝ) := by
    intro i
    obtain ⟨c, hc⟩ := exists_coord_abs_sub_eq_dist_linfSpace hD
      (f ⟨i.val, by omega⟩) (f ⟨n + i.val, by omega⟩)
    refine ⟨c, ?_⟩
    rw [hc, hiso', simpleGraphMetricSpace_dist, cycleGraph_even_antipodal_dist hn i]
  choose coord hcoord using hex
  have hinj : Function.Injective coord := by
    intro i j heq
    by_contra hij
    set c := coord i
    have hi_eq : |f ⟨i.val, by omega⟩ c - f ⟨n + i.val, by omega⟩ c| = (n : ℝ) := hcoord i
    have hj_eq : |f ⟨j.val, by omega⟩ c - f ⟨n + j.val, by omega⟩ c| = (n : ℝ) := by
      rw [heq]; exact hcoord j
    have hcross := exists_cross_abs_sub_ge_min
      (f ⟨i.val, by omega⟩ c) (f ⟨n + i.val, by omega⟩ c)
      (f ⟨j.val, by omega⟩ c) (f ⟨n + j.val, by omega⟩ c)
    rw [hi_eq, hj_eq, min_self] at hcross
    have hlip : ∀ u v : Fin (2 * n), |f u c - f v c| ≤
        ((SimpleGraph.cycleGraph (2 * n)).dist u v : ℝ) := fun u v ↦ by
      calc |f u c - f v c| ≤ dist (f u) (f v) := abs_sub_le_dist_linfSpace _ _ c
        _ = ((SimpleGraph.cycleGraph (2 * n)).dist u v : ℝ) := by
          rw [hiso' u v, simpleGraphMetricSpace_dist]
    have hlt := cycleGraph_even_cross_lt hn hij
    have h1 : |f ⟨i.val, by omega⟩ c - f ⟨j.val, by omega⟩ c| < (n : ℝ) :=
      lt_of_le_of_lt (hlip _ _) (by exact_mod_cast hlt.1)
    have h2 : |f ⟨i.val, by omega⟩ c - f ⟨n + j.val, by omega⟩ c| < (n : ℝ) :=
      lt_of_le_of_lt (hlip _ _) (by exact_mod_cast hlt.2.1)
    have h3 : |f ⟨n + i.val, by omega⟩ c - f ⟨j.val, by omega⟩ c| < (n : ℝ) :=
      lt_of_le_of_lt (hlip _ _) (by exact_mod_cast hlt.2.2.1)
    have h4 : |f ⟨n + i.val, by omega⟩ c - f ⟨n + j.val, by omega⟩ c| < (n : ℝ) :=
      lt_of_le_of_lt (hlip _ _) (by exact_mod_cast hlt.2.2.2)
    have hmax_lt := max_lt (max_lt h1 h2) (max_lt h3 h4)
    linarith
  have hcard := Fintype.card_le_of_injective coord hinj
  simpa using hcard

/-- Core contradiction for Theorem 5.1 (Part 2): for `n ≥ 2` and any priority ordering `π` of
`C_{2n}` placing `v_n` and `v_{n+1}` at positions `1` and `2`, no isometric embedding of `C_{2n}`
into `LinfSpace D` can have prioritized dimension `α` with `max (α 1) (α 2) < n`. -/
private lemma cycleGraph_no_priority_core {n D : ℕ} (hn : 2 ≤ n) (α : ℕ → ℕ)
    (hα : max (α 1) (α 2) < n)
    (π : Fin (2 * n) ≃ Fin (2 * n))
    (hπ0 : π ⟨0, by omega⟩ = ⟨n, by omega⟩)
    (hπ1 : π ⟨1, by omega⟩ = ⟨n + 1, by omega⟩)
    (f : Fin (2 * n) → LinfSpace D)
    (hiso : @IsMetricIsometry (Fin (2 * n)) (LinfSpace D)
      (simpleGraphMetricSpace (SimpleGraph.cycleGraph (2 * n))
        (cycleGraph_connected (by omega))).toPseudoMetricSpace _ f)
    (hprio : HasPrioritizedDim f π α) : False := by
  have hiso' := (@isMetricIsometry_iff (Fin (2 * n)) (LinfSpace D)
    (simpleGraphMetricSpace (SimpleGraph.cycleGraph (2 * n))
      (cycleGraph_connected (by omega))).toPseudoMetricSpace _ f).mp hiso
  have hprio' := hasPrioritizedDim_iff.mp hprio
  have hD : 0 < D := lt_of_lt_of_le (by omega) (thm_planar_embedding_lb_dim (by omega) f hiso)
  have hvanish : ∀ c : Fin D, max (α 1) (α 2) ≤ c.val →
      f ⟨n, by omega⟩ c = 0 ∧ f ⟨n + 1, by omega⟩ c = 0 := by
    intro c hc
    have h1 : f (π ⟨0, by omega⟩) c = 0 := hprio' ⟨0, by omega⟩ c (le_trans (le_max_left _ _) hc)
    have h2 : f (π ⟨1, by omega⟩) c = 0 := hprio' ⟨1, by omega⟩ c (le_trans (le_max_right _ _) hc)
    rw [hπ0] at h1
    rw [hπ1] at h2
    exact ⟨h1, h2⟩
  have hlip : ∀ (c : Fin D) (u v : Fin (2 * n)),
      |f u c - f v c| ≤ ((SimpleGraph.cycleGraph (2 * n)).dist u v : ℝ) := fun c u v ↦ by
    calc |f u c - f v c| ≤ dist (f u) (f v) := abs_sub_le_dist_linfSpace _ _ c
      _ = ((SimpleGraph.cycleGraph (2 * n)).dist u v : ℝ) := by
        rw [hiso' u v, simpleGraphMetricSpace_dist]
  have hnot_sat : ∀ (c : Fin D), max (α 1) (α 2) ≤ c.val → ∀ i : Fin n,
      |f ⟨i.val, by omega⟩ c - f ⟨n + i.val, by omega⟩ c| < (n : ℝ) := by
    intro c hc i
    obtain ⟨hvn, hvn1⟩ := hvanish c hc
    have hi := i.isLt
    by_cases hi0 : i.val = 0
    · have hv_eq : (⟨n + i.val, by omega⟩ : Fin (2 * n)) = ⟨n, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hv0_eq : (⟨i.val, by omega⟩ : Fin (2 * n)) = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hv_eq, hv0_eq, hvn, ← hvn1]
      have hd : (SimpleGraph.cycleGraph (2 * n)).dist ⟨0, by omega⟩ ⟨n + 1, by omega⟩ = n - 1 := by
        rw [cycleGraph_dist_eq (by omega), cycDist_even_eq]
        dsimp only
        split_ifs <;> omega
      have hle := hlip c ⟨0, by omega⟩ ⟨n + 1, by omega⟩
      rw [hd] at hle
      have hlt : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (show n - 1 < n by omega)
      linarith
    · have hd1 : (SimpleGraph.cycleGraph (2 * n)).dist ⟨i.val, by omega⟩ ⟨n, by omega⟩ =
          n - i.val := by
        rw [cycleGraph_dist_eq (by omega), cycDist_even_eq]
        dsimp only
        split_ifs <;> omega
      have hd2 : (SimpleGraph.cycleGraph (2 * n)).dist ⟨n + 1, by omega⟩ ⟨n + i.val, by omega⟩ =
          i.val - 1 := by
        rw [cycleGraph_dist_eq (by omega), cycDist_even_eq]
        dsimp only
        split_ifs <;> omega
      have h1 := hlip c ⟨i.val, by omega⟩ ⟨n, by omega⟩
      have h2 := hlip c ⟨n + 1, by omega⟩ ⟨n + i.val, by omega⟩
      rw [hd1] at h1
      rw [hd2] at h2
      have htri : |f ⟨i.val, by omega⟩ c - f ⟨n + i.val, by omega⟩ c| ≤
          |f ⟨i.val, by omega⟩ c - f ⟨n, by omega⟩ c| +
          |f ⟨n + 1, by omega⟩ c - f ⟨n + i.val, by omega⟩ c| := by
        rw [hvn, hvn1, sub_zero, zero_sub, abs_neg]
        simpa [sub_eq_add_neg] using
          abs_add_le (f ⟨i.val, by omega⟩ c) (-f ⟨n + i.val, by omega⟩ c)
      have hsum : ((n - i.val : ℕ) : ℝ) + ((i.val - 1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show (n - i.val) + (i.val - 1) = n - 1 by omega)
      have hlt : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (show n - 1 < n by omega)
      linarith
  have hex : ∀ i : Fin n,
      ∃ c : Fin D, |f ⟨i.val, by omega⟩ c - f ⟨n + i.val, by omega⟩ c| = (n : ℝ) := by
    intro i
    obtain ⟨c, hc⟩ := exists_coord_abs_sub_eq_dist_linfSpace hD
      (f ⟨i.val, by omega⟩) (f ⟨n + i.val, by omega⟩)
    refine ⟨c, ?_⟩
    rw [hc, hiso', simpleGraphMetricSpace_dist, cycleGraph_even_antipodal_dist (by omega) i]
  choose coord hcoord using hex
  have hcoord_lt : ∀ i : Fin n, (coord i).val < max (α 1) (α 2) := by
    intro i
    by_contra hge
    have hlt := hnot_sat (coord i) (not_lt.mp hge) i
    linarith [hcoord i]
  have hinj : Function.Injective coord := by
    intro i j heq
    by_contra hij
    set c := coord i
    have hi_eq : |f ⟨i.val, by omega⟩ c - f ⟨n + i.val, by omega⟩ c| = (n : ℝ) := hcoord i
    have hj_eq : |f ⟨j.val, by omega⟩ c - f ⟨n + j.val, by omega⟩ c| = (n : ℝ) := by
      rw [heq]; exact hcoord j
    have hcross := exists_cross_abs_sub_ge_min
      (f ⟨i.val, by omega⟩ c) (f ⟨n + i.val, by omega⟩ c)
      (f ⟨j.val, by omega⟩ c) (f ⟨n + j.val, by omega⟩ c)
    rw [hi_eq, hj_eq, min_self] at hcross
    have hlt := cycleGraph_even_cross_lt (by omega) hij
    have h1 : |f ⟨i.val, by omega⟩ c - f ⟨j.val, by omega⟩ c| < (n : ℝ) :=
      lt_of_le_of_lt (hlip c _ _) (by exact_mod_cast hlt.1)
    have h2 : |f ⟨i.val, by omega⟩ c - f ⟨n + j.val, by omega⟩ c| < (n : ℝ) :=
      lt_of_le_of_lt (hlip c _ _) (by exact_mod_cast hlt.2.1)
    have h3 : |f ⟨n + i.val, by omega⟩ c - f ⟨j.val, by omega⟩ c| < (n : ℝ) :=
      lt_of_le_of_lt (hlip c _ _) (by exact_mod_cast hlt.2.2.1)
    have h4 : |f ⟨n + i.val, by omega⟩ c - f ⟨n + j.val, by omega⟩ c| < (n : ℝ) :=
      lt_of_le_of_lt (hlip c _ _) (by exact_mod_cast hlt.2.2.2)
    have hmax_lt := max_lt (max_lt h1 h2) (max_lt h3 h4)
    linarith
  let coord' : Fin n → Fin (max (α 1) (α 2)) := fun i ↦ ⟨(coord i).val, hcoord_lt i⟩
  have hinj' : Function.Injective coord' := by
    intro i j heq
    have hval : (coord i).val = (coord j).val :=
      congrArg (fun x : Fin (max (α 1) (α 2)) ↦ x.val) heq
    exact hinj (Fin.ext hval)
  have hcard := Fintype.card_le_of_injective coord' hinj'
  simp only [Fintype.card_fin] at hcard
  omega

/-- Construct a bijection `π : Fin (2 * n) ≃ Fin (2 * n)` (`n ≥ 2`) placing `v_n` at index `0`
(priority `1`) and `v_{n+1}` at index `1` (priority `2`). -/
private def cyclePriorityEquiv {n : ℕ} (hn : 2 ≤ n) : Fin (2 * n) ≃ Fin (2 * n) :=
  (Equiv.swap (⟨0, by omega⟩ : Fin (2 * n)) ⟨n, by omega⟩).trans
    (Equiv.swap (⟨1, by omega⟩ : Fin (2 * n)) ⟨n + 1, by omega⟩)

private lemma cyclePriorityEquiv_zero {n : ℕ} (hn : 2 ≤ n) :
    cyclePriorityEquiv hn ⟨0, by omega⟩ = ⟨n, by omega⟩ := by
  dsimp [cyclePriorityEquiv]
  rw [Equiv.swap_apply_left]
  exact Equiv.swap_apply_of_ne_of_ne
    (Fin.ne_of_val_ne (by dsimp only; omega))
    (Fin.ne_of_val_ne (by dsimp only; omega))

private lemma cyclePriorityEquiv_one {n : ℕ} (hn : 2 ≤ n) :
    cyclePriorityEquiv hn ⟨1, by omega⟩ = ⟨n + 1, by omega⟩ := by
  dsimp [cyclePriorityEquiv]
  have h1 : Equiv.swap (⟨0, by omega⟩ : Fin (2 * n)) ⟨n, by omega⟩ ⟨1, by omega⟩ =
      ⟨1, by omega⟩ :=
    Equiv.swap_apply_of_ne_of_ne
      (Fin.ne_of_val_ne (by dsimp only; omega))
      (Fin.ne_of_val_ne (by dsimp only; omega))
  rw [h1, Equiv.swap_apply_left]

/-- **Theorem 5.1 (Part 2, `thm:PlanarEmbeddingLB`, sequence space $\ell_\infty$)**: there is no
function `α : ℕ → ℕ` such that every unweighted cycle graph `C_m` (`m ≥ 1`, hence every connected
unweighted planar graph) with arbitrary priority ordering `π` admits an isometric embedding into
`LinfSeq` with prioritized dimension `α`. -/
theorem thm_planar_embedding_no_priority (α : ℕ → ℕ) :
    ¬ (∀ (m : ℕ) (hm : 1 ≤ m) (π : Fin m ≃ Fin m),
      let _ := simpleGraphMetricSpace (SimpleGraph.cycleGraph m) (cycleGraph_connected hm)
      ∃ f : Fin m → LinfSeq, IsMetricIsometry f ∧ HasPrioritizedDimLp f π α) := by
  intro hall
  let n : ℕ := max (α 1) (α 2) + 2
  have hn : 2 ≤ n := by omega
  have hα : max (α 1) (α 2) < n := by omega
  obtain ⟨f, hiso, hprio⟩ := hall (2 * n) (by omega) (cyclePriorityEquiv hn)
  obtain ⟨D, g, hdist, hprioD⟩ := exists_piLp_of_hasPrioritizedDimLp hprio
  have hiso' := (@isMetricIsometry_iff (Fin (2 * n)) LinfSeq
    (simpleGraphMetricSpace (SimpleGraph.cycleGraph (2 * n))
      (cycleGraph_connected (by omega))).toPseudoMetricSpace _ f).mp hiso
  have hisoD : @IsMetricIsometry (Fin (2 * n)) (LinfSpace D)
      (simpleGraphMetricSpace (SimpleGraph.cycleGraph (2 * n))
        (cycleGraph_connected (by omega))).toPseudoMetricSpace _ g :=
    (@isMetricIsometry_iff (Fin (2 * n)) (LinfSpace D)
      (simpleGraphMetricSpace (SimpleGraph.cycleGraph (2 * n))
        (cycleGraph_connected (by omega))).toPseudoMetricSpace _ g).mpr fun u v ↦ by
      rw [hdist u v]
      exact hiso' u v
  exact cycleGraph_no_priority_core hn α hα (cyclePriorityEquiv hn)
    (cyclePriorityEquiv_zero hn) (cyclePriorityEquiv_one hn) g hisoD hprioD

/-- **Theorem 5.1 (Part 2, finite-dimensional $\ell_\infty^D$)**: there is no function
`α : ℕ → ℕ` such that every unweighted cycle graph `C_m` (`m ≥ 1`) with arbitrary priority
ordering `π` admits an isometric embedding into some `LinfSpace D` with prioritized dimension
`α`. -/
theorem thm_planar_embedding_no_priority_fin (α : ℕ → ℕ) :
    ¬ (∀ (m : ℕ) (hm : 1 ≤ m) (π : Fin m ≃ Fin m),
      let _ := simpleGraphMetricSpace (SimpleGraph.cycleGraph m) (cycleGraph_connected hm)
      ∃ (D : ℕ) (f : Fin m → LinfSpace D), IsMetricIsometry f ∧ HasPrioritizedDim f π α) := by
  intro hall
  let n : ℕ := max (α 1) (α 2) + 2
  have hn : 2 ≤ n := by omega
  have hα : max (α 1) (α 2) < n := by omega
  obtain ⟨D, f, hiso, hprio⟩ := hall (2 * n) (by omega) (cyclePriorityEquiv hn)
  exact cycleGraph_no_priority_core hn α hα (cyclePriorityEquiv hn)
    (cyclePriorityEquiv_zero hn) (cyclePriorityEquiv_one hn) f hiso hprio

end Papers.arxiv_1907_06857

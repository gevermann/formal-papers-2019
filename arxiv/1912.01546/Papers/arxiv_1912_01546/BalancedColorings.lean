module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armen R. Davtyan, Gevorg M. Minasyan,
   Petros A. Petrosyan, "On the deficiency of complete multipartite graphs", arXiv:1912.01546v1,
   https://arxiv.org/abs/1912.01546v1. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.IntervalEdgeColoring.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic

import PaperLib.Combinatorics.EdgeColoring.Factorization
import PaperLib.Combinatorics.IntervalEdgeColoring.CompleteEven
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Balanced Complete Multipartite Colorings for `arXiv:1912.01546v1`

This module proves the two paired-spectrum interval edge-coloring lemmas for balanced complete
multipartite graphs `K_{n, ..., n}` used in Section 3 (Theorems 3.5, 3.6, and 3.7) of
Davtyan--Minasyan--Petrosyan (*On the deficiency of complete multipartite graphs*,
`arXiv:1912.01546v1`), using only standard Lean axioms:

- `blowup` and `blowup_adj`: vertex blow-up of a base simple graph by independent sets of size
  `m`.
- `exists_oddPart_balanced_coloring`: paired-spectrum interval coloring of `K_{2k}(n)` (`r = 2k - 1`
  odd) via blow-up of `PaperLib.Combinatorics.IntervalEdgeColoring.CompleteEven`.
- `evenBaseGraph`, `evenBasePart`, `evenBaseGraph_adj_iff`, `evenBasePart_eq_last_iff`,
  `card_fiber_evenBasePart`, and `exists_evenSize_balanced_coloring`: paired-spectrum interval
  coloring of `K_{r+1}(2m)` (`n = 2m` even) via blow-up of a punctured round-robin
  `1`-factorization from `PaperLib.Combinatorics.EdgeColoring.Factorization`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_1912_01546

/-! ### Blow-up arithmetic and graph construction -/

section BlowupHelpers

private theorem get_symm_eq {V K : Type*} {G : SimpleGraph V} (C : G.EdgeLabeling K)
    {u v : V} (huv : G.Adj u v) (hvu : G.Adj v u) : C.get v u hvu = C.get u v huv := by
  rw [EdgeLabeling.get_eq, EdgeLabeling.get_eq]
  congr 1
  exact Subtype.ext Sym2.eq_swap

private theorem mul_add_inj {m a₁ a₂ b₁ b₂ : ℕ} (h₁ : b₁ < m) (h₂ : b₂ < m)
    (heq : a₁ * m + b₁ = a₂ * m + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have ha : a₁ = a₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (a₁ + 1) * m ≤ a₂ * m := Nat.mul_le_mul_right m hlt; nlinarith
    · have : (a₂ + 1) * m ≤ a₁ * m := Nat.mul_le_mul_right m hgt; nlinarith
  exact ⟨ha, by rw [ha] at heq; omega⟩

/-- Blow-up of a simple graph `G₀` on `W` by independent sets of size `m`. -/
def blowup {W : Type*} (G₀ : SimpleGraph W) (m : ℕ) : SimpleGraph (W × Fin m) where
  Adj u v := G₀.Adj u.1 v.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ G₀.loopless.irrefl u.1 h⟩

/-- Adjacency characterization for `blowup`. -/
@[simp]
theorem blowup_adj {W : Type*} (G₀ : SimpleGraph W) (m : ℕ) (u v : W × Fin m) :
    (blowup G₀ m).Adj u v ↔ G₀.Adj u.1 v.1 := Iff.rfl

private def blowupLabeling {W : Type*} {G₀ : SimpleGraph W}
    (f : G₀.EdgeLabeling ℕ) (m : ℕ) : (blowup G₀ m).EdgeLabeling ℕ :=
  EdgeLabeling.mk
    (fun u v h ↦ (f.get u.1 v.1 h - 1) * m + u.2.1 + v.2.1 + 1)
    (fun u v h ↦ by
      have hsym : f.get v.1 u.1 h.symm = f.get u.1 v.1 h := get_symm_eq f h h.symm
      rw [hsym]; omega)

private theorem isProperEdgeColoring_blowupLabeling {W : Type*} {G₀ : SimpleGraph W}
    {f : G₀.EdgeLabeling ℕ} (hf : G₀.IsProperEdgeColoring f)
    (hpos : ∀ u v (h : G₀.Adj u v), 1 ≤ f.get u v h) (m : ℕ) :
    (blowup G₀ m).IsProperEdgeColoring (blowupLabeling f m) := by
  rw [isProperEdgeColoring_iff_forall_adj]
  intro u v₁ v₂ h₁ h₂ heq
  have h₁' : G₀.Adj u.1 v₁.1 := h₁
  have h₂' : G₀.Adj u.1 v₂.1 := h₂
  change (f.get u.1 v₁.1 h₁' - 1) * m + u.2.1 + v₁.2.1 + 1 =
    (f.get u.1 v₂.1 h₂' - 1) * m + u.2.1 + v₂.2.1 + 1 at heq
  obtain ⟨hq, hj⟩ := mul_add_inj (a₁ := f.get u.1 v₁.1 h₁' - 1) (a₂ := f.get u.1 v₂.1 h₂' - 1)
    v₁.2.isLt v₂.2.isLt (by omega)
  have hf1 := hpos u.1 v₁.1 h₁'
  have hf2 := hpos u.1 v₂.1 h₂'
  have hfeq : f.get u.1 v₁.1 h₁' = f.get u.1 v₂.1 h₂' := by omega
  rw [EdgeLabeling.get_eq, EdgeLabeling.get_eq] at hfeq
  have hw : v₁.1 = v₂.1 :=
    (isProperEdgeColoring_iff_forall_adj.mp hf) u.1 v₁.1 v₂.1 h₁' h₂' hfeq
  exact Prod.ext hw (Fin.ext hj)

private theorem incidentColorSet_blowupLabeling {W : Type*} {G₀ : SimpleGraph W}
    {f : G₀.EdgeLabeling ℕ} {w : W} {lo hi m : ℕ} (hm : 0 < m)
    (hspec : f.incidentColorSet w = Set.Icc (lo + 1) hi) (j : Fin m) :
    (blowupLabeling f m).incidentColorSet (w, j) =
      Set.Icc (j.1 + 1 + lo * m) (j.1 + hi * m) := by
  ext x
  rw [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
  constructor
  · rintro ⟨⟨w', j'⟩, hadj, rfl⟩
    change j.1 + 1 + lo * m ≤ (f.get w w' hadj - 1) * m + j.1 + j'.1 + 1 ∧
      (f.get w w' hadj - 1) * m + j.1 + j'.1 + 1 ≤ j.1 + hi * m
    have hmem : f.get w w' hadj ∈ Set.Icc (lo + 1) hi :=
      hspec ▸ f.mem_incidentColorSet_of_adj hadj
    rw [Set.mem_Icc] at hmem
    have hlo : lo * m ≤ (f.get w w' hadj - 1) * m := Nat.mul_le_mul_right m (by omega)
    have hhi : f.get w w' hadj * m ≤ hi * m := Nat.mul_le_mul_right m hmem.2
    have hmul : (f.get w w' hadj - 1) * m + m = f.get w w' hadj * m := by
      have : f.get w w' hadj - 1 + 1 = f.get w w' hadj := by omega
      calc (f.get w w' hadj - 1) * m + m = (f.get w w' hadj - 1 + 1) * m := by ring
        _ = f.get w w' hadj * m := by rw [this]
    have hj' := j'.isLt
    omega
  · rintro ⟨hlo, hhi⟩
    set t := x - (j.1 + 1)
    have hlo_t : lo * m ≤ t := by omega
    have hhi_t : t < hi * m := by omega
    set q := t / m
    set rem := t % m
    have hdiv : m * q + rem = t := Nat.div_add_mod t m
    have hrem : rem < m := Nat.mod_lt t hm
    have hq_lo : lo ≤ q := by
      by_contra hlt
      have : (q + 1) * m ≤ lo * m := Nat.mul_le_mul_right m (by omega)
      nlinarith
    have hq_hi : q + 1 ≤ hi := by
      by_contra hgt
      have : hi * m ≤ q * m := Nat.mul_le_mul_right m (by omega)
      nlinarith
    have hmem : q + 1 ∈ f.incidentColorSet w := by rw [hspec, Set.mem_Icc]; omega
    obtain ⟨w', hadj, hcol⟩ := EdgeLabeling.mem_incidentColorSet_iff.mp hmem
    refine ⟨(w', ⟨rem, hrem⟩), hadj, ?_⟩
    change (f.get w w' hadj - 1) * m + j.1 + rem + 1 = x
    rw [hcol]
    have hqsub : q + 1 - 1 = q := Nat.add_sub_cancel q 1
    have hcomm : q * m = m * q := Nat.mul_comm q m
    rw [hqsub, hcomm]
    omega

end BlowupHelpers

/-! ### Odd `r` balanced coloring via `CompleteEven` blow-up -/

section OddPartColoring

/-- Paired-spectrum proper edge coloring of `blowup (⊤ : SimpleGraph (Fin k × Bool)) n`
for `0 < k` and `0 < n`, giving every twin vertex `((i, b), j)` incident spectrum
`[j + 1 + i * n, j + (2 * k - 1 + i) * n]`. -/
theorem exists_oddPart_balanced_coloring {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    ∃ α : (blowup (⊤ : SimpleGraph (Fin k × Bool)) n).EdgeLabeling ℕ,
      (blowup (⊤ : SimpleGraph (Fin k × Bool)) n).IsProperEdgeColoring α ∧
      ∀ (i : Fin k) (b : Bool) (j : Fin n),
        α.incidentColorSet ((i, b), j) =
          Set.Icc (j.1 + 1 + i.1 * n) (j.1 + (2 * k - 1 + i.1) * n) := by
  obtain ⟨f, e, hf, hspec⟩ :=
    exists_twinEquiv_isNormalizedIntervalEdgeColoring_completeGraph_even
      (W := Fin (2 * k)) hk (by simp)
  let iso : (⊤ : SimpleGraph (Fin k × Bool)) ≃g completeGraph (Fin (2 * k)) :=
    Iso.completeGraph e
  let f' : (⊤ : SimpleGraph (Fin k × Bool)).EdgeLabeling ℕ := f.pullback iso.toHom
  have hf'_prop : (⊤ : SimpleGraph (Fin k × Bool)).IsProperEdgeColoring f' :=
    hf.1.pullback_of_injective iso.toHom iso.injective
  have hf'_spec : ∀ (i : Fin k) (b : Bool),
      f'.incidentColorSet (i, b) = Set.Icc (i.1 + 1) (i.1 + (2 * k - 1)) := by
    intro i b
    rw [f.incidentColorSet_pullback_iso iso (i, b)]
    exact (hspec i b).1
  have hf'_pos : ∀ u v (h : (⊤ : SimpleGraph (Fin k × Bool)).Adj u v), 1 ≤ f'.get u v h := by
    intro u v h
    have hmem : f'.get u v h ∈ Set.Icc (u.1.1 + 1) (u.1.1 + (2 * k - 1)) := by
      rw [← hf'_spec u.1 u.2]
      exact f'.mem_incidentColorSet_of_adj h
    exact le_trans (Nat.le_add_left 1 u.1.1) hmem.1
  refine ⟨blowupLabeling f' n, isProperEdgeColoring_blowupLabeling hf'_prop hf'_pos n, ?_⟩
  intro i b j
  have h := incidentColorSet_blowupLabeling hn (hf'_spec i b) j
  have hcomm : i.1 + (2 * k - 1) = 2 * k - 1 + i.1 := Nat.add_comm _ _
  rwa [hcomm] at h

end OddPartColoring

/-! ### Even `n` balanced coloring via punctured round-robin `1`-factorization -/

section EvenSizeColoring

private def twinToOpt (r : ℕ) : Fin (r + 1) × Bool → Option (ZMod (2 * r + 1))
  | (⟨0, _⟩, false) => none
  | (⟨0, _⟩, true) => some 0
  | (⟨i + 1, _⟩, false) => some ((2 * i + 1 : ℕ) : ZMod (2 * r + 1))
  | (⟨i + 1, _⟩, true) => some ((2 * i + 2 : ℕ) : ZMod (2 * r + 1))

private def optToTwin (r : ℕ) : Option (ZMod (2 * r + 1)) → Fin (r + 1) × Bool
  | none => (⟨0, Nat.succ_pos r⟩, false)
  | some x => (⟨(x.val + 1) / 2, by have := x.val_lt; omega⟩, decide (x.val % 2 = 0))

private def twinOptEquiv (r : ℕ) : Fin (r + 1) × Bool ≃ Option (ZMod (2 * r + 1)) where
  toFun := twinToOpt r
  invFun := optToTwin r
  left_inv := by
    rintro ⟨⟨i, hi⟩, b⟩
    rcases i with _ | i <;> cases b
    · rfl
    · simp [twinToOpt, optToTwin]
    · have hval : (((2 * i + 1 : ℕ) : ZMod (2 * r + 1))).val = 2 * i + 1 :=
        ZMod.val_natCast_of_lt (by omega)
      simp only [twinToOpt, optToTwin, hval]
      ext <;> simp; omega
    · have hval : (((2 * i + 2 : ℕ) : ZMod (2 * r + 1))).val = 2 * i + 2 :=
        ZMod.val_natCast_of_lt (by omega)
      simp only [twinToOpt, optToTwin, hval]
      ext <;> simp; omega
  right_inv := by
    rintro (_ | x)
    · rfl
    · have hxlt := x.val_lt
      by_cases hx0 : x.val = 0
      · have hx : x = 0 := (ZMod.val_eq_zero x).mp hx0
        subst hx; simp only [optToTwin, ZMod.val_zero]; rfl
      · by_cases heven : x.val % 2 = 0
        · obtain ⟨i, hi1, hi2⟩ : ∃ i : ℕ, (x.val + 1) / 2 = i + 1 ∧ 2 * i + 2 = x.val :=
            ⟨x.val / 2 - 1, by omega, by omega⟩
          simp only [optToTwin, heven, decide_true]
          rw [show (⟨(x.val + 1) / 2, by omega⟩ : Fin (r + 1)) = ⟨i + 1, by omega⟩ from Fin.ext hi1]
          simp only [twinToOpt, hi2, ZMod.natCast_zmod_val]
        · obtain ⟨i, hi1, hi2⟩ : ∃ i : ℕ, (x.val + 1) / 2 = i + 1 ∧ 2 * i + 1 = x.val :=
            ⟨(x.val - 1) / 2, by omega, by omega⟩
          simp only [optToTwin, heven, decide_false]
          rw [show (⟨(x.val + 1) / 2, by omega⟩ : Fin (r + 1)) = ⟨i + 1, by omega⟩ from Fin.ext hi1]
          simp only [twinToOpt, hi2, ZMod.natCast_zmod_val]

private def optLevel (r : ℕ) (v : Option (ZMod (2 * r + 1))) : ℕ :=
  ((twinOptEquiv r).symm v).1.val

private theorem optLevel_twin (r : ℕ) (i : Fin (r + 1)) (b : Bool) :
    optLevel r (twinOptEquiv r (i, b)) = i.val := by
  simp [optLevel]

private theorem optLevel_le (r : ℕ) (v : Option (ZMod (2 * r + 1))) : optLevel r v ≤ r :=
  Nat.lt_succ_iff.mp ((twinOptEquiv r).symm v).1.isLt

private theorem two_mul_half_zmod (r : ℕ) :
    (2 : ZMod (2 * r + 1)) * ((r + 1 : ℕ) : ZMod (2 * r + 1)) = 1 := by
  have hcast :
      (2 : ZMod (2 * r + 1)) * ((r + 1 : ℕ) : ZMod (2 * r + 1)) =
        ((2 * r + 1 + 1 : ℕ) : ZMod (2 * r + 1)) := by push_cast; ring
  rw [hcast, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]

private def rrRound (r : ℕ) :
    ∀ u v : Option (ZMod (2 * r + 1)), u ≠ v → ZMod (2 * r + 1)
  | none, none, huv => (huv rfl).elim
  | none, some y, _ => y
  | some x, none, _ => x
  | some x, some y, _ => ((r + 1 : ℕ) : ZMod (2 * r + 1)) * (x + y)

private theorem two_mul_rrRound_some (r : ℕ) {x y : ZMod (2 * r + 1)}
    (h : (some x : Option (ZMod (2 * r + 1))) ≠ some y) :
    2 * rrRound r (some x) (some y) h = x + y := by
  calc
    2 * rrRound r (some x) (some y) h
      = (2 * ((r + 1 : ℕ) : ZMod (2 * r + 1))) * (x + y) := by dsimp [rrRound]; ring
    _ = 1 * (x + y) := by rw [two_mul_half_zmod]
    _ = x + y := one_mul _

private theorem roundRobinPartner_rrRound (r : ℕ) {u v : Option (ZMod (2 * r + 1))}
    (huv : u ≠ v) : roundRobinPartner r (rrRound r u v huv) u = v := by
  rcases u with _ | x <;> rcases v with _ | y
  · exact (huv rfl).elim
  · rfl
  · exact roundRobinPartner_some_self r x
  · have hxy : x ≠ y := fun h ↦ huv (congrArg some h)
    have h2 := two_mul_rrRound_some r huv
    have hxk : x ≠ rrRound r (some x) (some y) huv := fun h ↦ hxy (by
      have h2x : x + x = x + y := by
        calc x + x = 2 * x := by ring
          _ = 2 * rrRound r (some x) (some y) huv := congrArg (2 * ·) h
          _ = x + y := h2
      exact add_left_cancel h2x)
    rw [roundRobinPartner_some_of_ne r hxk, Option.some.injEq, h2]
    ring

private theorem rrRound_eq_of_partner (r : ℕ) {u v : Option (ZMod (2 * r + 1))}
    (huv : u ≠ v) {k : ZMod (2 * r + 1)} (hk : roundRobinPartner r k u = v) :
    rrRound r u v huv = k := by
  by_contra hne
  exact (SimpleGraph.disjoint_left.mp
    ((isKFactorization_top_option_zmod r).pairwise_disjoint hne)) u v
    (roundRobinPartner_rrRound r huv) hk

private theorem rrRound_symm (r : ℕ) {u v : Option (ZMod (2 * r + 1))}
    (huv : u ≠ v) (hvu : v ≠ u) : rrRound r v u hvu = rrRound r u v huv := by
  apply rrRound_eq_of_partner r hvu
  have hv := roundRobinPartner_rrRound r huv
  have hinv := (isOneFactor_top_roundRobinPartner r (rrRound r u v huv)).apply_apply u
  rwa [hv] at hinv

private theorem optLevel_le_rrRound_imp (r : ℕ) {u v : Option (ZMod (2 * r + 1))} (huv : u ≠ v)
    (hlt : (rrRound r u v huv).val < r) (hu : optLevel r u ≤ (rrRound r u v huv).val) :
    optLevel r v ≤ (rrRound r u v huv).val := by
  rcases u with _ | x <;> rcases v with _ | y
  · exact (huv rfl).elim
  · simp only [rrRound, optLevel, twinOptEquiv, optToTwin, Equiv.coe_fn_symm_mk] at hlt ⊢; omega
  · simp only [optLevel, twinOptEquiv, optToTwin, Equiv.coe_fn_symm_mk]; exact Nat.zero_le _
  · set k := rrRound r (some x) (some y) huv
    simp only [optLevel, twinOptEquiv, optToTwin, Equiv.coe_fn_symm_mk] at hu ⊢
    let d : ℕ := 2 * k.val - x.val
    have hd_lt : d < 2 * r + 1 := by omega
    have hsum_nat : x.val + d = 2 * k.val := by omega
    have hsum_zmod : x + (d : ZMod (2 * r + 1)) = 2 * k := by
      have hcast :
          ((x.val + d : ℕ) : ZMod (2 * r + 1)) = ((2 * k.val : ℕ) : ZMod (2 * r + 1)) :=
        congrArg Nat.cast hsum_nat
      simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] using hcast
    have hy_eq : y = (d : ZMod (2 * r + 1)) :=
      add_left_cancel ((two_mul_rrRound_some r huv).symm.trans hsum_zmod.symm)
    have hy_val : y.val = d := by rw [hy_eq]; exact ZMod.val_natCast_of_lt hd_lt
    omega

private theorem optLevel_le_rrRound_iff (r : ℕ) {u v : Option (ZMod (2 * r + 1))} (huv : u ≠ v) :
    optLevel r u ≤ (rrRound r u v huv).val ↔ optLevel r v ≤ (rrRound r u v huv).val := by
  by_cases hlt : (rrRound r u v huv).val < r
  · refine ⟨optLevel_le_rrRound_imp r huv hlt, fun hv ↦ ?_⟩
    have hlt' : (rrRound r v u huv.symm).val < r := by rwa [rrRound_symm r huv huv.symm]
    have hv' : optLevel r v ≤ (rrRound r v u huv.symm).val := by rwa [rrRound_symm r huv huv.symm]
    have hu' := optLevel_le_rrRound_imp r huv.symm hlt' hv'
    rwa [rrRound_symm r huv huv.symm] at hu'
  · exact iff_of_true ((optLevel_le r u).trans (Nat.not_lt.mp hlt))
      ((optLevel_le r v).trans (Nat.not_lt.mp hlt))

private def delRound (r : ℕ) : ZMod (2 * r + 1) :=
  ((2 * r - 1 : ℕ) : ZMod (2 * r + 1))

private theorem val_delRound {r : ℕ} (hr : 0 < r) : (delRound r).val = 2 * r - 1 :=
  ZMod.val_natCast_of_lt (by omega)

private def puncturedGraph (r : ℕ) : SimpleGraph (Option (ZMod (2 * r + 1))) where
  Adj u v := u ≠ v ∧ roundRobinPartner r (delRound r) u ≠ v
  symm := ⟨fun u v ⟨huv, hdel⟩ ↦ ⟨huv.symm, fun h ↦ hdel (by
    rw [← h, (isOneFactor_top_roundRobinPartner r (delRound r)).apply_apply v])⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private def reindexRound (r : ℕ) (k : ZMod (2 * r + 1)) : ℕ :=
  if k.val = 2 * r then 2 * r - 1 else k.val

private def evenBaseColor (r : ℕ) (u v : Option (ZMod (2 * r + 1)))
    (h : (puncturedGraph r).Adj u v) : ℕ :=
  let d := reindexRound r (rrRound r u v h.1)
  if d < optLevel r u then d + 2 * r + 1 else d + 1

private theorem evenBaseColor_symm {r : ℕ} (hr : 0 < r) (u v : Option (ZMod (2 * r + 1)))
    (h : (puncturedGraph r).Adj u v) :
    evenBaseColor r v u h.symm = evenBaseColor r u v h := by
  set k := rrRound r u v h.1
  have hsym : rrRound r v u h.symm.1 = k := rrRound_symm r h.1 h.symm.1
  simp only [evenBaseColor, hsym]
  set d := reindexRound r k
  have hiff : d < optLevel r v ↔ d < optLevel r u := by
    by_cases hkr : k.val < r
    · have hdk : d = k.val := by
        dsimp only [d, reindexRound]
        exact ite_eq_right_iff.mpr fun h' ↦ False.elim (by omega)
      rw [hdk, ← not_le, ← not_le]
      exact not_congr (optLevel_le_rrRound_iff r h.1).symm
    · have hd_ge : r ≤ d := by dsimp only [d, reindexRound]; split_ifs <;> omega
      exact iff_of_false
        (not_lt.mpr ((optLevel_le r v).trans hd_ge))
        (not_lt.mpr ((optLevel_le r u).trans hd_ge))
  simp only [hiff]

private def evenBaseLabeling {r : ℕ} (hr : 0 < r) : (puncturedGraph r).EdgeLabeling ℕ :=
  EdgeLabeling.mk (evenBaseColor r) (evenBaseColor_symm hr)

private theorem isProperEdgeColoring_evenBaseLabeling {r : ℕ} (hr : 0 < r) :
    (puncturedGraph r).IsProperEdgeColoring (evenBaseLabeling hr) := by
  rw [isProperEdgeColoring_iff_forall_adj]
  intro u v₁ v₂ h₁ h₂ heq
  change evenBaseColor r u v₁ h₁ = evenBaseColor r u v₂ h₂ at heq
  have h1' : u ≠ v₁ ∧ roundRobinPartner r (delRound r) u ≠ v₁ := h₁
  have h2' : u ≠ v₂ ∧ roundRobinPartner r (delRound r) u ≠ v₂ := h₂
  set k₁ := rrRound r u v₁ h1'.1
  set k₂ := rrRound r u v₂ h2'.1
  have hk₁_ne : k₁.val ≠ 2 * r - 1 := fun heq1 ↦
    h1'.2 ((ZMod.val_injective (2 * r + 1) (heq1.trans (val_delRound hr).symm)) ▸
      roundRobinPartner_rrRound r h1'.1)
  have hk₂_ne : k₂.val ≠ 2 * r - 1 := fun heq2 ↦
    h2'.2 ((ZMod.val_injective (2 * r + 1) (heq2.trans (val_delRound hr).symm)) ▸
      roundRobinPartner_rrRound r h2'.1)
  have hk₁_lt := k₁.val_lt; have hk₂_lt := k₂.val_lt
  have hd_eq : reindexRound r k₁ = reindexRound r k₂ := by
    have heq' : (if reindexRound r k₁ < optLevel r u then reindexRound r k₁ + 2 * r + 1
        else reindexRound r k₁ + 1) =
        (if reindexRound r k₂ < optLevel r u then reindexRound r k₂ + 2 * r + 1
        else reindexRound r k₂ + 1) := heq
    have h1 : reindexRound r k₁ < 2 * r := by dsimp only [reindexRound]; split_ifs <;> omega
    have h2 : reindexRound r k₂ < 2 * r := by dsimp only [reindexRound]; split_ifs <;> omega
    split_ifs at heq' <;> omega
  have hval_eq : k₁.val = k₂.val := by
    dsimp only [reindexRound] at hd_eq; split_ifs at hd_eq <;> omega
  have hk_eq : k₁ = k₂ := ZMod.val_injective (2 * r + 1) hval_eq
  calc v₁ = roundRobinPartner r k₁ u := (roundRobinPartner_rrRound r h1'.1).symm
    _ = roundRobinPartner r k₂ u := by rw [hk_eq]
    _ = v₂ := roundRobinPartner_rrRound r h2'.1

private theorem incidentColorSet_evenBaseLabeling {r : ℕ} (hr : 0 < r)
    (u : Option (ZMod (2 * r + 1))) :
    (evenBaseLabeling hr).incidentColorSet u =
      Set.Icc (optLevel r u + 1) (optLevel r u + 2 * r) := by
  set i := optLevel r u
  have hi : i ≤ r := optLevel_le r u
  ext c
  rw [EdgeLabeling.mem_incidentColorSet_iff, Set.mem_Icc]
  constructor
  · rintro ⟨v, hadj, rfl⟩
    change i + 1 ≤ evenBaseColor r u v hadj ∧ evenBaseColor r u v hadj ≤ i + 2 * r
    have hlt := (rrRound r u v hadj.1).val_lt
    have hne : (rrRound r u v hadj.1).val ≠ 2 * r - 1 := fun hval ↦
      hadj.2 ((ZMod.val_injective (2 * r + 1) (hval.trans (val_delRound hr).symm)) ▸
        roundRobinPartner_rrRound r hadj.1)
    have hd_lt : reindexRound r (rrRound r u v hadj.1) < 2 * r := by
      dsimp only [reindexRound]; split_ifs <;> omega
    dsimp only [evenBaseColor]
    split_ifs <;> omega
  · rintro ⟨hlo, hhi⟩
    let d : ℕ := if c ≤ 2 * r then c - 1 else c - (2 * r + 1)
    have hd_lt : d < 2 * r := by dsimp only [d]; split_ifs <;> omega
    let kNat : ℕ := if d = 2 * r - 1 then 2 * r else d
    have hkNat_lt : kNat < 2 * r + 1 := by dsimp only [kNat]; split_ifs <;> omega
    let k : ZMod (2 * r + 1) := (kNat : ZMod (2 * r + 1))
    have hk_val : k.val = kNat := ZMod.val_natCast_of_lt hkNat_lt
    have hk_ne_del : k ≠ delRound r := by
      intro heq
      have hval := congrArg ZMod.val heq
      rw [hk_val, val_delRound hr] at hval
      dsimp only [kNat] at hval; split_ifs at hval <;> omega
    set v := roundRobinPartner r k u
    have huv : u ≠ v := ((isOneFactor_top_roundRobinPartner r k).ne u).symm
    have hnotdel : roundRobinPartner r (delRound r) u ≠ v := fun heq ↦
      (SimpleGraph.disjoint_left.mp
        ((isKFactorization_top_option_zmod r).pairwise_disjoint hk_ne_del.symm)) u v heq rfl
    have hadj : (puncturedGraph r).Adj u v := ⟨huv, hnotdel⟩
    have hrr : rrRound r u v huv = k := rrRound_eq_of_partner r huv rfl
    have hreidx : reindexRound r k = d := by
      dsimp only [reindexRound]
      rw [hk_val]
      dsimp only [kNat]
      split_ifs <;> omega
    refine ⟨v, hadj, ?_⟩
    change evenBaseColor r u v hadj = c
    dsimp only [evenBaseColor]
    rw [hrr, hreidx]
    dsimp only [d]
    split_ifs <;> omega

private def delFactorIdx {r : ℕ} (hr : 0 < r) :
    Fin (r + 1) × Bool → Option (Fin (2 * r + 1))
  | (⟨p, hp⟩, b) =>
    if p < r - 1 then
      if b then some ⟨2 * r - 3 - p, by omega⟩ else some ⟨p, by omega⟩
    else if p = r - 1 then
      if b then some ⟨2 * r - 1, by omega⟩ else none
    else
      if b then some ⟨2 * r, by omega⟩ else some ⟨2 * r - 2, by omega⟩

private theorem delFactorIdx_injective {r : ℕ} (hr : 0 < r) :
    Function.Injective (delFactorIdx hr) := by
  rintro ⟨⟨p₁, hp₁⟩, b₁⟩ ⟨⟨p₂, hp₂⟩, b₂⟩ heq
  dsimp only [delFactorIdx] at heq
  cases b₁ <;> cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at heq
  all_goals split_ifs at heq with h1a h1b h2a h2b
  all_goals first
    | (rw [Option.some.injEq, Fin.mk.injEq] at heq
       refine Prod.ext (Fin.ext (by dsimp only; omega)) rfl)
    | (rw [Option.some.injEq, Fin.mk.injEq] at heq; exfalso; omega)
    | refine Prod.ext (Fin.ext (by dsimp only; omega)) rfl

private def delFactorPair {r : ℕ} (hr : 0 < r) (x : Fin (r + 1) × Bool) :
    Option (ZMod (2 * r + 1)) :=
  (delFactorIdx hr x).map fun y ↦ (y.1 : ZMod (2 * r + 1))

private theorem delFactorPair_injective {r : ℕ} (hr : 0 < r) :
    Function.Injective (delFactorPair hr) := by
  have hcast : Function.Injective (fun y : Fin (2 * r + 1) ↦ (y.1 : ZMod (2 * r + 1))) := by
    intro a b h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at hv
    exact Fin.ext hv
  exact (Option.map_injective hcast).comp (delFactorIdx_injective hr)

private noncomputable def delFactorEquiv {r : ℕ} (hr : 0 < r) :
    Fin (r + 1) × Bool ≃ Option (ZMod (2 * r + 1)) :=
  Equiv.ofBijective (delFactorPair hr)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨delFactorPair_injective hr, by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_option, ZMod.card]
        omega⟩)

private theorem roundRobinPartner_delFactorPair {r : ℕ} (hr : 0 < r) (p : Fin (r + 1)) :
    roundRobinPartner r (delRound r) (delFactorPair hr (p, false)) =
      delFactorPair hr (p, true) := by
  rcases p with ⟨p, hp⟩
  dsimp only [delFactorPair, delFactorIdx]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split_ifs with h1 h2
  · simp only [Option.map_some]
    have hne : ((p : ℕ) : ZMod (2 * r + 1)) ≠ delRound r := fun h ↦ by
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by omega), val_delRound hr] at hv; omega
    rw [roundRobinPartner_some_of_ne r hne, Option.some.injEq]
    have hcast :
        ((2 * r + 1 : ℕ) : ZMod (2 * r + 1)) +
            ((p + (2 * r - 3 - p) : ℕ) : ZMod (2 * r + 1)) =
          ((2 * (2 * r - 1) : ℕ) : ZMod (2 * r + 1)) := by
      rw [← Nat.cast_add]; exact congrArg Nat.cast (by omega)
    rw [ZMod.natCast_self, zero_add, Nat.cast_add, Nat.cast_mul] at hcast
    have hsum : ((p : ℕ) : ZMod (2 * r + 1)) + ((2 * r - 3 - p : ℕ) : ZMod (2 * r + 1)) =
        2 * delRound r := by simpa [delRound] using hcast
    exact (eq_sub_of_add_eq' hsum).symm
  · rfl
  · simp only [Option.map_some]
    have hne : (((2 * r - 2 : ℕ) : ZMod (2 * r + 1))) ≠ delRound r := fun h ↦ by
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by omega), val_delRound hr] at hv; omega
    rw [roundRobinPartner_some_of_ne r hne, Option.some.injEq]
    have hcast :
        (((2 * r - 2) + 2 * r : ℕ) : ZMod (2 * r + 1)) =
          ((2 * (2 * r - 1) : ℕ) : ZMod (2 * r + 1)) := congrArg Nat.cast (by omega)
    rw [Nat.cast_add, Nat.cast_mul] at hcast
    have hsum : (((2 * r - 2 : ℕ) : ZMod (2 * r + 1))) + (((2 * r : ℕ) : ZMod (2 * r + 1))) =
        2 * delRound r := by simpa [delRound] using hcast
    exact (eq_sub_of_add_eq' hsum).symm

private noncomputable def evenPartOf {r : ℕ} (hr : 0 < r)
    (w : Option (ZMod (2 * r + 1))) : Fin (r + 1) :=
  ((delFactorEquiv hr).symm w).1

private theorem puncturedGraph_adj_iff_evenPartOf {r : ℕ} (hr : 0 < r)
    (u v : Option (ZMod (2 * r + 1))) :
    (puncturedGraph r).Adj u v ↔ evenPartOf hr u ≠ evenPartOf hr v := by
  obtain ⟨⟨p₁, b₁⟩, rfl⟩ := (delFactorEquiv hr).surjective u
  obtain ⟨⟨p₂, b₂⟩, rfl⟩ := (delFactorEquiv hr).surjective v
  have hpart : ∀ x, evenPartOf hr (delFactorEquiv hr x) = x.1 := fun x ↦ by simp [evenPartOf]
  rw [hpart, hpart]
  change (delFactorPair hr (p₁, b₁) ≠ delFactorPair hr (p₂, b₂) ∧
    roundRobinPartner r (delRound r) (delFactorPair hr (p₁, b₁)) ≠ delFactorPair hr (p₂, b₂)) ↔
      p₁ ≠ p₂
  have hpartner : ∀ p b,
      roundRobinPartner r (delRound r) (delFactorPair hr (p, b)) = delFactorPair hr (p, !b) := by
    intro p b
    cases b
    · exact roundRobinPartner_delFactorPair hr p
    · rw [← roundRobinPartner_delFactorPair hr p]
      exact (isOneFactor_top_roundRobinPartner r (delRound r)).apply_apply _
  rw [hpartner]
  constructor
  · rintro ⟨h1, h2⟩ hp; subst hp
    cases b₁ <;> cases b₂
    · exact h1 rfl
    · exact h2 rfl
    · exact h2 rfl
    · exact h1 rfl
  · intro hp
    exact ⟨fun h ↦ hp (congrArg Prod.fst (delFactorPair_injective hr h)),
      fun h ↦ hp (congrArg Prod.fst (delFactorPair_injective hr h))⟩

private theorem evenPartOf_eq_last_iff {r : ℕ} (hr : 0 < r) (i : Fin (r + 1)) (b : Bool) :
    evenPartOf hr (twinOptEquiv r (i, b)) = Fin.last r ↔ ¬ (b = false ∨ i.1 < r - 1) := by
  have hlast_false : delFactorPair hr (Fin.last r, false) =
      twinOptEquiv r (⟨r - 1, by omega⟩, true) := by
    dsimp only [delFactorPair, delFactorIdx]
    change Option.map _ (if r < r - 1 then _ else if r = r - 1 then _
      else some (⟨2 * r - 2, by omega⟩ : Fin (2 * r + 1))) =
        twinToOpt r (⟨r - 1, by omega⟩, true)
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))]
    simp only [Option.map_some]
    rcases Nat.eq_or_lt_of_le hr with rfl | hr2
    · rfl
    · obtain ⟨t, ht⟩ : ∃ t : ℕ, r - 1 = t + 1 := ⟨r - 2, by omega⟩
      rw [show (⟨r - 1, by omega⟩ : Fin (r + 1)) = ⟨t + 1, by omega⟩ from Fin.ext ht]
      dsimp only [twinToOpt]
      rw [show 2 * r - 2 = 2 * t + 2 by omega]
  have hlast_true : delFactorPair hr (Fin.last r, true) =
      twinOptEquiv r (⟨r, by omega⟩, true) := by
    dsimp only [delFactorPair, delFactorIdx]
    change Option.map _ (if r < r - 1 then _ else if r = r - 1 then _
      else some (⟨2 * r, by omega⟩ : Fin (2 * r + 1))) =
        twinToOpt r (⟨r, by omega⟩, true)
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega)),
      ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))]
    simp only [Option.map_some]
    obtain ⟨t, ht⟩ : ∃ t : ℕ, r = t + 1 := ⟨r - 1, by omega⟩
    rw [show (⟨r, by omega⟩ : Fin (r + 1)) = ⟨t + 1, by omega⟩ from Fin.ext ht]
    dsimp only [twinToOpt]
    rw [show 2 * r = 2 * t + 2 by omega]
  have hiff_last : ∀ w : Option (ZMod (2 * r + 1)),
      evenPartOf hr w = Fin.last r ↔
        w = delFactorPair hr (Fin.last r, false) ∨ w = delFactorPair hr (Fin.last r, true) := by
    intro w
    obtain ⟨⟨p, c⟩, rfl⟩ := (delFactorEquiv hr).surjective w
    have hp : evenPartOf hr (delFactorEquiv hr (p, c)) = p := by simp [evenPartOf]
    rw [hp]
    change p = Fin.last r ↔
      delFactorPair hr (p, c) = delFactorPair hr (Fin.last r, false) ∨
        delFactorPair hr (p, c) = delFactorPair hr (Fin.last r, true)
    constructor
    · rintro rfl; cases c <;> simp
    · rintro (h | h) <;> exact congrArg Prod.fst (delFactorPair_injective hr h)
  rw [hiff_last, hlast_false, hlast_true]
  simp only [(twinOptEquiv r).injective.eq_iff, Prod.mk.injEq, Fin.ext_iff]
  have hi := i.isLt
  cases b
  · simp
  · simp; omega

/-- Transported base graph on `Fin (r + 1) × Bool` obtained by deleting one `1`-factor from
`K_{2(r + 1)}`. -/
def evenBaseGraph (r : ℕ) : SimpleGraph (Fin (r + 1) × Bool) :=
  (puncturedGraph r).comap (twinOptEquiv r)

/-- Part index `Fin (r + 1)` of a vertex `u : Fin (r + 1) × Bool` in `evenBaseGraph r`. -/
noncomputable def evenBasePart {r : ℕ} (hr : 0 < r) (u : Fin (r + 1) × Bool) : Fin (r + 1) :=
  evenPartOf hr (twinOptEquiv r u)

/-- Adjacency characterization for `evenBaseGraph r` in terms of `evenBasePart`. -/
theorem evenBaseGraph_adj_iff {r : ℕ} (hr : 0 < r) (u v : Fin (r + 1) × Bool) :
    (evenBaseGraph r).Adj u v ↔ evenBasePart hr u ≠ evenBasePart hr v :=
  puncturedGraph_adj_iff_evenPartOf hr (twinOptEquiv r u) (twinOptEquiv r v)

/-- Characterization of vertices belonging to the last part `Fin.last r` of `evenBaseGraph r`. -/
theorem evenBasePart_eq_last_iff {r : ℕ} (hr : 0 < r) (i : Fin (r + 1)) (b : Bool) :
    evenBasePart hr (i, b) = Fin.last r ↔ ¬ (b = false ∨ i.1 < r - 1) :=
  evenPartOf_eq_last_iff hr i b

/-- Every part fiber of `evenBasePart hr` lifted by `Fin m` has cardinality `2 * m`. -/
theorem card_fiber_evenBasePart {r m : ℕ} (hr : 0 < r) (q : Fin (r + 1)) :
    Fintype.card {x : (Fin (r + 1) × Bool) × Fin m // evenBasePart hr x.1 = q} = 2 * m := by
  let φ : {x : (Fin (r + 1) × Bool) × Fin m // evenBasePart hr x.1 = q} ≃ Bool × Fin m :=
    { toFun := fun ⟨⟨p, j⟩, _⟩ ↦ (((delFactorEquiv hr).symm (twinOptEquiv r p)).2, j)
      invFun := fun ⟨c, j⟩ ↦ ⟨((twinOptEquiv r).symm (delFactorEquiv hr (q, c)), j),
        by simp [evenBasePart, evenPartOf]⟩
      left_inv := by
        rintro ⟨⟨p, j⟩, hp⟩
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        have hpair : (q, ((delFactorEquiv hr).symm (twinOptEquiv r p)).2) =
            (delFactorEquiv hr).symm (twinOptEquiv r p) := Prod.ext hp.symm rfl
        rw [hpair, (delFactorEquiv hr).apply_symm_apply, (twinOptEquiv r).symm_apply_apply]
      right_inv := fun ⟨c, j⟩ ↦ by simp }
  rw [Fintype.card_congr φ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

/-- Paired-spectrum proper edge coloring of `blowup (evenBaseGraph r) m` (`r ≥ 1`, `m ≥ 1`),
giving every vertex `((i, b), j)` incident spectrum `[j + 1 + i * m, j + (2 * r + i) * m]`. -/
theorem exists_evenSize_balanced_coloring {r m : ℕ} (hr : 0 < r) (hm : 0 < m) :
    ∃ γ : (blowup (evenBaseGraph r) m).EdgeLabeling ℕ,
      (blowup (evenBaseGraph r) m).IsProperEdgeColoring γ ∧
      ∀ (i : Fin (r + 1)) (b : Bool) (j : Fin m),
        γ.incidentColorSet ((i, b), j) =
          Set.Icc (j.1 + 1 + i.1 * m) (j.1 + (2 * r + i.1) * m) := by
  let iso : evenBaseGraph r ≃g puncturedGraph r :=
    { toEquiv := twinOptEquiv r, map_rel_iff' := Iff.rfl }
  let f' : (evenBaseGraph r).EdgeLabeling ℕ := (evenBaseLabeling hr).pullback iso.toHom
  have hf'_prop : (evenBaseGraph r).IsProperEdgeColoring f' :=
    (isProperEdgeColoring_evenBaseLabeling hr).pullback_of_injective iso.toHom iso.injective
  have hf'_spec : ∀ (i : Fin (r + 1)) (b : Bool),
      f'.incidentColorSet (i, b) = Set.Icc (i.1 + 1) (i.1 + 2 * r) := by
    intro i b
    rw [(evenBaseLabeling hr).incidentColorSet_pullback_iso iso (i, b)]
    change (evenBaseLabeling hr).incidentColorSet (twinOptEquiv r (i, b)) = _
    rw [incidentColorSet_evenBaseLabeling hr, optLevel_twin]
  have hf'_pos : ∀ u v (h : (evenBaseGraph r).Adj u v), 1 ≤ f'.get u v h := by
    intro u v h
    have hmem : f'.get u v h ∈ Set.Icc (u.1.1 + 1) (u.1.1 + 2 * r) := by
      rw [← hf'_spec u.1 u.2]
      exact f'.mem_incidentColorSet_of_adj h
    exact le_trans (Nat.le_add_left 1 u.1.1) hmem.1
  refine ⟨blowupLabeling f' m, isProperEdgeColoring_blowupLabeling hf'_prop hf'_pos m, ?_⟩
  intro i b j
  have h := incidentColorSet_blowupLabeling hm (hf'_spec i b) j
  have hcomm : i.1 + 2 * r = 2 * r + i.1 := Nat.add_comm _ _
  rwa [hcomm] at h

end EvenSizeColoring

end Papers.arxiv_1912_01546

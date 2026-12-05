module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Garlík, "Resolution Lower Bounds for
   Refutation Statements", lipics-mfcs-2019-37, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2019.37. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2019_37.Prelims
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# Levelled Resolution Refutations and Propositional Refutation Statements

Formalizes Section 3 (Definition 6, Proposition 7, and clauses (1)–(15) of `REF_{s,t}^F`) of
Michal Garlík, *Resolution Lower Bounds for Refutation Statements* (LIPIcs MFCS 2019,
`doi:10.4230/LIPIcs.MFCS.2019.37`).

## Main definitions

* `cnfOfFamily`: converts an indexed family `F : Fin r → Clause (Fin n)` into a `CNF (Fin n)`.
* `LevelledResRefutation`: a resolution refutation of `s` levels of `t` clauses (Definition 6).
* `RefVar`, `refFormula`: variables and all 15 clause families (1)–(15) of `REF_{s,t}^F`.

## Main results

* `proposition7_levelled_simulation`: height-preserving quadratic simulation of resolution by
  levelled resolution (`h` levels of `3 * s` clauses, Proposition 7).
* `refFormula_satisfiable_of_nonTaut_levelled`: any non-tautological levelled refutation yields a
  satisfying assignment of `REF_{s,t}^F`.
* `refutableInSize_ref_of_subfamily`: restricting `I`-variables to a subfamily of `F` preserves
  resolution refutation size.
-/

public section

namespace Papers.lipics_mfcs_2019_37

open Cslib.Logic.PL

/-! ### Indexed CNF families and Definition 6 -/

/-- The CNF formed by listing an indexed family of `r` clauses in `n` variables. -/
def cnfOfFamily {n r : ℕ} (F : Fin r → Clause (Fin n)) : CNF (Fin n) :=
  (List.finRange r).map F

/-- Membership in `cnfOfFamily F`. -/
@[simp] theorem mem_cnfOfFamily {n r : ℕ} {F : Fin r → Clause (Fin n)} {c : Clause (Fin n)} :
    c ∈ cnfOfFamily F ↔ ∃ m : Fin r, F m = c := by
  simp [cnfOfFamily]

/-- Length of `cnfOfFamily F`. -/
@[simp] theorem length_cnfOfFamily {n r : ℕ} (F : Fin r → Clause (Fin n)) :
    (cnfOfFamily F).length = r := by
  simp [cnfOfFamily]

/-- **Definition 6**: a resolution refutation of `F` of `s` levels of `t` clauses (`1 ≤ s`,
`1 ≤ t`), where level `0` clauses weaken clauses of `F`, level `i + 1` clauses weaken resolvents
of two clauses from level `i`, and the final clause `(s - 1, t - 1)` is empty. -/
structure LevelledResRefutation {n r : ℕ} (F : Fin r → Clause (Fin n)) (s t : ℕ) where
  /-- At least one level. -/
  hs : 0 < s
  /-- At least one clause per level. -/
  ht : 0 < t
  /-- Matrix of clauses `C_{i, j}` indexed by `(i, j) ∈ Fin s × Fin t`. -/
  clause : Fin s → Fin t → Clause (Fin n)
  /-- Level 1 (0-based `0`) clauses are weakenings of clauses of `F`. -/
  levelZero : ∀ j : Fin t, ∃ m : Fin r, Clause.IsWeakening (clause ⟨0, hs⟩ j) (F m)
  /-- Level `i + 1` clauses are weakenings of resolvents of two clauses from level `i`. -/
  levelStep : ∀ (i : Fin (s - 1)) (j : Fin t),
    ∃ (j₁ j₂ : Fin t) (k : Fin n),
      Clause.IsResWeakOf (clause ⟨i.val + 1, by omega⟩ j)
        (clause ⟨i.val, by omega⟩ j₁) (clause ⟨i.val, by omega⟩ j₂) k
  /-- The final clause `C_{s, t}` is empty. -/
  finalEmpty : clause ⟨s - 1, by omega⟩ ⟨t - 1, by omega⟩ = []

/-- Predicate asserting that `F` has a resolution refutation of `s` levels of `t` clauses. -/
def HasLevelledResRefutation {n r : ℕ} (F : Fin r → Clause (Fin n)) (s t : ℕ) : Prop :=
  Nonempty (LevelledResRefutation F s t)

/-! ### Proposition 7: Height-preserving simulation by levelled resolution -/

/-- A non-tautological clause of width at most `n - 1` on `Fin n` (`1 ≤ n`) omits some variable. -/
private theorem exists_unused_var {n : ℕ} (hn : 1 ≤ n) {c : Clause (Fin n)}
    (hw : c.width ≤ n - 1) : ∃ k : Fin n, (k, true) ∉ c ∧ (k, false) ∉ c := by
  have hcard : (c.toFinset.image Prod.fst).card < (Finset.univ : Finset (Fin n)).card := by
    calc (c.toFinset.image Prod.fst).card ≤ c.toFinset.card := Finset.card_image_le
      _ ≤ n - 1 := hw
      _ < n := by omega
      _ = (Finset.univ : Finset (Fin n)).card := by simp
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨k, fun ht => hk ?_, fun hf => hk ?_⟩
  · exact Finset.mem_image.2 ⟨(k, true), List.mem_toFinset.2 ht, rfl⟩
  · exact Finset.mem_image.2 ⟨(k, false), List.mem_toFinset.2 hf, rfl⟩

/-- The resolvent of two non-tautological clauses on `x` (when non-tautological) has width at most
`n - 1`. -/
private theorem width_resolvent_le_pred {n : ℕ} {c₁ c₂ : Clause (Fin n)} {x : Fin n}
    (hnt₁ : Clause.IsNonTaut c₁) (hnt₂ : Clause.IsNonTaut c₂)
    (hx₁ : (x, true) ∈ c₁) (hx₂ : (x, false) ∈ c₂)
    (hntr : Clause.IsNonTaut (c₁.resolvent c₂ x)) :
    (c₁.resolvent c₂ x).width ≤ n - 1 := by
  let R := c₁.resolvent c₂ x
  have hnox : ∀ l ∈ R, l.1 ≠ x := by
    rintro ⟨u, b⟩ hl rfl
    rcases Clause.mem_resolvent.1 hl with ⟨h1, hne1⟩ | ⟨h2, hne2⟩
    · cases b
      · exact hnt₁ u ⟨hx₁, h1⟩
      · exact hne1 rfl
    · cases b
      · exact hne2 rfl
      · exact hnt₂ u ⟨h2, hx₂⟩
  have hinj : Set.InjOn Prod.fst (R.toFinset : Set (Literal (Fin n))) := by
    rintro ⟨u₁, b₁⟩ h1 ⟨u₂, b₂⟩ h2 (rfl : u₁ = u₂)
    have h1' : (u₁, b₁) ∈ R := List.mem_toFinset.1 h1
    have h2' : (u₁, b₂) ∈ R := List.mem_toFinset.1 h2
    cases b₁ <;> cases b₂
    · rfl
    · exact absurd ⟨h2', h1'⟩ (hntr u₁)
    · exact absurd ⟨h1', h2'⟩ (hntr u₁)
    · rfl
  have hsub : R.toFinset.image Prod.fst ⊆ (Finset.univ : Finset (Fin n)).erase x := by
    intro u hu
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hu
    exact Finset.mem_erase.2 ⟨hnox l (List.mem_toFinset.1 hl), Finset.mem_univ _⟩
  calc R.width = R.toFinset.card := rfl
    _ = (R.toFinset.image Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.univ : Finset (Fin n)).erase x).card := Finset.card_le_card hsub
    _ = n - 1 := by simp

/-- Cleaned line data used in the proof of Proposition 7. -/
private inductive CleanLine (n r s : ℕ)
  | taut
  | ok (c : Clause (Fin n)) (lvl : ℕ)
      (orig : Sum (Fin r) (Fin s × Fin s × Fin n))

/-- Invariant for the prefix cleaning construction in Proposition 7. -/
private def CleanInv {n r : ℕ} (F : Fin r → Clause (Fin n))
    (π : ResWeakProof (cnfOfFamily F)) (k : ℕ)
    (clean : ∀ i < k, CleanLine n r π.clauses.length) : Prop :=
  ∀ i (hi : i < k) (hlt : i < π.clauses.length),
    match clean i hi with
    | .taut => ¬ Clause.IsNonTaut (π.clauses[i]'hlt)
    | .ok c lvl orig =>
      Clause.IsNonTaut c ∧ c.width ≤ n - 1 ∧ Clause.IsWeakening (π.clauses[i]'hlt) c ∧
      1 ≤ lvl ∧ lvl ≤ π.heightAt ⟨i, hlt⟩ ∧
      match orig with
      | .inl m => lvl = 1 ∧ Clause.IsWeakening c (F m)
      | .inr (v, w, x) =>
        ∃ (hv : v.val < i) (hw : w.val < i),
          match clean v.val (hv.trans hi), clean w.val (hw.trans hi) with
          | .ok cv lv _, .ok cw lw _ =>
            lv < lvl ∧ lw < lvl ∧ Clause.IsResWeakOf c cv cw x
          | _, _ => False

/-- Inductive prefix cleaning: removes tautologies and keeps width `≤ n - 1` without increasing
line heights. -/
private theorem exists_clean_prefix {n r : ℕ} {F : Fin r → Clause (Fin n)}
    (hF : ∀ m : Fin r, (F m).width ≤ n - 1) (π : ResWeakProof (cnfOfFamily F)) :
    ∀ k, k ≤ π.clauses.length →
      ∃ clean : ∀ i < k, CleanLine n r π.clauses.length, CleanInv F π k clean := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk
    obtain ⟨clean, hinv⟩ := ih (Nat.le_of_succ_le hk)
    have hval := π.valid ⟨k, hk⟩
    have hstep_k : ∃ line : CleanLine n r π.clauses.length,
        match line with
        | .taut => ¬ Clause.IsNonTaut (π.clauses[k]'hk)
        | .ok c lvl orig =>
          Clause.IsNonTaut c ∧ c.width ≤ n - 1 ∧ Clause.IsWeakening (π.clauses[k]'hk) c ∧
          1 ≤ lvl ∧ lvl ≤ π.heightAt ⟨k, hk⟩ ∧
          match orig with
          | .inl m => lvl = 1 ∧ Clause.IsWeakening c (F m)
          | .inr (v, w, x) =>
            ∃ (hv : v.val < k) (hw : w.val < k),
              match clean v.val hv, clean w.val hw with
              | .ok cv lv _, .ok cw lw _ =>
                lv < lvl ∧ lw < lvl ∧ Clause.IsResWeakOf c cv cw x
              | _, _ => False := by
      cases hs : π.steps ⟨k, hk⟩ with
      | ax d =>
        rw [hs] at hval
        obtain ⟨hd_mem, hwk⟩ := hval
        obtain ⟨m, rfl⟩ := mem_cnfOfFamily.1 hd_mem
        by_cases hnt : Clause.IsNonTaut (F m)
        · refine ⟨.ok (F m) 1 (.inl m), hnt, hF m, hwk, le_rfl, ?_, rfl, fun _ hl => hl⟩
          rw [π.heightAt_ax hs]
        · exact ⟨.taut, fun hntk => hnt (hntk.of_weakening hwk)⟩
      | res v w x =>
        rw [hs] at hval
        obtain ⟨hv, hw, hx₁, hx₂, hwk⟩ := hval
        obtain ⟨hv', hw', hht⟩ := π.heightAt_res hs
        have hinv_v := hinv v hv (hv.trans hk)
        have hinv_w := hinv w hw (hw.trans hk)
        have hcopy : ∀ (u : ℕ) (hu : u < k),
            u = v ∨ u = w →
            Clause.IsWeakening (π.clauses[k]'hk) (π.clauses[u]'(hu.trans hk)) →
            ∃ line : CleanLine n r π.clauses.length,
              match line with
              | .taut => ¬ Clause.IsNonTaut (π.clauses[k]'hk)
              | .ok c lvl orig =>
                Clause.IsNonTaut c ∧ c.width ≤ n - 1 ∧ Clause.IsWeakening (π.clauses[k]'hk) c ∧
                1 ≤ lvl ∧ lvl ≤ π.heightAt ⟨k, hk⟩ ∧
                match orig with
                | .inl m => lvl = 1 ∧ Clause.IsWeakening c (F m)
                | .inr (v₀, w₀, x₀) =>
                  ∃ (hv₀ : v₀.val < k) (hw₀ : w₀.val < k),
                    match clean v₀.val hv₀, clean w₀.val hw₀ with
                    | .ok cv lv _, .ok cw lw _ =>
                      lv < lvl ∧ lw < lvl ∧ Clause.IsResWeakOf c cv cw x₀
                    | _, _ => False := by
          intro u hu huv hsub_u
          have hinv_u := hinv u hu (hu.trans hk)
          have hht_u : π.heightAt ⟨u, hu.trans hk⟩ ≤ π.heightAt ⟨k, hk⟩ := by
            rcases huv with rfl | rfl <;> omega
          cases hcu : clean u hu with
          | taut =>
            rw [hcu] at hinv_u
            exact ⟨.taut, fun hntk => hinv_u (hntk.of_weakening hsub_u)⟩
          | ok c lvl orig =>
            rw [hcu] at hinv_u
            obtain ⟨hntc, hwc, hwkc, h1, hle, horig⟩ := hinv_u
            refine ⟨.ok c lvl orig, hntc, hwc, fun l hl => hsub_u l (hwkc l hl),
              h1, hle.trans hht_u, ?_⟩
            cases orig with
            | inl m => exact horig
            | inr p =>
              obtain ⟨v₀, w₀, x₀⟩ := p
              obtain ⟨hv₀, hw₀, hres₀⟩ := horig
              exact ⟨hv₀.trans hu, hw₀.trans hu, hres₀⟩
        cases hcv : clean v hv with
        | taut =>
          rw [hcv] at hinv_v
          rw [Clause.isNonTaut_iff] at hinv_v
          push Not at hinv_v
          obtain ⟨y, hyt, hyf⟩ := hinv_v
          by_cases hyx : y = x
          · subst hyx
            have hxf : (y, false) ∈ π.clauses[k]'hk :=
              hwk _ (Clause.mem_resolvent.2 (Or.inl ⟨hyf, by simp⟩))
            refine hcopy w hw (Or.inr rfl) fun l hl => ?_
            by_cases hly : l = (y, false)
            · exact hly ▸ hxf
            · exact hwk l (Clause.mem_resolvent.2 (Or.inr ⟨hl, hly⟩))
          · refine ⟨.taut, fun hntk => hntk y ⟨?_, ?_⟩⟩
            · exact hwk _ (Clause.mem_resolvent.2 (Or.inl ⟨hyt, by simp [hyx]⟩))
            · exact hwk _ (Clause.mem_resolvent.2 (Or.inl ⟨hyf, by simp [hyx]⟩))
        | ok cv lv origv =>
          rw [hcv] at hinv_v
          obtain ⟨hntv, _, hwkv, h1v, hlev, _⟩ := hinv_v
          cases hcw : clean w hw with
          | taut =>
            rw [hcw] at hinv_w
            rw [Clause.isNonTaut_iff] at hinv_w
            push Not at hinv_w
            obtain ⟨y, hyt, hyf⟩ := hinv_w
            by_cases hyx : y = x
            · subst hyx
              have hxt : (y, true) ∈ π.clauses[k]'hk :=
                hwk _ (Clause.mem_resolvent.2 (Or.inr ⟨hyt, by simp⟩))
              refine hcopy v hv (Or.inl rfl) fun l hl => ?_
              by_cases hly : l = (y, true)
              · exact hly ▸ hxt
              · exact hwk l (Clause.mem_resolvent.2 (Or.inl ⟨hl, hly⟩))
            · refine ⟨.taut, fun hntk => hntk y ⟨?_, ?_⟩⟩
              · exact hwk _ (Clause.mem_resolvent.2 (Or.inr ⟨hyt, by simp [hyx]⟩))
              · exact hwk _ (Clause.mem_resolvent.2 (Or.inr ⟨hyf, by simp [hyx]⟩))
          | ok cw lw origw =>
            rw [hcw] at hinv_w
            obtain ⟨hntw, _, hwkw, h1w, hlew, _⟩ := hinv_w
            by_cases hxv : (x, true) ∈ cv
            · by_cases hxw : (x, false) ∈ cw
              · let R := cv.resolvent cw x
                have hRsub : Clause.IsWeakening (π.clauses[k]'hk) R := fun l hl =>
                  hwk l (Clause.resolvent_subset_resolvent hwkv hwkw l hl)
                by_cases hntR : Clause.IsNonTaut R
                · have hRw : R.width ≤ n - 1 :=
                    width_resolvent_le_pred hntv hntw hxv hxw hntR
                  refine ⟨.ok R (1 + max lv lw) (.inr (⟨v, hv.trans hk⟩, ⟨w, hw.trans hk⟩, x)),
                    hntR, hRw, hRsub, by omega, by omega, hv, hw, ?_⟩
                  rw [hcv, hcw]
                  exact ⟨by omega, by omega, hxv, hxw, fun _ hl => hl⟩
                · exact ⟨.taut, fun hntk => hntR (hntk.of_weakening hRsub)⟩
              · have hsubw : Clause.IsWeakening (π.clauses[k]'hk) cw := fun l hl =>
                  hwk l (Clause.subset_resolvent_right hwkw hxw l hl)
                refine ⟨.ok cw lw origw, hntw, ?_, hsubw, h1w, by omega, ?_⟩
                · have := hinv w hw (hw.trans hk); rw [hcw] at this; exact this.2.1
                · have := hinv w hw (hw.trans hk); rw [hcw] at this
                  cases origw with
                  | inl m => exact this.2.2.2.2.2
                  | inr p =>
                    obtain ⟨v₀, w₀, x₀⟩ := p
                    obtain ⟨hv₀, hw₀, hres₀⟩ := this.2.2.2.2.2
                    exact ⟨hv₀.trans hw, hw₀.trans hw, hres₀⟩
            · have hsubv : Clause.IsWeakening (π.clauses[k]'hk) cv := fun l hl =>
                hwk l (Clause.subset_resolvent_left hwkv hxv l hl)
              refine ⟨.ok cv lv origv, hntv, ?_, hsubv, h1v, by omega, ?_⟩
              · have := hinv v hv (hv.trans hk); rw [hcv] at this; exact this.2.1
              · have := hinv v hv (hv.trans hk); rw [hcv] at this
                cases origv with
                | inl m => exact this.2.2.2.2.2
                | inr p =>
                  obtain ⟨v₀, w₀, x₀⟩ := p
                  obtain ⟨hv₀, hw₀, hres₀⟩ := this.2.2.2.2.2
                  exact ⟨hv₀.trans hv, hw₀.trans hv, hres₀⟩
    obtain ⟨line, hline⟩ := hstep_k
    let clean' : ∀ i < k + 1, CleanLine n r π.clauses.length := fun i hi =>
      if hik : i < k then clean i hik else line
    refine ⟨clean', fun i hi hlt => ?_⟩
    by_cases hik : i < k
    · simp only [clean', hik, ↓reduceDIte]
      have hi_inv := hinv i hik hlt
      cases hci : clean i hik with
      | taut => rw [hci] at hi_inv; exact hi_inv
      | ok c lvl orig =>
        rw [hci] at hi_inv
        obtain ⟨h1, h2, h3, h4, h5, horig⟩ := hi_inv
        refine ⟨h1, h2, h3, h4, h5, ?_⟩
        cases orig with
        | inl m => exact horig
        | inr p =>
          obtain ⟨v₀, w₀, x₀⟩ := p
          obtain ⟨hv₀, hw₀, hres₀⟩ := horig
          refine ⟨hv₀, hw₀, ?_⟩
          have hv₀k : v₀.val < k := hv₀.trans hik
          have hw₀k : w₀.val < k := hw₀.trans hik
          simp only [hv₀k, hw₀k, ↓reduceDIte]
          exact hres₀
    · have hik_eq : i = k := by omega
      subst hik_eq
      simp only [clean', lt_irrefl, ↓reduceDIte]
      cases hline_eq : line with
      | taut => rw [hline_eq] at hline; exact hline
      | ok c lvl orig =>
        rw [hline_eq] at hline
        obtain ⟨h1, h2, h3, h4, h5, horig⟩ := hline
        refine ⟨h1, h2, h3, h4, h5, ?_⟩
        cases orig with
        | inl m => exact horig
        | inr p =>
          obtain ⟨v₀, w₀, x₀⟩ := p
          obtain ⟨hv₀, hw₀, hres₀⟩ := horig
          refine ⟨hv₀, hw₀, ?_⟩
          simp only [hv₀, hw₀, ↓reduceDIte]
          exact hres₀

/-- **Proposition 7** (Section 3): If an `(n - 1)`-CNF `F` in `n` variables has a resolution
refutation of height `h` and length `s`, then `F` has a resolution refutation of `h` levels of
`3 * s` clauses (in fact, with all clauses non-tautological). -/
theorem proposition7_levelled_simulation {n r h s : ℕ} {F : Fin r → Clause (Fin n)}
    (hF : ∀ m : Fin r, (F m).width ≤ n - 1) (π : ResWeakProof (cnfOfFamily F))
    (href : π.IsRefutation) (hh : π.height = h) (hs : π.clauses.length = s) :
    ∃ R : LevelledResRefutation F h (3 * s),
      ∀ i j, Clause.IsNonTaut (R.clause i j) := by
  classical
  obtain ⟨hne, hlast⟩ := href
  have hs_pos : 0 < s := by rw [← hs]; exact List.length_pos_of_ne_nil hne
  have hh_pos : 0 < h := by
    rw [← hh]
    have h0 : 0 < π.clauses.length := by omega
    exact (π.one_le_heightAt ⟨0, h0⟩).trans (π.heightAt_le_height ⟨0, h0⟩)
  obtain ⟨clean, hinv⟩ := exists_clean_prefix hF π π.clauses.length le_rfl
  have hlast_idx : s - 1 < π.clauses.length := by omega
  have hlast_eq : π.clauses[s - 1]'hlast_idx = [] := by
    have heq : π.clauses[π.clauses.length - 1]'(Nat.sub_lt (by omega) Nat.one_pos) = [] := by
      rw [← List.getLast_eq_getElem hne]; exact hlast
    convert heq using 2; omega
  -- Extract a base non-tautological axiom clause `F m₀` by descent from `s - 1`
  have hex_ax : ∀ i (hi : i < π.clauses.length),
      (∃ c lvl orig, clean i hi = .ok c lvl orig) → ∃ m₀ : Fin r, Clause.IsNonTaut (F m₀) := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi ⟨c, lvl, orig, hci⟩
      have hi_inv := hinv i hi hi
      rw [hci] at hi_inv
      obtain ⟨hntc, _, _, _, _, horig⟩ := hi_inv
      cases orig with
      | inl m => exact ⟨m, hntc.of_weakening horig.2⟩
      | inr p =>
        obtain ⟨v, w, x⟩ := p
        obtain ⟨hv, hw, hres⟩ := horig
        cases hcv : clean v.val (hv.trans hi) with
        | taut => rw [hcv] at hres; exact False.elim hres
        | ok cv lv ov => exact ih v.val hv (hv.trans hi) ⟨cv, lv, ov, hcv⟩
  have hlast_ok : ∃ c lvl orig, clean (s - 1) hlast_idx = .ok c lvl orig := by
    have hi_inv := hinv (s - 1) hlast_idx hlast_idx
    cases hcl : clean (s - 1) hlast_idx with
    | taut =>
      rw [hcl, hlast_eq] at hi_inv
      exact absurd Clause.isNonTaut_nil hi_inv
    | ok c lvl orig => exact ⟨c, lvl, orig, rfl⟩
  obtain ⟨m₀, hm₀_nt⟩ := hex_ax (s - 1) hlast_idx hlast_ok
  by_cases hn : n = 0
  · subst hn
    have hhh : h = 1 := by
      have hle : π.height ≤ 1 := π.height_le_of_forall fun a => by
        cases ha' : π.steps a with
        | ax d => rw [π.heightAt_ax ha']
        | res _ _ x => exact Fin.elim0 x
      omega
    have hFm₀_nil : F m₀ = [] := by
      cases h : F m₀ with
      | nil => rfl
      | cons l _ => exact Fin.elim0 l.1
    refine ⟨⟨hh_pos, by omega, fun _ _ => [], ?_, ?_, rfl⟩, fun _ _ => Clause.isNonTaut_nil⟩
    · intro j; exact ⟨m₀, by rw [hFm₀_nil]; exact Clause.isWeakening_nil _⟩
    · intro i; exact absurd i.isLt (by omega)
  · have hn1 : 1 ≤ n := by omega
    have hmiss : ∀ (c : Clause (Fin n)), c.width ≤ n - 1 →
        { k : Fin n // (k, true) ∉ c ∧ (k, false) ∉ c } := fun c hw =>
      ⟨(exists_unused_var hn1 hw).choose, (exists_unused_var hn1 hw).choose_spec⟩
    let D₀ : Clause (Fin n) := F m₀
    let k₀ : Fin n := (hmiss D₀ (hF m₀)).1
    have hk₀_spec : (k₀, true) ∉ D₀ ∧ (k₀, false) ∉ D₀ := (hmiss D₀ (hF m₀)).2
    have htriple_nt : ∀ (c : Clause (Fin n)) (k : Fin n),
        Clause.IsNonTaut c → (k, true) ∉ c → (k, false) ∉ c →
        Clause.IsNonTaut ((k, true) :: c) ∧ Clause.IsNonTaut ((k, false) :: c) := by
      intro c k hnt ht hf
      constructor
      · intro v ⟨h1, h2⟩
        rcases List.mem_cons.1 h1 with h1 | h1
        · rcases List.mem_cons.1 h2 with h2 | h2
          · simp at h2
          · have hvk : v = k := (Prod.mk.inj h1).1
            exact hf (hvk ▸ h2)
        · rcases List.mem_cons.1 h2 with h2 | h2
          · simp at h2
          · exact hnt v ⟨h1, h2⟩
      · intro v ⟨h1, h2⟩
        rcases List.mem_cons.1 h1 with h1 | h1
        · simp at h1
        · rcases List.mem_cons.1 h2 with h2 | h2
          · have hvk : v = k := (Prod.mk.inj h2).1
            exact ht (hvk ▸ h1)
          · exact hnt v ⟨h1, h2⟩
    have hself_rep : ∀ (c : Clause (Fin n)) (k : Fin n),
        (k, true) ∉ c → (k, false) ∉ c →
        ∀ e : Clause (Fin n), Clause.IsWeakening e c →
          Clause.IsResWeakOf e ((k, true) :: c) ((k, false) :: c) k := by
      intro c k _ _ e hwe
      refine ⟨List.mem_cons_self, List.mem_cons_self, fun l hl => ?_⟩
      rcases Clause.mem_resolvent.1 hl with ⟨hl, hne1⟩ | ⟨hl, hne2⟩
      · rcases List.mem_cons.1 hl with rfl | hl
        · exact absurd rfl hne1
        · exact hwe l hl
      · rcases List.mem_cons.1 hl with rfl | hl
        · exact absurd rfl hne2
        · exact hwe l hl
    let pickMiss : Clause (Fin n) → Fin n := fun c =>
      if hw : c.width ≤ n - 1 then (hmiss c hw).1 else ⟨0, hn1⟩
    have hpickMiss_spec : ∀ c : Clause (Fin n), c.width ≤ n - 1 →
        (pickMiss c, true) ∉ c ∧ (pickMiss c, false) ∉ c := fun c hw => by
      simp only [pickMiss, hw, ↓reduceDIte]
      exact (hmiss c hw).2
    let tripleClause : Clause (Fin n) → Fin n → Fin 3 → Clause (Fin n) := fun c k rem =>
      match rem.val with
      | 0 => (k, true) :: c
      | 1 => (k, false) :: c
      | _ => c
    let slotClause : Fin h → Fin s → Fin 3 → Clause (Fin n) := fun i u rem =>
      match clean u.val (by omega) with
      | .ok c lvl _ =>
        if lvl ≤ i.val + 1 then tripleClause c (pickMiss c) rem
        else tripleClause D₀ k₀ rem
      | .taut => tripleClause D₀ k₀ rem
    let M : Fin h → Fin (3 * s) → Clause (Fin n) := fun i j =>
      slotClause i ⟨j.val / 3, by omega⟩ ⟨j.val % 3, by omega⟩
    have hM_slot : ∀ (i : Fin h) (u : Fin s) (rem : Fin 3),
        M i ⟨3 * u.val + rem.val, by omega⟩ = slotClause i u rem := by
      intro i u rem
      dsimp only [M]
      congr 1 <;> ext <;> dsimp <;> omega
    have htriple_wk : ∀ (c d : Clause (Fin n)) (k : Fin n) (rem : Fin 3),
        Clause.IsWeakening c d → Clause.IsWeakening (tripleClause c k rem) d := by
      intro c d k rem hwk
      match rem with
      | ⟨0, _⟩ => exact fun l hl => List.mem_cons_of_mem _ (hwk l hl)
      | ⟨1, _⟩ => exact fun l hl => List.mem_cons_of_mem _ (hwk l hl)
      | ⟨2, _⟩ => exact hwk
    refine ⟨⟨hh_pos, by omega, M, ?_, ?_, ?_⟩, ?_⟩
    · -- Level 0
      intro j
      dsimp only [M, slotClause]
      set u : Fin s := ⟨j.val / 3, by omega⟩
      set rem : Fin 3 := ⟨j.val % 3, by omega⟩
      have hu : u.val < π.clauses.length := by omega
      have hinv_u := hinv u.val hu hu
      cases hcu : clean u.val hu with
      | taut => exact ⟨m₀, htriple_wk D₀ D₀ k₀ rem fun _ hl => hl⟩
      | ok c lvl orig =>
        rw [hcu] at hinv_u
        by_cases hle1 : lvl ≤ 0 + 1
        · simp only [hle1, ↓reduceIte]
          have hlvl1 : lvl = 1 := by omega
          cases orig with
          | inl m =>
            exact ⟨m, htriple_wk c (F m) (pickMiss c) rem hinv_u.2.2.2.2.2.2⟩
          | inr p =>
            obtain ⟨v, w, x⟩ := p
            obtain ⟨hv, hw, hres⟩ := hinv_u.2.2.2.2.2
            cases hcv : clean v.val (hv.trans hu) with
            | taut => rw [hcv] at hres; exact False.elim hres
            | ok cv lv ov =>
              cases hcw : clean w.val (hw.trans hu) with
              | taut => rw [hcv, hcw] at hres; exact False.elim hres
              | ok cw lw ow =>
                rw [hcv, hcw] at hres
                have hlv1 : 1 ≤ lv := by
                  have := hinv v.val (hv.trans hu) (hv.trans hu); rw [hcv] at this
                  exact this.2.2.2.1
                omega
        · simp only [hle1, ↓reduceIte]
          exact ⟨m₀, htriple_wk D₀ D₀ k₀ rem fun _ hl => hl⟩
    · -- Level step i -> i + 1
      intro i j
      set u : Fin s := ⟨j.val / 3, by omega⟩
      set rem : Fin 3 := ⟨j.val % 3, by omega⟩
      have hu : u.val < π.clauses.length := by omega
      have hinv_u := hinv u.val hu hu
      have hdefault :
          (∀ r : Fin 3, slotClause ⟨i.val, by omega⟩ u r = tripleClause D₀ k₀ r) →
          Clause.IsWeakening (M ⟨i.val + 1, by omega⟩ j) D₀ →
          ∃ (j₁ j₂ : Fin (3 * s)) (k : Fin n),
            Clause.IsResWeakOf (M ⟨i.val + 1, by omega⟩ j)
              (M ⟨i.val, by omega⟩ j₁) (M ⟨i.val, by omega⟩ j₂) k := by
        intro hprev hwk
        refine ⟨⟨3 * u.val + 0, by omega⟩, ⟨3 * u.val + 1, by omega⟩, k₀, ?_⟩
        rw [hM_slot ⟨i.val, by omega⟩ u ⟨0, by omega⟩, hM_slot ⟨i.val, by omega⟩ u ⟨1, by omega⟩,
          hprev ⟨0, by omega⟩, hprev ⟨1, by omega⟩]
        exact hself_rep D₀ k₀ hk₀_spec.1 hk₀_spec.2 _ hwk
      cases hcu : clean u.val hu with
      | taut =>
        apply hdefault
        · intro r; simp only [slotClause, hcu]
        · change Clause.IsWeakening (slotClause ⟨i.val + 1, by omega⟩ u rem) D₀
          simp only [slotClause, hcu]
          exact htriple_wk D₀ D₀ k₀ rem fun _ hl => hl
      | ok c lvl orig =>
        rw [hcu] at hinv_u
        by_cases hlt : lvl ≤ i.val + 1
        · have hle_next : lvl ≤ i.val + 1 + 1 := by omega
          have hwc : c.width ≤ n - 1 := hinv_u.2.1
          have hku_spec := hpickMiss_spec c hwc
          refine ⟨⟨3 * u.val + 0, by omega⟩, ⟨3 * u.val + 1, by omega⟩, pickMiss c, ?_⟩
          rw [hM_slot ⟨i.val, by omega⟩ u ⟨0, by omega⟩,
            hM_slot ⟨i.val, by omega⟩ u ⟨1, by omega⟩]
          have hp0 : slotClause ⟨i.val, by omega⟩ u ⟨0, by omega⟩ = (pickMiss c, true) :: c := by
            simp only [slotClause, hcu, hlt, ↓reduceIte, tripleClause]
          have hp1 : slotClause ⟨i.val, by omega⟩ u ⟨1, by omega⟩ = (pickMiss c, false) :: c := by
            simp only [slotClause, hcu, hlt, ↓reduceIte, tripleClause]
          rw [hp0, hp1]
          apply hself_rep c (pickMiss c) hku_spec.1 hku_spec.2
          change Clause.IsWeakening (slotClause ⟨i.val + 1, by omega⟩ u rem) c
          simp only [slotClause, hcu, hle_next, ↓reduceIte]
          exact htriple_wk c c (pickMiss c) rem fun _ hl => hl
        · by_cases heq : lvl = i.val + 2
          · have hle_next : lvl ≤ i.val + 1 + 1 := by omega
            cases orig with
            | inl m => exact absurd hinv_u.2.2.2.2.2.1 (by omega)
            | inr p =>
              obtain ⟨v, w, x⟩ := p
              obtain ⟨hv, hw, hres⟩ := hinv_u.2.2.2.2.2
              cases hcv : clean v.val (hv.trans hu) with
              | taut => rw [hcv] at hres; exact False.elim hres
              | ok cv lv ov =>
                cases hcw : clean w.val (hw.trans hu) with
                | taut => rw [hcv, hcw] at hres; exact False.elim hres
                | ok cw lw ow =>
                  rw [hcv, hcw] at hres
                  obtain ⟨hlv_lt, hlw_lt, hres_c⟩ := hres
                  have hlv_le : lv ≤ i.val + 1 := by omega
                  have hlw_le : lw ≤ i.val + 1 := by omega
                  let vf : Fin s := ⟨v.val, by omega⟩
                  let wf : Fin s := ⟨w.val, by omega⟩
                  refine ⟨⟨3 * vf.val + 2, by omega⟩, ⟨3 * wf.val + 2, by omega⟩, x, ?_⟩
                  rw [hM_slot ⟨i.val, by omega⟩ vf ⟨2, by omega⟩,
                    hM_slot ⟨i.val, by omega⟩ wf ⟨2, by omega⟩]
                  have hmv : slotClause ⟨i.val, by omega⟩ vf ⟨2, by omega⟩ = cv := by
                    simp only [slotClause, vf, hcv, hlv_le, ↓reduceIte, tripleClause]
                  have hmw : slotClause ⟨i.val, by omega⟩ wf ⟨2, by omega⟩ = cw := by
                    simp only [slotClause, wf, hcw, hlw_le, ↓reduceIte, tripleClause]
                  rw [hmv, hmw]
                  refine ⟨hres_c.1, hres_c.2.1, fun l hl => ?_⟩
                  have hlc : l ∈ c := hres_c.2.2 l hl
                  change l ∈ slotClause ⟨i.val + 1, by omega⟩ u rem
                  simp only [slotClause, hcu, hle_next, ↓reduceIte]
                  exact htriple_wk c c (pickMiss c) rem (fun _ hx => hx) l hlc
          · have hnot_next : ¬ lvl ≤ i.val + 1 + 1 := by omega
            apply hdefault
            · intro r; simp only [slotClause, hcu, hlt, ↓reduceIte]
            · change Clause.IsWeakening (slotClause ⟨i.val + 1, by omega⟩ u rem) D₀
              simp only [slotClause, hcu, hnot_next, ↓reduceIte]
              exact htriple_wk D₀ D₀ k₀ rem fun _ hl => hl
    · -- Final clause `(h - 1, 3 * s - 1)` is `[]`
      have hidx_eq : (⟨3 * s - 1, by omega⟩ : Fin (3 * s)) =
          ⟨3 * (s - 1) + 2, by omega⟩ := by ext; dsimp; omega
      rw [hidx_eq, hM_slot ⟨h - 1, by omega⟩ ⟨s - 1, by omega⟩ ⟨2, by omega⟩]
      obtain ⟨c, lvl, orig, hcl⟩ := hlast_ok
      have hinv_last := hinv (s - 1) hlast_idx hlast_idx
      rw [hcl] at hinv_last
      have hle_h : lvl ≤ (h - 1) + 1 := by
        have h1 := hinv_last.2.2.2.2.1
        have h2 := π.heightAt_le_height ⟨s - 1, hlast_idx⟩
        omega
      have hc_nil : c = [] := by
        cases c with
        | nil => rfl
        | cons l _ =>
          have : l ∈ π.clauses[s - 1]'hlast_idx := hinv_last.2.2.1 l List.mem_cons_self
          rw [hlast_eq] at this; simp at this
      simp only [slotClause, hcl, hle_h, ↓reduceIte, tripleClause, hc_nil]
    · -- Every clause in `M` is non-tautological
      intro i j
      dsimp only [M, slotClause]
      set u : Fin s := ⟨j.val / 3, by omega⟩
      set rem : Fin 3 := ⟨j.val % 3, by omega⟩
      have hu : u.val < π.clauses.length := by omega
      have hD₀_nt := htriple_nt D₀ k₀ hm₀_nt hk₀_spec.1 hk₀_spec.2
      have htriple_is_nt : ∀ (c : Clause (Fin n)) (k : Fin n),
          Clause.IsNonTaut c → (k, true) ∉ c → (k, false) ∉ c →
          Clause.IsNonTaut (tripleClause c k rem) := by
        intro c k hntc ht hf
        have hp := htriple_nt c k hntc ht hf
        match rem with
        | ⟨0, _⟩ => exact hp.1
        | ⟨1, _⟩ => exact hp.2
        | ⟨2, _⟩ => exact hntc
      cases hcu : clean u.val hu with
      | taut => exact htriple_is_nt D₀ k₀ hm₀_nt hk₀_spec.1 hk₀_spec.2
      | ok c lvl orig =>
        by_cases hle : lvl ≤ i.val + 1
        · simp only [hle, ↓reduceIte]
          have hinv_u := hinv u.val hu hu
          rw [hcu] at hinv_u
          have hspec := hpickMiss_spec c hinv_u.2.1
          exact htriple_is_nt c (pickMiss c) hinv_u.1 hspec.1 hspec.2
        · simp only [hle, ↓reduceIte]
          exact htriple_is_nt D₀ k₀ hm₀_nt hk₀_spec.1 hk₀_spec.2

/-! ### The refutation statement `REF_{s, t}^F` (Section 3, clauses (1)–(15)) -/

/-- Variables of the levelled refutation statement `REF_{s, t}^F` (Section 3).
Here `i : Fin (s - 1)` represents 0-based level `i.val + 1` (1-based level `i.val + 2`), whose
child level is 0-based `i.val`. -/
inductive RefVar (n r s t : ℕ)
  /-- `D(i, j, k, b)`: literal `x_k^b` belongs to clause `C_{i, j}`. -/
  | D (i : Fin s) (j : Fin t) (k : Fin n) (b : Bool)
  /-- `L(i, j, j')`: `C_{i, j'}` is the left (positive-pivot) premise of `C_{i+1, j}`. -/
  | L (i : Fin (s - 1)) (j j' : Fin t)
  /-- `R(i, j, j')`: `C_{i, j'}` is the right (negative-pivot) premise of `C_{i+1, j}`. -/
  | R (i : Fin (s - 1)) (j j' : Fin t)
  /-- `V(i, j, k)`: `C_{i+1, j}` is derived by resolving on variable `x_k`. -/
  | V (i : Fin (s - 1)) (j : Fin t) (k : Fin n)
  /-- `I(j, m)`: `C_{0, j}` is a weakening of clause `C_m` of `F`. -/
  | I (j : Fin t) (m : Fin r)
  deriving DecidableEq

/-- Helper: 0-based level `i.val + 1` in `Fin s` from `i : Fin (s - 1)`. -/
@[expose] def finLevelSucc {s : ℕ} (i : Fin (s - 1)) : Fin s :=
  ⟨i.val + 1, by omega⟩

/-- Helper: 0-based level `i.val` in `Fin s` from `i : Fin (s - 1)`. -/
@[expose] def finLevelPred {s : ℕ} (i : Fin (s - 1)) : Fin s :=
  ⟨i.val, by omega⟩

/-- The underlying value of `finLevelSucc i` is `i.val + 1`. -/
@[simp] theorem val_finLevelSucc {s : ℕ} (i : Fin (s - 1)) : (finLevelSucc i).val = i.val + 1 :=
  rfl

/-- The underlying value of `finLevelPred i` is `i.val`. -/
@[simp] theorem val_finLevelPred {s : ℕ} (i : Fin (s - 1)) : (finLevelPred i).val = i.val :=
  rfl

/-- Clause (1): `¬I(j, m) ∨ D(0, j, k, b)` for `x_k^b ∈ F m`. -/
def refClauses1 {n r : ℕ} (F : Fin r → Clause (Fin n)) (s t : ℕ) : CNF (RefVar n r s t) :=
  if hs : 0 < s then
    (List.finRange t).flatMap fun j =>
      (List.finRange r).flatMap fun m =>
        (F m).map fun l => [(RefVar.I j m, false), (RefVar.D ⟨0, hs⟩ j l.1 l.2, true)]
  else []

/-- Clause (2): `¬D(i, j, k, true) ∨ ¬D(i, j, k, false)`. -/
def refClauses2 (n r s t : ℕ) : CNF (RefVar n r s t) :=
  (List.finRange s).flatMap fun i =>
    (List.finRange t).flatMap fun j =>
      (List.finRange n).map fun k =>
        [(RefVar.D i j k true, false), (RefVar.D i j k false, false)]

/-- Clause (3): `¬L(i, j, j') ∨ ¬V(i, j, k) ∨ D(i, j', k, true)`. -/
def refClauses3 (n r s t : ℕ) : CNF (RefVar n r s t) :=
  (List.finRange (s - 1)).flatMap fun i =>
    (List.finRange t).flatMap fun j =>
      (List.finRange t).flatMap fun j' =>
        (List.finRange n).map fun k =>
          [(RefVar.L i j j', false), (RefVar.V i j k, false),
            (RefVar.D (finLevelPred i) j' k true, true)]

/-- Clause (4): `¬R(i, j, j') ∨ ¬V(i, j, k) ∨ D(i, j', k, false)`. -/
def refClauses4 (n r s t : ℕ) : CNF (RefVar n r s t) :=
  (List.finRange (s - 1)).flatMap fun i =>
    (List.finRange t).flatMap fun j =>
      (List.finRange t).flatMap fun j' =>
        (List.finRange n).map fun k =>
          [(RefVar.R i j j', false), (RefVar.V i j k, false),
            (RefVar.D (finLevelPred i) j' k false, true)]

/-- Clause (5): `¬L(i, j, j') ∨ ¬V(i, j, k) ∨ ¬D(i, j', k', b) ∨ D(i+1, j, k', b)` for
`(k', b) ≠ (k, true)`. -/
def refClauses5 (n r s t : ℕ) : CNF (RefVar n r s t) :=
  (List.finRange (s - 1)).flatMap fun i =>
    (List.finRange t).flatMap fun j =>
      (List.finRange t).flatMap fun j' =>
        (List.finRange n).flatMap fun k =>
          (List.finRange n).flatMap fun k' =>
            ([false, true].filter fun b => decide ((k', b) ≠ (k, true))).map fun b =>
              [(RefVar.L i j j', false), (RefVar.V i j k, false),
                (RefVar.D (finLevelPred i) j' k' b, false),
                (RefVar.D (finLevelSucc i) j k' b, true)]

/-- Clause (6): `¬R(i, j, j') ∨ ¬V(i, j, k) ∨ ¬D(i, j', k', b) ∨ D(i+1, j, k', b)` for
`(k', b) ≠ (k, false)`. -/
def refClauses6 (n r s t : ℕ) : CNF (RefVar n r s t) :=
  (List.finRange (s - 1)).flatMap fun i =>
    (List.finRange t).flatMap fun j =>
      (List.finRange t).flatMap fun j' =>
        (List.finRange n).flatMap fun k =>
          (List.finRange n).flatMap fun k' =>
            ([false, true].filter fun b => decide ((k', b) ≠ (k, false))).map fun b =>
              [(RefVar.R i j j', false), (RefVar.V i j k, false),
                (RefVar.D (finLevelPred i) j' k' b, false),
                (RefVar.D (finLevelSucc i) j k' b, true)]

/-- Clause (7): `¬D(s - 1, t - 1, k, b)`. -/
def refClauses7 (n r s t : ℕ) : CNF (RefVar n r s t) :=
  if hst : 0 < s ∧ 0 < t then
    (List.finRange n).flatMap fun k =>
      [false, true].map fun b =>
        [(RefVar.D ⟨s - 1, by omega⟩ ⟨t - 1, by omega⟩ k b, false)]
  else []

/-- Clause (8): `V(i, j, 0) ∨ ⋯ ∨ V(i, j, n - 1)`. -/
def refClauses8 (n r s t : ℕ) : CNF (RefVar n r s t) :=
  (List.finRange (s - 1)).flatMap fun i =>
    (List.finRange t).map fun j =>
      (List.finRange n).map fun k => (RefVar.V i j k, true)

/-- Clause (9): `I(j, 0) ∨ ⋯ ∨ I(j, r - 1)`. -/
def refClauses9 (n r s t : ℕ) : CNF (RefVar n r s t) :=
  (List.finRange t).map fun j =>
    (List.finRange r).map fun m => (RefVar.I j m, true)

/-- Clause (10): `L(i, j, 0) ∨ ⋯ ∨ L(i, j, t - 1)`. -/
def refClauses10 (n r s t : ℕ) : CNF (RefVar n r s t) :=
  (List.finRange (s - 1)).flatMap fun i =>
    (List.finRange t).map fun j =>
      (List.finRange t).map fun j' => (RefVar.L i j j', true)

/-- Clause (11): `R(i, j, 0) ∨ ⋯ ∨ R(i, j, t - 1)`. -/
def refClauses11 (n r s t : ℕ) : CNF (RefVar n r s t) :=
  (List.finRange (s - 1)).flatMap fun i =>
    (List.finRange t).map fun j =>
      (List.finRange t).map fun j' => (RefVar.R i j j', true)

/-- Clause (12): `¬V(i, j, k) ∨ ¬V(i, j, k')` (`k ≠ k'`). -/
def refClauses12 (n r s t : ℕ) : CNF (RefVar n r s t) :=
  (List.finRange (s - 1)).flatMap fun i =>
    (List.finRange t).flatMap fun j =>
      (List.finRange n).flatMap fun k =>
        ((List.finRange n).filter fun k' => decide (k ≠ k')).map fun k' =>
          [(RefVar.V i j k, false), (RefVar.V i j k', false)]

/-- Clause (13): `¬I(j, m) ∨ ¬I(j, m')` (`m ≠ m'`). -/
def refClauses13 (n r s t : ℕ) : CNF (RefVar n r s t) :=
  (List.finRange t).flatMap fun j =>
    (List.finRange r).flatMap fun m =>
      ((List.finRange r).filter fun m' => decide (m ≠ m')).map fun m' =>
        [(RefVar.I j m, false), (RefVar.I j m', false)]

/-- Clause (14): `¬L(i, j, j') ∨ ¬L(i, j, j'')` (`j' ≠ j''`). -/
def refClauses14 (n r s t : ℕ) : CNF (RefVar n r s t) :=
  (List.finRange (s - 1)).flatMap fun i =>
    (List.finRange t).flatMap fun j =>
      (List.finRange t).flatMap fun j' =>
        ((List.finRange t).filter fun j'' => decide (j' ≠ j'')).map fun j'' =>
          [(RefVar.L i j j', false), (RefVar.L i j j'', false)]

/-- Clause (15): `¬R(i, j, j') ∨ ¬R(i, j, j'')` (`j' ≠ j''`). -/
def refClauses15 (n r s t : ℕ) : CNF (RefVar n r s t) :=
  (List.finRange (s - 1)).flatMap fun i =>
    (List.finRange t).flatMap fun j =>
      (List.finRange t).flatMap fun j' =>
        ((List.finRange t).filter fun j'' => decide (j' ≠ j'')).map fun j'' =>
          [(RefVar.R i j j', false), (RefVar.R i j j'', false)]

/-- Clauses (2)–(15) shared between `REF_{s, t}^F` and `REF_{s, t}^{n, r}`. -/
def refClausesCore (n r s t : ℕ) : CNF (RefVar n r s t) :=
  refClauses2 n r s t ++ refClauses3 n r s t ++ refClauses4 n r s t ++
  refClauses5 n r s t ++ refClauses6 n r s t ++ refClauses7 n r s t ++
  refClauses8 n r s t ++ refClauses9 n r s t ++ refClauses10 n r s t ++
  refClauses11 n r s t ++ refClauses12 n r s t ++ refClauses13 n r s t ++
  refClauses14 n r s t ++ refClauses15 n r s t

/-- The propositional refutation statement `REF_{s, t}^F` (Section 3, union of clauses (1)–(15)). -/
def refFormula {n r : ℕ} (F : Fin r → Clause (Fin n)) (s t : ℕ) : CNF (RefVar n r s t) :=
  refClauses1 F s t ++ refClausesCore n r s t

/-- Membership characterization for `refClauses1`. -/
theorem mem_refClauses1 {n r s t : ℕ} {F : Fin r → Clause (Fin n)} {c : Clause (RefVar n r s t)} :
    c ∈ refClauses1 F s t ↔
      ∃ (hs : 0 < s) (j : Fin t) (m : Fin r) (k : Fin n) (b : Bool),
        (k, b) ∈ F m ∧ c = [(RefVar.I j m, false), (RefVar.D ⟨0, hs⟩ j k b, true)] := by
  unfold refClauses1
  split_ifs with hs
  · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, Prod.exists]
    constructor
    · rintro ⟨j, m, k, b, hkb, rfl⟩; exact ⟨hs, j, m, k, b, hkb, rfl⟩
    · rintro ⟨_, j, m, k, b, hkb, rfl⟩; exact ⟨j, m, k, b, hkb, rfl⟩
  · simp [hs]

/-- Membership characterization for `refClauses2`. -/
theorem mem_refClauses2 {n r s t : ℕ} {c : Clause (RefVar n r s t)} :
    c ∈ refClauses2 n r s t ↔
      ∃ (i : Fin s) (j : Fin t) (k : Fin n),
        c = [(RefVar.D i j k true, false), (RefVar.D i j k false, false)] := by
  simp [refClauses2, eq_comm]

/-- Membership characterization for `refClauses3`. -/
theorem mem_refClauses3 {n r s t : ℕ} {c : Clause (RefVar n r s t)} :
    c ∈ refClauses3 n r s t ↔
      ∃ (i : Fin (s - 1)) (j j' : Fin t) (k : Fin n),
        c = [(RefVar.L i j j', false), (RefVar.V i j k, false),
          (RefVar.D (finLevelPred i) j' k true, true)] := by
  simp [refClauses3, eq_comm]

/-- Membership characterization for `refClauses4`. -/
theorem mem_refClauses4 {n r s t : ℕ} {c : Clause (RefVar n r s t)} :
    c ∈ refClauses4 n r s t ↔
      ∃ (i : Fin (s - 1)) (j j' : Fin t) (k : Fin n),
        c = [(RefVar.R i j j', false), (RefVar.V i j k, false),
          (RefVar.D (finLevelPred i) j' k false, true)] := by
  simp [refClauses4, eq_comm]

/-- Membership characterization for `refClauses5`. -/
theorem mem_refClauses5 {n r s t : ℕ} {c : Clause (RefVar n r s t)} :
    c ∈ refClauses5 n r s t ↔
      ∃ (i : Fin (s - 1)) (j j' : Fin t) (k k' : Fin n) (b : Bool),
        (k', b) ≠ (k, true) ∧
        c = [(RefVar.L i j j', false), (RefVar.V i j k, false),
          (RefVar.D (finLevelPred i) j' k' b, false),
          (RefVar.D (finLevelSucc i) j k' b, true)] := by
  simp only [refClauses5, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
  constructor
  · rintro ⟨i, j, j', k, k', b, ⟨_, hne⟩, rfl⟩
    exact ⟨i, j, j', k, k', b, hne, rfl⟩
  · rintro ⟨i, j, j', k, k', b, hne, rfl⟩
    exact ⟨i, j, j', k, k', b, ⟨by cases b <;> simp, hne⟩, rfl⟩

/-- Membership characterization for `refClauses6`. -/
theorem mem_refClauses6 {n r s t : ℕ} {c : Clause (RefVar n r s t)} :
    c ∈ refClauses6 n r s t ↔
      ∃ (i : Fin (s - 1)) (j j' : Fin t) (k k' : Fin n) (b : Bool),
        (k', b) ≠ (k, false) ∧
        c = [(RefVar.R i j j', false), (RefVar.V i j k, false),
          (RefVar.D (finLevelPred i) j' k' b, false),
          (RefVar.D (finLevelSucc i) j k' b, true)] := by
  simp only [refClauses6, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq]
  constructor
  · rintro ⟨i, j, j', k, k', b, ⟨_, hne⟩, rfl⟩
    exact ⟨i, j, j', k, k', b, hne, rfl⟩
  · rintro ⟨i, j, j', k, k', b, hne, rfl⟩
    exact ⟨i, j, j', k, k', b, ⟨by cases b <;> simp, hne⟩, rfl⟩

/-- Membership characterization for `refClauses7`. -/
theorem mem_refClauses7 {n r s t : ℕ} {c : Clause (RefVar n r s t)} :
    c ∈ refClauses7 n r s t ↔
      ∃ (hs : 0 < s) (ht : 0 < t) (k : Fin n) (b : Bool),
        c = [(RefVar.D ⟨s - 1, by omega⟩ ⟨t - 1, by omega⟩ k b, false)] := by
  unfold refClauses7
  split_ifs with hst
  · simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false]
    constructor
    · rintro ⟨k, b, _, rfl⟩; exact ⟨hst.1, hst.2, k, b, rfl⟩
    · rintro ⟨_, _, k, b, rfl⟩; exact ⟨k, b, by cases b <;> simp, rfl⟩
  · constructor
    · intro h; simp at h
    · rintro ⟨hs, ht, _⟩; exact absurd ⟨hs, ht⟩ hst

/-- Membership characterization for `refClauses8`. -/
theorem mem_refClauses8 {n r s t : ℕ} {c : Clause (RefVar n r s t)} :
    c ∈ refClauses8 n r s t ↔
      ∃ (i : Fin (s - 1)) (j : Fin t),
        c = (List.finRange n).map fun k => (RefVar.V i j k, true) := by
  simp [refClauses8, eq_comm]

/-- Membership characterization for `refClauses9`. -/
theorem mem_refClauses9 {n r s t : ℕ} {c : Clause (RefVar n r s t)} :
    c ∈ refClauses9 n r s t ↔
      ∃ j : Fin t, c = (List.finRange r).map fun m => (RefVar.I j m, true) := by
  simp [refClauses9, eq_comm]

/-- Membership characterization for `refClauses10`. -/
theorem mem_refClauses10 {n r s t : ℕ} {c : Clause (RefVar n r s t)} :
    c ∈ refClauses10 n r s t ↔
      ∃ (i : Fin (s - 1)) (j : Fin t),
        c = (List.finRange t).map fun j' => (RefVar.L i j j', true) := by
  simp [refClauses10, eq_comm]

/-- Membership characterization for `refClauses11`. -/
theorem mem_refClauses11 {n r s t : ℕ} {c : Clause (RefVar n r s t)} :
    c ∈ refClauses11 n r s t ↔
      ∃ (i : Fin (s - 1)) (j : Fin t),
        c = (List.finRange t).map fun j' => (RefVar.R i j j', true) := by
  simp [refClauses11, eq_comm]

/-- Membership characterization for `refClauses12`. -/
theorem mem_refClauses12 {n r s t : ℕ} {c : Clause (RefVar n r s t)} :
    c ∈ refClauses12 n r s t ↔
      ∃ (i : Fin (s - 1)) (j : Fin t) (k k' : Fin n),
        k ≠ k' ∧ c = [(RefVar.V i j k, false), (RefVar.V i j k', false)] := by
  simp only [refClauses12, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨i, j, k, k', hne, h⟩ => ⟨i, j, k, k', hne, h.symm⟩,
    fun ⟨i, j, k, k', hne, h⟩ => ⟨i, j, k, k', hne, h.symm⟩⟩

/-- Membership characterization for `refClauses13`. -/
theorem mem_refClauses13 {n r s t : ℕ} {c : Clause (RefVar n r s t)} :
    c ∈ refClauses13 n r s t ↔
      ∃ (j : Fin t) (m m' : Fin r),
        m ≠ m' ∧ c = [(RefVar.I j m, false), (RefVar.I j m', false)] := by
  simp only [refClauses13, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨j, m, m', hne, h⟩ => ⟨j, m, m', hne, h.symm⟩,
    fun ⟨j, m, m', hne, h⟩ => ⟨j, m, m', hne, h.symm⟩⟩

/-- Membership characterization for `refClauses14`. -/
theorem mem_refClauses14 {n r s t : ℕ} {c : Clause (RefVar n r s t)} :
    c ∈ refClauses14 n r s t ↔
      ∃ (i : Fin (s - 1)) (j j' j'' : Fin t),
        j' ≠ j'' ∧ c = [(RefVar.L i j j', false), (RefVar.L i j j'', false)] := by
  simp only [refClauses14, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨i, j, j', j'', hne, h⟩ => ⟨i, j, j', j'', hne, h.symm⟩,
    fun ⟨i, j, j', j'', hne, h⟩ => ⟨i, j, j', j'', hne, h.symm⟩⟩

/-- Membership characterization for `refClauses15`. -/
theorem mem_refClauses15 {n r s t : ℕ} {c : Clause (RefVar n r s t)} :
    c ∈ refClauses15 n r s t ↔
      ∃ (i : Fin (s - 1)) (j j' j'' : Fin t),
        j' ≠ j'' ∧ c = [(RefVar.R i j j', false), (RefVar.R i j j'', false)] := by
  simp only [refClauses15, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨i, j, j', j'', hne, h⟩ => ⟨i, j, j', j'', hne, h.symm⟩,
    fun ⟨i, j, j', j'', hne, h⟩ => ⟨i, j, j', j'', hne, h.symm⟩⟩

/-- Any clause of `refFormula F s t` belongs to one of the 15 clause families. -/
theorem mem_refFormula_iff {n r s t : ℕ} {F : Fin r → Clause (Fin n)}
    {c : Clause (RefVar n r s t)} :
    c ∈ refFormula F s t ↔
      c ∈ refClauses1 F s t ∨ c ∈ refClauses2 n r s t ∨ c ∈ refClauses3 n r s t ∨
      c ∈ refClauses4 n r s t ∨ c ∈ refClauses5 n r s t ∨ c ∈ refClauses6 n r s t ∨
      c ∈ refClauses7 n r s t ∨ c ∈ refClauses8 n r s t ∨ c ∈ refClauses9 n r s t ∨
      c ∈ refClauses10 n r s t ∨ c ∈ refClauses11 n r s t ∨ c ∈ refClauses12 n r s t ∨
      c ∈ refClauses13 n r s t ∨ c ∈ refClauses14 n r s t ∨ c ∈ refClauses15 n r s t := by
  simp only [refFormula, refClausesCore, List.mem_append]
  tauto

/-- **Completeness of `REF_{s, t}^F`**: a non-tautological levelled resolution refutation of `F`
with `s` levels of `t` clauses satisfies `refFormula F s t`. -/
theorem refFormula_satisfiable_of_nonTaut_levelled {n r s t : ℕ} {F : Fin r → Clause (Fin n)}
    (R : LevelledResRefutation F s t) (hnt : ∀ i j, Clause.IsNonTaut (R.clause i j)) :
    (refFormula F s t).Satisfiable := by
  classical
  let σ : RefVar n r s t → Bool := fun v =>
    match v with
    | .D i j k b => decide ((k, b) ∈ R.clause i j)
    | .I j m => decide (m = (R.levelZero j).choose)
    | .L i j j' => decide (j' = (R.levelStep i j).choose)
    | .R i j j' => decide (j' = (R.levelStep i j).choose_spec.choose)
    | .V i j k => decide (k = (R.levelStep i j).choose_spec.choose_spec.choose)
  refine ⟨σ, (CNF.eval_eq_true_iff σ _).2 fun c hc => ?_⟩
  rcases mem_refFormula_iff.1 hc with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 |
      h11 | h12 | h13 | h14 | h15
  · obtain ⟨hs, j, m, k, b, hkb, rfl⟩ := mem_refClauses1.1 h1
    rw [Clause.eval_eq_true_iff]
    by_cases hm : m = (R.levelZero j).choose
    · refine ⟨(RefVar.D ⟨0, hs⟩ j k b, true), by simp, ?_⟩
      simp only [σ, decide_eq_true_eq]
      exact (R.levelZero j).choose_spec (k, b) (hm ▸ hkb)
    · exact ⟨(RefVar.I j m, false), by simp, by simp [σ, hm]⟩
  · obtain ⟨i, j, k, rfl⟩ := mem_refClauses2.1 h2
    rw [Clause.eval_eq_true_iff]
    by_cases ht : (k, true) ∈ R.clause i j
    · have hf : (k, false) ∉ R.clause i j := fun hf => hnt i j k ⟨ht, hf⟩
      exact ⟨(RefVar.D i j k false, false), by simp, by simp [σ, hf]⟩
    · exact ⟨(RefVar.D i j k true, false), by simp, by simp [σ, ht]⟩
  · obtain ⟨i, j, j', k, rfl⟩ := mem_refClauses3.1 h3
    rw [Clause.eval_eq_true_iff]
    by_cases hj' : j' = (R.levelStep i j).choose
    · by_cases hk : k = (R.levelStep i j).choose_spec.choose_spec.choose
      · refine ⟨(RefVar.D (finLevelPred i) j' k true, true), by simp, ?_⟩
        simp only [σ, decide_eq_true_eq, finLevelPred]
        rw [hj', hk]
        exact (R.levelStep i j).choose_spec.choose_spec.choose_spec.1
      · exact ⟨(RefVar.V i j k, false), by simp, by simp [σ, hk]⟩
    · exact ⟨(RefVar.L i j j', false), by simp, by simp [σ, hj']⟩
  · obtain ⟨i, j, j', k, rfl⟩ := mem_refClauses4.1 h4
    rw [Clause.eval_eq_true_iff]
    by_cases hj' : j' = (R.levelStep i j).choose_spec.choose
    · by_cases hk : k = (R.levelStep i j).choose_spec.choose_spec.choose
      · refine ⟨(RefVar.D (finLevelPred i) j' k false, true), by simp, ?_⟩
        simp only [σ, decide_eq_true_eq, finLevelPred]
        rw [hj', hk]
        exact (R.levelStep i j).choose_spec.choose_spec.choose_spec.2.1
      · exact ⟨(RefVar.V i j k, false), by simp, by simp [σ, hk]⟩
    · exact ⟨(RefVar.R i j j', false), by simp, by simp [σ, hj']⟩
  · obtain ⟨i, j, j', k, k', b, hne, rfl⟩ := mem_refClauses5.1 h5
    rw [Clause.eval_eq_true_iff]
    by_cases hj' : j' = (R.levelStep i j).choose
    · by_cases hk : k = (R.levelStep i j).choose_spec.choose_spec.choose
      · by_cases hmem : (k', b) ∈ R.clause (finLevelPred i) j'
        · refine ⟨(RefVar.D (finLevelSucc i) j k' b, true), by simp, ?_⟩
          simp only [σ, decide_eq_true_eq, finLevelSucc]
          have hspec := (R.levelStep i j).choose_spec.choose_spec.choose_spec.2.2
          apply hspec
          rw [Clause.mem_resolvent]
          left
          refine ⟨?_, by rwa [← hk]⟩
          simpa [finLevelPred, hj'] using hmem
        · exact ⟨(RefVar.D (finLevelPred i) j' k' b, false), by simp, by simp [σ, hmem]⟩
      · exact ⟨(RefVar.V i j k, false), by simp, by simp [σ, hk]⟩
    · exact ⟨(RefVar.L i j j', false), by simp, by simp [σ, hj']⟩
  · obtain ⟨i, j, j', k, k', b, hne, rfl⟩ := mem_refClauses6.1 h6
    rw [Clause.eval_eq_true_iff]
    by_cases hj' : j' = (R.levelStep i j).choose_spec.choose
    · by_cases hk : k = (R.levelStep i j).choose_spec.choose_spec.choose
      · by_cases hmem : (k', b) ∈ R.clause (finLevelPred i) j'
        · refine ⟨(RefVar.D (finLevelSucc i) j k' b, true), by simp, ?_⟩
          simp only [σ, decide_eq_true_eq, finLevelSucc]
          have hspec := (R.levelStep i j).choose_spec.choose_spec.choose_spec.2.2
          apply hspec
          rw [Clause.mem_resolvent]
          right
          refine ⟨?_, by rwa [← hk]⟩
          simpa [finLevelPred, hj'] using hmem
        · exact ⟨(RefVar.D (finLevelPred i) j' k' b, false), by simp, by simp [σ, hmem]⟩
      · exact ⟨(RefVar.V i j k, false), by simp, by simp [σ, hk]⟩
    · exact ⟨(RefVar.R i j j', false), by simp, by simp [σ, hj']⟩
  · obtain ⟨hs, ht, k, b, rfl⟩ := mem_refClauses7.1 h7
    rw [Clause.eval_eq_true_iff]
    exact ⟨(RefVar.D ⟨s - 1, by omega⟩ ⟨t - 1, by omega⟩ k b, false), by simp,
      by simp [σ, R.finalEmpty]⟩
  · obtain ⟨i, j, rfl⟩ := mem_refClauses8.1 h8
    rw [Clause.eval_eq_true_iff]
    let k := (R.levelStep i j).choose_spec.choose_spec.choose
    exact ⟨(RefVar.V i j k, true), List.mem_map.2 ⟨k, List.mem_finRange k, rfl⟩, by simp [σ, k]⟩
  · obtain ⟨j, rfl⟩ := mem_refClauses9.1 h9
    rw [Clause.eval_eq_true_iff]
    let m := (R.levelZero j).choose
    exact ⟨(RefVar.I j m, true), List.mem_map.2 ⟨m, List.mem_finRange m, rfl⟩, by simp [σ, m]⟩
  · obtain ⟨i, j, rfl⟩ := mem_refClauses10.1 h10
    rw [Clause.eval_eq_true_iff]
    let j' := (R.levelStep i j).choose
    exact ⟨(RefVar.L i j j', true), List.mem_map.2 ⟨j', List.mem_finRange j', rfl⟩,
      by simp [σ, j']⟩
  · obtain ⟨i, j, rfl⟩ := mem_refClauses11.1 h11
    rw [Clause.eval_eq_true_iff]
    let j' := (R.levelStep i j).choose_spec.choose
    exact ⟨(RefVar.R i j j', true), List.mem_map.2 ⟨j', List.mem_finRange j', rfl⟩,
      by simp [σ, j']⟩
  · obtain ⟨i, j, k, k', hne, rfl⟩ := mem_refClauses12.1 h12
    rw [Clause.eval_eq_true_iff]
    by_cases hk : k = (R.levelStep i j).choose_spec.choose_spec.choose
    · exact ⟨(RefVar.V i j k', false), by simp, by simp [σ, ← hk, hne.symm]⟩
    · exact ⟨(RefVar.V i j k, false), by simp, by simp [σ, hk]⟩
  · obtain ⟨j, m, m', hne, rfl⟩ := mem_refClauses13.1 h13
    rw [Clause.eval_eq_true_iff]
    by_cases hm : m = (R.levelZero j).choose
    · exact ⟨(RefVar.I j m', false), by simp, by simp [σ, ← hm, hne.symm]⟩
    · exact ⟨(RefVar.I j m, false), by simp, by simp [σ, hm]⟩
  · obtain ⟨i, j, j', j'', hne, rfl⟩ := mem_refClauses14.1 h14
    rw [Clause.eval_eq_true_iff]
    by_cases hj' : j' = (R.levelStep i j).choose
    · exact ⟨(RefVar.L i j j'', false), by simp, by simp [σ, ← hj', hne.symm]⟩
    · exact ⟨(RefVar.L i j j', false), by simp, by simp [σ, hj']⟩
  · obtain ⟨i, j, j', j'', hne, rfl⟩ := mem_refClauses15.1 h15
    rw [Clause.eval_eq_true_iff]
    by_cases hj' : j' = (R.levelStep i j).choose_spec.choose
    · exact ⟨(RefVar.R i j j'', false), by simp, by simp [σ, ← hj', hne.symm]⟩
    · exact ⟨(RefVar.R i j j', false), by simp, by simp [σ, hj']⟩

/-- Filtering out tautological clauses from `F` via an injective index map `ι : Fin r' → Fin r`
reduces resolution refutations of `REF_{s, t}^F` to resolution refutations of `REF_{s, t}^{F ∘ ι}`
of no greater length (by setting `I(j, m) = false` for `m ∉ range ι`). -/
theorem refutableInSize_ref_of_subfamily {n r r' s t L : ℕ} {F : Fin r → Clause (Fin n)}
    (ι : Fin r' → Fin r) (hι : Function.Injective ι)
    (h : (refFormula F s t).RefutableInSize L) :
    (refFormula (F ∘ ι) s t).RefutableInSize L := by
  classical
  let τ : LitSubst (RefVar n r s t) (RefVar n r' s t) := fun v =>
    match v with
    | .D i j k b => .inr (.D i j k b, true)
    | .L i j j' => .inr (.L i j j', true)
    | .R i j j' => .inr (.R i j j', true)
    | .V i j k => .inr (.V i j k, true)
    | .I j m =>
      if hm : ∃ m' : Fin r', ι m' = m then
        .inr (.I j hm.choose, true)
      else .inl false
  have hsub := refutableInSize_substNonTaut τ h
  apply refutableInSize_of_forall_weakening _ hsub
  intro d hd
  obtain ⟨⟨c, hc, hsat, rfl⟩, _⟩ := CNF.mem_substNonTaut.1 hd
  have hkeepLit : ∀ (w : RefVar n r s t) (v : RefVar n r' s t) (b : Bool),
      τ w = .inr (v, true) → Literal.subst τ (w, b) = .inr (v, b) := by
    intro w v b hw
    rw [Literal.subst_of_eq_inr hw]
    cases b <;> rfl
  rcases mem_refFormula_iff.1 hc with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 |
      h11 | h12 | h13 | h14 | h15
  · obtain ⟨hs, j, m, k, b, hkb, rfl⟩ := mem_refClauses1.1 h1
    by_cases hm : ∃ m' : Fin r', ι m' = m
    · refine ⟨[(RefVar.I j hm.choose, false), (RefVar.D ⟨0, hs⟩ j k b, true)],
        mem_refFormula_iff.2 (Or.inl (mem_refClauses1.2
          ⟨hs, j, hm.choose, k, b, by simpa [hm.choose_spec] using hkb, rfl⟩)), ?_⟩
      intro l hl
      rw [Clause.mem_subst]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact ⟨(RefVar.I j m, false), by simp, hkeepLit _ _ false (by simp [τ, hm])⟩
      · exact ⟨(RefVar.D ⟨0, hs⟩ j k b, true), by simp, hkeepLit _ _ true rfl⟩
    · exfalso
      have hτm : Literal.subst τ (RefVar.I j m, false) = .inl true := by
        have h0 : τ (RefVar.I j m) = .inl false := by simp [τ, hm]
        rw [Literal.subst_of_eq_inl h0]; rfl
      have : Clause.isSatBySubst τ [(RefVar.I j m, false), (RefVar.D ⟨0, hs⟩ j k b, true)] = true :=
        Clause.isSatBySubst_eq_true_iff.2 ⟨_, List.mem_cons_self, hτm⟩
      simp [hsat] at this
  · obtain ⟨i, j, k, rfl⟩ := mem_refClauses2.1 h2
    refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inl (mem_refClauses2.2 ⟨i, j, k, rfl⟩))), ?_⟩
    intro l hl; rw [Clause.mem_subst]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact ⟨(RefVar.D i j k true, false), by simp, hkeepLit _ _ false rfl⟩
    · exact ⟨(RefVar.D i j k false, false), by simp, hkeepLit _ _ false rfl⟩
  · obtain ⟨i, j, j', k, rfl⟩ := mem_refClauses3.1 h3
    refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inl
      (mem_refClauses3.2 ⟨i, j, j', k, rfl⟩)))), ?_⟩
    intro l hl; rw [Clause.mem_subst]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact ⟨(RefVar.L i j j', false), by simp, hkeepLit _ _ false rfl⟩
    · exact ⟨(RefVar.V i j k, false), by simp, hkeepLit _ _ false rfl⟩
    · exact ⟨(RefVar.D (finLevelPred i) j' k true, true), by simp, hkeepLit _ _ true rfl⟩
  · obtain ⟨i, j, j', k, rfl⟩ := mem_refClauses4.1 h4
    refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inl
      (mem_refClauses4.2 ⟨i, j, j', k, rfl⟩))))), ?_⟩
    intro l hl; rw [Clause.mem_subst]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact ⟨(RefVar.R i j j', false), by simp, hkeepLit _ _ false rfl⟩
    · exact ⟨(RefVar.V i j k, false), by simp, hkeepLit _ _ false rfl⟩
    · exact ⟨(RefVar.D (finLevelPred i) j' k false, true), by simp, hkeepLit _ _ true rfl⟩
  · obtain ⟨i, j, j', k, k', b, hne, rfl⟩ := mem_refClauses5.1 h5
    refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (mem_refClauses5.2 ⟨i, j, j', k, k', b, hne, rfl⟩)))))), ?_⟩
    intro l hl; rw [Clause.mem_subst]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact ⟨(RefVar.L i j j', false), by simp, hkeepLit _ _ false rfl⟩
    · exact ⟨(RefVar.V i j k, false), by simp, hkeepLit _ _ false rfl⟩
    · exact ⟨(RefVar.D (finLevelPred i) j' k' b, false), by simp, hkeepLit _ _ false rfl⟩
    · exact ⟨(RefVar.D (finLevelSucc i) j k' b, true), by simp, hkeepLit _ _ true rfl⟩
  · obtain ⟨i, j, j', k, k', b, hne, rfl⟩ := mem_refClauses6.1 h6
    refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (mem_refClauses6.2 ⟨i, j, j', k, k', b, hne, rfl⟩))))))), ?_⟩
    intro l hl; rw [Clause.mem_subst]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact ⟨(RefVar.R i j j', false), by simp, hkeepLit _ _ false rfl⟩
    · exact ⟨(RefVar.V i j k, false), by simp, hkeepLit _ _ false rfl⟩
    · exact ⟨(RefVar.D (finLevelPred i) j' k' b, false), by simp, hkeepLit _ _ false rfl⟩
    · exact ⟨(RefVar.D (finLevelSucc i) j k' b, true), by simp, hkeepLit _ _ true rfl⟩
  · obtain ⟨hs, ht, k, b, rfl⟩ := mem_refClauses7.1 h7
    refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (mem_refClauses7.2 ⟨hs, ht, k, b, rfl⟩)))))))), ?_⟩
    intro l hl; rw [Clause.mem_subst]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl
    exact ⟨(RefVar.D ⟨s - 1, by omega⟩ ⟨t - 1, by omega⟩ k b, false), by simp,
      hkeepLit _ _ false rfl⟩
  · obtain ⟨i, j, rfl⟩ := mem_refClauses8.1 h8
    refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (mem_refClauses8.2 ⟨i, j, rfl⟩))))))))), ?_⟩
    intro l hl; rw [Clause.mem_subst]
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hl
    exact ⟨(RefVar.V i j k, true), List.mem_map.2 ⟨k, List.mem_finRange k, rfl⟩,
      hkeepLit _ _ true rfl⟩
  · obtain ⟨j, rfl⟩ := mem_refClauses9.1 h9
    refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inl (mem_refClauses9.2 ⟨j, rfl⟩)))))))))), ?_⟩
    intro l hl; rw [Clause.mem_subst]
    obtain ⟨m', _, rfl⟩ := List.mem_map.1 hl
    have hm : ∃ m'' : Fin r', ι m'' = ι m' := ⟨m', rfl⟩
    have hch : hm.choose = m' := hι hm.choose_spec
    refine ⟨(RefVar.I j (ι m'), true), List.mem_map.2 ⟨ι m', List.mem_finRange _, rfl⟩, ?_⟩
    have hτm : τ (RefVar.I j (ι m')) = .inr (RefVar.I j m', true) := by
      simp only [τ, hm, ↓reduceDIte, hch]
    exact hkeepLit _ _ true hτm
  · obtain ⟨i, j, rfl⟩ := mem_refClauses10.1 h10
    refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inl (mem_refClauses10.2 ⟨i, j, rfl⟩))))))))))), ?_⟩
    intro l hl; rw [Clause.mem_subst]
    obtain ⟨j', _, rfl⟩ := List.mem_map.1 hl
    exact ⟨(RefVar.L i j j', true), List.mem_map.2 ⟨j', List.mem_finRange j', rfl⟩,
      hkeepLit _ _ true rfl⟩
  · obtain ⟨i, j, rfl⟩ := mem_refClauses11.1 h11
    refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inl (mem_refClauses11.2 ⟨i, j, rfl⟩)))))))))))), ?_⟩
    intro l hl; rw [Clause.mem_subst]
    obtain ⟨j', _, rfl⟩ := List.mem_map.1 hl
    exact ⟨(RefVar.R i j j', true), List.mem_map.2 ⟨j', List.mem_finRange j', rfl⟩,
      hkeepLit _ _ true rfl⟩
  · obtain ⟨i, j, k, k', hne, rfl⟩ := mem_refClauses12.1 h12
    refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (mem_refClauses12.2 ⟨i, j, k, k', hne, rfl⟩))))))))))))), ?_⟩
    intro l hl; rw [Clause.mem_subst]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact ⟨(RefVar.V i j k, false), by simp, hkeepLit _ _ false rfl⟩
    · exact ⟨(RefVar.V i j k', false), by simp, hkeepLit _ _ false rfl⟩
  · obtain ⟨j, m, m', hne, rfl⟩ := mem_refClauses13.1 h13
    by_cases hm : ∃ a : Fin r', ι a = m
    · by_cases hm' : ∃ a' : Fin r', ι a' = m'
      · have hne' : hm.choose ≠ hm'.choose := fun heq =>
          hne (hm.choose_spec.symm.trans ((congrArg ι heq).trans hm'.choose_spec))
        refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (mem_refClauses13.2 ⟨j, hm.choose, hm'.choose, hne', rfl⟩)))))))))))))), ?_⟩
        intro l hl; rw [Clause.mem_subst]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · exact ⟨(RefVar.I j m, false), by simp, hkeepLit _ _ false (by simp [τ, hm])⟩
        · exact ⟨(RefVar.I j m', false), by simp, hkeepLit _ _ false (by simp [τ, hm'])⟩
      · exfalso
        have hτm : Literal.subst τ (RefVar.I j m', false) = .inl true := by
          have h0 : τ (RefVar.I j m') = .inl false := by simp [τ, hm']
          rw [Literal.subst_of_eq_inl h0]; rfl
        have : Clause.isSatBySubst τ [(RefVar.I j m, false), (RefVar.I j m', false)] = true :=
          Clause.isSatBySubst_eq_true_iff.2 ⟨_, by simp, hτm⟩
        simp [hsat] at this
    · exfalso
      have hτm : Literal.subst τ (RefVar.I j m, false) = .inl true := by
        have h0 : τ (RefVar.I j m) = .inl false := by simp [τ, hm]
        rw [Literal.subst_of_eq_inl h0]; rfl
      have : Clause.isSatBySubst τ [(RefVar.I j m, false), (RefVar.I j m', false)] = true :=
        Clause.isSatBySubst_eq_true_iff.2 ⟨_, List.mem_cons_self, hτm⟩
      simp [hsat] at this
  · obtain ⟨i, j, j', j'', hne, rfl⟩ := mem_refClauses14.1 h14
    refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (mem_refClauses14.2 ⟨i, j, j', j'', hne, rfl⟩))))))))))))))), ?_⟩
    intro l hl; rw [Clause.mem_subst]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact ⟨(RefVar.L i j j', false), by simp, hkeepLit _ _ false rfl⟩
    · exact ⟨(RefVar.L i j j'', false), by simp, hkeepLit _ _ false rfl⟩
  · obtain ⟨i, j, j', j'', hne, rfl⟩ := mem_refClauses15.1 h15
    refine ⟨_, mem_refFormula_iff.2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (mem_refClauses15.2 ⟨i, j, j', j'', hne, rfl⟩))))))))))))))), ?_⟩
    intro l hl; rw [Clause.mem_subst]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact ⟨(RefVar.R i j j', false), by simp, hkeepLit _ _ false rfl⟩
    · exact ⟨(RefVar.R i j j'', false), by simp, hkeepLit _ _ false rfl⟩

end Papers.lipics_mfcs_2019_37

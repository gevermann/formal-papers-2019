module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vishesh Jain, "Quantitative invertibility of random matrices: a combinatorial perspective",
arXiv:1908.11255v3 (2021-09-03), https://arxiv.org/abs/1908.11255, published in Discrete Analysis
2021:10 (doi:10.19086/da.27994, published 2021-09-06). Original paper copyright (c) 2019-2021
Vishesh Jain, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1908_11255.SignedZeroSums

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Counting Lemma for `ZMod p × ZMod p` Vectors (Appendix A)

Double-counting upper bound on the set `badVectors p k s n t α` of vectors in
`(ZMod p × ZMod p)^n` whose every `s`-or-larger coordinate subset has at least
`t * 2 ^ (2 * k) * |I| ^ (2 * k) / p` signed zero-sum solutions with at least `(1 + α) * k`
distinct indices.

## Main declarations

- `badVectors`, `mem_badVectors`: the bad vector set
  `\mathbf{B}_{k, s, ≥ t}^α(n)`.
- `CountingTriple`, `countingTriples`,
  `mem_countingTriples`, `Compatible`,
  `compatible_iff`: the structured triples `\mathcal{Z}` and compatibility.
- `card_countingTriples_le`, `card_compatible_vectors_le`,
  `card_compatible_triples_ge`: the three double-counting claims of Appendix A.
- `card_badVectors_le`: the counting lemma
  `|(badVectors p k s n t α)| ≤ (α * t) ^ (s - n) * p ^ (n + s)`.

## Source correspondence

- `main.tex` (`arXiv:1908.11255v3`):
  - Theorem 5.4 and Appendix A: `badVectors`,
    `countingTriples`, `Compatible`, `card_countingTriples_le`, `card_compatible_vectors_le`,
    `card_compatible_triples_ge`, `card_badVectors_le`.

-/

public section

namespace Papers.arxiv_1908_11255

/-! ### Counting Lemma and Appendix A Double-Counting -/

section CountingLemma

/-- The set `Bad_{k, s, ≥ t}^α(n)` of vectors `v : Fin n → ZMod p × ZMod p` whose restriction to
every subset `I ⊆ Fin n` of size at least `s` has `rkCount ≥ t * 2^(2k) * |I|^(2k) / p`. -/
noncomputable def badVectors (p : ℕ) [NeZero p] (k s n : ℕ) (t α : ℝ) :
    Finset (Fin n → ZMod p × ZMod p) := by
  classical
  exact Finset.univ.filter fun v ↦
    ∀ I : Finset (Fin n), s ≤ I.card →
      t * (2 : ℝ) ^ (2 * k) * (I.card : ℝ) ^ (2 * k) / (p : ℝ) ≤
        (rkCount (fun i : I ↦ v i) k α : ℝ)

lemma mem_badVectors {p : ℕ} [NeZero p] {k s n : ℕ} {t α : ℝ}
    {v : Fin n → ZMod p × ZMod p} :
    v ∈ badVectors p k s n t α ↔
      ∀ I : Finset (Fin n), s ≤ I.card →
        t * (2 : ℝ) ^ (2 * k) * (I.card : ℝ) ^ (2 * k) / (p : ℝ) ≤
          (rkCount (fun i : I ↦ v i) k α : ℝ) := by
  classical
  simp [badVectors]

/-- The ambient type of triples `(I, perm, steps)` in the signed zero-sum double-counting argument:
`I` is a subset of `Fin n`, `perm : Fin (n - s) → Fin n` lists the remaining coordinates
`i_{s+1}, ..., i_n`, and `steps j = (F_j, ε^j)` records the `2k`-tuple of indices and signs at
step `j`. -/
abbrev CountingTriple (k s n : ℕ) : Type :=
  Finset (Fin n) × (Fin (n - s) → Fin n) ×
    (Fin (n - s) → (Fin (2 * k) → Fin n) × (Fin (2 * k) → Bool))

/-- The set `Z` of valid triples `(I, (i_{s+1}, ..., i_n), ((F_j, ε^j))_{j=s+1}^n)` satisfying:
1. `I.card = s`;
2. `perm` is an injection whose image is `Finset.univ \ I`;
3. For each step `j`, `F_j (last) = perm j` and all earlier entries of `F_j` lie in
   `I ∪ {perm r | r < j}`. -/
def countingTriples (k s n : ℕ) (hk : 1 ≤ k) : Finset (CountingTriple k s n) :=
  Finset.univ.filter fun z ↦
    z.1.card = s ∧
    Function.Injective z.2.1 ∧
    Finset.univ.image z.2.1 = Finset.univ \ z.1 ∧
    ∀ j : Fin (n - s),
      (z.2.2 j).1 ⟨2 * k - 1, by omega⟩ = z.2.1 j ∧
      ∀ r : Fin (2 * k), r.1 < 2 * k - 1 →
        (z.2.2 j).1 r ∈ z.1 ∨ ∃ r' : Fin (n - s), r'.1 < j.1 ∧ (z.2.2 j).1 r = z.2.1 r'

lemma mem_countingTriples {k s n : ℕ} {hk : 1 ≤ k} {z : CountingTriple k s n} :
    z ∈ countingTriples k s n hk ↔
      z.1.card = s ∧
      Function.Injective z.2.1 ∧
      Finset.univ.image z.2.1 = Finset.univ \ z.1 ∧
      ∀ j : Fin (n - s),
        (z.2.2 j).1 ⟨2 * k - 1, by omega⟩ = z.2.1 j ∧
        ∀ r : Fin (2 * k), r.1 < 2 * k - 1 →
          (z.2.2 j).1 r ∈ z.1 ∨ ∃ r' : Fin (n - s), r'.1 < j.1 ∧ (z.2.2 j).1 r = z.2.1 r' := by
  simp [countingTriples]

/-- A vector `a : Fin n → ZMod p × ZMod p` is compatible with a triple `z` if for every step `j`,
the signed sum `∑ r, ± a (F_j r)` vanishes. -/
def Compatible {p k s n : ℕ} (a : Fin n → ZMod p × ZMod p) (z : CountingTriple k s n) : Prop :=
  ∀ j : Fin (n - s), signedSum a k (z.2.2 j).2 (z.2.2 j).1 = 0

lemma compatible_iff {p k s n : ℕ} (a : Fin n → ZMod p × ZMod p) (z : CountingTriple k s n) :
    Compatible a z ↔ ∀ j : Fin (n - s), signedSum a k (z.2.2 j).2 (z.2.2 j).1 = 0 :=
  Iff.rfl

/-- Decidability of `Compatible a z`. -/
instance instDecidableCompatible {p k s n : ℕ} (a : Fin n → ZMod p × ZMod p)
    (z : CountingTriple k s n) :
    Decidable (Compatible a z) :=
  decidable_of_iff (∀ j : Fin (n - s), signedSum a k (z.2.2 j).2 (z.2.2 j).1 = 0)
    (compatible_iff a z).symm

private lemma prod_range_succ_eq_div_factorial {s m : ℕ} (hs : 1 ≤ s) :
    (∏ j ∈ Finset.range m, ((s + j : ℕ) : ℝ)) =
      (((s + m - 1).factorial : ℝ) / ((s - 1).factorial : ℝ)) := by
  induction m with
  | zero =>
    simp only [Finset.prod_range_zero, add_zero]
    have hpos : (0 : ℝ) < ((s - 1).factorial : ℝ) := by positivity
    rw [div_self hpos.ne']
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]
    have hfac : (s + (m + 1) - 1).factorial = (s + m) * (s + m - 1).factorial := by
      have h1 : s + (m + 1) - 1 = (s + m - 1) + 1 := by omega
      rw [h1, Nat.factorial_succ]
      congr 1
      omega
    have hfacR : ((s + (m + 1) - 1).factorial : ℝ) =
        ((s + m : ℕ) : ℝ) * ((s + m - 1).factorial : ℝ) := by exact_mod_cast hfac
    rw [hfacR]
    ring

private lemma card_countingTriples_eq_prod {k s n : ℕ} (hk : 1 ≤ k) :
    ((countingTriples k s n hk).card : ℝ) =
      ((n.choose s : ℝ) * ((n - s).factorial : ℝ)) *
        ∏ j ∈ Finset.range (n - s), ((2 : ℝ) ^ (2 * k) * ((s + j : ℕ) : ℝ) ^ (2 * k - 1)) := by
  classical
  set P : Finset (Finset (Fin n) × (Fin (n - s) → Fin n)) :=
    Finset.univ.filter fun u ↦
      u.1.card = s ∧ Function.Injective u.2 ∧ Finset.univ.image u.2 = Finset.univ \ u.1
  have hP_card : P.card = n.choose s * (n - s).factorial := by
    have hP_eq :
        P = (Finset.univ.powersetCard s).biUnion fun I ↦
          (Finset.univ.filter fun perm : Fin (n - s) → Fin n ↦
            Function.Injective perm ∧ Finset.univ.image perm = Finset.univ \ I).map
            ⟨fun perm ↦ (I, perm), fun _ _ h ↦ (Prod.mk.inj h).2⟩ := by
      ext ⟨I, perm⟩
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_powersetCard, Finset.subset_univ, Finset.mem_map]
      constructor
      · rintro ⟨hI, hinj, himg⟩
        exact ⟨I, hI, perm, ⟨hinj, himg⟩, rfl⟩
      · rintro ⟨I', hI', perm', ⟨hinj, himg⟩, hpair⟩
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        exact ⟨hI', hinj, himg⟩
    rw [hP_eq, Finset.card_biUnion]
    · have hfiber : ∀ I ∈ Finset.univ.powersetCard s,
          ((Finset.univ.filter fun perm : Fin (n - s) → Fin n ↦
            Function.Injective perm ∧ Finset.univ.image perm = Finset.univ \ I).map
            ⟨fun perm ↦ (I, perm), fun _ _ h ↦ (Prod.mk.inj h).2⟩).card = (n - s).factorial := by
        intro I hI
        rw [Finset.card_map]
        have hI_card : I.card = s := (Finset.mem_powersetCard.mp hI).2
        have hcompl_card : (Finset.univ \ I : Finset (Fin n)).card = n - s := by
          have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
          rw [Finset.card_univ, Fintype.card_fin, hI_card] at hadd
          omega
        let eCompl : (Finset.univ \ I : Finset (Fin n)) ≃ Fin (n - s) :=
          Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcompl_card])
        have hcard_equiv :
            (Finset.univ.filter fun perm : Fin (n - s) → Fin n ↦
              Function.Injective perm ∧ Finset.univ.image perm = Finset.univ \ I).card =
              Fintype.card (Equiv.Perm (Fin (n - s))) := by
          refine Finset.card_bij
            (fun perm hperm ↦
              Equiv.ofBijective (fun j ↦ eCompl ⟨perm j, by
                have hmem : perm j ∈ Finset.univ.image perm :=
                  Finset.mem_image_of_mem perm (Finset.mem_univ j)
                rw [(Finset.mem_filter.mp hperm).2.2] at hmem
                exact hmem⟩)
                ⟨fun a b hab ↦ (Finset.mem_filter.mp hperm).2.1
                    (congrArg Subtype.val (eCompl.injective hab)),
                 fun y ↦ by
                  have hy := (eCompl.symm y).2
                  have hx' : (eCompl.symm y).1 ∈ Finset.univ.image perm := by
                    rw [(Finset.mem_filter.mp hperm).2.2]
                    exact hy
                  rcases Finset.mem_image.mp hx' with ⟨j, _, hj⟩
                  exact ⟨j, by
                    have hsub : (⟨perm j, by
                        have hmem : perm j ∈ Finset.univ.image perm :=
                          Finset.mem_image_of_mem perm (Finset.mem_univ j)
                        rw [(Finset.mem_filter.mp hperm).2.2] at hmem
                        exact hmem⟩ : (Finset.univ \ I : Finset (Fin n))) = eCompl.symm y :=
                      Subtype.ext hj
                    dsimp only
                    rw [hsub]
                    simp⟩⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro p₁ _ p₂ _ h
            funext j
            exact congrArg Subtype.val (eCompl.injective (Equiv.congr_fun h j))
          · intro e _
            refine ⟨fun j ↦ (eCompl.symm (e j)).1,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
            · intro a b hab
              exact e.injective (eCompl.symm.injective (Subtype.ext hab))
            · ext x
              simp only [Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨j, rfl⟩; exact (eCompl.symm (e j)).2
              · intro hx
                refine ⟨e.symm (eCompl ⟨x, hx⟩), ?_⟩
                simp
            · ext j
              simp
        rw [hcard_equiv, Fintype.card_perm, Fintype.card_fin]
      rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · intro I₁ _ I₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      simp only [Finset.mem_map] at hz₁ hz₂
      rcases hz₁ with ⟨_, _, rfl⟩
      rcases hz₂ with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  have hZ_eq :
      countingTriples k s n hk =
        P.biUnion fun u ↦
          (Finset.univ.filter fun steps :
              Fin (n - s) → (Fin (2 * k) → Fin n) × (Fin (2 * k) → Bool) ↦
            ∀ j : Fin (n - s),
              (steps j).1 ⟨2 * k - 1, by omega⟩ = u.2 j ∧
              ∀ r : Fin (2 * k), r.1 < 2 * k - 1 →
                (steps j).1 r ∈ u.1 ∨
                  ∃ r' : Fin (n - s), r'.1 < j.1 ∧ (steps j).1 r = u.2 r').map
            ⟨fun steps ↦ (u.1, u.2, steps), fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2⟩ := by
    ext ⟨I, perm, steps⟩
    simp only [mem_countingTriples, P, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_map]
    constructor
    · rintro ⟨hI, hinj, himg, hsteps⟩
      exact ⟨(I, perm), ⟨hI, hinj, himg⟩, steps, hsteps, rfl⟩
    · rintro ⟨⟨I', perm'⟩, ⟨hI', hinj', himg'⟩, steps', hsteps', h⟩
      rcases Prod.mk.inj h with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact ⟨hI', hinj', himg', hsteps'⟩
  have hZ_card :
      (countingTriples k s n hk).card =
        P.card * ∏ j ∈ Finset.range (n - s), (2 ^ (2 * k) * (s + j) ^ (2 * k - 1)) := by
    rw [hZ_eq, Finset.card_biUnion]
    · have hfiber : ∀ u ∈ P,
          ((Finset.univ.filter fun steps :
              Fin (n - s) → (Fin (2 * k) → Fin n) × (Fin (2 * k) → Bool) ↦
            ∀ j : Fin (n - s),
              (steps j).1 ⟨2 * k - 1, by omega⟩ = u.2 j ∧
              ∀ r : Fin (2 * k), r.1 < 2 * k - 1 →
                (steps j).1 r ∈ u.1 ∨
                  ∃ r' : Fin (n - s), r'.1 < j.1 ∧ (steps j).1 r = u.2 r').map
            ⟨fun steps ↦ (u.1, u.2, steps),
              fun _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).2).2⟩).card =
            ∏ j ∈ Finset.range (n - s), (2 ^ (2 * k) * (s + j) ^ (2 * k - 1)) := by
        intro u hu
        rcases (Finset.mem_filter.mp hu).2 with ⟨hI_card, hinj, himg⟩
        rw [Finset.card_map]
        let allowed : Fin (n - s) → Finset (Fin n) := fun j ↦
          u.1 ∪ (Finset.univ.filter fun r' : Fin (n - s) ↦ r'.1 < j.1).image u.2
        have hall_card : ∀ j : Fin (n - s), (allowed j).card = s + j.1 := by
          intro j
          have hdisj : Disjoint u.1
              ((Finset.univ.filter fun r' : Fin (n - s) ↦ r'.1 < j.1).image u.2) := by
            rw [Finset.disjoint_left]
            intro x hx₁ hx₂
            rcases Finset.mem_image.mp hx₂ with ⟨r', _, rfl⟩
            have hmem : u.2 r' ∈ Finset.univ.image u.2 :=
              Finset.mem_image_of_mem u.2 (Finset.mem_univ r')
            rw [himg] at hmem
            exact (Finset.mem_sdiff.mp hmem).2 hx₁
          rw [Finset.card_union_of_disjoint hdisj, hI_card,
            Finset.card_image_of_injective _ hinj]
          congr 1
          trans (Finset.range j.1).card
          · refine Finset.card_bij (fun r' _ ↦ r'.1) ?_ ?_ ?_
            · intro r' hr'
              exact Finset.mem_range.mpr (Finset.mem_filter.mp hr').2
            · intro a _ b _ h; exact Fin.ext h
            · intro m hm
              have hmlt : m < j.1 := Finset.mem_range.mp hm
              exact ⟨⟨m, lt_trans hmlt j.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmlt⟩, rfl⟩
          · exact Finset.card_range j.1
        let stepSet : Fin (n - s) → Finset ((Fin (2 * k) → Fin n) × (Fin (2 * k) → Bool)) :=
          fun j ↦ Finset.univ.filter fun st ↦
            st.1 ⟨2 * k - 1, by omega⟩ = u.2 j ∧
            ∀ r : Fin (2 * k), r.1 < 2 * k - 1 → st.1 r ∈ allowed j
        have hpi_eq :
            (Finset.univ.filter fun steps :
                Fin (n - s) → (Fin (2 * k) → Fin n) × (Fin (2 * k) → Bool) ↦
              ∀ j : Fin (n - s),
                (steps j).1 ⟨2 * k - 1, by omega⟩ = u.2 j ∧
                ∀ r : Fin (2 * k), r.1 < 2 * k - 1 →
                  (steps j).1 r ∈ u.1 ∨
                    ∃ r' : Fin (n - s), r'.1 < j.1 ∧ (steps j).1 r = u.2 r') =
              Fintype.piFinset stepSet := by
          ext steps
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, stepSet,
            allowed, Finset.mem_union, Finset.mem_image, eq_comm]
        rw [hpi_eq, Fintype.card_piFinset]
        have hstep_card : ∀ j : Fin (n - s),
            (stepSet j).card = 2 ^ (2 * k) * (s + j.1) ^ (2 * k - 1) := by
          intro j
          have hbij :
              (stepSet j).card =
                Fintype.card ((Fin (2 * k) → Bool) × (Fin (2 * k - 1) → allowed j)) := by
            refine Finset.card_bij
              (fun st hst ↦
                (st.2, fun r : Fin (2 * k - 1) ↦
                  ⟨st.1 ⟨r.1, by omega⟩, (Finset.mem_filter.mp hst).2.2 ⟨r.1, by omega⟩ r.2⟩))
              ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro st₁ hst₁ st₂ hst₂ h
              rcases Prod.mk.inj h with ⟨hε, hf⟩
              apply Prod.ext
              · funext r
                by_cases hr : r.1 < 2 * k - 1
                · exact congrArg Subtype.val (congrFun hf ⟨r.1, hr⟩)
                · have hreq : r = ⟨2 * k - 1, by omega⟩ := by
                    have hlt := r.2
                    ext; dsimp; omega
                  rw [hreq, (Finset.mem_filter.mp hst₁).2.1, (Finset.mem_filter.mp hst₂).2.1]
              · exact hε
            · intro ⟨ε, g⟩ _
              let f : Fin (2 * k) → Fin n := fun r ↦
                if hr : r.1 < 2 * k - 1 then (g ⟨r.1, hr⟩).1 else u.2 j
              refine ⟨(f, ε), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
              · simp [f]
              · intro r hr
                simp only [f, hr, ↓reduceDIte]
                exact (g ⟨r.1, hr⟩).2
              · apply Prod.ext
                · rfl
                · funext r; simp [f, r.2]
          rw [hbij, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, Fintype.card_fin, Fintype.card_coe, hall_card j]
        rw [Finset.prod_congr rfl (fun j _ ↦ hstep_card j)]
        exact Fin.prod_univ_eq_prod_range (fun m ↦ 2 ^ (2 * k) * (s + m) ^ (2 * k - 1)) (n - s)
      rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
    · intro u₁ _ u₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz₁ hz₂
      simp only [Finset.mem_map] at hz₁ hz₂
      rcases hz₁ with ⟨_, _, rfl⟩
      rcases hz₂ with ⟨_, _, h⟩
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      exact hne (Prod.ext h1 (Prod.mk.inj h2).1).symm
  rw [hZ_card, hP_card]
  push_cast
  rfl

/-- Upper bound on the number of valid triples: the cardinality of `countingTriples k s n hk`
is at most `(s / n) ^ (2 * k - 1) * (2 ^ (n - s) * n! / s!) ^ (2 * k)`. -/
theorem card_countingTriples_le {k s n : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) (hsn : s ≤ n) :
    ((countingTriples k s n hk).card : ℝ) ≤
      ((s : ℝ) / (n : ℝ)) ^ (2 * k - 1) *
        ((2 : ℝ) ^ (n - s) * ((n.factorial : ℝ) / (s.factorial : ℝ))) ^ (2 * k) := by
  have heq := card_countingTriples_eq_prod (k := k) (s := s) (n := n) hk
  rw [heq]
  have hn_ge1 : 1 ≤ n := le_trans hs hsn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hsfac_pos : (0 : ℝ) < (s.factorial : ℝ) := by positivity
  have hsm1_pos : (0 : ℝ) < ((s - 1).factorial : ℝ) := by positivity
  have hprod_split :
      (∏ j ∈ Finset.range (n - s), ((2 : ℝ) ^ (2 * k) * ((s + j : ℕ) : ℝ) ^ (2 * k - 1))) =
        ((2 : ℝ) ^ (2 * k)) ^ (n - s) *
          (∏ j ∈ Finset.range (n - s), ((s + j : ℕ) : ℝ)) ^ (2 * k - 1) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_pow]
  rw [hprod_split, prod_range_succ_eq_div_factorial hs]
  have hsm : s + (n - s) - 1 = n - 1 := by omega
  rw [hsm]
  have hchoose_fac : (n.choose s : ℝ) * ((n - s).factorial : ℝ) =
      (n.factorial : ℝ) / (s.factorial : ℝ) := by
    have hnat : n.choose s * s.factorial * (n - s).factorial = n.factorial :=
      Nat.choose_mul_factorial_mul_factorial hsn
    have hR :
        (n.choose s : ℝ) * (s.factorial : ℝ) * ((n - s).factorial : ℝ) = (n.factorial : ℝ) := by
      exact_mod_cast hnat
    rw [eq_div_iff hsfac_pos.ne']
    linarith
  have hn_fac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    have hnat : n.factorial = n * (n - 1).factorial :=
      (Nat.mul_factorial_pred (Nat.pos_iff_ne_zero.mp hn_ge1)).symm
    exact_mod_cast hnat
  have hs_fac : (s.factorial : ℝ) = (s : ℝ) * ((s - 1).factorial : ℝ) := by
    have hnat : s.factorial = s * (s - 1).factorial :=
      (Nat.mul_factorial_pred (Nat.pos_iff_ne_zero.mp hs)).symm
    exact_mod_cast hnat
  have hratio : ((n - 1).factorial : ℝ) / ((s - 1).factorial : ℝ) =
      ((s : ℝ) / (n : ℝ)) * ((n.factorial : ℝ) / (s.factorial : ℝ)) := by
    rw [hn_fac, hs_fac]
    field_simp [hn_pos.ne', hs_pos.ne', hsm1_pos.ne']
  rw [hchoose_fac, hratio, mul_pow, mul_pow]
  have h2pow : ((2 : ℝ) ^ (2 * k)) ^ (n - s) = ((2 : ℝ) ^ (n - s)) ^ (2 * k) := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  have hfac_pow :
      (n.factorial : ℝ) / (s.factorial : ℝ) *
          ((n.factorial : ℝ) / (s.factorial : ℝ)) ^ (2 * k - 1) =
        ((n.factorial : ℝ) / (s.factorial : ℝ)) ^ (2 * k) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ 2 * k)]
  rw [h2pow]
  apply le_of_eq
  calc (n.factorial : ℝ) / (s.factorial : ℝ) *
        (((2 : ℝ) ^ (n - s)) ^ (2 * k) *
          (((s : ℝ) / (n : ℝ)) ^ (2 * k - 1) *
            ((n.factorial : ℝ) / (s.factorial : ℝ)) ^ (2 * k - 1)))
      = ((s : ℝ) / (n : ℝ)) ^ (2 * k - 1) *
          (((2 : ℝ) ^ (n - s)) ^ (2 * k) *
            ((n.factorial : ℝ) / (s.factorial : ℝ) *
              ((n.factorial : ℝ) / (s.factorial : ℝ)) ^ (2 * k - 1))) := by ring
    _ = ((s : ℝ) / (n : ℝ)) ^ (2 * k - 1) *
          (((2 : ℝ) ^ (n - s)) ^ (2 * k) *
            ((n.factorial : ℝ) / (s.factorial : ℝ)) ^ (2 * k)) := by rw [hfac_pow]

/-- Fiber bound over triples: every triple `z ∈ countingTriples k s n hk` is compatible with at most
`p ^ (2 * s)` vectors `a : Fin n → ZMod p × ZMod p`. -/
theorem card_compatible_vectors_le {p k s n : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {z : CountingTriple k s n} (hz : z ∈ countingTriples k s n hk) :
    (Finset.univ.filter fun a : Fin n → ZMod p × ZMod p ↦ Compatible a z).card ≤ p ^ (2 * s) := by
  classical
  rcases (mem_countingTriples.mp hz) with ⟨hI_card, hinj, himg, hsteps⟩
  have hinj_res :
      Set.InjOn (fun (a : Fin n → ZMod p × ZMod p) (i : z.1) ↦ a i)
        (Finset.univ.filter fun a : Fin n → ZMod p × ZMod p ↦ Compatible a z) := by
    intro a₁ ha₁ a₂ ha₂ hres
    have hcomp₁ : Compatible a₁ z := (Finset.mem_filter.mp ha₁).2
    have hcomp₂ : Compatible a₂ z := (Finset.mem_filter.mp ha₂).2
    have hagree_I : ∀ i ∈ z.1, a₁ i = a₂ i := fun i hi ↦ congrFun hres ⟨i, hi⟩
    have hagree_perm : ∀ m : ℕ, (hm : m < n - s) → a₁ (z.2.1 ⟨m, hm⟩) = a₂ (z.2.1 ⟨m, hm⟩) := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro hm
        let j : Fin (n - s) := ⟨m, hm⟩
        have hstep := hsteps j
        have hsum₁ := hcomp₁ j
        have hsum₂ := hcomp₂ j
        let last : Fin (2 * k) := ⟨2 * k - 1, by omega⟩
        have hsplit : ∀ a : Fin n → ZMod p × ZMod p,
            signedSum a k (z.2.2 j).2 (z.2.2 j).1 =
              (if (z.2.2 j).2 last then a (z.2.1 j) else -a (z.2.1 j)) +
                ∑ r ∈ Finset.univ.erase last,
                  if (z.2.2 j).2 r then a ((z.2.2 j).1 r) else -a ((z.2.2 j).1 r) := by
          intro a
          rw [signedSum_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ last), hstep.1]
        rw [hsplit a₁] at hsum₁
        rw [hsplit a₂] at hsum₂
        have htail :
            ∑ r ∈ Finset.univ.erase last,
              (if (z.2.2 j).2 r then a₁ ((z.2.2 j).1 r) else -a₁ ((z.2.2 j).1 r)) =
            ∑ r ∈ Finset.univ.erase last,
              (if (z.2.2 j).2 r then a₂ ((z.2.2 j).1 r) else -a₂ ((z.2.2 j).1 r)) := by
          apply Finset.sum_congr rfl
          intro r hr
          have hr_ne : r ≠ last := Finset.ne_of_mem_erase hr
          have hr_lt : r.1 < 2 * k - 1 := by
            have : r.1 ≠ 2 * k - 1 := fun heq ↦ hr_ne (Fin.ext heq)
            omega
          rcases hstep.2 r hr_lt with hI | ⟨r', hr'lt, hreq⟩
          · rw [hagree_I _ hI]
          · rw [hreq, ih r'.1 hr'lt r'.2]
        rw [htail] at hsum₁
        have hlast_eq :
            (if (z.2.2 j).2 last then a₁ (z.2.1 j) else -a₁ (z.2.1 j)) =
              (if (z.2.2 j).2 last then a₂ (z.2.1 j) else -a₂ (z.2.1 j)) :=
          add_right_cancel (hsum₁.trans hsum₂.symm)
        cases hsign : (z.2.2 j).2 last
        · simp only [hsign, Bool.false_eq_true, ↓reduceIte, neg_inj] at hlast_eq
          exact hlast_eq
        · simp only [hsign, ↓reduceIte] at hlast_eq
          exact hlast_eq
    funext i
    by_cases hi : i ∈ z.1
    · exact hagree_I i hi
    · have him : i ∈ Finset.univ.image z.2.1 := by
        rw [himg]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
      rcases Finset.mem_image.mp him with ⟨j, _, rfl⟩
      exact hagree_perm j.1 j.2
  calc (Finset.univ.filter fun a : Fin n → ZMod p × ZMod p ↦ Compatible a z).card
      = ((Finset.univ.filter fun a : Fin n → ZMod p × ZMod p ↦ Compatible a z).image
          (fun (a : Fin n → ZMod p × ZMod p) (i : z.1) ↦ a i)).card :=
        (Finset.card_image_of_injOn hinj_res).symm
    _ ≤ Fintype.card (z.1 → ZMod p × ZMod p) := Finset.card_le_univ _
    _ = p ^ (2 * s) := by
        rw [Fintype.card_fun, Fintype.card_prod, ZMod.card, Fintype.card_coe, hI_card, ← sq,
          ← pow_mul]

/-- Given any `v : ι → ZMod p × ZMod p` with `1 ≤ k`, the number of zero-sum solutions `(ε, f)`
in `signedZeroSols v k α` whose last coordinate `f (2k - 1)` is unique is at least
`α * rkCount v k α`. -/
private lemma card_unique_last_ge {ι : Type*} [Fintype ι] [DecidableEq ι] {p k : ℕ}
    (hk : 1 ≤ k) (v : ι → ZMod p × ZMod p) {α : ℝ} :
    α * (rkCount v k α : ℝ) ≤
      (((signedZeroSols v k α).filter fun q ↦
          ∀ r : Fin (2 * k), r.1 < 2 * k - 1 → q.2 r ≠ q.2 ⟨2 * k - 1, by omega⟩).card : ℝ) := by
  classical
  let last : Fin (2 * k) := ⟨2 * k - 1, by omega⟩
  have hlast_val : last.1 = 2 * k - 1 := rfl
  let S := signedZeroSols v k α
  let uniqPos (f : Fin (2 * k) → ι) : Finset (Fin (2 * k)) :=
    Finset.univ.filter fun i ↦ ∀ j : Fin (2 * k), j ≠ i → f j ≠ f i
  have huniq_ge : ∀ q ∈ S, 2 * α * (k : ℝ) ≤ ((uniqPos q.2).card : ℝ) := by
    intro q hq
    have hcard_img : (1 + α) * (k : ℝ) ≤ ((Finset.univ.image q.2).card : ℝ) :=
      (mem_signedZeroSols v k α).mp hq |>.2
    let img := Finset.univ.image q.2
    let img1 := img.filter fun x ↦ (Finset.univ.filter fun j ↦ q.2 j = x).card = 1
    let img2 := img.filter fun x ↦ 2 ≤ (Finset.univ.filter fun j ↦ q.2 j = x).card
    have hpart_img : img = img1 ∪ img2 := by
      ext x
      simp only [img1, img2, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        have hpos : 1 ≤ (Finset.univ.filter fun r ↦ q.2 r = q.2 j).card :=
          Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
        by_cases h1 : (Finset.univ.filter fun r ↦ q.2 r = q.2 j).card = 1
        · exact Or.inl ⟨hx, h1⟩
        · exact Or.inr ⟨hx, by omega⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hdisj : Disjoint img1 img2 := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      have c1 := (Finset.mem_filter.mp h1).2
      have c2 := (Finset.mem_filter.mp h2).2
      omega
    have hcard_img_eq : img.card = img1.card + img2.card := by
      rw [hpart_img, Finset.card_union_of_disjoint hdisj]
    have hsum_fibers :
        ∑ x ∈ img, (Finset.univ.filter fun j ↦ q.2 j = x).card = 2 * k := by
      have := Finset.card_eq_sum_card_fiberwise (f := q.2) (s := Finset.univ) (t := img)
        (fun j _ ↦ Finset.mem_image_of_mem q.2 (Finset.mem_univ j))
      simpa [Fintype.card_fin] using this.symm
    have himg1_eq : img1.card = (uniqPos q.2).card := by
      refine Finset.card_bij (fun x hx ↦
        (Finset.card_eq_one.mp (Finset.mem_filter.mp hx).2).choose) ?_ ?_ ?_
      · intro x hx
        have hspec := (Finset.card_eq_one.mp (Finset.mem_filter.mp hx).2).choose_spec
        set i := (Finset.card_eq_one.mp (Finset.mem_filter.mp hx).2).choose
        have hi_mem : i ∈ Finset.univ.filter fun j ↦ q.2 j = x := by
          rw [hspec]; exact Finset.mem_singleton_self i
        have hqi : q.2 i = x := (Finset.mem_filter.mp hi_mem).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j hji hqji ↦ hji ?_⟩
        have hj_mem : j ∈ Finset.univ.filter fun r ↦ q.2 r = x :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hqji.trans hqi⟩
        rw [hspec, Finset.mem_singleton] at hj_mem
        exact hj_mem
      · intro x₁ hx₁ x₂ hx₂ heq
        have hspec₁ := (Finset.card_eq_one.mp (Finset.mem_filter.mp hx₁).2).choose_spec
        have hspec₂ := (Finset.card_eq_one.mp (Finset.mem_filter.mp hx₂).2).choose_spec
        set i₁ := (Finset.card_eq_one.mp (Finset.mem_filter.mp hx₁).2).choose
        set i₂ := (Finset.card_eq_one.mp (Finset.mem_filter.mp hx₂).2).choose
        have h1 : q.2 i₁ = x₁ := by
          have hm : i₁ ∈ Finset.univ.filter fun j ↦ q.2 j = x₁ := by
            rw [hspec₁]; exact Finset.mem_singleton_self i₁
          exact (Finset.mem_filter.mp hm).2
        have h2 : q.2 i₂ = x₂ := by
          have hm : i₂ ∈ Finset.univ.filter fun j ↦ q.2 j = x₂ := by
            rw [hspec₂]; exact Finset.mem_singleton_self i₂
          exact (Finset.mem_filter.mp hm).2
        rw [← h1, ← h2, heq]
      · intro i hi
        have huniq := (Finset.mem_filter.mp hi).2
        have hfib : (Finset.univ.filter fun j ↦ q.2 j = q.2 i) = {i} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h ↦ by_contra fun hne ↦ huniq j hne h, fun h ↦ h ▸ rfl⟩
        have hx_mem : q.2 i ∈ img1 :=
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem q.2 (Finset.mem_univ i), by simp [hfib]⟩
        refine ⟨q.2 i, hx_mem, ?_⟩
        have hspec := (Finset.card_eq_one.mp (Finset.mem_filter.mp hx_mem).2).choose_spec
        exact (Finset.singleton_injective (hfib.symm.trans hspec)).symm
    have h2k_ge : img1.card + 2 * img2.card ≤ 2 * k := by
      rw [← hsum_fibers, hpart_img, Finset.sum_union hdisj]
      have hs1 : img1.card = ∑ x ∈ img1, (Finset.univ.filter fun j ↦ q.2 j = x).card := by
        rw [Finset.sum_congr rfl (fun x hx ↦ (Finset.mem_filter.mp hx).2), Finset.sum_const,
          smul_eq_mul, mul_one]
      have hs2 : 2 * img2.card ≤ ∑ x ∈ img2, (Finset.univ.filter fun j ↦ q.2 j = x).card := by
        calc 2 * img2.card = ∑ _x ∈ img2, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ x ∈ img2, (Finset.univ.filter fun j ↦ q.2 j = x).card :=
            Finset.sum_le_sum (fun x hx ↦ (Finset.mem_filter.mp hx).2)
      omega
    have hnat : 2 * img.card ≤ (uniqPos q.2).card + 2 * k := by omega
    have hR : 2 * (img.card : ℝ) ≤ ((uniqPos q.2).card : ℝ) + 2 * (k : ℝ) := by exact_mod_cast hnat
    linarith
  have hsymm : ∀ i : Fin (2 * k),
      (S.filter fun q ↦ i ∈ uniqPos q.2).card = (S.filter fun q ↦ last ∈ uniqPos q.2).card := by
    intro i
    let σ : Equiv.Perm (Fin (2 * k)) := Equiv.swap i last
    refine Finset.card_bij (fun q _ ↦ (q.1 ∘ σ, q.2 ∘ σ)) ?_ ?_ ?_
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqS, hiu⟩
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [mem_signedZeroSols] at hqS ⊢
        refine ⟨(signedSum_comp_equiv v k q.1 q.2 σ).trans hqS.1, ?_⟩
        have himg : Finset.univ.image (q.2 ∘ σ) = Finset.univ.image q.2 := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp]
          exact ⟨fun ⟨j, hj⟩ ↦ ⟨σ j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩
        rw [himg]
        exact hqS.2
      · rw [Finset.mem_filter] at hiu ⊢
        refine ⟨Finset.mem_univ _, fun j hjl ↦ ?_⟩
        simp only [Function.comp, σ, Equiv.swap_apply_right]
        exact hiu.2 (σ j) (fun heq ↦ hjl (σ.injective (by simp [σ, heq])))
    · intro q₁ _ q₂ _ h
      rcases Prod.mk.inj h with ⟨h1, h2⟩
      apply Prod.ext <;> funext j
      · simpa [Function.comp] using congrFun h1 (σ.symm j)
      · simpa [Function.comp] using congrFun h2 (σ.symm j)
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqS, hlu⟩
      refine ⟨(q.1 ∘ σ, q.2 ∘ σ), Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
      · rw [mem_signedZeroSols] at hqS ⊢
        refine ⟨(signedSum_comp_equiv v k q.1 q.2 σ).trans hqS.1, ?_⟩
        have himg : Finset.univ.image (q.2 ∘ σ) = Finset.univ.image q.2 := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp]
          exact ⟨fun ⟨j, hj⟩ ↦ ⟨σ j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩
        rw [himg]
        exact hqS.2
      · rw [Finset.mem_filter] at hlu ⊢
        refine ⟨Finset.mem_univ _, fun j hji ↦ ?_⟩
        simp only [Function.comp, σ, Equiv.swap_apply_left]
        exact hlu.2 (σ j) (fun heq ↦ hji (σ.injective (by simp [σ, heq])))
      · apply Prod.ext <;> funext j <;> simp [Function.comp, σ]
  have hdouble :
      ∑ q ∈ S, (uniqPos q.2).card =
        (2 * k) * (S.filter fun q ↦ last ∈ uniqPos q.2).card := by
    calc ∑ q ∈ S, (uniqPos q.2).card
        = ∑ q ∈ S, ∑ i : Fin (2 * k), if i ∈ uniqPos q.2 then 1 else 0 := by
            apply Finset.sum_congr rfl; intro q _; simp
      _ = ∑ i : Fin (2 * k), ∑ q ∈ S, if i ∈ uniqPos q.2 then 1 else 0 := Finset.sum_comm
      _ = ∑ i : Fin (2 * k), (S.filter fun q ↦ i ∈ uniqPos q.2).card := by
            apply Finset.sum_congr rfl; intro i _; simp
      _ = ∑ _i : Fin (2 * k), (S.filter fun q ↦ last ∈ uniqPos q.2).card :=
            Finset.sum_congr rfl (fun i _ ↦ hsymm i)
      _ = (2 * k) * (S.filter fun q ↦ last ∈ uniqPos q.2).card := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hfilter_eq :
      (S.filter fun q ↦ last ∈ uniqPos q.2) =
        S.filter fun q ↦ ∀ r : Fin (2 * k), r.1 < 2 * k - 1 → q.2 r ≠ q.2 last := by
    ext q
    simp only [Finset.mem_filter, uniqPos, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hq, h⟩
      exact ⟨hq, fun r hr ↦ h r (fun heq ↦ by have := congrArg Fin.val heq; omega)⟩
    · rintro ⟨hq, h⟩
      refine ⟨hq, fun r hne ↦ h r ?_⟩
      have hne_val : r.1 ≠ 2 * k - 1 := fun heq ↦ hne (Fin.ext (by omega))
      have hlt := r.2
      omega
  have hsum_ge : (S.card : ℝ) * (2 * α * (k : ℝ)) ≤
      (2 * (k : ℝ)) * ((S.filter fun q ↦ last ∈ uniqPos q.2).card : ℝ) := by
    have h1 : (S.card : ℝ) * (2 * α * (k : ℝ)) ≤ ∑ q ∈ S, ((uniqPos q.2).card : ℝ) := by
      calc (S.card : ℝ) * (2 * α * (k : ℝ))
          = ∑ _q ∈ S, (2 * α * (k : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ q ∈ S, ((uniqPos q.2).card : ℝ) := Finset.sum_le_sum huniq_ge
    have h2 : ∑ q ∈ S, ((uniqPos q.2).card : ℝ) =
        (2 * (k : ℝ)) * ((S.filter fun q ↦ last ∈ uniqPos q.2).card : ℝ) := by
      have hcast : ((∑ q ∈ S, (uniqPos q.2).card : ℕ) : ℝ) =
          (((2 * k) * (S.filter fun q ↦ last ∈ uniqPos q.2).card : ℕ) : ℝ) := by
        exact_mod_cast hdouble
      push_cast at hcast
      exact hcast
    linarith
  rw [← hfilter_eq, rkCount_def]
  have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  nlinarith

private lemma card_chains_ge {p k s n : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hs : 1 ≤ s)
    {t α : ℝ} (ht : 0 < t) (hα : 0 < α) {a : Fin n → ZMod p × ZMod p}
    (ha : a ∈ badVectors p k s n t α) :
    ∀ m : ℕ, ∀ A : Finset (Fin n), A.card = s + m →
      (∏ j ∈ Finset.range m,
          (α * t * (2 : ℝ) ^ (2 * k) * ((s + j + 1 : ℕ) : ℝ) ^ (2 * k) / (p : ℝ))) ≤
        ((Finset.univ.filter fun c :
            (Fin m → Fin n) × (Fin m → (Fin (2 * k) → Fin n) × (Fin (2 * k) → Bool)) ↦
          Function.Injective c.1 ∧
          (∀ j : Fin m, c.1 j ∈ A) ∧
          ∀ j : Fin m,
            signedSum a k (c.2 j).2 (c.2 j).1 = 0 ∧
            (c.2 j).1 ⟨2 * k - 1, by omega⟩ = c.1 j ∧
            ∀ r : Fin (2 * k), r.1 < 2 * k - 1 →
              (c.2 j).1 r ∈
                A \ (Finset.univ.filter fun j' : Fin m ↦ j.1 ≤ j'.1).image c.1).card : ℝ) := by
  classical
  intro m
  induction m with
  | zero =>
    intro A _
    simp only [Finset.prod_range_zero]
    have hne : (Finset.univ.filter fun c :
        (Fin 0 → Fin n) × (Fin 0 → (Fin (2 * k) → Fin n) × (Fin (2 * k) → Bool)) ↦
        Function.Injective c.1 ∧
        (∀ j : Fin 0, c.1 j ∈ A) ∧
        ∀ j : Fin 0,
          signedSum a k (c.2 j).2 (c.2 j).1 = 0 ∧
          (c.2 j).1 ⟨2 * k - 1, by omega⟩ = c.1 j ∧
          ∀ r : Fin (2 * k), r.1 < 2 * k - 1 →
            (c.2 j).1 r ∈
              A \ (Finset.univ.filter fun j' : Fin 0 ↦ j.1 ≤ j'.1).image c.1).Nonempty :=
      ⟨(Fin.elim0, Fin.elim0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ j.elim0,
        fun j ↦ j.elim0, fun j ↦ j.elim0⟩⟩
    exact_mod_cast hne.card_pos
  | succ m ih =>
    intro A hA_card
    rw [Finset.prod_range_succ]
    let last : Fin (2 * k) := ⟨2 * k - 1, by omega⟩
    let Q := (signedZeroSols (fun i : A ↦ a i) k α).filter fun q ↦
      ∀ r : Fin (2 * k), r.1 < 2 * k - 1 → q.2 r ≠ q.2 last
    have hQ_ge :
        α * t * (2 : ℝ) ^ (2 * k) * ((s + m + 1 : ℕ) : ℝ) ^ (2 * k) / (p : ℝ) ≤ (Q.card : ℝ) := by
      have hbad := (mem_badVectors.mp ha) A (by omega)
      have huniq := card_unique_last_ge hk (fun i : A ↦ a i) (α := α)
      have h1 : α * (t * (2 : ℝ) ^ (2 * k) * (A.card : ℝ) ^ (2 * k) / (p : ℝ)) ≤
          α * (rkCount (fun i : A ↦ a i) k α : ℝ) :=
        mul_le_mul_of_nonneg_left hbad hα.le
      rw [hA_card] at h1
      have heq : α * (t * (2 : ℝ) ^ (2 * k) * ((s + (m + 1) : ℕ) : ℝ) ^ (2 * k) / (p : ℝ)) =
          α * t * (2 : ℝ) ^ (2 * k) * ((s + m + 1 : ℕ) : ℝ) ^ (2 * k) / (p : ℝ) := by
        have : s + (m + 1) = s + m + 1 := by omega
        rw [this]
        ring
      linarith
    let chainSet : Finset (Fin n) → (r : ℕ) →
        Finset ((Fin r → Fin n) × (Fin r → (Fin (2 * k) → Fin n) × (Fin (2 * k) → Bool))) :=
      fun B r ↦ Finset.univ.filter fun c ↦
        Function.Injective c.1 ∧
        (∀ j : Fin r, c.1 j ∈ B) ∧
        ∀ j : Fin r,
          signedSum a k (c.2 j).2 (c.2 j).1 = 0 ∧
          (c.2 j).1 last = c.1 j ∧
          ∀ i : Fin (2 * k), i.1 < 2 * k - 1 →
            (c.2 j).1 i ∈ B \ (Finset.univ.filter fun j' : Fin r ↦ j.1 ≤ j'.1).image c.1
    change _ ≤ ((chainSet A (m + 1)).card : ℝ)
    have hcard_sum :
        ∑ q ∈ Q, (chainSet (A.erase (q.2 last).1) m).card ≤ (chainSet A (m + 1)).card := by
      rw [← Finset.card_sigma]
      let lift : (Σ _q : (Fin (2 * k) → Bool) × (Fin (2 * k) → A),
          (Fin m → Fin n) × (Fin m → (Fin (2 * k) → Fin n) × (Fin (2 * k) → Bool))) →
          (Fin (m + 1) → Fin n) × (Fin (m + 1) → (Fin (2 * k) → Fin n) × (Fin (2 * k) → Bool)) :=
        fun ⟨q, c⟩ ↦
          (Fin.snoc c.1 (q.2 last).1,
           Fin.snoc c.2 (fun i ↦ (q.2 i).1, q.1))
      refine Finset.card_le_card_of_injOn lift ?_ ?_
      · intro ⟨q, c⟩ hqc
        rw [Finset.mem_coe, Finset.mem_sigma] at hqc
        rcases hqc with ⟨hqQ, hc⟩
        rcases Finset.mem_filter.mp hqQ with ⟨hqS, hq_uniq⟩
        rcases (mem_signedZeroSols _ _ _).mp hqS with ⟨hq_sum, _⟩
        rcases (Finset.mem_filter.mp hc).2 with ⟨hc_inj, hc_mem, hc_step⟩
        rw [Finset.mem_coe]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
        · intro j₁ j₂ heq
          induction j₁ using Fin.lastCases with
          | last =>
            induction j₂ using Fin.lastCases with
            | last => rfl
            | cast i₂ =>
              simp only [lift, Fin.snoc_last, Fin.snoc_castSucc] at heq
              exact absurd heq.symm (Finset.mem_erase.mp (hc_mem i₂)).1
          | cast i₁ =>
            induction j₂ using Fin.lastCases with
            | last =>
              simp only [lift, Fin.snoc_last, Fin.snoc_castSucc] at heq
              exact absurd heq (Finset.mem_erase.mp (hc_mem i₁)).1
            | cast i₂ =>
              simp only [lift, Fin.snoc_castSucc] at heq
              exact congrArg Fin.castSucc (hc_inj heq)
        · intro j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simp only [lift, Fin.snoc_last]
            exact (q.2 last).2
          · simp only [lift, Fin.snoc_castSucc]
            exact Finset.mem_of_mem_erase (hc_mem i)
        · intro j
          induction j using Fin.lastCases with
          | last =>
            simp only [lift, Fin.snoc_last]
            refine ⟨(signedSum_comp a Subtype.val k q.1 q.2).symm.trans hq_sum,
              by simp, fun r hr ↦ ?_⟩
            refine Finset.mem_sdiff.mpr ⟨(q.2 r).2, fun hmem ↦ ?_⟩
            rcases Finset.mem_image.mp hmem with ⟨j', hj', hjeq⟩
            have hj'le : m ≤ j'.1 := (Finset.mem_filter.mp hj').2
            have hj'eq : j' = Fin.last m := by ext; simp [Fin.val_last]; omega
            rw [hj'eq, Fin.snoc_last] at hjeq
            exact hq_uniq r hr (Subtype.ext hjeq.symm)
          | cast i =>
            simp only [lift, Fin.snoc_castSucc]
            rcases hc_step i with ⟨hsum, hlast, hprev⟩
            refine ⟨hsum, hlast, fun r hr ↦ ?_⟩
            have hmem := hprev r hr
            rw [Finset.mem_sdiff] at hmem ⊢
            refine ⟨Finset.mem_of_mem_erase hmem.1, fun himg ↦ ?_⟩
            rcases Finset.mem_image.mp himg with ⟨j', hj', hjeq⟩
            refine Fin.lastCases ?_ (fun i' ↦ ?_) j' hj' hjeq
            · intro _ hjeq
              simp only [Fin.snoc_last] at hjeq
              exact (Finset.mem_erase.mp hmem.1).1 hjeq.symm
            · intro hj' hjeq
              simp only [Fin.snoc_castSucc] at hjeq
              have hle : i.1 ≤ i'.1 := by
                have := (Finset.mem_filter.mp hj').2
                simpa [Fin.val_castSucc] using this
              exact hmem.2 (Finset.mem_image.mpr ⟨i',
                Finset.mem_filter.mpr ⟨Finset.mem_univ i', hle⟩, hjeq⟩)
      · intro ⟨q₁, c₁⟩ h₁ ⟨q₂, c₂⟩ h₂ heq
        simp only [lift, Prod.mk.injEq] at heq
        rcases heq with ⟨hperm, hsteps⟩
        have hc₁ : c₁.1 = c₂.1 := by
          funext i
          have := congrFun hperm (Fin.castSucc i)
          simpa [Fin.snoc_castSucc] using this
        have hc₂ : c₁.2 = c₂.2 := by
          funext i
          have hsn := congrFun hsteps (Fin.castSucc i)
          simp only [Fin.snoc_castSucc] at hsn
          exact Prod.ext (funext (congrFun (congrArg Prod.fst hsn)))
            (funext (congrFun (congrArg Prod.snd hsn)))
        have hq : q₁ = q₂ := by
          have hsn := congrFun hsteps (Fin.last m)
          simp only [Fin.snoc_last] at hsn
          apply Prod.ext
          · exact funext (congrFun (congrArg Prod.snd hsn))
          · funext r
            exact Subtype.ext (congrFun (congrArg Prod.fst hsn) r)
        rcases hq with rfl
        have hc : c₁ = c₂ := Prod.ext hc₁ hc₂
        rcases hc with rfl
        rfl
    have hih_all : ∀ q ∈ Q,
        (∏ j ∈ Finset.range m,
          (α * t * (2 : ℝ) ^ (2 * k) * ((s + j + 1 : ℕ) : ℝ) ^ (2 * k) / (p : ℝ))) ≤
          ((chainSet (A.erase (q.2 last).1) m).card : ℝ) := by
      intro q _
      apply ih (A.erase (q.2 last).1)
      rw [Finset.card_erase_of_mem (q.2 last).2, hA_card]
      omega
    have hsum_R :
        (Q.card : ℝ) *
          (∏ j ∈ Finset.range m,
            (α * t * (2 : ℝ) ^ (2 * k) * ((s + j + 1 : ℕ) : ℝ) ^ (2 * k) / (p : ℝ))) ≤
          ((chainSet A (m + 1)).card : ℝ) := by
      have h1 :
          (Q.card : ℝ) *
            (∏ j ∈ Finset.range m,
              (α * t * (2 : ℝ) ^ (2 * k) * ((s + j + 1 : ℕ) : ℝ) ^ (2 * k) / (p : ℝ))) ≤
            ∑ q ∈ Q, ((chainSet (A.erase (q.2 last).1) m).card : ℝ) := by
        calc (Q.card : ℝ) * _
            = ∑ _q ∈ Q, _ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ q ∈ Q, ((chainSet (A.erase (q.2 last).1) m).card : ℝ) :=
              Finset.sum_le_sum hih_all
      have h2 : (∑ q ∈ Q, ((chainSet (A.erase (q.2 last).1) m).card : ℝ)) ≤
          ((chainSet A (m + 1)).card : ℝ) := by exact_mod_cast hcard_sum
      linarith
    have hprod_nonneg :
        0 ≤ ∏ j ∈ Finset.range m,
          (α * t * (2 : ℝ) ^ (2 * k) * ((s + j + 1 : ℕ) : ℝ) ^ (2 * k) / (p : ℝ)) := by
      apply Finset.prod_nonneg
      intro j _
      have hp_pos : (0 : ℝ) < (p : ℝ) := by
        have := (Fact.out : p.Prime).pos
        positivity
      positivity
    calc (∏ j ∈ Finset.range m,
            (α * t * (2 : ℝ) ^ (2 * k) * ((s + j + 1 : ℕ) : ℝ) ^ (2 * k) / (p : ℝ))) *
          (α * t * (2 : ℝ) ^ (2 * k) * ((s + m + 1 : ℕ) : ℝ) ^ (2 * k) / (p : ℝ))
        ≤ (∏ j ∈ Finset.range m,
            (α * t * (2 : ℝ) ^ (2 * k) * ((s + j + 1 : ℕ) : ℝ) ^ (2 * k) / (p : ℝ))) *
          (Q.card : ℝ) := mul_le_mul_of_nonneg_left hQ_ge hprod_nonneg
      _ = (Q.card : ℝ) * (∏ j ∈ Finset.range m,
            (α * t * (2 : ℝ) ^ (2 * k) * ((s + j + 1 : ℕ) : ℝ) ^ (2 * k) / (p : ℝ))) := mul_comm _ _
      _ ≤ ((chainSet A (m + 1)).card : ℝ) := hsum_R

/-- Fiber lower bound over bad vectors: every vector `a ∈ badVectors p k s n t α` is compatible
with at least `(2 ^ (n - s) * n! / s!) ^ (2 * k) * (α * t / p) ^ (n - s)` triples in
`countingTriples k s n hk`. -/
theorem card_compatible_triples_ge {p k s n : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hs : 1 ≤ s)
    (hsn : s ≤ n) {t α : ℝ} (ht : 0 < t) (hα : 0 < α) {a : Fin n → ZMod p × ZMod p}
    (ha : a ∈ badVectors p k s n t α) :
    ((2 : ℝ) ^ (n - s) * ((n.factorial : ℝ) / (s.factorial : ℝ))) ^ (2 * k) *
        (α * t / (p : ℝ)) ^ (n - s) ≤
      (((countingTriples k s n hk).filter fun z ↦ Compatible a z).card : ℝ) := by
  classical
  have hchain := card_chains_ge hk hs ht hα ha (n - s) Finset.univ
    (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  let C := Finset.univ.filter fun c :
      (Fin (n - s) → Fin n) × (Fin (n - s) → (Fin (2 * k) → Fin n) × (Fin (2 * k) → Bool)) ↦
    Function.Injective c.1 ∧
    (∀ j : Fin (n - s), c.1 j ∈ (Finset.univ : Finset (Fin n))) ∧
    ∀ j : Fin (n - s),
      signedSum a k (c.2 j).2 (c.2 j).1 = 0 ∧
      (c.2 j).1 ⟨2 * k - 1, by omega⟩ = c.1 j ∧
      ∀ r : Fin (2 * k), r.1 < 2 * k - 1 →
        (c.2 j).1 r ∈ (Finset.univ : Finset (Fin n)) \
          (Finset.univ.filter fun j' : Fin (n - s) ↦ j.1 ≤ j'.1).image c.1
  have hle_card : C.card ≤ ((countingTriples k s n hk).filter fun z ↦ Compatible a z).card := by
    refine Finset.card_le_card_of_injOn
      (fun c ↦ (Finset.univ \ Finset.univ.image c.1, c.1, c.2)) ?_ ?_
    · intro c hc
      rcases (Finset.mem_filter.mp hc).2 with ⟨hc_inj, _, hc_step⟩
      rw [Finset.mem_coe, Finset.mem_filter, mem_countingTriples, compatible_iff]
      refine ⟨⟨?_, hc_inj, ?_, ?_⟩, fun j ↦ (hc_step j).1⟩
      · have hadd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Finset.univ.image c.1))
        rw [Finset.card_univ, Fintype.card_fin,
          Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin] at hadd
        dsimp only
        omega
      · ext x
        simp
      · intro j
        refine ⟨(hc_step j).2.1, fun r hr ↦ ?_⟩
        have hmem := (hc_step j).2.2 r hr
        rw [Finset.mem_sdiff] at hmem
        by_cases himg : (c.2 j).1 r ∈ Finset.univ.image c.1
        · right
          rcases Finset.mem_image.mp himg with ⟨r', _, hreq⟩
          refine ⟨r', ?_, hreq.symm⟩
          by_contra hle
          push Not at hle
          exact hmem.2 (Finset.mem_image.mpr ⟨r',
            Finset.mem_filter.mpr ⟨Finset.mem_univ r', hle⟩, hreq⟩)
        · left
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, himg⟩
    · intro c₁ _ c₂ _ h
      rcases Prod.mk.inj h with ⟨_, h2⟩
      exact Prod.ext (Prod.mk.inj h2).1 (Prod.mk.inj h2).2
  have hprod_eq :
      (∏ j ∈ Finset.range (n - s),
          (α * t * (2 : ℝ) ^ (2 * k) * ((s + j + 1 : ℕ) : ℝ) ^ (2 * k) / (p : ℝ))) =
        ((2 : ℝ) ^ (n - s) * ((n.factorial : ℝ) / (s.factorial : ℝ))) ^ (2 * k) *
          (α * t / (p : ℝ)) ^ (n - s) := by
    have hsplit :
        (∏ j ∈ Finset.range (n - s),
            (α * t * (2 : ℝ) ^ (2 * k) * ((s + j + 1 : ℕ) : ℝ) ^ (2 * k) / (p : ℝ))) =
          (∏ _j ∈ Finset.range (n - s), (α * t / (p : ℝ) * (2 : ℝ) ^ (2 * k))) *
            (∏ j ∈ Finset.range (n - s), ((s + 1 + j : ℕ) : ℝ)) ^ (2 * k) := by
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      have : s + j + 1 = s + 1 + j := by omega
      rw [this]
      ring
    rw [hsplit, Finset.prod_const, Finset.card_range, prod_range_succ_eq_div_factorial (by omega)]
    have hsm : s + 1 + (n - s) - 1 = n := by omega
    have hs1 : s + 1 - 1 = s := by omega
    rw [hsm, hs1, mul_pow, mul_pow]
    have h2pow : ((2 : ℝ) ^ (2 * k)) ^ (n - s) = ((2 : ℝ) ^ (n - s)) ^ (2 * k) := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [h2pow]
    ring
  have hle_R : (C.card : ℝ) ≤
      (((countingTriples k s n hk).filter fun z ↦ Compatible a z).card : ℝ) := by
    exact_mod_cast hle_card
  linarith

/-- Counting bound for `badVectors`: for prime `p`, `1 ≤ k`, `1 ≤ s ≤ n`, `0 < t`, and `0 < α`,
`|badVectors p k s n t α| ≤ (α * t) ^ (s - n) * p ^ (n + s)`. -/
theorem card_badVectors_le {p k s n : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hs : 1 ≤ s) (hsn : s ≤ n)
    {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    ((badVectors p k s n t α).card : ℝ) ≤
      (α * t) ^ ((s : ℤ) - (n : ℤ)) * (p : ℝ) ^ (n + s) := by
  classical
  set B := badVectors p k s n t α
  set Z := countingTriples k s n hk
  set F : ℝ := ((2 : ℝ) ^ (n - s) * ((n.factorial : ℝ) / (s.factorial : ℝ))) ^ (2 * k)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have := (Fact.out : p.Prime).pos
    positivity
  have hF_pos : 0 < F := by
    have : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have : (0 : ℝ) < (s.factorial : ℝ) := by positivity
    positivity
  have hdouble :
      (∑ a ∈ B, ((Z.filter fun z ↦ Compatible a z).card : ℝ)) =
        ∑ z ∈ Z, ((B.filter fun a ↦ Compatible a z).card : ℝ) := by
    have hnat :
        (∑ a ∈ B, (Z.filter fun z ↦ Compatible a z).card) =
          ∑ z ∈ Z, (B.filter fun a ↦ Compatible a z).card := by
      calc ∑ a ∈ B, (Z.filter fun z ↦ Compatible a z).card
          = ∑ a ∈ B, ∑ z ∈ Z, if Compatible a z then 1 else 0 := by
              apply Finset.sum_congr rfl; intro a _; simp
        _ = ∑ z ∈ Z, ∑ a ∈ B, if Compatible a z then 1 else 0 := Finset.sum_comm
        _ = ∑ z ∈ Z, (B.filter fun a ↦ Compatible a z).card := by
              apply Finset.sum_congr rfl; intro z _; simp
    exact_mod_cast hnat
  have hlower :
      (B.card : ℝ) * (F * (α * t / (p : ℝ)) ^ (n - s)) ≤
        ∑ a ∈ B, ((Z.filter fun z ↦ Compatible a z).card : ℝ) := by
    calc (B.card : ℝ) * (F * (α * t / (p : ℝ)) ^ (n - s))
        = ∑ _a ∈ B, (F * (α * t / (p : ℝ)) ^ (n - s)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ B, ((Z.filter fun z ↦ Compatible a z).card : ℝ) :=
          Finset.sum_le_sum (fun a ha ↦ card_compatible_triples_ge hk hs hsn ht hα ha)
  have hupper :
      (∑ z ∈ Z, ((B.filter fun a ↦ Compatible a z).card : ℝ)) ≤
        (Z.card : ℝ) * (p : ℝ) ^ (2 * s) := by
    calc (∑ z ∈ Z, ((B.filter fun a ↦ Compatible a z).card : ℝ))
        ≤ ∑ _z ∈ Z, (p : ℝ) ^ (2 * s) := by
            apply Finset.sum_le_sum
            intro z hz
            have hsub : (B.filter fun a ↦ Compatible a z).card ≤
                (Finset.univ.filter fun a : Fin n → ZMod p × ZMod p ↦ Compatible a z).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ B))
            have hle := le_trans hsub (card_compatible_vectors_le hk hz)
            exact_mod_cast hle
      _ = (Z.card : ℝ) * (p : ℝ) ^ (2 * s) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hZ_le : (Z.card : ℝ) ≤ F := by
    have hclaim1 := card_countingTriples_le hk hs hsn
    have hsn_le_one : ((s : ℝ) / (n : ℝ)) ^ (2 * k - 1) ≤ 1 := by
      have hs_le_n : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have : 1 ≤ n := le_trans hs hsn
        positivity
      have hdiv_le : (s : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hs_le_n
      exact pow_le_one₀ (by positivity) hdiv_le
    calc (Z.card : ℝ)
        ≤ ((s : ℝ) / (n : ℝ)) ^ (2 * k - 1) * F := hclaim1
      _ ≤ 1 * F := mul_le_mul_of_nonneg_right hsn_le_one hF_pos.le
      _ = F := one_mul F
  have hcomb :
      (B.card : ℝ) * (F * (α * t / (p : ℝ)) ^ (n - s)) ≤ F * (p : ℝ) ^ (2 * s) := by
    have h1 : (Z.card : ℝ) * (p : ℝ) ^ (2 * s) ≤ F * (p : ℝ) ^ (2 * s) :=
      mul_le_mul_of_nonneg_right hZ_le (by positivity)
    linarith
  have hcancel :
      (B.card : ℝ) * (α * t / (p : ℝ)) ^ (n - s) ≤ (p : ℝ) ^ (2 * s) := by
    nlinarith
  have hαt_pos : 0 < α * t := mul_pos hα ht
  have hdiv_pos : 0 < (α * t / (p : ℝ)) ^ (n - s) := by positivity
  have hdiv_le := (le_div_iff₀ hdiv_pos).mpr hcancel
  have hrhs_eq :
      (p : ℝ) ^ (2 * s) / (α * t / (p : ℝ)) ^ (n - s) =
        (α * t) ^ ((s : ℤ) - (n : ℤ)) * (p : ℝ) ^ (n + s) := by
    rw [div_pow, div_div_eq_mul_div, ← pow_add]
    have hexp_p : 2 * s + (n - s) = n + s := by omega
    rw [hexp_p]
    have hexp_z : (s : ℤ) - (n : ℤ) = -((n - s : ℕ) : ℤ) := by omega
    rw [hexp_z, zpow_neg, zpow_natCast]
    ring
  rwa [hrhs_eq] at hdiv_le

end CountingLemma

end Papers.arxiv_1908_11255

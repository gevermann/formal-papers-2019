module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jörg P. Bachmann, "The SuperM-Tree:
   Indexing metric spaces with sized objects", arXiv:1901.11453,
   https://arxiv.org/abs/1901.11453. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_1901_11453.MetricSubsetSpace
public import Papers.arxiv_1901_11453.SubsequenceL2
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

/-!
# Dog-Keeper (Discrete Fréchet) Distance on Subsequences (Section 2.2, Proposition 5)

This module formalizes Section 2.2 (`sec:dksubseq`, `main.tex:325-385`) of Jörg P. Bachmann,
*"The SuperM-Tree: Indexing metric spaces with sized objects"* (`arXiv:1901.11453`).

## Main definitions

* `Papers.arxiv_1901_11453.edk`: Extended (`ℝ≥0∞`-valued) recursive Dog-Keeper (discrete
  Fréchet) distance on sequences over any metric space `α` (`main.tex:331-339`).
* `Papers.arxiv_1901_11453.dk`: Real-valued Dog-Keeper distance `(edk S T).toReal`.
* `Papers.arxiv_1901_11453.esdk`: Extended subsequence Dog-Keeper distance
  `min_{j, ℓ} DK(S, T_j^ℓ)` (`main.tex:344`).
* `Papers.arxiv_1901_11453.sdk`: Real-valued subsequence Dog-Keeper distance `(esdk S T).toReal`.

## Main results

* `Papers.arxiv_1901_11453.edk_self`, `Papers.arxiv_1901_11453.edk_comm`, and
  `Papers.arxiv_1901_11453.edk_triangle`: Self-contained proof that Dog-Keeper distance is an
  extended pseudometric (proved under standard Lean axioms without external citations).
* `Papers.arxiv_1901_11453.exists_subseq_edk_le`: Contiguous subsequence restriction inequality
  for `edk` (`main.tex:369-370`).
* `Papers.arxiv_1901_11453.esdk_triangle`, `Papers.arxiv_1901_11453.sdk_triangle_of_nonempty`,
  and `Papers.arxiv_1901_11453.sdkPseudoMetricSubsetSpace`: Repaired Proposition 5
  (`prop:dkmetricsubsetspace`, `main.tex:349-385`) showing `(List α, lengthPreorder α, sdk)` is a
  `PseudoMetricSubsetSpace` for every metric space `α`.
* `Papers.arxiv_1901_11453.sdk_counterexample_diff_len`,
  `Papers.arxiv_1901_11453.sdk_counterexample_same_len`, and
  `Papers.arxiv_1901_11453.not_metricSubsetSpace_sdk`: Disproofs showing that literal axiom
  `S₂` fails for `sdk` (both on different-length `[0]` vs `[0, 1]` and on equal-length
  `[0, 0, 1]` vs `[0, 1, 1]`, where even `dk` vanishes due to stuttering).
-/

public section

open scoped ENNReal

namespace Papers.arxiv_1901_11453

/-- Extended (`ℝ≥0∞`-valued) recursive Dog-Keeper (discrete Fréchet) distance `DK(S, T)`
(`main.tex:331-339`), generalized to sequences over any metric space `α`. -/
noncomputable def edk {α : Type*} [MetricSpace α] : List α → List α → ℝ≥0∞
  | [], [] => 0
  | _ :: _, [] => ⊤
  | [], _ :: _ => ⊤
  | a :: s, b :: t =>
      max (edist a b) (min (edk s t) (min (edk (a :: s) t) (edk s (b :: t))))
termination_by s t => s.length + t.length

/-- Real-valued Dog-Keeper distance `dk(S, T) := (edk S T).toReal`. -/
noncomputable def dk {α : Type*} [MetricSpace α] (S T : List α) : ℝ :=
  (edk S T).toReal

/-- Base case `edk [] [] = 0` (`main.tex:332`). -/
theorem edk_nil_nil {α : Type*} [MetricSpace α] :
    edk ([] : List α) [] = 0 := by
  simp [edk]

/-- Base case `edk (a :: s) [] = ∞` (`main.tex:332`). -/
@[simp]
theorem edk_cons_nil {α : Type*} [MetricSpace α] (a : α) (s : List α) :
    edk (a :: s) [] = ⊤ := by
  simp [edk]

/-- Base case `edk [] (b :: t) = ∞` (`main.tex:332`). -/
@[simp]
theorem edk_nil_cons {α : Type*} [MetricSpace α] (b : α) (t : List α) :
    edk [] (b :: t) = ⊤ := by
  simp [edk]

/-- Recursive step of `edk` (`main.tex:333-338`). -/
theorem edk_cons_cons {α : Type*} [MetricSpace α] (a b : α) (s t : List α) :
    edk (a :: s) (b :: t) =
      max (edist a b) (min (edk s t) (min (edk (a :: s) t) (edk s (b :: t)))) := by
  rw [edk]

/-- Equivalence with the paper's verbatim `min`-of-`max` recursive formula (`main.tex:333-338`). -/
theorem edk_cons_cons_eq_min_max {α : Type*} [MetricSpace α] (a b : α) (s t : List α) :
    edk (a :: s) (b :: t) =
      min (max (edist a b) (edk s t))
        (min (max (edist a b) (edk (a :: s) t)) (max (edist a b) (edk s (b :: t)))) := by
  rw [edk_cons_cons, max_min_distrib_left, max_min_distrib_left]

/-- On singleton sequences, `edk [a] [b] = edist a b`. -/
@[simp]
theorem edk_singleton {α : Type*} [MetricSpace α] (a b : α) :
    edk [a] [b] = edist a b := by
  rw [edk_cons_cons, edk_nil_nil, edk_cons_nil, edk_nil_cons]
  simp

/-- Reflexivity: `edk S S = 0`. -/
@[simp]
theorem edk_self {α : Type*} [MetricSpace α] : ∀ S : List α, edk S S = 0
  | [] => edk_nil_nil
  | a :: s => by
      have ih := edk_self s
      refine le_antisymm ?_ zero_le
      rw [edk_cons_cons, edist_self]
      calc max 0 (min (edk s s) (min (edk (a :: s) s) (edk s (a :: s))))
          ≤ max 0 (edk s s) := max_le_max_left _ (min_le_left _ _)
        _ = 0 := by simp [ih]

/-- Symmetry: `edk S T = edk T S`. -/
theorem edk_comm {α : Type*} [MetricSpace α] (S T : List α) :
    edk S T = edk T S := by
  suffices ∀ n, ∀ S T : List α, S.length + T.length = n → edk S T = edk T S from
    this _ S T rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S T hlen
    cases S with
    | nil =>
      cases T with
      | nil => rfl
      | cons b t => simp
    | cons a s =>
      cases T with
      | nil => simp
      | cons b t =>
        rw [edk_cons_cons, edk_cons_cons, edist_comm]
        have h1 : edk s t = edk t s :=
          ih (s.length + t.length) (by simp only [List.length_cons] at hlen ⊢; omega) s t rfl
        have h2 : edk (a :: s) t = edk t (a :: s) :=
          ih ((a :: s).length + t.length)
            (by simp only [List.length_cons] at hlen ⊢; omega) (a :: s) t rfl
        have h3 : edk s (b :: t) = edk (b :: t) s :=
          ih (s.length + (b :: t).length)
            (by simp only [List.length_cons] at hlen ⊢; omega) s (b :: t) rfl
        rw [h1, h2, h3, min_comm (edk t (a :: s)) (edk (b :: t) s)]

/-- Finiteness of `edk` on nonempty sequences over a metric space. -/
theorem edk_ne_top_of_nonempty {α : Type*} [MetricSpace α]
    {S T : List α} (hS : S ≠ []) (hT : T ≠ []) :
    edk S T ≠ ⊤ := by
  suffices ∀ n, ∀ S T : List α, S.length + T.length = n → S ≠ [] → T ≠ [] → edk S T ≠ ⊤ from
    this _ S T rfl hS hT
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S T hlen hS hT
    cases S with
    | nil => exact (hS rfl).elim
    | cons a s =>
      cases T with
      | nil => exact (hT rfl).elim
      | cons b t =>
        cases s with
        | nil =>
          cases t with
          | nil =>
            rw [edk_singleton]
            exact edist_ne_top a b
          | cons b' t' =>
            have hrec : edk [a] (b' :: t') ≠ ⊤ :=
              ih (1 + (b' :: t').length)
                (by simp only [List.length_cons, List.length_nil] at hlen ⊢; omega) [a] (b' :: t')
                rfl (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
            have hle : edk [a] (b :: b' :: t') ≤ max (edist a b) (edk [a] (b' :: t')) := by
              rw [edk_cons_cons]
              exact max_le_max_left _ (le_trans (min_le_right _ _) (min_le_left _ _))
            have hlt : max (edist a b) (edk [a] (b' :: t')) < ⊤ :=
              max_lt (lt_top_iff_ne_top.mpr (edist_ne_top a b)) (lt_top_iff_ne_top.mpr hrec)
            exact ne_top_of_le_ne_top hlt.ne hle
        | cons a' s' =>
          have hrec : edk (a' :: s') (b :: t) ≠ ⊤ :=
            ih ((a' :: s').length + (b :: t).length)
              (by simp only [List.length_cons] at hlen ⊢; omega)
              (a' :: s') (b :: t) rfl (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
          have hle : edk (a :: a' :: s') (b :: t) ≤
              max (edist a b) (edk (a' :: s') (b :: t)) := by
            rw [edk_cons_cons]
            exact max_le_max_left _ (le_trans (min_le_right _ _) (min_le_right _ _))
          have hlt : max (edist a b) (edk (a' :: s') (b :: t)) < ⊤ :=
            max_lt (lt_top_iff_ne_top.mpr (edist_ne_top a b)) (lt_top_iff_ne_top.mpr hrec)
          exact ne_top_of_le_ne_top hlt.ne hle

/-- If `edk S T ≠ ⊤` and `S ≠ []`, then `T ≠ []`. -/
theorem nonempty_right_of_edk_ne_top {α : Type*} [MetricSpace α]
    {S T : List α} (hS : S ≠ []) (hfin : edk S T ≠ ⊤) : T ≠ [] := by
  intro hT
  subst hT
  cases S with
  | nil => exact hS rfl
  | cons a s => exact hfin (edk_cons_nil a s)

/-- Triangle inequality for the extended Dog-Keeper distance `edk` (`main.tex:371`,
proved from first principles without external citations). -/
theorem edk_triangle {α : Type*} [MetricSpace α] (S T U : List α) :
    edk S U ≤ edk S T + edk T U := by
  suffices ∀ n, ∀ S T U : List α, S.length + T.length + U.length = n →
      edk S U ≤ edk S T + edk T U from
    this _ S T U rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S T U hlen
    cases T with
    | nil =>
      cases S with
      | nil =>
        cases U with
        | nil => simp
        | cons c u => simp
      | cons a s => simp
    | cons b t =>
      cases S with
      | nil => simp
      | cons a s =>
        cases U with
        | nil => simp
        | cons c u =>
          set m₁ := min (edk s t) (min (edk (a :: s) t) (edk s (b :: t)))
          set m₂ := min (edk t u) (min (edk (b :: t) u) (edk t (c :: u)))
          have hST : edk (a :: s) (b :: t) = max (edist a b) m₁ := edk_cons_cons a b s t
          have hTU : edk (b :: t) (c :: u) = max (edist b c) m₂ := edk_cons_cons b c t u
          have hd : edist a c ≤ edk (a :: s) (b :: t) + edk (b :: t) (c :: u) := by
            calc edist a c
                ≤ edist a b + edist b c := edist_triangle a b c
              _ ≤ edk (a :: s) (b :: t) + edk (b :: t) (c :: u) := by
                  rw [hST, hTU]
                  exact add_le_add (le_max_left _ _) (le_max_left _ _)
          have hm₁_le : m₁ ≤ edk (a :: s) (b :: t) := by rw [hST]; exact le_max_right _ _
          have hm₂_le : m₂ ≤ edk (b :: t) (c :: u) := by rw [hTU]; exact le_max_right _ _
          have hchoice₁ : m₁ = edk s t ∨ m₁ = edk (a :: s) t ∨ m₁ = edk s (b :: t) := by
            rcases min_choice (edk s t) (min (edk (a :: s) t) (edk s (b :: t))) with h | h
            · exact Or.inl h
            · rcases min_choice (edk (a :: s) t) (edk s (b :: t)) with h' | h'
              · exact Or.inr (Or.inl (h.trans h'))
              · exact Or.inr (Or.inr (h.trans h'))
          have hchoice₂ : m₂ = edk t u ∨ m₂ = edk (b :: t) u ∨ m₂ = edk t (c :: u) := by
            rcases min_choice (edk t u) (min (edk (b :: t) u) (edk t (c :: u))) with h | h
            · exact Or.inl h
            · rcases min_choice (edk (b :: t) u) (edk t (c :: u)) with h' | h'
              · exact Or.inr (Or.inl (h.trans h'))
              · exact Or.inr (Or.inr (h.trans h'))
          have hstep_s : edk (a :: s) (c :: u) ≤ max (edist a c) (edk s (c :: u)) := by
            rw [edk_cons_cons]
            exact max_le_max_left _ (le_trans (min_le_right _ _) (min_le_right _ _))
          have hstep_u : edk (a :: s) (c :: u) ≤ max (edist a c) (edk (a :: s) u) := by
            rw [edk_cons_cons]
            exact max_le_max_left _ (le_trans (min_le_right _ _) (min_le_left _ _))
          have hstep_su : edk (a :: s) (c :: u) ≤ max (edist a c) (edk s u) := by
            rw [edk_cons_cons]
            exact max_le_max_left _ (min_le_left _ _)
          rcases hchoice₁ with h1 | h1 | h1
          · rcases hchoice₂ with h2 | h2 | h2
            · refine le_trans hstep_su (max_le hd ?_)
              have hrec := ih (s.length + t.length + u.length)
                (by simp only [List.length_cons] at hlen ⊢; omega) s t u rfl
              calc edk s u ≤ edk s t + edk t u := hrec
                _ = m₁ + m₂ := by rw [← h1, ← h2]
                _ ≤ edk (a :: s) (b :: t) + edk (b :: t) (c :: u) := add_le_add hm₁_le hm₂_le
            · refine le_trans hstep_u (max_le hd ?_)
              have hrec := ih ((a :: s).length + (b :: t).length + u.length)
                (by simp only [List.length_cons] at hlen ⊢; omega) (a :: s) (b :: t) u rfl
              calc edk (a :: s) u ≤ edk (a :: s) (b :: t) + edk (b :: t) u := hrec
                _ = edk (a :: s) (b :: t) + m₂ := by rw [← h2]
                _ ≤ edk (a :: s) (b :: t) + edk (b :: t) (c :: u) := add_le_add le_rfl hm₂_le
            · refine le_trans hstep_s (max_le hd ?_)
              have hrec := ih (s.length + t.length + (c :: u).length)
                (by simp only [List.length_cons] at hlen ⊢; omega) s t (c :: u) rfl
              calc edk s (c :: u) ≤ edk s t + edk t (c :: u) := hrec
                _ = m₁ + m₂ := by rw [← h1, ← h2]
                _ ≤ edk (a :: s) (b :: t) + edk (b :: t) (c :: u) := add_le_add hm₁_le hm₂_le
          · rcases hchoice₂ with h2 | h2 | h2
            · refine le_trans hstep_u (max_le hd ?_)
              have hrec := ih ((a :: s).length + t.length + u.length)
                (by simp only [List.length_cons] at hlen ⊢; omega) (a :: s) t u rfl
              calc edk (a :: s) u ≤ edk (a :: s) t + edk t u := hrec
                _ = m₁ + m₂ := by rw [← h1, ← h2]
                _ ≤ edk (a :: s) (b :: t) + edk (b :: t) (c :: u) := add_le_add hm₁_le hm₂_le
            · refine le_trans hstep_u (max_le hd ?_)
              have hrec := ih ((a :: s).length + (b :: t).length + u.length)
                (by simp only [List.length_cons] at hlen ⊢; omega) (a :: s) (b :: t) u rfl
              calc edk (a :: s) u ≤ edk (a :: s) (b :: t) + edk (b :: t) u := hrec
                _ = edk (a :: s) (b :: t) + m₂ := by rw [← h2]
                _ ≤ edk (a :: s) (b :: t) + edk (b :: t) (c :: u) := add_le_add le_rfl hm₂_le
            · have hrec := ih ((a :: s).length + t.length + (c :: u).length)
                (by simp only [List.length_cons] at hlen ⊢; omega) (a :: s) t (c :: u) rfl
              calc edk (a :: s) (c :: u) ≤ edk (a :: s) t + edk t (c :: u) := hrec
                _ = m₁ + m₂ := by rw [← h1, ← h2]
                _ ≤ edk (a :: s) (b :: t) + edk (b :: t) (c :: u) := add_le_add hm₁_le hm₂_le
          · refine le_trans hstep_s (max_le hd ?_)
            have hrec := ih (s.length + (b :: t).length + (c :: u).length)
              (by simp only [List.length_cons] at hlen ⊢; omega) s (b :: t) (c :: u) rfl
            calc edk s (c :: u) ≤ edk s (b :: t) + edk (b :: t) (c :: u) := hrec
              _ = m₁ + edk (b :: t) (c :: u) := by rw [← h1]
              _ ≤ edk (a :: s) (b :: t) + edk (b :: t) (c :: u) := add_le_add hm₁_le le_rfl

/-- Real-valued Dog-Keeper distance is nonnegative. -/
theorem dk_nonneg {α : Type*} [MetricSpace α] (S T : List α) : 0 ≤ dk S T :=
  ENNReal.toReal_nonneg

/-- Real-valued Dog-Keeper distance is reflexive: `dk S S = 0`. -/
@[simp]
theorem dk_self {α : Type*} [MetricSpace α] (S : List α) : dk S S = 0 := by
  simp [dk]

/-- Real-valued Dog-Keeper distance is symmetric: `dk S T = dk T S`. -/
theorem dk_comm {α : Type*} [MetricSpace α] (S T : List α) : dk S T = dk T S := by
  simp [dk, edk_comm]

/-- Real-valued Dog-Keeper distance satisfies the triangle inequality on nonempty sequences. -/
theorem dk_triangle_of_nonempty {α : Type*} [MetricSpace α]
    {S T U : List α} (hS : S ≠ []) (hT : T ≠ []) (hU : U ≠ []) :
    dk S U ≤ dk S T + dk T U := by
  unfold dk
  have h1 := edk_ne_top_of_nonempty hS hT
  have h2 := edk_ne_top_of_nonempty hT hU
  rw [← ENNReal.toReal_add h1 h2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) (edk_triangle S T U)

/-- Prefix restriction for `edk`: any nonempty prefix `T₁` of `T₁ ++ T₂` matches some nonempty
prefix `U₁` of `U` with `edk T₁ U₁ ≤ edk (T₁ ++ T₂) U`. -/
theorem exists_prefix_edk_le {α : Type*} [MetricSpace α]
    {T₁ T₂ U : List α} (hT₁ : T₁ ≠ []) (hU : U ≠ []) :
    ∃ U₁ U₂ : List α, U = U₁ ++ U₂ ∧ U₁ ≠ [] ∧ edk T₁ U₁ ≤ edk (T₁ ++ T₂) U := by
  suffices ∀ n, ∀ T₁ T₂ U : List α, (T₁ ++ T₂).length + U.length = n → T₁ ≠ [] → U ≠ [] →
      ∃ U₁ U₂ : List α, U = U₁ ++ U₂ ∧ U₁ ≠ [] ∧ edk T₁ U₁ ≤ edk (T₁ ++ T₂) U from
    this _ T₁ T₂ U rfl hT₁ hU
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T₁ T₂ U hlen hT₁ hU
    cases T₁ with
    | nil => exact (hT₁ rfl).elim
    | cons a s₁ =>
      cases U with
      | nil => exact (hU rfl).elim
      | cons b u' =>
        cases s₁ with
        | nil =>
          refine ⟨[b], u', rfl, List.cons_ne_nil _ _, ?_⟩
          rw [List.singleton_append, edk_singleton, edk_cons_cons]
          exact le_max_left _ _
        | cons a' s₁' =>
          have hcons : (a :: a' :: s₁') ++ T₂ = a :: ((a' :: s₁') ++ T₂) := rfl
          set m := min (edk ((a' :: s₁') ++ T₂) u')
            (min (edk (a :: ((a' :: s₁') ++ T₂)) u') (edk ((a' :: s₁') ++ T₂) (b :: u')))
          have hstep : edk ((a :: a' :: s₁') ++ T₂) (b :: u') = max (edist a b) m := by
            rw [hcons, edk_cons_cons]
          have hchoice : m = edk ((a' :: s₁') ++ T₂) u' ∨
              m = edk (a :: ((a' :: s₁') ++ T₂)) u' ∨
              m = edk ((a' :: s₁') ++ T₂) (b :: u') := by
            rcases min_choice (edk ((a' :: s₁') ++ T₂) u')
              (min (edk (a :: ((a' :: s₁') ++ T₂)) u')
                (edk ((a' :: s₁') ++ T₂) (b :: u'))) with h | h
            · exact Or.inl h
            · rcases min_choice (edk (a :: ((a' :: s₁') ++ T₂)) u')
                (edk ((a' :: s₁') ++ T₂) (b :: u')) with h' | h'
              · exact Or.inr (Or.inl (h.trans h'))
              · exact Or.inr (Or.inr (h.trans h'))
          rcases hchoice with hm | hm | hm
          · cases u' with
            | nil =>
              have hm_top : m = ⊤ := by rw [hm, List.cons_append, edk_cons_nil]
              have htop : edk ((a :: a' :: s₁') ++ T₂) [b] = ⊤ := by rw [hstep, hm_top]; simp
              exact ⟨[b], [], rfl, List.cons_ne_nil _ _, by rw [htop]; exact le_top⟩
            | cons b' u'' =>
              obtain ⟨u₁, u₂, hu_eq, hu₁_ne, hu_le⟩ :=
                ih (((a' :: s₁') ++ T₂).length + (b' :: u'').length)
                  (by simp only [List.length_cons, List.length_append] at hlen ⊢; omega)
                  (a' :: s₁') T₂ (b' :: u'') rfl
                  (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
              refine ⟨b :: u₁, u₂, by rw [hu_eq]; rfl, List.cons_ne_nil _ _, ?_⟩
              rw [hstep, edk_cons_cons]
              refine max_le_max_left _ ?_
              calc min (edk (a' :: s₁') u₁)
                    (min (edk (a :: a' :: s₁') u₁) (edk (a' :: s₁') (b :: u₁)))
                  ≤ edk (a' :: s₁') u₁ := min_le_left _ _
                _ ≤ edk ((a' :: s₁') ++ T₂) (b' :: u'') := hu_le
                _ = m := hm.symm
          · cases u' with
            | nil =>
              have hm_top : m = ⊤ := by rw [hm, edk_cons_nil]
              have htop : edk ((a :: a' :: s₁') ++ T₂) [b] = ⊤ := by rw [hstep, hm_top]; simp
              exact ⟨[b], [], rfl, List.cons_ne_nil _ _, by rw [htop]; exact le_top⟩
            | cons b' u'' =>
              obtain ⟨u₁, u₂, hu_eq, hu₁_ne, hu_le⟩ :=
                ih (((a :: a' :: s₁') ++ T₂).length + (b' :: u'').length)
                  (by simp only [List.length_cons, List.length_append] at hlen ⊢; omega)
                  (a :: a' :: s₁') T₂ (b' :: u'') rfl
                  (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
              refine ⟨b :: u₁, u₂, by rw [hu_eq]; rfl, List.cons_ne_nil _ _, ?_⟩
              rw [hstep, edk_cons_cons]
              refine max_le_max_left _ ?_
              calc min (edk (a' :: s₁') u₁)
                    (min (edk (a :: a' :: s₁') u₁) (edk (a' :: s₁') (b :: u₁)))
                  ≤ edk (a :: a' :: s₁') u₁ := le_trans (min_le_right _ _) (min_le_left _ _)
                _ ≤ edk ((a :: a' :: s₁') ++ T₂) (b' :: u'') := hu_le
                _ = m := hm.symm
          · obtain ⟨u₁, u₂, hu_eq, hu₁_ne, hu_le⟩ :=
              ih (((a' :: s₁') ++ T₂).length + (b :: u').length)
                (by simp only [List.length_cons, List.length_append] at hlen ⊢; omega)
                (a' :: s₁') T₂ (b :: u') rfl
                (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)
            cases u₁ with
            | nil => exact (hu₁_ne rfl).elim
            | cons b₀ u₁' =>
              have hb : b₀ = b := by
                have hhd := congrArg List.head? hu_eq
                simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hhd
                exact hhd.symm
              subst hb
              refine ⟨b₀ :: u₁', u₂, hu_eq, List.cons_ne_nil _ _, ?_⟩
              rw [hstep, edk_cons_cons]
              refine max_le_max_left _ ?_
              calc min (edk (a' :: s₁') u₁')
                    (min (edk (a :: a' :: s₁') u₁') (edk (a' :: s₁') (b₀ :: u₁')))
                  ≤ edk (a' :: s₁') (b₀ :: u₁') := le_trans (min_le_right _ _) (min_le_right _ _)
                _ ≤ edk ((a' :: s₁') ++ T₂) (b₀ :: u') := hu_le
                _ = m := hm.symm

/-- Suffix restriction for `edk`: any nonempty suffix `T₂` of `T₁ ++ T₂` matches some nonempty
suffix `U₂` of `U` with `edk T₂ U₂ ≤ edk (T₁ ++ T₂) U`. -/
theorem exists_suffix_edk_le {α : Type*} [MetricSpace α]
    {T₁ T₂ U : List α} (hT₂ : T₂ ≠ []) (hU : U ≠ []) :
    ∃ U₁ U₂ : List α, U = U₁ ++ U₂ ∧ U₂ ≠ [] ∧ edk T₂ U₂ ≤ edk (T₁ ++ T₂) U := by
  suffices ∀ n, ∀ T₁ T₂ U : List α, (T₁ ++ T₂).length + U.length = n → T₂ ≠ [] → U ≠ [] →
      ∃ U₁ U₂ : List α, U = U₁ ++ U₂ ∧ U₂ ≠ [] ∧ edk T₂ U₂ ≤ edk (T₁ ++ T₂) U from
    this _ T₁ T₂ U rfl hT₂ hU
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro T₁ T₂ U hlen hT₂ hU
    cases T₁ with
    | nil => exact ⟨[], U, rfl, hU, le_rfl⟩
    | cons a s₁ =>
      cases U with
      | nil => exact (hU rfl).elim
      | cons b u' =>
        have hcons : (a :: s₁) ++ T₂ = a :: (s₁ ++ T₂) := rfl
        set m := min (edk (s₁ ++ T₂) u')
          (min (edk (a :: (s₁ ++ T₂)) u') (edk (s₁ ++ T₂) (b :: u')))
        have hstep : edk ((a :: s₁) ++ T₂) (b :: u') = max (edist a b) m := by
          rw [hcons, edk_cons_cons]
        have hm_le : m ≤ edk ((a :: s₁) ++ T₂) (b :: u') := by
          rw [hstep]; exact le_max_right _ _
        have hchoice : m = edk (s₁ ++ T₂) u' ∨
            m = edk (a :: (s₁ ++ T₂)) u' ∨
            m = edk (s₁ ++ T₂) (b :: u') := by
          rcases min_choice (edk (s₁ ++ T₂) u')
            (min (edk (a :: (s₁ ++ T₂)) u') (edk (s₁ ++ T₂) (b :: u'))) with h | h
          · exact Or.inl h
          · rcases min_choice (edk (a :: (s₁ ++ T₂)) u') (edk (s₁ ++ T₂) (b :: u')) with h' | h'
            · exact Or.inr (Or.inl (h.trans h'))
            · exact Or.inr (Or.inr (h.trans h'))
        rcases hchoice with hm | hm | hm
        · cases u' with
          | nil =>
            have hne : s₁ ++ T₂ ≠ [] := fun h ↦ hT₂ (List.append_eq_nil_iff.mp h).2
            cases hst : s₁ ++ T₂ with
            | nil => exact (hne hst).elim
            | cons x xs =>
              have htop : edk ((a :: s₁) ++ T₂) [b] = ⊤ := by
                rw [hstep, hm, hst, edk_cons_nil]; simp
              exact ⟨[], [b], rfl, List.cons_ne_nil _ _, by rw [htop]; exact le_top⟩
          | cons b' u'' =>
            obtain ⟨u₁, u₂, hu_eq, hu₂_ne, hu_le⟩ :=
              ih ((s₁ ++ T₂).length + (b' :: u'').length)
                (by simp only [List.length_cons, List.length_append] at hlen ⊢; omega)
                s₁ T₂ (b' :: u'') rfl hT₂ (List.cons_ne_nil _ _)
            exact ⟨b :: u₁, u₂, by rw [hu_eq]; rfl, hu₂_ne,
              le_trans hu_le (hm ▸ hm_le)⟩
        · cases u' with
          | nil =>
            have htop : edk ((a :: s₁) ++ T₂) [b] = ⊤ := by
              rw [hstep, hm, edk_cons_nil]; simp
            exact ⟨[], [b], rfl, List.cons_ne_nil _ _, by rw [htop]; exact le_top⟩
          | cons b' u'' =>
            obtain ⟨u₁, u₂, hu_eq, hu₂_ne, hu_le⟩ :=
              ih (((a :: s₁) ++ T₂).length + (b' :: u'').length)
                (by simp only [List.length_cons, List.length_append] at hlen ⊢; omega)
                (a :: s₁) T₂ (b' :: u'') rfl hT₂ (List.cons_ne_nil _ _)
            exact ⟨b :: u₁, u₂, by rw [hu_eq]; rfl, hu₂_ne,
              le_trans hu_le (hm ▸ hm_le)⟩
        · obtain ⟨u₁, u₂, hu_eq, hu₂_ne, hu_le⟩ :=
            ih ((s₁ ++ T₂).length + (b :: u').length)
              (by simp only [List.length_cons, List.length_append] at hlen ⊢; omega)
              s₁ T₂ (b :: u') rfl hT₂ (List.cons_ne_nil _ _)
          exact ⟨u₁, u₂, hu_eq, hu₂_ne, le_trans hu_le (hm ▸ hm_le)⟩

/-- Contiguous subsequence restriction for `edk` (`main.tex:369-370`): any nonempty contiguous
subsequence `T_{s_a}^{s_ℓ}` of `T` maps to a nonempty contiguous subsequence `U_{u_a}^{u_ℓ}` of `U`
with `edk(T_{s_a}^{s_ℓ}, U_{u_a}^{u_ℓ}) ≤ edk(T, U)`. -/
theorem exists_subseq_edk_le {α : Type*} [MetricSpace α]
    {T U : List α} {s_a s_ℓ : ℕ} (hs : s_a + s_ℓ ≤ T.length) (hpos : 1 ≤ s_ℓ) (hU : U ≠ []) :
    ∃ u_a u_ℓ : ℕ, u_a + u_ℓ ≤ U.length ∧ 1 ≤ u_ℓ ∧
      edk (subseq T s_a s_ℓ) (subseq U u_a u_ℓ) ≤ edk T U := by
  have hdecomp : T = T.take s_a ++ (subseq T s_a s_ℓ ++ T.drop (s_a + s_ℓ)) :=
    subseq_decomp T s_a s_ℓ
  have hsub_ne : subseq T s_a s_ℓ ≠ [] := by
    intro h
    have hlen := subseq_length hs
    rw [h, List.length_nil] at hlen
    omega
  have hsuf_ne : subseq T s_a s_ℓ ++ T.drop (s_a + s_ℓ) ≠ [] :=
    fun h ↦ hsub_ne (List.append_eq_nil_iff.mp h).1
  obtain ⟨U₁, U₂, hU12, hU₂_ne, hle₁⟩ := exists_suffix_edk_le (T₁ := T.take s_a) hsuf_ne hU
  obtain ⟨U', U₃, hU23, hU'_ne, hle₂⟩ := exists_prefix_edk_le (T₂ := T.drop (s_a + s_ℓ))
    hsub_ne hU₂_ne
  have hU_full : U = U₁ ++ U' ++ U₃ := by rw [hU12, hU23, List.append_assoc]
  have hbound : U₁.length + U'.length ≤ U.length := by
    rw [hU_full]
    simp
  have hU'_eq : subseq U U₁.length U'.length = U' := by
    rw [hU_full]
    exact subseq_append_middle U₁ U' U₃
  have hU'_pos : 1 ≤ U'.length := List.length_pos_of_ne_nil hU'_ne
  refine ⟨U₁.length, U'.length, hbound, hU'_pos, ?_⟩
  rw [hU'_eq]
  calc edk (subseq T s_a s_ℓ) U'
      ≤ edk (subseq T s_a s_ℓ ++ T.drop (s_a + s_ℓ)) U₂ := hle₂
    _ ≤ edk (T.take s_a ++ (subseq T s_a s_ℓ ++ T.drop (s_a + s_ℓ))) U := hle₁
    _ = edk T U := by rw [← hdecomp]

/-- Finite set of all valid `(j, ℓ)` window index pairs in a sequence of length `n`. -/
def windowPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter fun p ↦ p.1 + p.2 ≤ n

/-- Membership characterization for `windowPairs`. -/
theorem mem_windowPairs {n : ℕ} {p : ℕ × ℕ} :
    p ∈ windowPairs n ↔ p.1 + p.2 ≤ n := by
  simp only [windowPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h ↦ h.2
  · intro h
    exact ⟨⟨by omega, by omega⟩, h⟩

/-- `windowPairs n` is always nonempty (containing `(0, 0)`). -/
theorem windowPairs_nonempty (n : ℕ) : (windowPairs n).Nonempty :=
  ⟨(0, 0), mem_windowPairs.mpr (by omega)⟩

/-- Extended (`ℝ≥0∞`-valued) subsequence Dog-Keeper distance `SDK(S, T) := min_{j, ℓ} DK(S, T_j^ℓ)`
(`main.tex:344`). -/
noncomputable def esdk {α : Type*} [MetricSpace α] (S T : List α) : ℝ≥0∞ :=
  (windowPairs T.length).inf fun p ↦ edk S (subseq T p.1 p.2)

/-- Real-valued subsequence Dog-Keeper distance `sdk(S, T) := (esdk S T).toReal`. -/
noncomputable def sdk {α : Type*} [MetricSpace α] (S T : List α) : ℝ :=
  (esdk S T).toReal

/-- `esdk S T ≤ edk S (subseq T j ℓ)` for every valid window `(j, ℓ)` in `T`. -/
theorem esdk_le_edk_subseq {α : Type*} [MetricSpace α]
    (S T : List α) {j ℓ : ℕ} (h : j + ℓ ≤ T.length) :
    esdk S T ≤ edk S (subseq T j ℓ) :=
  Finset.inf_le (f := fun p : ℕ × ℕ ↦ edk S (subseq T p.1 p.2))
    ((mem_windowPairs (p := (j, ℓ))).mpr h)

/-- `esdk S T ≤ edk S T` (choosing the full window `j = 0, ℓ = |T|`). -/
theorem esdk_le_edk {α : Type*} [MetricSpace α] (S T : List α) :
    esdk S T ≤ edk S T := by
  have h := esdk_le_edk_subseq S T (j := 0) (ℓ := T.length) (by omega)
  rwa [subseq_zero_length] at h

/-- `esdk [] T = 0` for every sequence `T`. -/
@[simp]
theorem esdk_nil {α : Type*} [MetricSpace α] (T : List α) :
    esdk ([] : List α) T = 0 := by
  refine le_antisymm ?_ zero_le
  have h := esdk_le_edk_subseq ([] : List α) T (j := 0) (ℓ := 0) (by omega)
  simpa only [subseq_zero, edk_nil_nil] using h

/-- Reflexivity: `esdk S S = 0`. -/
@[simp]
theorem esdk_self {α : Type*} [MetricSpace α] (S : List α) :
    esdk S S = 0 :=
  le_antisymm (le_trans (esdk_le_edk S S) (by simp)) zero_le

/-- Attainment of the optimal window `(j, ℓ)` for `esdk` (`main.tex:356-360`). -/
theorem exists_optimal_esdkWindow {α : Type*} [MetricSpace α] (S T : List α) :
    ∃ j ℓ : ℕ, j + ℓ ≤ T.length ∧ esdk S T = edk S (subseq T j ℓ) := by
  obtain ⟨⟨j, ℓ⟩, hmem, heq⟩ :=
    Finset.exists_mem_eq_inf (windowPairs T.length) (windowPairs_nonempty T.length)
      (fun p ↦ edk S (subseq T p.1 p.2))
  exact ⟨j, ℓ, mem_windowPairs.mp hmem, heq⟩

/-- Finiteness of `esdk` on nonempty sequences. -/
theorem esdk_ne_top_of_nonempty {α : Type*} [MetricSpace α]
    {S T : List α} (hS : S ≠ []) (hT : T ≠ []) :
    esdk S T ≠ ⊤ :=
  ne_top_of_le_ne_top (edk_ne_top_of_nonempty hS hT) (esdk_le_edk S T)

/-- Finiteness of `esdk S T` whenever `|S| ≤ |T|`. -/
theorem esdk_ne_top_of_length_le {α : Type*} [MetricSpace α]
    {S T : List α} (h : S.length ≤ T.length) :
    esdk S T ≠ ⊤ := by
  cases S with
  | nil => simp
  | cons a s =>
    have hT : T ≠ [] := by
      intro hnil
      subst hnil
      simp at h
    exact esdk_ne_top_of_nonempty (List.cons_ne_nil a s) hT

/-- Unconditional triangle inequality for `esdk` in `ℝ≥0∞` (proof of Proposition 5,
`prop:dkmetricsubsetspace`, `main.tex:354-385`). -/
theorem esdk_triangle {α : Type*} [MetricSpace α] (S T U : List α) :
    esdk S U ≤ esdk S T + esdk T U := by
  cases S with
  | nil => simp
  | cons a s =>
    by_cases h1 : esdk (a :: s) T = ⊤
    · simp [h1]
    by_cases h2 : esdk T U = ⊤
    · simp [h2]
    obtain ⟨s_a, s_ℓ, hs, hs_eq⟩ := exists_optimal_esdkWindow (a :: s) T
    obtain ⟨t_a, t_ℓ, ht, ht_eq⟩ := exists_optimal_esdkWindow T U
    have hs_ne : subseq T s_a s_ℓ ≠ [] :=
      nonempty_right_of_edk_ne_top (List.cons_ne_nil a s) (hs_eq ▸ h1)
    have hs_pos : 1 ≤ s_ℓ := by
      have hlen := subseq_length hs
      have hpos : 0 < (subseq T s_a s_ℓ).length := List.length_pos_of_ne_nil hs_ne
      omega
    have hT_ne : T ≠ [] := by
      intro hnil
      subst hnil
      simp at hs
      omega
    have ht_ne : subseq U t_a t_ℓ ≠ [] :=
      nonempty_right_of_edk_ne_top hT_ne (ht_eq ▸ h2)
    obtain ⟨v_a, v_ℓ, hv, _, hv_le⟩ := exists_subseq_edk_le hs hs_pos ht_ne
    have hv_len : v_a + v_ℓ ≤ t_ℓ := by rwa [subseq_length ht] at hv
    have huv_eq : subseq (subseq U t_a t_ℓ) v_a v_ℓ = subseq U (t_a + v_a) v_ℓ :=
      subseq_subseq U t_a v_a v_ℓ hv_len
    rw [huv_eq] at hv_le
    calc esdk (a :: s) U
        ≤ edk (a :: s) (subseq U (t_a + v_a) v_ℓ) :=
          esdk_le_edk_subseq (a :: s) U (by omega)
      _ ≤ edk (a :: s) (subseq T s_a s_ℓ) +
            edk (subseq T s_a s_ℓ) (subseq U (t_a + v_a) v_ℓ) :=
          edk_triangle _ _ _
      _ ≤ edk (a :: s) (subseq T s_a s_ℓ) + edk T (subseq U t_a t_ℓ) :=
          add_le_add le_rfl hv_le
      _ = esdk (a :: s) T + esdk T U := by rw [← hs_eq, ← ht_eq]

/-- Nonnegativity of real-valued `sdk`. -/
theorem sdk_nonneg {α : Type*} [MetricSpace α] (S T : List α) : 0 ≤ sdk S T :=
  ENNReal.toReal_nonneg

/-- Reflexivity of real-valued `sdk`. -/
@[simp]
theorem sdk_self {α : Type*} [MetricSpace α] (S : List α) : sdk S S = 0 := by
  simp [sdk]

/-- If `esdk S T = 0`, then real-valued `sdk S T = 0`. -/
theorem sdk_eq_zero_of_esdk_eq_zero {α : Type*} [MetricSpace α]
    {S T : List α} (h : esdk S T = 0) : sdk S T = 0 := by
  simp [sdk, h]

/-- Unconditional triangle inequality for real-valued `sdk` on nonempty sequences. -/
theorem sdk_triangle_of_nonempty {α : Type*} [MetricSpace α]
    {S T U : List α} (hS : S ≠ []) (hT : T ≠ []) (hU : U ≠ []) :
    sdk S U ≤ sdk S T + sdk T U := by
  unfold sdk
  have h1 := esdk_ne_top_of_nonempty hS hT
  have h2 := esdk_ne_top_of_nonempty hT hU
  rw [← ENNReal.toReal_add h1 h2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) (esdk_triangle S T U)

/-- Transitive-chain triangle inequality (`S₁`) for real-valued `sdk` on all finite sequences
(Proposition 5, `prop:dkmetricsubsetspace`, `main.tex:349-385`). -/
theorem sdk_triangle {α : Type*} [MetricSpace α]
    {S T U : List α} (hST : S.length ≤ T.length) (hTU : T.length ≤ U.length) :
    sdk S U ≤ sdk S T + sdk T U := by
  unfold sdk
  have h1 := esdk_ne_top_of_length_le hST
  have h2 := esdk_ne_top_of_length_le hTU
  rw [← ENNReal.toReal_add h1 h2]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) (esdk_triangle S T U)

/-- Repaired Proposition 5 (`prop:dkmetricsubsetspace`, `main.tex:349-352`):
`(List α, lengthPreorder α, sdk)` is a `PseudoMetricSubsetSpace` for every metric space `α`. -/
noncomputable def sdkPseudoMetricSubsetSpace (α : Type*) [MetricSpace α] :
    PseudoMetricSubsetSpace (List α) where
  preorder := lengthPreorder α
  dist := sdk
  dist_nonneg := sdk_nonneg
  dist_self := sdk_self
  dist_triangle h₁ h₂ :=
    sdk_triangle ((lengthPreorder_le _ _).mp h₁) ((lengthPreorder_le _ _).mp h₂)

/-- Preorder projection of `sdkPseudoMetricSubsetSpace`. -/
@[simp]
theorem sdkPseudoMetricSubsetSpace_preorder (α : Type*) [MetricSpace α] :
    (sdkPseudoMetricSubsetSpace α).preorder = lengthPreorder α := by
  rfl

/-- Preorder relation of `sdkPseudoMetricSubsetSpace`. -/
theorem sdkPseudoMetricSubsetSpace_le (α : Type*) [MetricSpace α] (S T : List α) :
    (sdkPseudoMetricSubsetSpace α).le S T ↔ S.length ≤ T.length :=
  lengthPreorder_le S T

/-- Distance projection of `sdkPseudoMetricSubsetSpace`. -/
@[simp]
theorem sdkPseudoMetricSubsetSpace_dist (α : Type*) [MetricSpace α] (S T : List α) :
    (sdkPseudoMetricSubsetSpace α).dist S T = sdk S T := by
  rfl

/-- Counterexample to literal axiom `S₂` for `sdk` on different-length nonempty sequences:
`S = [0]`, `T = [0, 1]` have `|S| ≤ |T|`, `sdk S T = 0`, and `S ≠ T`. -/
theorem sdk_counterexample_diff_len :
    let S : List ℝ := [0]
    let T : List ℝ := [0, 1]
    S ≠ [] ∧ T ≠ [] ∧ S.length ≤ T.length ∧ sdk S T = 0 ∧ S ≠ T := by
  refine ⟨by simp, by simp, by simp, ?_, by simp⟩
  unfold sdk
  have h0 : esdk ([0] : List ℝ) [0, 1] = 0 := by
    refine le_antisymm ?_ zero_le
    have h := esdk_le_edk_subseq ([0] : List ℝ) [0, 1] (j := 0) (ℓ := 1) (by simp)
    rw [subseq_cons_zero_one, edk_self] at h
    exact h
  rw [h0, ENNReal.toReal_zero]

/-- Stronger counterexample to literal axiom `S₂` for both `dk` and `sdk` on **equal-length**
nonempty real sequences: `S = [0, 0, 1]` and `T = [0, 1, 1]` have `|S| = |T| = 3`, `S ≠ T`, yet
`dk S T = 0` and `sdk S T = 0` (showing stuttering prevents even same-size separation). -/
theorem sdk_counterexample_same_len :
    let S : List ℝ := [0, 0, 1]
    let T : List ℝ := [0, 1, 1]
    S ≠ [] ∧ T ≠ [] ∧ S.length = T.length ∧ dk S T = 0 ∧ sdk S T = 0 ∧ S ≠ T := by
  have hed0 : edk ([0, 0, 1] : List ℝ) [0, 1, 1] = 0 := by
    refine le_antisymm ?_ zero_le
    have hstep1 : edk ([1] : List ℝ) [1, 1] = 0 := by
      refine le_antisymm ?_ zero_le
      rw [edk_cons_cons, edist_self]
      calc max 0 (min (edk ([] : List ℝ) [1])
              (min (edk ([1] : List ℝ) [1]) (edk ([] : List ℝ) [1, 1])))
          ≤ max 0 (edk ([1] : List ℝ) [1]) :=
            max_le_max_left _ (le_trans (min_le_right _ _) (min_le_left _ _))
        _ = 0 := by simp
    have hstep2 : edk ([0, 1] : List ℝ) [0, 1, 1] = 0 := by
      refine le_antisymm ?_ zero_le
      rw [edk_cons_cons, edist_self]
      calc max 0 (min (edk ([1] : List ℝ) [1, 1])
              (min (edk ([0, 1] : List ℝ) [1, 1]) (edk ([1] : List ℝ) [0, 1, 1])))
          ≤ max 0 (edk ([1] : List ℝ) [1, 1]) := max_le_max_left _ (min_le_left _ _)
        _ = 0 := by rw [hstep1]; simp
    rw [edk_cons_cons, edist_self]
    calc max 0 (min (edk ([0, 1] : List ℝ) [1, 1])
            (min (edk ([0, 0, 1] : List ℝ) [1, 1]) (edk ([0, 1] : List ℝ) [0, 1, 1])))
        ≤ max 0 (edk ([0, 1] : List ℝ) [0, 1, 1]) :=
          max_le_max_left _ (le_trans (min_le_right _ _) (min_le_right _ _))
      _ = 0 := by rw [hstep2]; simp
  have hesdk0 : esdk ([0, 0, 1] : List ℝ) [0, 1, 1] = 0 :=
    le_antisymm (le_trans (esdk_le_edk _ _) (le_of_eq hed0)) zero_le
  have hne : ([0, 0, 1] : List ℝ) ≠ [0, 1, 1] := by
    intro h
    have h1 := congrArg (fun l : List ℝ ↦ l.getD 1 0) h
    norm_num at h1
  refine ⟨by simp, by simp, by simp, ?_, ?_, hne⟩
  · simp [dk, hed0]
  · simp [sdk, hesdk0]

/-- Disproof of the literal `MetricSubsetSpace` claim in Proposition 5
(`prop:dkmetricsubsetspace`, `main.tex:349-352`): no literal `MetricSubsetSpace` on nonempty real
sequences with the length preorder can agree with `sdk` on `|S| ≤ |T|`. -/
theorem not_metricSubsetSpace_sdk :
    ¬ ∃ M : MetricSubsetSpace {S : List ℝ // S ≠ []},
      (∀ S T, M.le S T ↔ S.1.length ≤ T.1.length) ∧
      (∀ S T, S.1.length ≤ T.1.length → M.dist S T = sdk S.1 T.1) := by
  rintro ⟨M, _, hdist⟩
  let S : {S : List ℝ // S ≠ []} := ⟨[0], by simp⟩
  let T : {S : List ℝ // S ≠ []} := ⟨[0, 1], by simp⟩
  have hle : S.1.length ≤ T.1.length := by simp [S, T]
  have hzero : sdk S.1 T.1 = 0 := sdk_counterexample_diff_len.2.2.2.1
  have hM0 : M.dist S T = 0 := by rw [hdist S T hle, hzero]
  have hST : S = T := M.eq_of_dist_eq_zero hM0
  exact sdk_counterexample_diff_len.2.2.2.2 (congrArg Subtype.val hST)

end Papers.arxiv_1901_11453

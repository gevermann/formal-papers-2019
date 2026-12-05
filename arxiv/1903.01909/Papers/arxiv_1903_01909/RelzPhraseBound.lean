module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, Daniel Valenzuela,
   Gonzalo Navarro, Simon J. Puglisi, "Lempel-Ziv-like Parsing in Small Space",
   arXiv:1903.01909, https://arxiv.org/abs/1903.01909. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Fintype.Card
public import Papers.arxiv_1903_01909.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Upper Bound on the Number of ReLZ Phrases (Lemma 4)

This module proves **Lemma 4** (`lem:relz-phrases`) of Kosolobov, Valenzuela, Navarro, and
Puglisi, "Lempel--Ziv-like Parsing in Small Space" (`arXiv:1903.01909`, Section 4):

For every string `T` of length `n ≥ 2` over a finite alphabet of size `σ ≥ 2` and every prefix
parameter `ℓ : ℕ`, the number of phrases in the ReLZ parsing satisfies
`|(relzParse ℓ T)| ≤ 9 n / log_σ n`, independent of `ℓ`.
-/

public section

namespace Papers.arxiv_1903_01909

section RelzPhraseBound

variable {α : Type*}

private theorem sum_pow_le_two_mul_pow' {σ : ℕ} (hσ : 2 ≤ σ) (k : ℕ) :
    ∑ j ∈ Finset.range k, σ ^ (j + 1) ≤ 2 * σ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 : 2 * σ ^ k ≤ σ ^ (k + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hσ
    omega

private theorem twenty_mul_le_four_pow {m : ℕ} (hm : 3 ≤ m) : 20 * m ≤ 4 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ']
    have h4 : 20 ≤ 4 ^ k := by
      have : 4 ^ 3 ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      omega
    omega

private theorem list_getElem_eq_of_eq {β : Type*} {l₁ l₂ : List β} (heq : l₁ = l₂)
    {i : ℕ} (h₁ : i < l₁.length) (h₂ : i < l₂.length) : l₁[i]'h₁ = l₂[i]'h₂ := by
  subst heq; rfl

private theorem list_head?_eq_some_getElem {β : Type*} {l : List β} (h : 0 < l.length) :
    l.head? = some (l[0]'h) := by
  cases l with
  | nil => simp at h
  | cons a rest => rfl

/-- Prefix of `lzParse (rlzPrefParse ℓ T)` agrees 1-to-1 with singleton metasymbols on the first
`p - 1` phrases of `lzParse (T.take ℓ)` (no two consecutive phrases in the LZ prefix can merge). -/
private theorem lzParse_rlzPrefParse_prefix [DecidableEq α] (ℓ : ℕ) (T : List α) :
    let P := lzParse (T.take ℓ)
    let T' := rlzPrefParse ℓ T
    let Q := lzParse T'
    ∀ j : ℕ, (hj : j + 1 < P.length) →
      ∃ hjQ : j < Q.length, Q[j]'hjQ = [P[j]'(by omega)] ∧ (Q.take j).flatten.length = j := by
  intro P T' Q
  have hT'_eq : T' = P ++ rlzParse (T.take ℓ) (T.drop ℓ) := rfl
  have haux : ∀ (t : ℕ) (h r : List (List α)), r.length ≤ t → h ++ r = T' →
      ∀ k : ℕ, (hk : h.length + k + 1 < P.length) →
        ∃ hkQ : k < (lzParseAux t h r).length,
          (lzParseAux t h r)[k]'hkQ = [P[h.length + k]'(by omega)] ∧
          ((lzParseAux t h r).take k).flatten.length = k := by
    intro t
    induction t with
    | zero =>
      intro h r hr hhr k hk
      have hr0 : r.length = 0 := Nat.le_zero.1 hr
      have hlen : T'.length = h.length := by rw [← hhr, List.length_append, hr0]; omega
      have hPlen : P.length ≤ T'.length := by rw [hT'_eq, List.length_append]; omega
      omega
    | succ t ih =>
      intro h r hr hhr k hk
      have hPlen : P.length ≤ T'.length := by rw [hT'_eq, List.length_append]; omega
      have hr_ge : 2 ≤ r.length := by
        have := congrArg List.length hhr
        rw [List.length_append] at this
        omega
      cases r with
      | nil => simp at hr_ge
      | cons a r' =>
        cases r' with
        | nil => simp at hr_ge
        | cons b r'' =>
          have hstep1 : lzStepLen h (a :: b :: r'') = 1 := by
            apply lzStepLen_eq_one_of_le
            by_contra hgt
            push Not at hgt
            have h2 : 2 ≤ lzCopyLen h (a :: b :: r'') := hgt
            have hrep2 : HasPrevOcc h [a, b] :=
              (hasPrevOcc_take_lzCopyLen h (a :: b :: r'')).of_prefix
                (by rw [List.prefix_iff_eq_take]; simp [List.take_take, Nat.min_eq_left h2])
            rcases hasPrevOcc_iff.1 hrep2 with h0 | ⟨d, hd0, hdh, hpre⟩
            · cases h0
            · have hi_lt : h.length - d < h.length := by omega
              have hP_lt : h.length + 1 < P.length := by omega
              obtain ⟨tail, htail⟩ := hpre
              have h0eq : a = ((h ++ [a, b]).drop (h.length - d))[0]'(by
                  rw [List.length_drop, List.length_append]; simp; omega) := by
                have := congrArg (fun l => l[0]?) htail
                simp only [List.cons_append, List.getElem?_cons_zero,
                  List.getElem?_eq_getElem (show 0 < ((h ++ [a, b]).drop (h.length - d)).length by
                    rw [List.length_drop, List.length_append]; simp; omega)] at this
                exact Option.some.inj this
              have h1eq : b = ((h ++ [a, b]).drop (h.length - d))[1]'(by
                  rw [List.length_drop, List.length_append]; simp; omega) := by
                have := congrArg (fun l => l[1]?) htail
                simp only [List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
                  List.getElem?_eq_getElem (show 1 < ((h ++ [a, b]).drop (h.length - d)).length by
                    rw [List.length_drop, List.length_append]; simp; omega)] at this
                exact Option.some.inj this
              simp only [List.getElem_drop, Nat.add_zero, List.getElem_append_left hi_lt] at h0eq
              simp only [List.getElem_drop] at h1eq
              have hP_from_hr : ∀ m (hmP : m < P.length) (hmhr : m < (h ++ a :: b :: r'').length),
                  P[m]'hmP = (h ++ a :: b :: r'')[m]'hmhr := fun m hmP hmhr => by
                have h1 : P[m]'hmP = T'[m]'(by omega) := by
                  simp only [hT'_eq, List.getElem_append_left hmP]
                exact h1.trans (list_getElem_eq_of_eq hhr.symm (by omega) hmhr)
              have hPi : P[h.length - d]'(by omega) = a := by
                rw [hP_from_hr _ (by omega) (by rw [List.length_append]; omega),
                  List.getElem_append_left hi_lt, ← h0eq]
              have hPj : P[h.length]'(by omega) = a := by
                rw [hP_from_hr _ (by omega) (by simp), List.getElem_append_right le_rfl]; simp
              have hPj1 : P[h.length + 1]'hP_lt = b := by
                rw [hP_from_hr _ hP_lt (by simp), List.getElem_append_right (by omega)]; simp
              have hPi1 : P[h.length - d + 1]'(by omega) = b := by
                by_cases hd1 : d = 1
                · have heq_idx : h.length - d + 1 = h.length := by omega
                  rw [List.getElem_append_right (by omega)] at h1eq
                  have h0z : h.length - d + 1 - h.length = 0 := by omega
                  simp only [h0z, List.getElem_cons_zero] at h1eq
                  simp only [heq_idx, hPj, h1eq]
                · have hi1_lt : h.length - d + 1 < h.length := by omega
                  rw [List.getElem_append_left hi1_lt] at h1eq
                  rw [hP_from_hr _ (by omega) (by rw [List.length_append]; omega),
                    List.getElem_append_left hi1_lt, ← h1eq]
              have hb_ne : b ≠ [] := hPj1 ▸ ne_nil_of_mem_lzParse (List.getElem_mem _)
              cases hb_eq : b with
              | nil => exact absurd hb_eq hb_ne
              | cons c cs =>
                have hnext1 : (P[h.length - d + 1]'(by omega)).head? = some c := by
                  rw [hPi1, hb_eq]; rfl
                have hnext2 : (P[h.length + 1]'hP_lt).head? = some c := by
                  rw [hPj1, hb_eq]; rfl
                exact lzParse_ne_next_of_eq hi_lt hP_lt (hPi.trans hPj.symm) hnext1 hnext2 rfl
          rw [lzParseAux_cons_succ, hstep1]
          simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
          cases k with
          | zero =>
            have ha_eq : a = P[h.length]'(by omega) := by
              have h1 : (h ++ a :: b :: r'')[h.length]'(by simp) = a := by
                rw [List.getElem_append_right le_rfl]; simp
              have h2 : (h ++ a :: b :: r'')[h.length]'(by simp) = T'[h.length]'(by omega) :=
                list_getElem_eq_of_eq hhr (by simp) (by omega)
              have h3 : T'[h.length]'(by omega) = P[h.length]'(by omega) := by
                simp only [hT'_eq, List.getElem_append_left (show h.length < P.length by omega)]
              exact h1.symm.trans (h2.trans h3)
            refine ⟨by simp, ?_, by simp⟩
            simpa using ha_eq
          | succ k' =>
            have hhr' : (h ++ [a]) ++ (b :: r'') = T' := by
              simpa [List.append_assoc] using hhr
            have hlen' : (h ++ [a]).length + k' + 1 < P.length := by simp; omega
            obtain ⟨hk', hget', hflat'⟩ :=
              ih (h ++ [a]) (b :: r'') (by simp at hr ⊢; omega) hhr' k' hlen'
            have hidx : (h ++ [a]).length + k' = h.length + (k' + 1) := by simp; omega
            refine ⟨by simp; omega, ?_, ?_⟩
            · simp only [List.getElem_cons_succ, hget', hidx]
            · simp only [List.take_succ_cons, List.flatten_cons, List.length_append,
                List.length_singleton, hflat']
              omega
  intro j hj
  have hQ_aux : Q = lzParseAux T'.length [] T' := lzParse_eq_lzParseAux_of_le T' le_rfl
  simpa [hQ_aux] using haux T'.length [] T' le_rfl rfl j (by simpa using hj)

/-- Prefix-slice lemma for `HasPrevOcc`: if `u` is a prefix of `T.drop pos` with `pos < h.length`
and `h ++ u <+: T`, then `HasPrevOcc h u`. -/
private theorem hasPrevOcc_of_prefix_of_drop {β : Type*} {T h u : List β} {pos : ℕ}
    (hpos : pos < h.length) (hhu : h ++ u <+: T) (hu : u <+: T.drop pos) :
    HasPrevOcc h u := by
  rw [hasPrevOcc_iff]
  refine Or.inr ⟨h.length - pos, by omega, by omega, ?_⟩
  have hsub : h.length - (h.length - pos) = pos := by omega
  rw [hsub]
  obtain ⟨t1, ht1⟩ := hhu
  obtain ⟨t2, ht2⟩ := hu
  have hdropT : T.drop pos = (h ++ u).drop pos ++ t1 := by
    rw [← ht1, List.drop_append_of_le_length (by rw [List.length_append]; omega)]
  have htake_u : ((h ++ u).drop pos).take u.length = u := by
    have h1 : (T.drop pos).take u.length = u := by rw [← ht2, List.take_left]
    rw [hdropT,
      List.take_append_of_le_length (by rw [List.length_drop, List.length_append]; omega)] at h1
    exact h1
  refine ⟨((h ++ u).drop pos).drop u.length, ?_⟩
  have htd := List.take_append_drop u.length ((h ++ u).drop pos)
  rw [htake_u] at htd
  exact htd

/-- In the suffix part `j ≥ (lzParse (T.take ℓ)).length` of `relzParse ℓ T`, consecutive phrase
pairs `(ws[j], ws[j+1])` are pairwise distinct (`arXiv:1903.01909`, proof of Lemma 4). -/
private theorem relzParse_suffix_pair_injective [DecidableEq α] (ℓ : ℕ) (T : List α)
    {j₁ j₂ : ℕ} (hp : (lzParse (T.take ℓ)).length ≤ j₁) (h12 : j₁ < j₂)
    (hj₂ : j₂ + 1 < (relzParse ℓ T).length)
    (heq1 : (relzParse ℓ T)[j₁]'(by omega) = (relzParse ℓ T)[j₂]'(by omega))
    (heq2 : (relzParse ℓ T)[j₁ + 1]'(by omega) = (relzParse ℓ T)[j₂ + 1]'hj₂) : False := by
  set P := lzParse (T.take ℓ)
  set R := rlzParse (T.take ℓ) (T.drop ℓ)
  set T' := rlzPrefParse ℓ T
  set Q := lzParse T'
  have hT'_eq : T' = P ++ R := rfl
  have hQ_len : Q.length = (relzParse ℓ T).length := (length_relzParse ℓ T).symm
  have hQ_flat : Q.flatten = T' := flatten_lzParse T'
  have htake_ge : ∀ j, j ≤ Q.length → j ≤ (Q.take j).flatten.length := by
    intro j hj
    have hne : ∀ u ∈ Q.take j, u ≠ [] := fun u hu =>
      ne_nil_of_mem_lzParse (List.mem_of_mem_take hu)
    simpa [List.length_take, Nat.min_eq_left hj] using length_le_flatten_length hne
  have hs1_ge : P.length ≤ (Q.take j₁).flatten.length := hp.trans (htake_ge j₁ (by omega))
  have hs2_ge : P.length ≤ (Q.take j₂).flatten.length :=
    (hp.trans h12.le).trans (htake_ge j₂ (by omega))
  have hslice_R : ∀ (j : ℕ) (hj : j < Q.length), P.length ≤ (Q.take j).flatten.length →
      Q[j]'hj = (R.drop ((Q.take j).flatten.length - P.length)).take (Q[j]'hj).length := by
    intro j hj hge
    have hsplit : (Q.take j).flatten ++ (Q[j]'hj ++ (Q.drop (j + 1)).flatten) = P ++ R := by
      have hq : Q.take j ++ [Q[j]'hj] ++ Q.drop (j + 1) = Q := by
        rw [← List.take_succ_eq_append_getElem hj, List.take_append_drop]
      have hf := congrArg List.flatten hq
      rw [hQ_flat, hT'_eq, List.flatten_append, List.flatten_append, List.flatten_singleton,
        List.append_assoc] at hf
      exact hf
    have hdrop1 := congrArg (fun l => l.drop (Q.take j).flatten.length) hsplit
    rw [List.drop_left, List.drop_append, List.drop_eq_nil_of_le hge, List.nil_append] at hdrop1
    have htake1 := congrArg (fun l => l.take (Q[j]'hj).length) hdrop1
    rw [List.take_left] at htake1
    exact htake1
  have hQ_eq : ∀ (a b : ℕ) (ha : a < Q.length) (hb : b < Q.length),
      P.length ≤ (Q.take a).flatten.length → P.length ≤ (Q.take b).flatten.length →
      (Q[a]'ha).flatten = (Q[b]'hb).flatten → Q[a]'ha = Q[b]'hb := by
    intro a b ha hb hga hgb hfl
    have haR := hslice_R a ha hga
    have hbR := hslice_R b hb hgb
    rw [haR, hbR] at hfl ⊢
    exact rlzParse_slice_eq_of_flatten_eq (T.take ℓ) (T.drop ℓ) hfl
  have hfl1 : (Q[j₁]'(by omega)).flatten = (Q[j₂]'(by omega)).flatten := by
    rw [← getElem_relzParse ℓ T (by omega), ← getElem_relzParse ℓ T (by omega)]; exact heq1
  have hfl2 : (Q[j₁ + 1]'(by omega)).flatten = (Q[j₂ + 1]'(by omega)).flatten := by
    rw [← getElem_relzParse ℓ T (by omega), ← getElem_relzParse ℓ T hj₂]; exact heq2
  have hQ1 : Q[j₁]'(by omega) = Q[j₂]'(by omega) :=
    hQ_eq j₁ j₂ (by omega) (by omega) hs1_ge hs2_ge hfl1
  have hQ2 : Q[j₁ + 1]'(by omega) = Q[j₂ + 1]'(by omega) :=
    hQ_eq (j₁ + 1) (j₂ + 1) (by omega) (by omega)
      (by have := htake_ge (j₁ + 1) (by omega); omega)
      (by have := htake_ge (j₂ + 1) (by omega); omega) hfl2
  have hne2 : Q[j₂ + 1]'(by omega) ≠ [] := ne_nil_of_mem_lzParse (List.getElem_mem _)
  cases hx : Q[j₂ + 1]'(by omega) with
  | nil => exact absurd hx hne2
  | cons x xs =>
    have hhead : (Q[j₂ + 1]'(by omega)).head? = some x := by simp [hx]
    have hj₂Q : j₂ + 1 < (lzParse T').length := by change j₂ + 1 < Q.length; omega
    have hnot := lzParse_not_hasPrevOcc_append_next (T := T') (i := j₂) hj₂Q hhead
    apply hnot
    have hpos_lt : (Q.take j₁).flatten.length < (Q.take j₂).flatten.length := by
      have h1 : Q.take j₁ ++ [Q[j₁]'(by omega)] <+: Q.take j₂ := by
        rw [← List.take_succ_eq_append_getElem (show j₁ < Q.length by omega)]
        refine ⟨(Q.take j₂).drop (j₁ + 1), ?_⟩
        have ht : (Q.take j₂).take (j₁ + 1) = Q.take (j₁ + 1) := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        rw [← ht, List.take_append_drop]
      have hle := h1.flatten.length_le
      have hne1 : Q[j₁]'(by omega) ≠ [] := ne_nil_of_mem_lzParse (List.getElem_mem _)
      have hpos1 : 0 < (Q[j₁]'(by omega)).length := List.length_pos_iff.2 hne1
      simp only [List.flatten_append, List.flatten_singleton, List.length_append] at hle
      omega
    have htake2 : ∀ (j : ℕ) (hj : j + 1 < Q.length),
        Q.take j ++ [Q[j]'(by omega), Q[j + 1]'hj] <+: Q := by
      intro j hj
      have hstep1 := List.take_succ_eq_append_getElem (show j < Q.length by omega)
      have hstep2 := List.take_succ_eq_append_getElem hj
      rw [hstep1, List.append_assoc, List.singleton_append] at hstep2
      rw [← hstep2]
      exact List.take_prefix (j + 2) Q
    have hhu : (Q.take j₂).flatten ++ (Q[j₂]'(by omega) ++ [x]) <+: T' := by
      obtain ⟨rest, hrest⟩ := (htake2 j₂ (by omega)).flatten
      rw [hQ_flat] at hrest
      refine ⟨xs ++ rest, ?_⟩
      rw [← hrest, List.flatten_append, List.flatten_cons, List.flatten_cons, List.flatten_nil,
        List.append_nil, hx]
      simp [List.append_assoc]
    have hu_drop : Q[j₂]'(by omega) ++ [x] <+: T'.drop (Q.take j₁).flatten.length := by
      obtain ⟨rest, hrest⟩ := (htake2 j₁ (by omega)).flatten
      rw [hQ_flat] at hrest
      have hdrop : T'.drop (Q.take j₁).flatten.length =
          Q[j₁]'(by omega) ++ Q[j₁ + 1]'(by omega) ++ rest := by
        rw [← hrest]
        simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
          List.append_assoc, List.drop_left]
      rw [hdrop, hQ1, hQ2, hx]
      exact ⟨xs ++ rest, by simp [List.append_assoc]⟩
    exact hasPrevOcc_of_prefix_of_drop hpos_lt hhu hu_drop

/-- Counting bound: the number of strings over `α` of length in `[1, m]` is at most `2 * σ ^ m`
for `σ = Fintype.card α ≥ 2`. -/
private theorem card_short_strings_le [Fintype α]
    (hσ : 2 ≤ Fintype.card α) (m : ℕ) (S : Finset (List α))
    (hS : ∀ u ∈ S, 1 ≤ u.length ∧ u.length ≤ m) :
    S.card ≤ 2 * (Fintype.card α) ^ m := by
  classical
  rcases eq_or_ne m 0 with rfl | hm0
  · have hemp : S = ∅ := by
      ext u; simp only [Finset.notMem_empty, iff_false]
      intro hu; have := hS u hu; omega
    simp [hemp]
  rcases S.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · simp
  have hu₀_ne : u₀ ≠ [] := List.ne_nil_of_length_pos (by have := hS u₀ hu₀; omega)
  let a₀ : α := u₀[0]'(List.length_pos_iff.2 hu₀_ne)
  let emb' : List α → Σ r : Fin m, Fin (r.val + 1) → α := fun u =>
    if hu : 1 ≤ u.length ∧ u.length ≤ m then
      ⟨⟨u.length - 1, by omega⟩, fun j => u[j.val]'(by have := j.isLt; dsimp only at this; omega)⟩
    else ⟨⟨0, Nat.pos_of_ne_zero hm0⟩, fun _ => a₀⟩
  have hinj : Set.InjOn emb' (S : Set (List α)) := by
    intro u₁ hu₁ u₂ hu₂ heq
    have h1 := hS u₁ hu₁
    have h2 := hS u₂ hu₂
    simp only [emb', dite_eq_left h1, dite_eq_left h2] at heq
    have hlen : u₁.length = u₂.length := by
      have := congrArg (fun p => p.1.val) heq
      dsimp only at this; omega
    apply List.ext_getElem hlen
    intro j hj1 hj2
    have haux : ∀ {n₁ n₂ : ℕ} (f₁ : Fin n₁ → α) (f₂ : Fin n₂ → α) (hn : n₁ = n₂),
        HEq f₁ f₂ → ∀ (i : ℕ) (h₁ : i < n₁) (h₂ : i < n₂), f₁ ⟨i, h₁⟩ = f₂ ⟨i, h₂⟩ := by
      rintro n₁ _ f₁ f₂ rfl hheq i h₁ h₂
      cases eq_of_heq hheq; rfl
    exact haux _ _ (by omega) (Sigma.mk.inj heq).2 j (by omega) (by omega)
  calc S.card
      = (S.image emb').card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Σ r : Fin m, Fin (r.val + 1) → α) := Finset.card_le_univ _
    _ = ∑ r : Fin m, (Fintype.card α) ^ (r.val + 1) := by
        simp [Fintype.card_sigma, Fintype.card_pi]
    _ = ∑ r ∈ Finset.range m, (Fintype.card α) ^ (r + 1) :=
        Fin.sum_univ_eq_sum_range (fun r => (Fintype.card α) ^ (r + 1)) m
    _ ≤ 2 * (Fintype.card α) ^ m := sum_pow_le_two_mul_pow' hσ m

/-- Pure natural-number arithmetic core of Lemma 4 once the exception count `E` is bounded. -/
private theorem relz_phrase_nat_arith {σ n m z E : ℕ}
    (hσ : 2 ≤ σ) (hm2 : 2 ≤ m) (hsmall : σ ^ 9 < n) (hpow4m : σ ^ (4 * m) ≤ n)
    (hcomb : (m + 2) * z ≤ 2 * n + m * E)
    (hE : E ≤ 2 + 2 * σ ^ (m + 1) + 4 * σ ^ (2 * m)) :
    (4 * m + 4) * z ≤ 9 * n := by
  have hmain : (4 * m + 4) * m * E ≤ (m + 10) * n := by
    by_cases hm2_eq : m = 2
    · subst hm2_eq
      norm_num at hE
      have h4_le : 4 ≤ σ ^ 4 := by
        calc 4 ≤ 2 ^ 4 := by norm_num
          _ ≤ σ ^ 4 := Nat.pow_le_pow_left hσ 4
      have h3_le : 4 * σ ^ 3 ≤ 2 * σ ^ 4 := by
        have hp4 : σ ^ 4 = σ * σ ^ 3 := pow_succ' σ 3
        have hmul : 2 * σ ^ 3 ≤ σ * σ ^ 3 := Nat.mul_le_mul_right _ hσ
        omega
      have h2E : 2 * E ≤ 11 * σ ^ 4 := by omega
      have h32 : 11 * σ ^ 4 ≤ σ ^ 9 := by
        have h11 : 11 ≤ σ ^ 5 := by
          calc 11 ≤ 2 ^ 5 := by norm_num
            _ ≤ σ ^ 5 := Nat.pow_le_pow_left hσ 5
        calc 11 * σ ^ 4 ≤ σ ^ 5 * σ ^ 4 := Nat.mul_le_mul_right _ h11
          _ = σ ^ 9 := by rw [← pow_add]
      omega
    · have hm3 : 3 ≤ m := by omega
      have hE5 : E ≤ 5 * σ ^ (2 * m) := by
        have hsub_ge : 4 ≤ σ ^ (m - 1) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            _ ≤ σ ^ (m - 1) := Nat.pow_le_pow_left hσ _
        have hmul : 4 * σ ^ (m + 1) ≤ σ ^ (2 * m) := by
          calc 4 * σ ^ (m + 1) ≤ σ ^ (m - 1) * σ ^ (m + 1) := Nat.mul_le_mul_right _ hsub_ge
            _ = σ ^ (2 * m) := by rw [← pow_add]; congr 1; omega
        have hpos_pow : 1 ≤ σ ^ (m + 1) := Nat.one_le_pow _ _ (by omega)
        omega
      have h20m : 20 * m ≤ σ ^ (2 * m) := by
        calc 20 * m ≤ 4 ^ m := twenty_mul_le_four_pow hm3
          _ = (2 ^ 2) ^ m := by norm_num
          _ = 2 ^ (2 * m) := by rw [← pow_mul]
          _ ≤ σ ^ (2 * m) := Nat.pow_le_pow_left hσ _
      calc (4 * m + 4) * m * E
          ≤ (4 * m + 4) * m * (5 * σ ^ (2 * m)) := Nat.mul_le_mul_left _ hE5
        _ ≤ (4 * (m + 10)) * m * (5 * σ ^ (2 * m)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        _ = (m + 10) * ((20 * m) * σ ^ (2 * m)) := by ring
        _ ≤ (m + 10) * (σ ^ (2 * m) * σ ^ (2 * m)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h20m)
        _ = (m + 10) * σ ^ (4 * m) := by rw [← pow_add]; congr 2; omega
        _ ≤ (m + 10) * n := Nat.mul_le_mul_left _ hpow4m
  have hfinal : (m + 2) * ((4 * m + 4) * z) ≤ (m + 2) * (9 * n) := by
    calc (m + 2) * ((4 * m + 4) * z)
        = (4 * m + 4) * ((m + 2) * z) := by ring
      _ ≤ (4 * m + 4) * (2 * n + m * E) := Nat.mul_le_mul_left _ hcomb
      _ = (8 * m + 8) * n + (4 * m + 4) * m * E := by ring
      _ ≤ (8 * m + 8) * n + (m + 10) * n := Nat.add_le_add_left hmain _
      _ = (m + 2) * (9 * n) := by ring
  exact Nat.le_of_mul_le_mul_left hfinal (by omega)

/-- Exception count bound for short phrases in `relzParse ℓ T`. -/
private theorem relzParse_short_exc_card_le [Fintype α] [DecidableEq α]
    (hσ : 2 ≤ Fintype.card α) (ℓ m : ℕ) (T : List α) :
    let ws := relzParse ℓ T
    let excIdx : Finset (Fin ws.length) :=
      (Finset.univ.filter fun j : Fin ws.length => ws[j.val].length ≤ m).filter
        fun j => ∀ h : j.val + 1 < ws.length, ws[j.val + 1].length ≤ m
    excIdx.card ≤ 2 + 2 * (Fintype.card α) ^ (m + 1) + 4 * (Fintype.card α) ^ (2 * m) := by
  intro ws excIdx
  set σ : ℕ := Fintype.card α
  set P := lzParse (T.take ℓ)
  let excPref := excIdx.filter fun j => j.val + 1 < P.length
  let excBnd := excIdx.filter fun j => j.val + 1 = P.length
  let excSuff := excIdx.filter fun j => P.length ≤ j.val ∧ j.val + 1 < ws.length
  let excLast := excIdx.filter fun j => j.val + 1 = ws.length
  have hexc_sub : excIdx ⊆ excPref ∪ excBnd ∪ excSuff ∪ excLast := by
    intro j hj
    simp only [excPref, excBnd, excSuff, excLast, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : j.val + 1 < P.length
    · left; left; left; exact ⟨hj, h1⟩
    · by_cases h2 : j.val + 1 = P.length
      · left; left; right; exact ⟨hj, h2⟩
      · by_cases h3 : j.val + 1 < ws.length
        · left; right; exact ⟨hj, by omega, h3⟩
        · right; exact ⟨hj, by omega⟩
  have hcard_bnd : excBnd.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
    simp only [excBnd, Finset.mem_filter] at ha hb
    exact Fin.ext (by omega)
  have hcard_last : excLast.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
    simp only [excLast, Finset.mem_filter] at ha hb
    exact Fin.ext (by omega)
  have hcard_pref : excPref.card ≤ 2 * σ ^ (m + 1) := by
    let fPref : Fin ws.length → List α := fun j =>
      if hj : j.val + 1 < P.length then
        P[j.val]'(by omega) ++
          [(P[j.val + 1]'hj)[0]'(List.length_pos_of_ne_nil
            (ne_nil_of_mem_lzParse (List.getElem_mem hj)))]
      else []
    have hinj : Set.InjOn fPref (excPref : Set (Fin ws.length)) := by
      intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_coe, excPref, Finset.mem_filter] at hj₁ hj₂
      simp only [fPref, dite_eq_left hj₁.2, dite_eq_left hj₂.2] at heq
      have hlen_eq : (P[j₁.val]'(by omega)).length = (P[j₂.val]'(by omega)).length := by
        have := congrArg List.length heq
        simp only [List.length_append, List.length_singleton] at this; omega
      have hPeq : P[j₁.val]'(by omega) = P[j₂.val]'(by omega) := by
        have := congrArg (fun l => l.take (P[j₁.val]'(by omega)).length) heq
        rw [List.take_left, hlen_eq, List.take_left] at this
        exact this
      have hlast : (P[j₁.val + 1]'hj₁.2)[0]'(List.length_pos_of_ne_nil
            (ne_nil_of_mem_lzParse (List.getElem_mem hj₁.2))) =
          (P[j₂.val + 1]'hj₂.2)[0]'(List.length_pos_of_ne_nil
            (ne_nil_of_mem_lzParse (List.getElem_mem hj₂.2))) := by
        have := congrArg (fun l => l.drop (P[j₁.val]'(by omega)).length) heq
        rw [List.drop_left, hlen_eq, List.drop_left] at this
        simpa using this
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact lzParse_ne_next_of_eq hlt hj₂.2 hPeq
          (list_head?_eq_some_getElem _) (list_head?_eq_some_getElem _) hlast
      · exact lzParse_ne_next_of_eq hgt hj₁.2 hPeq.symm
          (list_head?_eq_some_getElem _) (list_head?_eq_some_getElem _) hlast.symm
    have hmem_len : ∀ u ∈ excPref.image fPref, 1 ≤ u.length ∧ u.length ≤ m + 1 := by
      intro u hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hu
      simp only [excPref, excIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [fPref, dite_eq_left hj.2, List.length_append, List.length_singleton]
      obtain ⟨hqj, hQget, _⟩ := lzParse_rlzPrefParse_prefix ℓ T j.val hj.2
      have hws_eq : ws[j.val] = P[j.val]'(by omega) := by
        rw [getElem_relzParse ℓ T j.isLt, hQget, List.flatten_singleton]
      have hlen_le : (P[j.val]'(by omega)).length ≤ m := hws_eq ▸ hj.1.1
      omega
    calc excPref.card = (excPref.image fPref).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ 2 * σ ^ (m + 1) := card_short_strings_le hσ (m + 1) _ hmem_len
  have hcard_suff : excSuff.card ≤ 4 * σ ^ (2 * m) := by
    let fSuff : Fin ws.length → List α × List α := fun j =>
      if h : j.val + 1 < ws.length then (ws[j.val], ws[j.val + 1]'h) else ([], [])
    have hinj : Set.InjOn fSuff (excSuff : Set (Fin ws.length)) := by
      intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_coe, excSuff, Finset.mem_filter] at hj₁ hj₂
      simp only [fSuff, dite_eq_left hj₁.2.2, dite_eq_left hj₂.2.2, Prod.mk.injEq] at heq
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact relzParse_suffix_pair_injective ℓ T hj₁.2.1 hlt hj₂.2.2 heq.1 heq.2
      · exact relzParse_suffix_pair_injective ℓ T hj₂.2.1 hgt hj₁.2.2 heq.1.symm heq.2.symm
    let S1 : Finset (List α) := (excSuff.image fSuff).image Prod.fst
    let S2 : Finset (List α) := (excSuff.image fSuff).image Prod.snd
    have hS1 : ∀ u ∈ S1, 1 ≤ u.length ∧ u.length ≤ m := by
      intro u hu
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
      simp only [excSuff, excIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [fSuff, dite_eq_left hj.2.2]
      exact ⟨List.length_pos_of_ne_nil (ne_nil_of_mem_relzParse (List.getElem_mem j.isLt)),
        hj.1.1⟩
    have hS2 : ∀ u ∈ S2, 1 ≤ u.length ∧ u.length ≤ m := by
      intro u hu
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
      simp only [excSuff, excIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [fSuff, dite_eq_left hj.2.2]
      exact ⟨List.length_pos_of_ne_nil (ne_nil_of_mem_relzParse (List.getElem_mem hj.2.2)),
        hj.1.2 hj.2.2⟩
    have hprod_sub : excSuff.image fSuff ⊆ S1 ×ˢ S2 := fun p hp =>
      Finset.mem_product.2
        ⟨Finset.mem_image_of_mem Prod.fst hp, Finset.mem_image_of_mem Prod.snd hp⟩
    calc excSuff.card
        = (excSuff.image fSuff).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (S1 ×ˢ S2).card := Finset.card_le_card hprod_sub
      _ = S1.card * S2.card := Finset.card_product _ _
      _ ≤ (2 * σ ^ m) * (2 * σ ^ m) :=
          Nat.mul_le_mul (card_short_strings_le hσ m S1 hS1) (card_short_strings_le hσ m S2 hS2)
      _ = 4 * (σ ^ m * σ ^ m) := by ring
      _ = 4 * σ ^ (m + m) := by rw [← pow_add]
      _ = 4 * σ ^ (2 * m) := by rw [two_mul]
  have h1 := Finset.card_le_card hexc_sub
  have h2 : (excPref ∪ excBnd ∪ excSuff ∪ excLast).card ≤
      excPref.card + excBnd.card + excSuff.card + excLast.card := by
    calc (excPref ∪ excBnd ∪ excSuff ∪ excLast).card
        ≤ (excPref ∪ excBnd ∪ excSuff).card + excLast.card := Finset.card_union_le _ _
      _ ≤ (excPref ∪ excBnd).card + excSuff.card + excLast.card := by
          gcongr; exact Finset.card_union_le _ _
      _ ≤ excPref.card + excBnd.card + excSuff.card + excLast.card := by
          gcongr; exact Finset.card_union_le _ _
  omega

/-- **Lemma 4** (`lem:relz-phrases`, `arXiv:1903.01909`, Section 4):
the number of phrases in `relzParse ℓ T` for any string `T` of length `n ≥ 2` over a finite
alphabet of size `σ ≥ 2` is at most `9 n / log_σ n`, independent of the prefix size `ℓ`. -/
theorem relzParse_length_le [Fintype α] [DecidableEq α]
    (hσ : 2 ≤ Fintype.card α) (ℓ : ℕ) (T : List α) (hT : 2 ≤ T.length) :
    ((relzParse ℓ T).length : ℝ) ≤
      9 * (T.length : ℝ) / Real.logb (Fintype.card α) T.length := by
  set σ : ℕ := Fintype.card α
  set n : ℕ := T.length
  set ws := relzParse ℓ T
  have hσ_gt1 : (1 : ℝ) < (σ : ℝ) := by exact_mod_cast (show 1 < σ by omega)
  have hlog_pos : 0 < Real.logb (σ : ℝ) (n : ℝ) :=
    Real.logb_pos hσ_gt1 (by exact_mod_cast (show 1 < n by omega))
  rw [le_div_iff₀ hlog_pos]
  by_cases hsmall : n ≤ σ ^ 9
  · have hlog_le9 : Real.logb (σ : ℝ) (n : ℝ) ≤ 9 := by
      have hnr : (n : ℝ) ≤ (σ : ℝ) ^ 9 := by exact_mod_cast hsmall
      calc Real.logb (σ : ℝ) (n : ℝ)
          ≤ Real.logb (σ : ℝ) ((σ : ℝ) ^ 9) :=
            Real.logb_le_logb_of_le hσ_gt1 (by positivity) hnr
        _ = (9 : ℕ) * Real.logb (σ : ℝ) (σ : ℝ) := Real.logb_pow _ _ _
        _ = 9 := by rw [Real.logb_self_eq_one hσ_gt1]; norm_num
    have hws_le_n : (ws.length : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast length_relzParse_le_length ℓ T
    calc (ws.length : ℝ) * Real.logb (σ : ℝ) (n : ℝ)
        ≤ (n : ℝ) * 9 := mul_le_mul hws_le_n hlog_le9 hlog_pos.le (Nat.cast_nonneg _)
      _ = 9 * (n : ℝ) := by ring
  push Not at hsmall
  set d : ℕ := Nat.log σ n
  have hd9 : 9 ≤ d := (Nat.le_log_iff_pow_le (by omega) (by omega)).2 hsmall.le
  set m : ℕ := d / 4
  have hm2 : 2 ≤ m := by omega
  have h4m_le_d : 4 * m ≤ d := by omega
  have hd1_le : d + 1 ≤ 4 * m + 4 := by omega
  have hpow4m_le_n : σ ^ (4 * m) ≤ n := by
    calc σ ^ (4 * m) ≤ σ ^ d := Nat.pow_le_pow_right (by omega) h4m_le_d
      _ ≤ n := Nat.pow_log_le_self σ (by omega)
  have hlog_lt : Real.logb (σ : ℝ) (n : ℝ) ≤ (4 * m + 4 : ℕ) := by
    have hlt_pow : n < σ ^ (d + 1) := Nat.lt_pow_succ_log_self (by omega) n
    have hle_pow : (n : ℝ) ≤ (σ : ℝ) ^ (4 * m + 4) := by
      exact_mod_cast hlt_pow.le.trans (Nat.pow_le_pow_right (by omega) hd1_le)
    calc Real.logb (σ : ℝ) (n : ℝ)
        ≤ Real.logb (σ : ℝ) ((σ : ℝ) ^ (4 * m + 4)) :=
          Real.logb_le_logb_of_le hσ_gt1 (by positivity) hle_pow
      _ = ((4 * m + 4 : ℕ) : ℝ) * Real.logb (σ : ℝ) (σ : ℝ) := Real.logb_pow _ _ _
      _ = (4 * m + 4 : ℕ) := by rw [Real.logb_self_eq_one hσ_gt1, mul_one]
  suffices hnat : (4 * m + 4) * ws.length ≤ 9 * n by
    have hreal : ((4 * m + 4 : ℕ) : ℝ) * (ws.length : ℝ) ≤ 9 * (n : ℝ) := by
      exact_mod_cast hnat
    calc (ws.length : ℝ) * Real.logb (σ : ℝ) (n : ℝ)
        ≤ (ws.length : ℝ) * ((4 * m + 4 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_lt (Nat.cast_nonneg _)
      _ = ((4 * m + 4 : ℕ) : ℝ) * (ws.length : ℝ) := by ring
      _ ≤ 9 * (n : ℝ) := hreal
  set P := lzParse (T.take ℓ)
  let shortIdx : Finset (Fin ws.length) := Finset.univ.filter fun j => ws[j.val].length ≤ m
  let longIdx : Finset (Fin ws.length) := Finset.univ.filter fun j => m < ws[j.val].length
  let excIdx : Finset (Fin ws.length) :=
    shortIdx.filter fun j => ∀ h : j.val + 1 < ws.length, ws[j.val + 1].length ≤ m
  let goodShort : Finset (Fin ws.length) :=
    shortIdx.filter fun j => ∃ h : j.val + 1 < ws.length, m < ws[j.val + 1].length
  have hdisj_sl : Disjoint shortIdx longIdx := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [shortIdx, longIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
    omega
  have hunion_sl : shortIdx ∪ longIdx = Finset.univ := by
    ext j; simp only [shortIdx, longIdx, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]; omega
  have hpart_all : shortIdx.card + longIdx.card = ws.length := by
    rw [← Finset.card_union_of_disjoint hdisj_sl, hunion_sl]; simp
  have hpart_short : shortIdx.card = goodShort.card + excIdx.card := by
    have hd : Disjoint goodShort excIdx := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [goodShort, excIdx, Finset.mem_filter] at hj1 hj2
      obtain ⟨h1, hlt⟩ := hj1.2
      have := hj2.2 h1; omega
    have hu : goodShort ∪ excIdx = shortIdx := by
      ext j
      simp only [goodShort, excIdx, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        by_cases h1 : ∃ hlt : j.val + 1 < ws.length, m < ws[j.val + 1].length
        · exact Or.inl ⟨h, h1⟩
        · push Not at h1; exact Or.inr ⟨h, h1⟩
    rw [← hu, Finset.card_union_of_disjoint hd]
  have hgood_le_long : goodShort.card ≤ longIdx.card := by
    let nxt : Fin ws.length → Fin ws.length := fun j =>
      if h : j.val + 1 < ws.length then ⟨j.val + 1, h⟩ else j
    have hinj : Set.InjOn nxt (goodShort : Set (Fin ws.length)) := by
      intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_coe, goodShort, Finset.mem_filter] at hj₁ hj₂
      obtain ⟨h1, _⟩ := hj₁.2
      obtain ⟨h2, _⟩ := hj₂.2
      simp only [nxt, dite_eq_left h1, dite_eq_left h2] at heq
      exact Fin.ext (by have := congrArg Fin.val heq; dsimp only at this; omega)
    have hsub : goodShort.image nxt ⊆ longIdx := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hk
      simp only [goodShort, Finset.mem_filter] at hj
      obtain ⟨h1, hlong⟩ := hj.2
      simp only [nxt, dite_eq_left h1, longIdx, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hlong
    calc goodShort.card = (goodShort.image nxt).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ longIdx.card := Finset.card_le_card hsub
  have hlen_sum : (m + 1) * longIdx.card + shortIdx.card ≤ n := by
    have htot : ∑ j : Fin ws.length, ws[j.val].length = n := by
      have hlen_flat : ws.flatten.length = n := congrArg List.length (flatten_relzParse ℓ T)
      rw [← hlen_flat, List.length_flatten, ← List.sum_ofFn]
      simp
    rw [← htot, ← hunion_sl, Finset.sum_union hdisj_sl]
    have hshort_le : shortIdx.card ≤ ∑ j ∈ shortIdx, ws[j.val].length := by
      calc shortIdx.card = ∑ _j ∈ shortIdx, 1 := by simp
        _ ≤ ∑ j ∈ shortIdx, ws[j.val].length := Finset.sum_le_sum fun j _ =>
            List.length_pos_of_ne_nil (ne_nil_of_mem_relzParse (List.getElem_mem j.isLt))
    have hlong_le : (m + 1) * longIdx.card ≤ ∑ j ∈ longIdx, ws[j.val].length := by
      calc (m + 1) * longIdx.card = ∑ _j ∈ longIdx, (m + 1) := by simp [mul_comm]
        _ ≤ ∑ j ∈ longIdx, ws[j.val].length := Finset.sum_le_sum fun j hj => by
            simp only [longIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hj; omega
    omega
  have hexc_le : excIdx.card ≤ 2 + 2 * σ ^ (m + 1) + 4 * σ ^ (2 * m) :=
    relzParse_short_exc_card_le hσ ℓ m T
  have hcomb : (m + 2) * ws.length ≤ 2 * n + m * excIdx.card := by
    have hshort_le : shortIdx.card ≤ longIdx.card + excIdx.card := by omega
    have h1 : (m + 2) * ws.length + m * longIdx.card =
        2 * ((m + 1) * longIdx.card + shortIdx.card) + m * shortIdx.card := by
      have hmul := congrArg (fun x => (m + 2) * x + m * longIdx.card) hpart_all
      rw [← hmul]; ring
    have h2 : 2 * ((m + 1) * longIdx.card + shortIdx.card) + m * shortIdx.card ≤
        2 * n + m * (longIdx.card + excIdx.card) :=
      Nat.add_le_add (Nat.mul_le_mul_left 2 hlen_sum) (Nat.mul_le_mul_left m hshort_le)
    have h3 : (m + 2) * ws.length + m * longIdx.card ≤
        (2 * n + m * excIdx.card) + m * longIdx.card := by
      calc (m + 2) * ws.length + m * longIdx.card
          ≤ 2 * n + m * (longIdx.card + excIdx.card) := h1 ▸ h2
        _ = (2 * n + m * excIdx.card) + m * longIdx.card := by ring
    exact Nat.le_of_add_le_add_right h3
  exact relz_phrase_nat_arith hσ hm2 hsmall hpow4m_le_n hcomb hexc_le

end RelzPhraseBound

end Papers.arxiv_1903_01909

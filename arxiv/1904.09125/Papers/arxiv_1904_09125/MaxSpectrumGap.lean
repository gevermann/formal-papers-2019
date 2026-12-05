module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joel D. Day, Pamela Fleischmann, Florin
   Manea, Dirk Nowotka, "k-Spectra of weakly-c-Balanced Words", arXiv:1904.09125 (v2),
   https://arxiv.org/abs/1904.09125. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1904_09125.Defs

/-!
# The Maximum-Spectrum Gap for Weakly-$0$-Balanced Binary Words

This module formalizes the characterization of weakly-$0$-balanced binary words of length $2k$
($\Sigma_{\mathrm{wzb}}^{2k}$, represented by `isStrictlyBalanced`) having $k$-spectrum of
cardinality $2^k - 1$ (one short of the full spectrum $2^k$) and the exclusion of any single
non-two-block factor from a $2^k - 1$ spectrum.

## Main declarations

- `Papers.arxiv_1904_09125.card_kSpectrum_lt_two_pow_sub_one`: if a weakly-$0$-balanced word $w$ of
  length $2k$ omits a length-$k$ word $u$ not of the form $\mathtt{b}^i\mathtt{a}^{k-i}$ or
  $\mathtt{a}^i\mathtt{b}^{k-i}$ ($1 \le i \le k - 1$), then $|\mathrm{ScatFact}_k(w)| < 2^k - 1$.
- `Papers.arxiv_1904_09125.kSpectrum_almostFull_word`: for $2 \le k$ and $0 \le i \le k - 2$,
  the word $(\mathtt{a}\mathtt{b})^i \mathtt{a}^2 \mathtt{b}^2 (\mathtt{a}\mathtt{b})^{k-i-2}$
  has $k$-spectrum equal to $\Sigma^k \setminus \{\mathtt{b}^{i+1}\mathtt{a}^{k-i-1}\}$ of
  cardinality $2^k - 1$.
- `Papers.arxiv_1904_09125.card_kSpectrum_eq_two_pow_sub_one_iff`: for $k \ge 3$ and
  weakly-$0$-balanced $w$ of length $2k$, $|\mathrm{ScatFact}_k(w)| = 2^k - 1$ if and only if $w$
  is equivalent under reversal and renaming to
  $(\mathtt{a}\mathtt{b})^i \mathtt{a}^2 \mathtt{b}^2 (\mathtt{a}\mathtt{b})^{k-i-2}$ for some
  $i \le k - 2$.
- `Papers.arxiv_1904_09125.card_kSpectrum_three_eq_seven_iff`: specialization to $k = 3$
  showing $|\mathrm{ScatFact}_3(w)| = 7$ iff $w$ is equivalent to $\mathtt{a}^2\mathtt{b}^2
  \mathtt{a}\mathtt{b}$ or $\mathtt{a}\mathtt{b}\mathtt{a}^2\mathtt{b}^2$.

## Source correspondence

Corresponds to Section 4 (`strictly.tex:1-206`) of `arXiv:1904.09125v2`:
- `strictly.tex:27-31` (Lemma 13): `card_kSpectrum_lt_two_pow_sub_one`
- `strictly.tex:70-77` (Proposition 14): `kSpectrum_almostFull_word`,
  `card_kSpectrum_eq_two_pow_sub_one_iff`
- `strictly.tex:203-206`: `card_kSpectrum_three_eq_seven_iff`.

## Formalization notes

In the proof of Lemma 13 (`strictly.tex:51-62`), the source claims that
$u_1 \mathtt{b}^{r-1}\mathtt{a}^s\mathtt{b}^{t+1} u_2 \in \mathrm{ScatFact}_k(w)$ implies
$u_1 \mathtt{b}^{r+1}\mathtt{a}^s\mathtt{b}^{t-1} u_2 \notin \mathrm{ScatFact}_k(w)$, which
fails for $w = \mathtt{a}^2\mathtt{b}^2\mathtt{a}^2\mathtt{b}^2$ and $u = \mathtt{baba}$.
Lemma 13 itself is valid and proved directly here via `altChoices`.
-/

public section

namespace Papers.arxiv_1904_09125

open scoped List

section Helpers

private lemma mem_univWords_iff {k : ℕ} {u : List Bool} :
    u ∈ (Finset.univ.image (List.ofFn : (Fin k → Bool) → List Bool)) ↔ u.length = k := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨f, _, rfl⟩
    exact List.length_ofFn
  · intro hlen
    refine ⟨fun i : Fin k ↦ u[i.1]'(hlen ▸ i.2), Finset.mem_univ _, ?_⟩
    exact List.ext_get (by simp [hlen]) fun i hi₁ hi₂ ↦ by simp

private lemma mem_kSpectrum_of_mem_altChoices {k : ℕ} {w u : List Bool}
    (hw : w ∈ altChoices k) (hu : u.length = k) :
    u ∈ w.kSpectrum k := by
  refine List.mem_kSpectrum_iff.mpr ⟨?_, hu⟩
  induction k generalizing w u with
  | zero =>
    rw [mem_altChoices_zero.mp hw, List.length_eq_zero_iff.mp hu]
  | succ k ih =>
    cases u with
    | nil => simp at hu
    | cons x xs =>
      simp only [List.length_cons, Nat.succ.injEq] at hu
      obtain ⟨v, hv, rfl | rfl⟩ := mem_altChoices_succ.mp hw
      · have hxs := ih hv hu
        rcases eq_ta_or_tb x with rfl | rfl
        · exact (hxs.cons tb).cons_cons ta
        · exact (hxs.cons_cons tb).cons ta
      · have hxs := ih hv hu
        rcases eq_ta_or_tb x with rfl | rfl
        · exact (hxs.cons_cons ta).cons tb
        · exact (hxs.cons ta).cons_cons tb

private lemma card_univWords (k : ℕ) :
    (Finset.univ.image (List.ofFn : (Fin k → Bool) → List Bool)).card = 2 ^ k := by
  have heq : Finset.univ.image (List.ofFn : (Fin k → Bool) → List Bool) =
      (altPow k).kSpectrum k := by
    ext u
    rw [mem_univWords_iff]
    exact ⟨fun hu ↦ mem_kSpectrum_of_mem_altChoices (altPow_mem_altChoices k) hu,
      List.length_of_mem_kSpectrum⟩
  rw [heq, (List.card_kSpectrum_eq_pow_iff (altPow k) k).mpr
    (fun u hu ↦ mem_kSpectrum_of_mem_altChoices (altPow_mem_altChoices k) hu)]
  simp

private lemma sublist_append_of_replicate_append_sublist {r : ℕ} {x : Bool}
    {u₂ l₁ l₂ : List Bool} (hsub : List.replicate r x ++ u₂ <+ l₁ ++ l₂)
    (hlt : l₁.count x < r) :
    List.replicate (r - l₁.count x) x ++ u₂ <+ l₂ := by
  rw [List.sublist_append_iff] at hsub
  obtain ⟨v₁, v₂, hvv, hv₁, hv₂⟩ := hsub
  have hv₁_lt : v₁.length < r := by
    by_contra hge
    have hle : r ≤ v₁.length := by omega
    have hpref : List.replicate r x <+: v₁ := by
      have hv_pref : v₁ <+: List.replicate r x ++ u₂ := ⟨v₂, hvv.symm⟩
      exact List.prefix_of_prefix_length_le
        (List.prefix_append (List.replicate r x) u₂) hv_pref (by simpa using hle)
    have hcx : r ≤ v₁.count x := by simpa using hpref.sublist.count_le x
    have hc1 : v₁.count x ≤ l₁.count x := hv₁.count_le x
    omega
  have hv₁_pref : v₁ <+: List.replicate r x :=
    List.prefix_of_prefix_length_le ⟨v₂, hvv.symm⟩
      (List.prefix_append (List.replicate r x) u₂) (by simpa using le_of_lt hv₁_lt)
  obtain ⟨z, hz⟩ := hv₁_pref
  have hz_eq : z = List.replicate (r - v₁.length) x := by
    have hmem : ∀ a ∈ z, a = x := fun a ha ↦
      List.eq_of_mem_replicate (hz ▸ List.mem_append_right v₁ ha)
    refine List.eq_replicate_iff.mpr ⟨?_, hmem⟩
    have := congrArg List.length hz
    simp only [List.length_append, List.length_replicate] at this
    omega
  have hv₂_eq : z ++ u₂ = v₂ := by
    have h1 : v₁ ++ (z ++ u₂) = v₁ ++ v₂ := by
      rw [← List.append_assoc, hz, hvv]
    exact List.append_cancel_left h1
  have hv₁_eq : v₁ = List.replicate v₁.length x := by
    refine List.eq_replicate_iff.mpr ⟨rfl, fun a ha ↦ ?_⟩
    exact List.eq_of_mem_replicate (hz ▸ List.mem_append_left z ha)
  have hv₁_count : v₁.length ≤ l₁.count x := by
    have h1 : v₁.count x = v₁.length := by
      conv_lhs => rw [hv₁_eq]
      simp
    exact h1 ▸ hv₁.count_le x
  have hrep_sub : List.replicate (r - l₁.count x) x <+ z := by
    rw [hz_eq, List.replicate_sublist_replicate]
    omega
  exact (hrep_sub.append (List.Sublist.refl u₂)).trans (hv₂_eq ▸ hv₂)

private lemma sublist_append_of_append_replicate_sublist {s : ℕ} {x : Bool}
    {u₁ l₁ l₂ : List Bool} (hsub : u₁ ++ List.replicate s x <+ l₁ ++ l₂)
    (hlt : l₂.count x < s) :
    u₁ ++ List.replicate (s - l₂.count x) x <+ l₁ := by
  have hrev := hsub.reverse
  simp only [List.reverse_append, List.reverse_replicate] at hrev
  have hlt' : l₂.reverse.count x < s := by simpa [List.count_reverse] using hlt
  have hres := sublist_append_of_replicate_append_sublist hrev hlt'
  have hres_rev := hres.reverse
  simpa [List.count_reverse, List.reverse_append, List.reverse_replicate] using hres_rev

private lemma altChoices_of_forall_twoBlock {k : ℕ} {w : List Bool}
    (hca : w.count ta = k) (hcb : w.count tb = k)
    (hsub : ∀ i, 1 ≤ i → i ≤ k - 1 →
      taPow i ++ tbPow (k - i) <+ w ∧ tbPow i ++ taPow (k - i) <+ w) :
    w ∈ altChoices k := by
  have hwlen : w.length = 2 * k := by
    have := count_ta_add_count_tb w
    omega
  suffices htake : ∀ m, m ≤ k → w.take (2 * m) ∈ altChoices m by
    rw [← List.take_of_length_le hwlen.le]
    exact htake k le_rfl
  intro m hm
  induction m with
  | zero => simp [altChoices_zero]
  | succ m ih =>
    have hpm : w.take (2 * m) ∈ altChoices m := ih (by omega)
    set p := w.take (2 * m)
    set q := w.drop (2 * m)
    have hpq : p ++ q = w := List.take_append_drop (2 * m) w
    have hplen : p.length = 2 * m := length_of_mem_altChoices hpm
    have hpbal : isStrictlyBalanced p := isStrictlyBalanced_of_mem_altChoices hpm
    have ⟨hpa, hpb⟩ := counts_of_isStrictlyBalanced_length hpbal hplen
    have hqlen : q.length = 2 * (k - m) := by
      have := congrArg List.length hpq
      simp only [List.length_append, hplen, hwlen] at this
      omega
    have hqa : q.count ta = k - m := by
      have := congrArg (List.count ta) hpq
      simp only [List.count_append, hpa, hca] at this
      omega
    have hqb : q.count tb = k - m := by
      have := congrArg (List.count tb) hpq
      simp only [List.count_append, hpb, hcb] at this
      omega
    have hq2 : 2 ≤ q.length := by rw [hqlen]; omega
    rcases q with _ | ⟨x, _ | ⟨y, q'⟩⟩
    · simp at hq2
    · simp at hq2
    · have htake_succ : w.take (2 * (m + 1)) = p ++ [x, y] := by
        have hdrop : w = p ++ (x :: y :: q') := hpq.symm
        conv_lhs => rw [hdrop, List.take_append]
        simp [hplen, List.take_of_length_le (by omega : p.length ≤ 2 * (m + 1)),
          show 2 * (m + 1) - 2 * m = 2 by omega]
      rw [htake_succ]
      refine mem_altChoices_succ_right.mpr ⟨p, hpm, ?_⟩
      by_cases hlast : m = k - 1
      · have hq'_nil : q' = [] := by
          have : q'.length = 0 := by simp at hqlen; omega
          exact List.length_eq_zero_iff.mp this
        subst hq'_nil
        rcases eq_ta_or_tb x with rfl | rfl <;> rcases eq_ta_or_tb y with rfl | rfl
        · simp only [List.count_cons, List.count_nil, ta_ne_tb, beq_iff_eq, ite_false] at hqb
          omega
        · exact Or.inl rfl
        · exact Or.inr rfl
        · simp only [List.count_cons, List.count_nil, tb_ne_ta, beq_iff_eq, ite_false] at hqa
          omega
      · have hm1 : 1 ≤ m + 1 := by omega
        have hm2 : m + 1 ≤ k - 1 := by omega
        obtain ⟨hab, hba⟩ := hsub (m + 1) hm1 hm2
        rcases eq_ta_or_tb x with rfl | rfl <;> rcases eq_ta_or_tb y with rfl | rfl
        · have hw' : w = (p ++ [ta, ta]) ++ q' := by
            rw [← hpq]; simp [List.append_assoc]
          rw [hw'] at hba
          have hlt_b : (p ++ [ta, ta]).count tb < m + 1 := by
            simp only [List.count_append, List.count_cons, List.count_nil, ta_ne_tb,
              beq_iff_eq, ite_false, hpb]
            omega
          have hres := sublist_append_of_replicate_append_sublist
            (x := tb) (r := m + 1) (u₂ := taPow (k - (m + 1))) hba hlt_b
          have hca_res := hres.count_le ta
          simp only [List.count_append, List.count_replicate, beq_iff_eq, tb_ne_ta,
            ite_false, count_ta_taPow, Nat.zero_add] at hca_res
          simp only [List.count_cons, beq_self_eq_true, ite_true] at hqa
          omega
        · exact Or.inl rfl
        · exact Or.inr rfl
        · have hw' : w = (p ++ [tb, tb]) ++ q' := by
            rw [← hpq]; simp [List.append_assoc]
          rw [hw'] at hab
          have hlt_a : (p ++ [tb, tb]).count ta < m + 1 := by
            simp only [List.count_append, List.count_cons, List.count_nil, tb_ne_ta,
              beq_iff_eq, ite_false, hpa]
            omega
          have hres := sublist_append_of_replicate_append_sublist
            (x := ta) (r := m + 1) (u₂ := tbPow (k - (m + 1))) hab hlt_a
          have hcb_res := hres.count_le tb
          simp only [List.count_append, List.count_replicate, beq_iff_eq, ta_ne_tb,
            ite_false, count_tb_tbPow, Nat.zero_add] at hcb_res
          simp only [List.count_cons, beq_self_eq_true, ite_true] at hqb
          omega

end Helpers

section SingleElement

/-- If a strictly balanced word $w$ of length $2k$ omits a length-$k$ word $u$ that is not of the
two-block form $\mathtt{b}^i\mathtt{a}^{k-i}$ or $\mathtt{a}^i\mathtt{b}^{k-i}$
($1 \le i \le k - 1$), then its $k$-spectrum has strictly fewer than $2^k - 1$ elements. -/
theorem card_kSpectrum_lt_two_pow_sub_one {k : ℕ} {w u : List Bool}
    (hw : isStrictlyBalanced w) (hlen : w.length = 2 * k)
    (hu_len : u.length = k) (hu_not : u ∉ w.kSpectrum k)
    (hu_non_twoBlock : ∀ i, 1 ≤ i → i ≤ k - 1 →
      u ≠ tbPow i ++ taPow (k - i) ∧ u ≠ taPow i ++ tbPow (k - i)) :
    (w.kSpectrum k).card < 2 ^ k - 1 := by
  by_contra hge
  have hle : 2 ^ k - 1 ≤ (w.kSpectrum k).card := by omega
  let univK : Finset (List Bool) := Finset.univ.image (List.ofFn : (Fin k → Bool) → List Bool)
  have hu_mem : u ∈ univK := mem_univWords_iff.mpr hu_len
  have hsub : w.kSpectrum k ⊆ univK.erase u := by
    intro v hv
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · rintro rfl
      exact hu_not hv
    · exact mem_univWords_iff.mpr (List.length_of_mem_kSpectrum hv)
  have hcard_erase : (univK.erase u).card = 2 ^ k - 1 := by
    rw [Finset.card_erase_of_mem hu_mem, card_univWords]
  have heq : w.kSpectrum k = univK.erase u :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard_erase]; exact hle)
  have ⟨hca, hcb⟩ := counts_of_isStrictlyBalanced_length hw hlen
  have htwo : ∀ i, 1 ≤ i → i ≤ k - 1 →
      taPow i ++ tbPow (k - i) <+ w ∧ tbPow i ++ taPow (k - i) <+ w := by
    intro i hi₁ hi₂
    have hne := hu_non_twoBlock i hi₁ hi₂
    have hmem1 : taPow i ++ tbPow (k - i) ∈ w.kSpectrum k := by
      rw [heq, Finset.mem_erase, mem_univWords_iff]
      exact ⟨hne.2.symm, by simp; omega⟩
    have hmem2 : tbPow i ++ taPow (k - i) ∈ w.kSpectrum k := by
      rw [heq, Finset.mem_erase, mem_univWords_iff]
      exact ⟨hne.1.symm, by simp; omega⟩
    exact ⟨List.sublist_of_mem_kSpectrum hmem1, List.sublist_of_mem_kSpectrum hmem2⟩
  have hw_alt : w ∈ altChoices k := altChoices_of_forall_twoBlock hca hcb htwo
  exact hu_not (mem_kSpectrum_of_mem_altChoices hw_alt hu_len)

end SingleElement

section AlmostFull

private lemma not_ta : (!ta) = tb := by decide

private lemma not_tb : (!tb) = ta := by decide

private lemma flipWord_altPow_eq_tail (m : ℕ) :
    altPow m ++ [ta] = ta :: flipWord (altPow m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [altPow_succ, List.append_assoc, ih]
    simp

private lemma reverse_flipWord_altPow (m : ℕ) :
    (flipWord (altPow m)).reverse = altPow m := by
  rw [altPow_def, flipWord_wordPow, reverse_wordPow]
  simp

private lemma flipWord_reverse_altPow (m : ℕ) :
    flipWord (altPow m).reverse = altPow m := by
  rw [← flipWord_reverse]
  exact reverse_flipWord_altPow m

private lemma sublist_altPow_pred_append_ta :
    ∀ {m : ℕ} {v : List Bool}, 1 ≤ m → v.length = m → v ≠ tbPow m →
      v <+ altPow (m - 1) ++ [ta]
  | 0, _, hm, _, _ => by omega
  | _ + 1, [], _, hlen, _ => by simp at hlen
  | m + 1, x :: xs, _, hlen, hne => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    rcases eq_ta_or_tb x with rfl | rfl
    · have hxs_mem : xs ∈ (flipWord (altPow m)).kSpectrum m := by
        refine mem_kSpectrum_of_mem_altChoices ?_ hlen
        exact flipWord_mem_altChoices (altPow_mem_altChoices m)
      have hxs_sub : xs <+ flipWord (altPow m) := List.sublist_of_mem_kSpectrum hxs_mem
      have hsub := hxs_sub.cons_cons ta
      simpa [Nat.succ_sub_one, flipWord_altPow_eq_tail] using hsub
    · have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        have hxs_nil : xs = [] := List.length_eq_zero_iff.mp hlen
        subst hxs_nil
        exact hne rfl
      have hxs_ne : xs ≠ tbPow m := by
        intro heq
        apply hne
        rw [tbPow_succ, heq]
      have hxs_sub := sublist_altPow_pred_append_ta hm1 hlen hxs_ne
      have halt : altPow m = [ta, tb] ++ altPow (m - 1) := by
        obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        subst hn
        rfl
      have hsub : tb :: xs <+ ta :: tb :: (altPow (m - 1) ++ [ta]) :=
        (hxs_sub.cons_cons tb).cons ta
      simpa [Nat.succ_sub_one, halt, List.append_assoc] using hsub

/-- For $2 \le k$ and $i \le k - 2$, the word
$(\mathtt{a}\mathtt{b})^i \mathtt{a}^2 \mathtt{b}^2 (\mathtt{a}\mathtt{b})^{k-i-2}$ has
$k$-spectrum equal to all length-$k$ words except $\mathtt{b}^{i+1}\mathtt{a}^{k-i-1}$, and
hence cardinality $2^k - 1$. -/
theorem kSpectrum_almostFull_word {k i : ℕ} (hk : 2 ≤ k) (hi : i ≤ k - 2) :
    (altPow i ++ [ta, ta, tb, tb] ++ altPow (k - i - 2)).kSpectrum k =
      (Finset.univ.image (List.ofFn : (Fin k → Bool) → List Bool)).erase
        (tbPow (i + 1) ++ taPow (k - i - 1)) ∧
    ((altPow i ++ [ta, ta, tb, tb] ++ altPow (k - i - 2)).kSpectrum k).card = 2 ^ k - 1 := by
  set w := altPow i ++ [ta, ta, tb, tb] ++ altPow (k - i - 2)
  set u₀ := tbPow (i + 1) ++ taPow (k - i - 1)
  set univK : Finset (List Bool) := Finset.univ.image (List.ofFn : (Fin k → Bool) → List Bool)
  have hu₀_not : u₀ ∉ w.kSpectrum k := by
    intro hmem
    have hsub := List.sublist_of_mem_kSpectrum hmem
    have hw' : w = (altPow i ++ [ta, ta]) ++ ([tb, tb] ++ altPow (k - i - 2)) := by
      simp [w, List.append_assoc]
    rw [hw'] at hsub
    have hlt_b : (altPow i ++ [ta, ta]).count tb < i + 1 := by
      simp only [List.count_append, List.count_cons, List.count_nil, ta_ne_tb,
        beq_iff_eq, ite_false, count_tb_altPow]
      omega
    have hres := sublist_append_of_replicate_append_sublist
      (x := tb) (r := i + 1) (u₂ := taPow (k - i - 1)) hsub hlt_b
    have hca := hres.count_le ta
    simp only [List.count_append, List.count_replicate, beq_iff_eq, tb_ne_ta,
      ite_false, count_ta_taPow, Nat.zero_add, List.count_cons, List.count_nil,
      count_ta_altPow] at hca
    omega
  have hspec : w.kSpectrum k = univK.erase u₀ := by
    ext u
    rw [List.mem_kSpectrum_iff, Finset.mem_erase, mem_univWords_iff]
    constructor
    · rintro ⟨hsub, hlen⟩
      refine ⟨?_, hlen⟩
      rintro rfl
      exact hu₀_not (List.mem_kSpectrum_iff.mpr ⟨hsub, hlen⟩)
    · rintro ⟨hne, hlen⟩
      refine ⟨?_, hlen⟩
      let u₁ := u.take i
      let mid := (u.drop i).take 2
      let u₂ := u.drop (i + 2)
      have hu₁_len : u₁.length = i := by simp [u₁, hlen]; omega
      have hmid_len : mid.length = 2 := by simp [mid, hlen]; omega
      have hu₂_len : u₂.length = k - i - 2 := by simp [u₂, hlen]; omega
      have hsplit : u = u₁ ++ mid ++ u₂ := by
        have h1 : u = u.take i ++ u.drop i := (List.take_append_drop i u).symm
        have h2 : u.drop i = mid ++ u₂ := by
          simp [mid, u₂]
        rw [h1, h2, List.append_assoc]
      rcases mid with _ | ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩
      · simp at hmid_len
      · simp at hmid_len
      · rw [hsplit]
        by_cases hxy : [x, y] = [tb, ta]
        · have hne_parts : u₁ ≠ tbPow i ∨ u₂ ≠ taPow (k - i - 2) := by
            by_contra hboth
            push Not at hboth
            apply hne
            rw [hsplit, hboth.1, hboth.2, hxy]
            simp only [u₀, tbPow_add,
              show k - i - 1 = 1 + (k - i - 2) by omega, taPow_add]
            simp [List.append_assoc]
          rcases hne_parts with hu₁_ne | hu₂_ne
          · have hi1 : 1 ≤ i := by
              by_contra hi0
              have hi_zero : i = 0 := by omega
              subst hi_zero
              exact hu₁_ne (List.length_eq_zero_iff.mp hu₁_len)
            have hu₁_sub : u₁ <+ altPow (i - 1) ++ [ta] :=
              sublist_altPow_pred_append_ta hi1 hu₁_len hu₁_ne
            have hu₁_b : u₁ ++ [tb] <+ altPow i := by
              have halt : altPow i = (altPow (i - 1) ++ [ta]) ++ [tb] := by
                obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
                subst hm
                rw [Nat.succ_sub_one, altPow_def, wordPow_succ', ← altPow_def, List.append_assoc]
                rfl
              rw [halt]
              exact hu₁_sub.append (List.Sublist.refl [tb])
            have hu₂_sub : u₂ <+ altPow (k - i - 2) :=
              List.sublist_of_mem_kSpectrum
                (mem_kSpectrum_of_mem_altChoices (altPow_mem_altChoices _) hu₂_len)
            have hau₂ : [ta] ++ u₂ <+ [ta, ta, tb, tb] ++ altPow (k - i - 2) := by
              have hta_mid : [ta] <+ [ta, ta, tb, tb] := by decide
              exact hta_mid.append hu₂_sub
            have hu_eq : u₁ ++ [x, y] ++ u₂ = (u₁ ++ [tb]) ++ ([ta] ++ u₂) := by
              rw [hxy]; simp [List.append_assoc]
            rw [hu_eq]
            simpa [w, List.append_assoc] using hu₁_b.append hau₂
          · have hk2 : 1 ≤ k - i - 2 := by
              by_contra hk0
              have hzero : k - i - 2 = 0 := by omega
              rw [hzero] at hu₂_len hu₂_ne
              exact hu₂_ne (List.length_eq_zero_iff.mp hu₂_len)
            let u₂' := (flipWord u₂).reverse
            have hu₂'_len : u₂'.length = k - i - 2 := by simp [u₂', hu₂_len]
            have hu₂'_ne : u₂' ≠ tbPow (k - i - 2) := by
              intro h
              apply hu₂_ne
              have := congrArg (fun l ↦ flipWord l.reverse) h
              simpa [u₂', flipWord_reverse] using this
            have hu₂'_sub := sublist_altPow_pred_append_ta hk2 hu₂'_len hu₂'_ne
            have hu₂_sub : u₂ <+ [tb] ++ altPow (k - i - 3) := by
              have hrev := (sublist_flipWord_iff.mpr hu₂'_sub).reverse
              simpa [u₂', flipWord_reverse, flipWord_reverse_altPow,
                show k - i - 2 - 1 = k - i - 3 by omega, not_ta, not_tb] using hrev
            have hau₂ : [ta] ++ u₂ <+ altPow (k - i - 2) := by
              have halt : altPow (k - i - 2) = [ta] ++ ([tb] ++ altPow (k - i - 3)) := by
                obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k - i - 2 ≠ 0)
                rw [hm, show k - i - 3 = m by omega, altPow_succ]
                rfl
              rw [halt]
              exact (List.Sublist.refl [ta]).append hu₂_sub
            have hu₁_sub : u₁ <+ altPow i :=
              List.sublist_of_mem_kSpectrum
                (mem_kSpectrum_of_mem_altChoices (altPow_mem_altChoices _) hu₁_len)
            have hu₁_b : u₁ ++ [tb] <+ altPow i ++ [ta, ta, tb, tb] := by
              have htb_mid : [tb] <+ [ta, ta, tb, tb] := by decide
              exact hu₁_sub.append htb_mid
            have hu_eq : u₁ ++ [x, y] ++ u₂ = (u₁ ++ [tb]) ++ ([ta] ++ u₂) := by
              rw [hxy]; simp [List.append_assoc]
            rw [hu_eq]
            simpa [w, List.append_assoc] using hu₁_b.append hau₂
        · have hu₁_sub : u₁ <+ altPow i :=
            List.sublist_of_mem_kSpectrum
              (mem_kSpectrum_of_mem_altChoices (altPow_mem_altChoices _) hu₁_len)
          have hu₂_sub : u₂ <+ altPow (k - i - 2) :=
            List.sublist_of_mem_kSpectrum
              (mem_kSpectrum_of_mem_altChoices (altPow_mem_altChoices _) hu₂_len)
          have hmid_sub : [x, y] <+ [ta, ta, tb, tb] := by
            rcases eq_ta_or_tb x with rfl | rfl <;> rcases eq_ta_or_tb y with rfl | rfl
            · decide
            · decide
            · exact (hxy rfl).elim
            · decide
          exact (hu₁_sub.append hmid_sub).append hu₂_sub
      · simp at hmid_len
  refine ⟨hspec, ?_⟩
  have hu₀_mem : u₀ ∈ univK := mem_univWords_iff.mpr (by simp [u₀]; omega)
  rw [hspec, Finset.card_erase_of_mem hu₀_mem, card_univWords]

private lemma exists_split_nth_tb :
    ∀ (r : ℕ) (l : List Bool), 1 ≤ r → r ≤ l.count tb →
      ∃ p q : List Bool, l = p ++ [tb] ++ q ∧ p.count tb = r - 1 ∧ q.count tb = l.count tb - r
  | _, [], hr, hle => by simp at hle; omega
  | r, x :: xs, hr, hle => by
    rcases eq_ta_or_tb x with rfl | rfl
    · have hle' : r ≤ xs.count tb := by
        simp only [List.count_cons, ta_ne_tb, beq_iff_eq, ite_false] at hle
        omega
      obtain ⟨p, q, hsplit, hp, hq⟩ := exists_split_nth_tb r xs hr hle'
      refine ⟨ta :: p, q, by simp [hsplit], ?_, ?_⟩
      · simp only [List.count_cons, ta_ne_tb, beq_iff_eq, ite_false, hp, Nat.add_zero]
      · simp only [List.count_cons, ta_ne_tb, beq_iff_eq, ite_false, hq, Nat.add_zero]
    · by_cases hr1 : r = 1
      · subst hr1
        exact ⟨[], xs, rfl, rfl, by simp⟩
      · have hle' : r - 1 ≤ xs.count tb := by
          simp only [List.count_cons, beq_self_eq_true, ite_true] at hle
          omega
        obtain ⟨p, q, hsplit, hp, hq⟩ := exists_split_nth_tb (r - 1) xs (by omega) hle'
        refine ⟨tb :: p, q, by simp [hsplit], ?_, ?_⟩
        · simp only [List.count_cons, beq_self_eq_true, ite_true, hp]
          omega
        · simp only [List.count_cons, beq_self_eq_true, ite_true] at hq ⊢
          omega

private lemma split_tb_tb_of_missing_tbPow_taPow {k i : ℕ} {w : List Bool}
    (hk : 2 ≤ k) (hi : i ≤ k - 2)
    (hw : isStrictlyBalanced w) (hlen : w.length = 2 * k)
    (hmiss : ¬ (tbPow (i + 1) ++ taPow (k - i - 1) <+ w))
    (hnext : tbPow (i + 2) ++ taPow (k - i - 2) <+ w) :
    ∃ p₁ q₁ : List Bool, w = p₁ ++ [tb, tb] ++ q₁ ∧
      p₁.count ta = i + 2 ∧ p₁.count tb = i ∧
      q₁.count ta = k - i - 2 ∧ q₁.count tb = k - i - 2 := by
  have ⟨hca, hcb⟩ := counts_of_isStrictlyBalanced_length hw hlen
  obtain ⟨p₁, rest, hsplit1, hp₁_b, hrest_b⟩ :=
    exists_split_nth_tb (i + 1) w (by omega) (by omega)
  have hrest_b1 : 1 ≤ rest.count tb := by omega
  obtain ⟨mid, q₁, hsplit2, hmid_b, hq₁_b⟩ :=
    exists_split_nth_tb 1 rest (by omega) hrest_b1
  have hw_split : w = p₁ ++ [tb] ++ mid ++ [tb] ++ q₁ := by
    rw [hsplit1, hsplit2]
    simp [List.append_assoc]
  have hp₁_b' : p₁.count tb = i := by omega
  have hmid_b' : mid.count tb = 0 := by omega
  have hq₁_b' : q₁.count tb = k - i - 2 := by omega
  have ha_sum : p₁.count ta + mid.count ta + q₁.count ta = k := by
    have := congrArg (List.count ta) hw_split
    simp only [List.count_append, List.count_cons, List.count_nil, tb_ne_ta,
      beq_iff_eq, ite_false, hca] at this
    omega
  have hp₁_a_ge : i + 2 ≤ p₁.count ta := by
    by_contra hlt
    apply hmiss
    have hp₁_tb : tbPow (i + 1) <+ p₁ ++ [tb] := by
      rw [tbPow_sublist_iff]
      simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true,
        ite_true, hp₁_b']
      omega
    have hrest_ta : taPow (k - i - 1) <+ mid ++ [tb] ++ q₁ := by
      rw [taPow_sublist_iff]
      simp only [List.count_append, List.count_cons, List.count_nil, tb_ne_ta,
        beq_iff_eq, ite_false]
      omega
    have hres := hp₁_tb.append hrest_ta
    simpa [hw_split, List.append_assoc] using hres
  have hq₁_a_ge : k - i - 2 ≤ q₁.count ta := by
    have hnext' : tbPow (i + 2) ++ taPow (k - i - 2) <+
        (p₁ ++ [tb] ++ mid) ++ (tb :: q₁) := by
      simpa [hw_split, List.append_assoc] using hnext
    have hlt_b : (p₁ ++ [tb] ++ mid).count tb < i + 2 := by
      simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true,
        ite_true, hp₁_b', hmid_b']
      omega
    have hres := sublist_append_of_replicate_append_sublist
      (x := tb) (r := i + 2) (u₂ := taPow (k - i - 2)) hnext' hlt_b
    have hsub1 : i + 2 - (p₁ ++ [tb] ++ mid).count tb = 1 := by
      simp only [List.count_append, List.count_cons, List.count_nil, beq_self_eq_true,
        ite_true, hp₁_b', hmid_b']
      omega
    rw [hsub1, List.replicate_one, List.singleton_append] at hres
    have hsub_ta : taPow (k - i - 2) <+ q₁ := by
      cases hres with
      | cons _ h1 => exact (List.sublist_cons_self tb _).trans h1
      | cons_cons _ h1 => exact h1
    exact taPow_sublist_iff.mp hsub_ta
  have hp₁_a : p₁.count ta = i + 2 := by omega
  have hmid_a : mid.count ta = 0 := by omega
  have hq₁_a : q₁.count ta = k - i - 2 := by omega
  have hmid_nil : mid = [] := by
    have := count_ta_add_count_tb mid
    exact List.length_eq_zero_iff.mp (by omega)
  subst hmid_nil
  exact ⟨p₁, q₁, by simpa [List.append_assoc] using hw_split, hp₁_a, hp₁_b', hq₁_a, hq₁_b'⟩

private lemma prefix_eq_altPow_of_middle_missing {k i : ℕ} {w₁ w₂ : List Bool}
    (hk : 2 ≤ k) (hi : i ≤ k - 2)
    (hw₁_len : w₁.length = 2 * i) (hw₁_ta : w₁.count ta = i) (hw₁_tb : w₁.count tb = i)
    (hw₂_ta : w₂.count ta = k - i - 2) (hw₂_tb : w₂.count tb = k - i - 2)
    (hother : ∀ u : List Bool, u.length = k →
      u ≠ tbPow (i + 1) ++ taPow (k - i - 1) →
      u <+ w₁ ++ [ta, ta, tb, tb] ++ w₂) :
    w₁ = altPow i := by
  suffices htake : ∀ m, m ≤ i → w₁.take (2 * m) = altPow m by
    rw [← List.take_of_length_le hw₁_len.le]
    exact htake i le_rfl
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_lt : m < i := by omega
    have hpm : w₁.take (2 * m) = altPow m := ih (by omega)
    set p := w₁.take (2 * m)
    set q := w₁.drop (2 * m)
    have hpq : p ++ q = w₁ := List.take_append_drop (2 * m) w₁
    have hplen : p.length = 2 * m := by simp [p, hw₁_len]; omega
    have hpa : p.count ta = m := by rw [hpm, count_ta_altPow]
    have hpb : p.count tb = m := by rw [hpm, count_tb_altPow]
    have hqlen : q.length = 2 * (i - m) := by
      have := congrArg List.length hpq
      simp only [List.length_append, hplen, hw₁_len] at this
      omega
    have hqa : q.count ta = i - m := by
      have := congrArg (List.count ta) hpq
      simp only [List.count_append, hpa, hw₁_ta] at this
      omega
    have hqb : q.count tb = i - m := by
      have := congrArg (List.count tb) hpq
      simp only [List.count_append, hpb, hw₁_tb] at this
      omega
    have hq2 : 2 ≤ q.length := by rw [hqlen]; omega
    rcases q with _ | ⟨x, _ | ⟨y, q'⟩⟩
    · simp at hq2
    · simp at hq2
    · have htake_succ : w₁.take (2 * (m + 1)) = p ++ [x, y] := by
        have h1 : w₁ = p ++ (x :: y :: q') := hpq.symm
        conv_lhs => rw [h1, List.take_append]
        simp [hplen, List.take_of_length_le (by omega : p.length ≤ 2 * (m + 1)),
          show 2 * (m + 1) - 2 * m = 2 by omega]
      have halt_succ : altPow (m + 1) = altPow m ++ [ta, tb] := by
        rw [altPow_def, wordPow_succ', ← altPow_def]
      rw [htake_succ, halt_succ, ← hpm]
      congr 1
      rcases eq_ta_or_tb x with rfl | rfl <;> rcases eq_ta_or_tb y with rfl | rfl
      · have hne : tbPow (m + 1) ++ taPow (k - m - 1) ≠ tbPow (i + 1) ++ taPow (k - i - 1) := by
          intro heq
          have := (tbPow_append_taPow_inj heq).1
          omega
        have hsub := hother (tbPow (m + 1) ++ taPow (k - m - 1)) (by simp; omega) hne
        have hw' : w₁ ++ [ta, ta, tb, tb] ++ w₂ =
            (p ++ [ta, ta]) ++ (q' ++ [ta, ta, tb, tb] ++ w₂) := by
          rw [← hpq]; simp [List.append_assoc]
        rw [hw'] at hsub
        have hlt_b : (p ++ [ta, ta]).count tb < m + 1 := by
          simp only [List.count_append, List.count_cons, List.count_nil, ta_ne_tb,
            beq_iff_eq, ite_false, hpb]
          omega
        have hres := sublist_append_of_replicate_append_sublist
          (x := tb) (r := m + 1) (u₂ := taPow (k - m - 1)) hsub hlt_b
        have hca := hres.count_le ta
        simp only [List.count_append, List.count_replicate, beq_iff_eq, beq_self_eq_true,
          tb_ne_ta, ite_true, ite_false, count_ta_taPow, Nat.zero_add, List.count_cons,
          List.count_nil, hw₂_ta] at hca
        simp only [List.count_cons, beq_self_eq_true, ite_true] at hqa
        omega
      · rfl
      · let u := taPow (m + 1) ++ tbPow (i - m) ++ taPow (k - i - 1)
        have hne : u ≠ tbPow (i + 1) ++ taPow (k - i - 1) := by
          intro heq
          have hget := congrArg List.head? heq
          simp only [u, List.append_assoc, taPow_succ, tbPow_succ, List.cons_append,
            List.head?_cons, Option.some.injEq] at hget
          exact ta_ne_tb hget
        have hsub := hother u (by simp [u]; omega) hne
        have hw' : w₁ ++ [ta, ta, tb, tb] ++ w₂ =
            (p ++ [tb]) ++ (ta :: q' ++ [ta, ta, tb, tb] ++ w₂) := by
          rw [← hpq]; simp [List.append_assoc]
        rw [hw'] at hsub
        have hsub' : taPow (m + 1) ++ (tbPow (i - m) ++ taPow (k - i - 1)) <+
            (p ++ [tb]) ++ (ta :: q' ++ [ta, ta, tb, tb] ++ w₂) := by
          simpa [u, List.append_assoc] using hsub
        have hlt_a : (p ++ [tb]).count ta < m + 1 := by
          simp only [List.count_append, List.count_cons, List.count_nil, tb_ne_ta,
            beq_iff_eq, ite_false, hpa]
          omega
        have hres1 := sublist_append_of_replicate_append_sublist
          (x := ta) (r := m + 1) (u₂ := tbPow (i - m) ++ taPow (k - i - 1)) hsub' hlt_a
        have hsub1 : m + 1 - (p ++ [tb]).count ta = 1 := by
          simp only [List.count_append, List.count_cons, List.count_nil, tb_ne_ta,
            beq_iff_eq, ite_false, hpa]
          omega
        have hres1' : (taPow 1 ++ tbPow (i - m)) ++ taPow (k - i - 1) <+
            (ta :: q' ++ [ta, ta]) ++ ([tb, tb] ++ w₂) := by
          rw [hsub1] at hres1
          simpa [List.append_assoc, taPow_def] using hres1
        have hlt_a2 : ([tb, tb] ++ w₂).count ta < k - i - 1 := by
          simp only [List.count_append, List.count_cons, List.count_nil, tb_ne_ta,
            beq_iff_eq, ite_false, hw₂_ta]
          omega
        have hres2 := sublist_append_of_append_replicate_sublist
          (x := ta) (s := k - i - 1) (u₁ := taPow 1 ++ tbPow (i - m)) hres1' hlt_a2
        have hcb := hres2.count_le tb
        simp only [List.count_append, List.count_replicate, beq_iff_eq, ta_ne_tb,
          ite_false, count_tb_tbPow, count_tb_taPow, List.count_cons, List.count_nil] at hcb
        simp only [List.count_cons, beq_iff_eq, beq_self_eq_true, ta_ne_tb,
          ite_true, ite_false] at hqb
        omega
      · have hne : taPow (m + 1) ++ tbPow (k - m - 1) ≠ tbPow (i + 1) ++ taPow (k - i - 1) := by
          intro heq
          have hget := congrArg List.head? heq
          simp only [taPow_succ, tbPow_succ, List.cons_append, List.head?_cons,
            Option.some.injEq] at hget
          exact ta_ne_tb hget
        have hsub := hother (taPow (m + 1) ++ tbPow (k - m - 1)) (by simp; omega) hne
        have hw' : w₁ ++ [ta, ta, tb, tb] ++ w₂ =
            (p ++ [tb, tb]) ++ (q' ++ [ta, ta, tb, tb] ++ w₂) := by
          rw [← hpq]; simp [List.append_assoc]
        rw [hw'] at hsub
        have hlt_a : (p ++ [tb, tb]).count ta < m + 1 := by
          simp only [List.count_append, List.count_cons, List.count_nil, tb_ne_ta,
            beq_iff_eq, ite_false, hpa]
          omega
        have hres := sublist_append_of_replicate_append_sublist
          (x := ta) (r := m + 1) (u₂ := tbPow (k - m - 1)) hsub hlt_a
        have hcb := hres.count_le tb
        simp only [List.count_append, List.count_replicate, beq_iff_eq, beq_self_eq_true,
          ta_ne_tb, ite_true, ite_false, count_tb_tbPow, Nat.zero_add, List.count_cons,
          List.count_nil, hw₂_tb] at hcb
        simp only [List.count_cons, beq_self_eq_true, ite_true] at hqb
        omega

private lemma eq_altPow_middle_of_missing_tbPow_taPow {k i : ℕ} {w : List Bool}
    (hk : 2 ≤ k) (hi : i ≤ k - 2)
    (hw : isStrictlyBalanced w) (hlen : w.length = 2 * k)
    (hmiss : tbPow (i + 1) ++ taPow (k - i - 1) ∉ w.kSpectrum k)
    (hother : ∀ u : List Bool, u.length = k →
      u ≠ tbPow (i + 1) ++ taPow (k - i - 1) → u ∈ w.kSpectrum k) :
    w = altPow i ++ [ta, ta, tb, tb] ++ altPow (k - i - 2) := by
  have hmiss_sub : ¬ (tbPow (i + 1) ++ taPow (k - i - 1) <+ w) := fun h ↦
    hmiss (List.mem_kSpectrum_iff.mpr ⟨h, by simp; omega⟩)
  have hnext_ne : tbPow (i + 2) ++ taPow (k - i - 2) ≠ tbPow (i + 1) ++ taPow (k - i - 1) := by
    intro heq
    have := (tbPow_append_taPow_inj heq).1
    omega
  have hnext_sub : tbPow (i + 2) ++ taPow (k - i - 2) <+ w :=
    List.sublist_of_mem_kSpectrum (hother _ (by simp; omega) hnext_ne)
  obtain ⟨p₁, w₂, hw_split1, hp₁_a, hp₁_b, hw₂_a, hw₂_b⟩ :=
    split_tb_tb_of_missing_tbPow_taPow hk hi hw hlen hmiss_sub hnext_sub
  let i' := k - i - 2
  let w' := (flipWord w).reverse
  have hi' : i' ≤ k - 2 := by omega
  have hw' : isStrictlyBalanced w' := by simpa [w'] using hw
  have hlen' : w'.length = 2 * k := by simp [w', hlen]
  have hmem_w' : ∀ v : List Bool, v ∈ w'.kSpectrum k ↔ (flipWord v).reverse ∈ w.kSpectrum k := by
    intro v
    rw [List.mem_kSpectrum_iff, List.mem_kSpectrum_iff]
    constructor
    · rintro ⟨hsub, hvl⟩
      have hsub' : (flipWord v).reverse <+ w := by
        have h1 := (sublist_flipWord_iff.mpr hsub).reverse
        simpa [w', flipWord_reverse] using h1
      exact ⟨hsub', by simpa using hvl⟩
    · rintro ⟨hsub, hvl⟩
      have hsub' : v <+ w' := by
        have h1 := sublist_flipWord_iff.mpr hsub.reverse
        simpa [w', flipWord_reverse] using h1
      exact ⟨hsub', by simpa using hvl⟩
  have hinv_u : (flipWord (tbPow (i' + 1) ++ taPow (k - i' - 1))).reverse =
      tbPow (i + 1) ++ taPow (k - i - 1) := by
    simp only [flipWord_append, flipWord_tbPow, flipWord_taPow, List.reverse_append,
      reverse_taPow, reverse_tbPow]
    rw [show k - i' - 1 = i + 1 by omega, show i' + 1 = k - i - 1 by omega]
  have hmiss' : ¬ (tbPow (i' + 1) ++ taPow (k - i' - 1) <+ w') := by
    intro hsub
    have hmem : tbPow (i' + 1) ++ taPow (k - i' - 1) ∈ w'.kSpectrum k :=
      List.mem_kSpectrum_iff.mpr ⟨hsub, by simp [i']; omega⟩
    rw [hmem_w', hinv_u] at hmem
    exact hmiss hmem
  have hother' : ∀ u : List Bool, u.length = k →
      u ≠ tbPow (i' + 1) ++ taPow (k - i' - 1) → u ∈ w'.kSpectrum k := by
    intro u hul hune
    rw [hmem_w']
    refine hother _ (by simpa using hul) ?_
    intro heq
    apply hune
    rw [← hinv_u] at heq
    have h1 := congrArg (fun l ↦ (flipWord l).reverse) heq
    simpa [flipWord_reverse] using h1
  have hnext'_ne : tbPow (i' + 2) ++ taPow (k - i' - 2) ≠
      tbPow (i' + 1) ++ taPow (k - i' - 1) := by
    intro heq
    have := (tbPow_append_taPow_inj heq).1
    omega
  have hnext'_sub : tbPow (i' + 2) ++ taPow (k - i' - 2) <+ w' :=
    List.sublist_of_mem_kSpectrum (hother' _ (by simp [i']; omega) hnext'_ne)
  obtain ⟨p₁', q₁', hw'_split, hp₁'_a, hp₁'_b, hq₁'_a, hq₁'_b⟩ :=
    split_tb_tb_of_missing_tbPow_taPow hk hi' hw' hlen' hmiss' hnext'_sub
  let w₁ := (flipWord q₁').reverse
  let r₂ := (flipWord p₁').reverse
  have hw_split2 : w = w₁ ++ [ta, ta] ++ r₂ := by
    have h1 := congrArg (fun l ↦ (flipWord l).reverse) hw'_split
    simpa [w', w₁, r₂, flipWord_reverse, not_ta, not_tb, List.append_assoc] using h1
  have hw₁_a : w₁.count ta = i := by simp [w₁, hq₁'_b, i']; omega
  have hw₁_b : w₁.count tb = i := by simp [w₁, hq₁'_a, i']; omega
  have hw₁_len : w₁.length = 2 * i := by
    have := count_ta_add_count_tb w₁
    omega
  have hp₁_len : p₁.length = 2 * i + 2 := by
    have := count_ta_add_count_tb p₁
    omega
  have hp₁_eq : p₁ = w₁ ++ [ta, ta] := by
    have hcat : p₁ ++ ([tb, tb] ++ w₂) = (w₁ ++ [ta, ta]) ++ r₂ := by
      simpa [List.append_assoc] using hw_split1.symm.trans hw_split2
    exact (List.append_inj hcat (by simp [hp₁_len, hw₁_len])).1
  have hw_mid : w = w₁ ++ [ta, ta, tb, tb] ++ w₂ := by
    rw [hw_split1, hp₁_eq]
    simp [List.append_assoc]
  have hw₂_len : w₂.length = 2 * (k - i - 2) := by
    have := count_ta_add_count_tb w₂
    omega
  have hw₁_eq : w₁ = altPow i := by
    refine prefix_eq_altPow_of_middle_missing hk hi hw₁_len hw₁_a hw₁_b hw₂_a hw₂_b ?_
    intro u hul hune
    rw [← hw_mid]
    exact List.sublist_of_mem_kSpectrum (hother u hul hune)
  have hw₂_eq : w₂ = altPow (k - i - 2) := by
    let w₁' := (flipWord w₂).reverse
    let w₂' := (flipWord w₁).reverse
    have hw₁'_len : w₁'.length = 2 * i' := by simp [w₁', hw₂_len, i']
    have hw₁'_a : w₁'.count ta = i' := by simp [w₁', hw₂_b, i']
    have hw₁'_b : w₁'.count tb = i' := by simp [w₁', hw₂_a, i']
    have hw₂'_a : w₂'.count ta = k - i' - 2 := by simp [w₂', hw₁_b, i']; omega
    have hw₂'_b : w₂'.count tb = k - i' - 2 := by simp [w₂', hw₁_a, i']; omega
    have hw'_mid : w' = w₁' ++ [ta, ta, tb, tb] ++ w₂' := by
      have h1 := congrArg (fun l ↦ (flipWord l).reverse) hw_mid
      simpa [w', w₁', w₂', flipWord_reverse, not_ta, not_tb, List.append_assoc] using h1
    have hw₁'_eq : w₁' = altPow i' := by
      refine prefix_eq_altPow_of_middle_missing hk hi' hw₁'_len hw₁'_a hw₁'_b hw₂'_a hw₂'_b ?_
      intro u hul hune
      rw [← hw'_mid]
      exact List.sublist_of_mem_kSpectrum (hother' u hul hune)
    have h2 := congrArg (fun l ↦ (flipWord l).reverse) hw₁'_eq
    rw [reverse_flipWord_altPow] at h2
    simpa [w₁', flipWord_reverse, i'] using h2
  rw [hw_mid, hw₁_eq, hw₂_eq]

/-- Characterization of strictly balanced words of length $2k$ ($k \ge 3$) whose $k$-spectrum has
cardinality $2^k - 1$: they are precisely the words equivalent under reversal and renaming to
$(\mathtt{a}\mathtt{b})^i \mathtt{a}^2 \mathtt{b}^2 (\mathtt{a}\mathtt{b})^{k-i-2}$ for some
$0 \le i \le k - 2$. -/
theorem card_kSpectrum_eq_two_pow_sub_one_iff {k : ℕ} {w : List Bool}
    (hk : 3 ≤ k) (hw : isStrictlyBalanced w) (hlen : w.length = 2 * k) :
    (w.kSpectrum k).card = 2 ^ k - 1 ↔
      ∃ i ≤ k - 2, EquivUpToRevFlip (altPow i ++ [ta, ta, tb, tb] ++ altPow (k - i - 2)) w := by
  constructor
  · intro hcard
    let univK : Finset (List Bool) := Finset.univ.image (List.ofFn : (Fin k → Bool) → List Bool)
    have hsub : w.kSpectrum k ⊆ univK := by
      intro v hv
      exact mem_univWords_iff.mpr (List.length_of_mem_kSpectrum hv)
    have hssub : w.kSpectrum k ⊂ univK :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ by
        have h1 : 2 ^ k - 1 = 2 ^ k := by
          rw [← hcard, heq, card_univWords]
        have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        omega⟩
    obtain ⟨u, hu_univ, hu_not⟩ := Finset.exists_of_ssubset hssub
    have hu_len : u.length = k := mem_univWords_iff.mp hu_univ
    have hex_twoBlock : ∃ j, 1 ≤ j ∧ j ≤ k - 1 ∧
        (u = tbPow j ++ taPow (k - j) ∨ u = taPow j ++ tbPow (k - j)) := by
      by_contra hno
      push Not at hno
      have hlt := card_kSpectrum_lt_two_pow_sub_one hw hlen hu_len hu_not fun j hj₁ hj₂ ↦
        hno j hj₁ hj₂
      omega
    have hcard_erase : (univK.erase u).card = 2 ^ k - 1 := by
      rw [Finset.card_erase_of_mem hu_univ, card_univWords]
    have hsub_erase : w.kSpectrum k ⊆ univK.erase u := by
      intro v hv
      refine Finset.mem_erase.mpr ⟨?_, hsub hv⟩
      rintro rfl
      exact hu_not hv
    have heq_erase : w.kSpectrum k = univK.erase u :=
      Finset.eq_of_subset_of_card_le hsub_erase (by rw [hcard_erase, hcard])
    have hall_other : ∀ v : List Bool, v.length = k → v ≠ u → v ∈ w.kSpectrum k := by
      intro v hvl hvne
      rw [heq_erase, Finset.mem_erase, mem_univWords_iff]
      exact ⟨hvne, hvl⟩
    obtain ⟨j, hj₁, hj₂, hform⟩ := hex_twoBlock
    let i := j - 1
    have hi : i ≤ k - 2 := by omega
    have hj_eq : j = i + 1 := by omega
    have hkj_eq : k - j = k - i - 1 := by omega
    rw [hkj_eq, hj_eq] at hform
    refine ⟨i, hi, ?_⟩
    rcases hform with rfl | rfl
    · have hw_eq := eq_altPow_middle_of_missing_tbPow_taPow (by omega) hi hw hlen hu_not
        hall_other
      rw [hw_eq]
      exact equivUpToRevFlip_refl _
    · have hw_flip : isStrictlyBalanced (flipWord w) := (isStrictlyBalanced_flipWord w).mpr hw
      have hlen_flip : (flipWord w).length = 2 * k := by simp [hlen]
      have hmiss_flip : tbPow (i + 1) ++ taPow (k - i - 1) ∉ (flipWord w).kSpectrum k := by
        rw [kSpectrum_flipWord, Finset.mem_image]
        rintro ⟨v, hv, hfv⟩
        have hv_eq : v = taPow (i + 1) ++ tbPow (k - i - 1) := by
          have := congrArg flipWord hfv
          simpa using this
        subst hv_eq
        exact hu_not hv
      have hother_flip : ∀ v : List Bool, v.length = k →
          v ≠ tbPow (i + 1) ++ taPow (k - i - 1) → v ∈ (flipWord w).kSpectrum k := by
        intro v hvl hvne
        rw [kSpectrum_flipWord, Finset.mem_image]
        refine ⟨flipWord v, hall_other (flipWord v) (by simpa using hvl) ?_,
          flipWord_flipWord v⟩
        intro heq
        apply hvne
        have := congrArg flipWord heq
        simpa using this
      have hw_eq := eq_altPow_middle_of_missing_tbPow_taPow (by omega) hi hw_flip hlen_flip
        hmiss_flip hother_flip
      refine Or.inr (Or.inr (Or.inl ?_))
      have := congrArg flipWord hw_eq
      simpa using this
  · rintro ⟨i, hi, hequiv⟩
    rw [← card_kSpectrum_eq_of_equivUpToRevFlip hequiv k]
    exact (kSpectrum_almostFull_word (by omega) hi).2

/-- Specialization to $k = 3$: a strictly balanced word $w$ of length $6$ has a $3$-spectrum of
cardinality $7$ if and only if it is equivalent under reversal and renaming to
$\mathtt{a}^2\mathtt{b}^2\mathtt{a}\mathtt{b}$ or
$\mathtt{a}\mathtt{b}\mathtt{a}^2\mathtt{b}^2$. -/
theorem card_kSpectrum_three_eq_seven_iff {w : List Bool}
    (hw : isStrictlyBalanced w) (hlen : w.length = 6) :
    (w.kSpectrum 3).card = 7 ↔
      EquivUpToRevFlip [ta, ta, tb, tb, ta, tb] w ∨
        EquivUpToRevFlip [ta, tb, ta, ta, tb, tb] w := by
  rw [show (7 : ℕ) = 2 ^ 3 - 1 by decide,
    card_kSpectrum_eq_two_pow_sub_one_iff (by omega) hw (by omega)]
  constructor
  · rintro ⟨i, hi, heq⟩
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact Or.inl (by simpa [altPow_zero, altPow_succ] using heq)
    · exact Or.inr (by simpa [altPow_zero, altPow_succ] using heq)
  · rintro (heq | heq)
    · exact ⟨0, by omega, by simpa [altPow_zero, altPow_succ] using heq⟩
    · exact ⟨1, by omega, by simpa [altPow_zero, altPow_succ] using heq⟩

end AlmostFull

end Papers.arxiv_1904_09125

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
# Reconstruction of Weakly-$0$-Balanced Binary Words from $k$-Spectra

This module formalizes Section 5 (`reconstruct.tex:1-170`) of `arXiv:1904.09125v2`, covering
Dress--Erdős reconstruction from $(k + 1)$-spectra, the direct reconstruction algorithm for
weakly-$0$-balanced words of length $2k$ ($\Sigma_{\mathrm{wzb}}^{2k}$, represented by
`isStrictlyBalanced`), the weakly-$0$-balanced reconstruction conjecture, the reconstruction
theorem for weakly-$0$-balanced words with at most two $\mathtt{b}$-blocks, and the
symmetric-difference example on $4$-spectra. All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1904_09125.prop_erdos_counterexample_short`,
  `Papers.arxiv_1904_09125.prop_erdos_counterexample_diff_len`: literal counterexamples to
  Proposition 23 when words have length at most $k$ or unequal lengths.
- `Papers.arxiv_1904_09125.prop_erdos_strictlyBalanced`: direct proof via
  $\mathtt{a}^i\mathtt{b}\mathtt{a}^{k-i}$ and $\mathtt{b}^i\mathtt{a}\mathtt{b}^{k-i}$ queries
  for weakly-$0$-balanced words of length $2k$.
- `Papers.arxiv_1904_09125.prop_erdos_dress_erdos`: repaired general Dress--Erdős theorem for
  equal-length words satisfying $k + 1 \le |w| \le 2k$.
- `Papers.arxiv_1904_09125.strictlyBalancedSpectrum`,
  `Papers.arxiv_1904_09125.balancedReconstructionConjecture`: the weakly-$0$-balanced $k$-spectrum
  and Conjecture 24.
- `Papers.arxiv_1904_09125.twoBBlockWord`, `Papers.arxiv_1904_09125.propjoel_odd`,
  `Papers.arxiv_1904_09125.propjoel_even`, `Papers.arxiv_1904_09125.propjoel`: unique
  reconstruction of weakly-$0$-balanced words in
  $\mathtt{a}^*\mathtt{b}^*\mathtt{a}^*\mathtt{b}^*\mathtt{a}^*$ (Proposition 25).
- `Papers.arxiv_1904_09125.reconstruct_symmDiff_counterexample`,
  `Papers.arxiv_1904_09125.reconstruct_symmDiff_example`: refutation of the literal second
  pair and verification of the repaired symmetric-difference example.

## Source correspondence

Corresponds to `reconstruct.tex:1-170` of `arXiv:1904.09125v2`:
- `reconstruct.tex:14-41` (Proposition 23):
  `prop_erdos_counterexample_short`, `prop_erdos_counterexample_diff_len`,
  `prop_erdos_strictlyBalanced`, `prop_erdos_dress_erdos`
- `reconstruct.tex:62-68` (Conjecture 24):
  `strictlyBalancedSpectrum`, `balancedReconstructionConjecture`
- `reconstruct.tex:77-148` (Proposition 25):
  `twoBBlockWord`, `propjoel_odd`, `propjoel_even`, `propjoel`
- `reconstruct.tex:160-169`: `reconstruct_symmDiff_counterexample`, `reconstruct_symmDiff_example`.

## Formalization notes

1. Proposition 23 (`reconstruct.tex:14-18`) states
   $\mathrm{ScatFact}_{k+1}(w) = \mathrm{ScatFact}_{k+1}(w') \implies w = w'$ for all
   $w, w' \in \Sigma^{\le 2k}$, omitting both the lower length bound $k + 1 \le |w|$
   (`prop_erdos_counterexample_short`) and the equal-length hypothesis $|w| = |w'|$
   (`prop_erdos_counterexample_diff_len`). Adding both hypotheses yields the valid Dress--Erdős
   statement (`prop_erdos_dress_erdos`). Its proof text (`reconstruct.tex:22-37`) also writes
   $\mathrm{ScatFact}_k$ instead of $\mathrm{ScatFact}_{k+1}$ for length-$(k+1)$ queries.
2. In the proof of Proposition 25 (`reconstruct.tex:124-137`), the claim that at
   least one of $m_1, m_2$ is strictly less than $(k - 1)/2$ fails when $\ell = 1$ and
   $i = k - i - \ell = (k - 1)/2$, though $(m_1, m_2)$ still uniquely determines $i$; the prose
   also writes $j = m_1$ for $i = m_1$ and $j - k$ for $k - j$. The proposition statement itself
   holds unconditionally (`propjoel`).
3. In the symmetric-difference example (`reconstruct.tex:160-169`), for
   $w = (\mathtt{ab})^3$, $w' = (\mathtt{ba})^3$, and $w'' = (\mathtt{ab})^2\mathtt{ba}$, the
   symmetric difference of the weakly-$0$-balanced $4$-spectra of $w'$ and $w''$ is
   $\{\mathtt{a}^2\mathtt{b}^2, \mathtt{b}^2\mathtt{a}^2, \mathtt{ba}^2\mathtt{b}\}$ rather than
   $\{\mathtt{ba}^2\mathtt{b}\}$ (`reconstruct_symmDiff_counterexample`); the singleton
   $\{\mathtt{ba}^2\mathtt{b}\}$ is obtained for $w$ and $w''$ (`reconstruct_symmDiff_example`).
-/

public section

namespace Papers.arxiv_1904_09125

open scoped List

section DressErdos

/-- Literal counterexample to the Dress--Erdős statement without the lower length bound:
for `k = 2`, `[ta]` and `[tb]` have length `≤ 2 * 2` and equal empty `3`-spectra, yet differ. -/
theorem prop_erdos_counterexample_short :
    ([ta] : List Bool).length ≤ 2 * 2 ∧ ([tb] : List Bool).length ≤ 2 * 2 ∧
      ([ta] : List Bool).kSpectrum (2 + 1) = ([tb] : List Bool).kSpectrum (2 + 1) ∧
      ([ta] : List Bool) ≠ [tb] := by
  decide

/-- Literal counterexample to the Dress--Erdős statement without equal lengths:
for `k = 2`, `taPow 3` and `taPow 4` have lengths `≤ 2 * 2` and identical nonempty `3`-spectra
`{taPow 3}`, yet differ. -/
theorem prop_erdos_counterexample_diff_len :
    (taPow 3).length ≤ 2 * 2 ∧ (taPow 4).length ≤ 2 * 2 ∧
      (taPow 3).kSpectrum 3 = (taPow 4).kSpectrum 3 ∧ taPow 3 ≠ taPow 4 := by
  decide

private lemma eq_taPow_of_count_tb_zero {w : List Bool} (h : w.count tb = 0) :
    w = taPow w.length := by
  rw [taPow_def, List.eq_replicate_iff]
  refine ⟨rfl, fun x hx ↦ ?_⟩
  rcases eq_ta_or_tb x with rfl | rfl
  · rfl
  · have hpos : 0 < w.count tb := List.count_pos_iff.mpr hx
    omega

private lemma eq_tbPow_of_count_ta_zero {w : List Bool} (h : w.count ta = 0) :
    w = tbPow w.length := by
  rw [tbPow_def, List.eq_replicate_iff]
  refine ⟨rfl, fun x hx ↦ ?_⟩
  rcases eq_ta_or_tb x with rfl | rfl
  · have hpos : 0 < w.count ta := List.count_pos_iff.mpr hx
    omega
  · rfl

private lemma sublist_taPow_tb_taPow_iff {pref rest : List Bool} {x : Bool} {k : ℕ}
    (hpref : pref = [] ∨ ∃ p₀, pref = p₀ ++ [ta])
    (htot : (pref ++ x :: rest).count ta = k) (hlt : pref.count ta < k) :
    taPow (pref.count ta) ++ [tb] ++ taPow (k - pref.count ta) <+ pref ++ x :: rest ↔
      x = tb := by
  set p := pref.count ta
  constructor
  · intro hsub
    by_contra hx
    have hx_ta : x = ta := by rcases eq_ta_or_tb x with rfl | rfl <;> tauto
    subst hx_ta
    rw [List.sublist_append_iff] at hsub
    obtain ⟨u₁, u₂, hu, hu₁, hu₂⟩ := hsub
    have hu₁_ta : u₁.count ta ≤ p := hu₁.count_le ta
    have hrest_ta : rest.count ta = k - p - 1 := by
      simp only [List.count_append, List.count_cons_self] at htot
      omega
    have hu₂_ta : u₂.count ta ≤ k - p := by
      have hc := hu₂.count_le ta
      simp only [List.count_cons_self] at hc
      omega
    have hsum_ta : u₁.count ta + u₂.count ta = k := by
      have hc := (congrArg (List.count ta) hu).symm
      simp only [List.count_append, count_ta_taPow, List.count_singleton,
        beq_iff_eq, tb_ne_ta, ite_false, Nat.add_zero] at hc
      omega
    have hu₁_eq_ta : u₁.count ta = p := by omega
    have hu₂_eq_ta : u₂.count ta = k - p := by omega
    have hsum_tb : u₁.count tb + u₂.count tb = 1 := by
      have hc := (congrArg (List.count tb) hu).symm
      simp only [List.count_append, count_tb_taPow, List.count_singleton_self,
        Nat.zero_add, Nat.add_zero] at hc
      exact hc
    by_cases htb1 : u₁.count tb = 0
    · have hu₁_rep : u₁ = taPow p := by
        have hlen1 : u₁.length = p := by
          have := count_ta_add_count_tb u₁
          omega
        rw [← hlen1]
        exact eq_taPow_of_count_tb_zero htb1
      rw [hu₁_rep, List.append_assoc] at hu
      have hu₂_eq : u₂ = [tb] ++ taPow (k - p) := (List.append_cancel_left hu).symm
      rw [hu₂_eq] at hu₂
      simp only [List.singleton_append] at hu₂
      cases hu₂ with
      | cons _ hsub' =>
        have hsub_tail : taPow (k - p) <+ rest :=
          (List.sublist_cons_self tb _).trans hsub'
        have hle := taPow_sublist_iff.mp hsub_tail
        omega
    · have htb2_zero : u₂.count tb = 0 := by omega
      have hu₂_rep : u₂ = taPow (k - p) := by
        have hlen2 : u₂.length = k - p := by
          have := count_ta_add_count_tb u₂
          omega
        rw [← hlen2]
        exact eq_taPow_of_count_tb_zero htb2_zero
      rw [hu₂_rep] at hu
      have hu₁_eq : u₁ = taPow p ++ [tb] := (List.append_cancel_right hu).symm
      rw [hu₁_eq] at hu₁
      rcases hpref with rfl | ⟨p₀, rfl⟩
      · have hc := hu₁.count_le tb
        simp at hc
      · rw [List.sublist_append_iff] at hu₁
        obtain ⟨a₁, a₂, ha, ha₁, ha₂⟩ := hu₁
        rcases List.sublist_singleton.mp ha₂ with rfl | rfl
        · simp only [List.append_nil] at ha
          have hc := ha₁.count_le ta
          have hca : a₁.count ta = p := by
            have hc' := (congrArg (List.count ta) ha).symm
            simp only [List.count_append, count_ta_taPow, List.count_singleton,
              beq_iff_eq, tb_ne_ta, ite_false, Nat.add_zero] at hc'
            exact hc'
          have hp_eq : p = p₀.count ta + 1 := by
            simp only [p, List.count_append, List.count_singleton_self]
          omega
        · have hlast := congrArg List.getLast? ha
          rw [List.getLast?_append_of_ne_nil (taPow p) (List.cons_ne_nil _ _),
            List.getLast?_append_of_ne_nil a₁ (List.cons_ne_nil _ _),
            List.getLast?_singleton, List.getLast?_singleton, Option.some.injEq] at hlast
          exact tb_ne_ta hlast
  · rintro rfl
    have hrest_ta : rest.count ta = k - p := by
      simp only [List.count_append, List.count_cons_of_ne tb_ne_ta] at htot
      omega
    have h1 : taPow p <+ pref := taPow_sublist_iff.mpr le_rfl
    have h2 : [tb] ++ taPow (k - p) <+ tb :: rest := by
      simpa using (taPow_sublist_iff.mpr (by omega)).cons_cons tb
    simpa [List.append_assoc] using h1.append h2

private lemma sublist_tbPow_ta_tbPow_iff {pref rest : List Bool} {x : Bool} {k : ℕ}
    (hpref : pref = [] ∨ ∃ p₀, pref = p₀ ++ [tb])
    (htot : (pref ++ x :: rest).count tb = k) (hlt : pref.count tb < k) :
    tbPow (pref.count tb) ++ [ta] ++ tbPow (k - pref.count tb) <+ pref ++ x :: rest ↔
      x = ta := by
  have hpref' : flipWord pref = [] ∨ ∃ p₀', flipWord pref = p₀' ++ [ta] := by
    rcases hpref with rfl | ⟨p₀, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨flipWord p₀, by simp⟩
  have htot' : (flipWord pref ++ (!x) :: flipWord rest).count ta = k := by
    have h1 : flipWord pref ++ (!x) :: flipWord rest = flipWord (pref ++ x :: rest) := by
      simp
    rw [h1, count_ta_flipWord]
    exact htot
  have hlt' : (flipWord pref).count ta < k := by
    simpa [count_ta_flipWord] using hlt
  have hiff := sublist_taPow_tb_taPow_iff hpref' htot' hlt'
  have hsub_iff :
      tbPow (pref.count tb) ++ [ta] ++ tbPow (k - pref.count tb) <+ pref ++ x :: rest ↔
        taPow ((flipWord pref).count ta) ++ [tb] ++ taPow (k - (flipWord pref).count ta) <+
          flipWord pref ++ (!x) :: flipWord rest := by
    rw [← sublist_flipWord_iff]
    simp
  rw [hsub_iff, hiff]
  cases x <;> decide

/-- Direct reconstruction proof for strictly balanced words of length `2 * k` via
`taPow i ++ [tb] ++ taPow (k - i)` and `tbPow i ++ [ta] ++ tbPow (k - i)` queries. -/
theorem prop_erdos_strictlyBalanced {k : ℕ} {w w' : List Bool}
    (hw : isStrictlyBalanced w) (hw' : isStrictlyBalanced w')
    (hlen : w.length = 2 * k) (hlen' : w'.length = 2 * k)
    (hspec : w.kSpectrum (k + 1) = w'.kSpectrum (k + 1)) :
    w = w' := by
  obtain ⟨hwa, hwb⟩ := counts_of_isStrictlyBalanced_length hw hlen
  obtain ⟨hw'a, hw'b⟩ := counts_of_isStrictlyBalanced_length hw' hlen'
  have hquery_a : ∀ i ≤ k,
      taPow i ++ [tb] ++ taPow (k - i) <+ w ↔ taPow i ++ [tb] ++ taPow (k - i) <+ w' := by
    intro i hi
    have hlen_q : (taPow i ++ [tb] ++ taPow (k - i)).length = k + 1 := by
      simp; omega
    have hmem : taPow i ++ [tb] ++ taPow (k - i) ∈ w.kSpectrum (k + 1) ↔
        taPow i ++ [tb] ++ taPow (k - i) ∈ w'.kSpectrum (k + 1) := by
      rw [hspec]
    simp only [List.mem_kSpectrum_iff, hlen_q, and_true] at hmem
    exact hmem
  have hquery_b : ∀ i ≤ k,
      tbPow i ++ [ta] ++ tbPow (k - i) <+ w ↔ tbPow i ++ [ta] ++ tbPow (k - i) <+ w' := by
    intro i hi
    have hlen_q : (tbPow i ++ [ta] ++ tbPow (k - i)).length = k + 1 := by
      simp; omega
    have hmem : tbPow i ++ [ta] ++ tbPow (k - i) ∈ w.kSpectrum (k + 1) ↔
        tbPow i ++ [ta] ++ tbPow (k - i) ∈ w'.kSpectrum (k + 1) := by
      rw [hspec]
    simp only [List.mem_kSpectrum_iff, hlen_q, and_true] at hmem
    exact hmem
  have hrec : ∀ n (pref rw rw' : List Bool), rw.length = n → rw'.length = n →
      w = pref ++ rw → w' = pref ++ rw' → rw = rw' := by
    intro n
    induction n with
    | zero =>
      intro pref rw rw' hrw hrw' _ _
      rw [List.length_eq_zero_iff.mp hrw, List.length_eq_zero_iff.mp hrw']
    | succ n ih =>
      intro pref rw rw' hrw hrw' hw_eq hw'_eq
      cases rw with
      | nil => simp at hrw
      | cons x r₁ =>
        cases rw' with
        | nil => simp at hrw'
        | cons y r₂ =>
          have hr₁ : r₁.length = n := by simpa using hrw
          have hr₂ : r₂.length = n := by simpa using hrw'
          by_cases hpa : pref.count ta = k
          · have h1 : (x :: r₁).count ta = 0 := by
              have := congrArg (List.count ta) hw_eq
              simp only [List.count_append] at this
              omega
            have h2 : (y :: r₂).count ta = 0 := by
              have := congrArg (List.count ta) hw'_eq
              simp only [List.count_append] at this
              omega
            rw [eq_tbPow_of_count_ta_zero h1, eq_tbPow_of_count_ta_zero h2, hrw, hrw']
          · by_cases hpb : pref.count tb = k
            · have h1 : (x :: r₁).count tb = 0 := by
                have := congrArg (List.count tb) hw_eq
                simp only [List.count_append] at this
                omega
              have h2 : (y :: r₂).count tb = 0 := by
                have := congrArg (List.count tb) hw'_eq
                simp only [List.count_append] at this
                omega
              rw [eq_taPow_of_count_tb_zero h1, eq_taPow_of_count_tb_zero h2, hrw, hrw']
            · have hpa_lt : pref.count ta < k := by
                have hc := (hw_eq ▸ List.sublist_append_left pref (x :: r₁)).count_le ta
                omega
              have hpb_lt : pref.count tb < k := by
                have hc := (hw_eq ▸ List.sublist_append_left pref (x :: r₁)).count_le tb
                omega
              have hxy : x = y := by
                rcases List.eq_nil_or_concat pref with rfl | ⟨p₀, z, hpref⟩
                · have h1 := sublist_taPow_tb_taPow_iff (pref := []) (rest := r₁) (x := x)
                    (Or.inl rfl) (hw_eq ▸ hwa) hpa_lt
                  have h2 := sublist_taPow_tb_taPow_iff (pref := []) (rest := r₂) (x := y)
                    (Or.inl rfl) (hw'_eq ▸ hw'a) hpa_lt
                  have hq := hquery_a ([].count ta) (Nat.le_of_lt hpa_lt)
                  rw [hw_eq, hw'_eq, h1, h2] at hq
                  cases x <;> cases y <;> first | rfl | exact absurd hq (by decide)
                · rw [List.concat_eq_append] at hpref
                  subst hpref
                  rcases eq_ta_or_tb z with rfl | rfl
                  · have h1 := sublist_taPow_tb_taPow_iff (pref := p₀ ++ [ta]) (rest := r₁)
                      (x := x) (Or.inr ⟨p₀, rfl⟩) (hw_eq ▸ hwa) hpa_lt
                    have h2 := sublist_taPow_tb_taPow_iff (pref := p₀ ++ [ta]) (rest := r₂)
                      (x := y) (Or.inr ⟨p₀, rfl⟩) (hw'_eq ▸ hw'a) hpa_lt
                    have hq := hquery_a ((p₀ ++ [ta]).count ta) (Nat.le_of_lt hpa_lt)
                    rw [hw_eq, hw'_eq, h1, h2] at hq
                    cases x <;> cases y <;> first | rfl | exact absurd hq (by decide)
                  · have h1 := sublist_tbPow_ta_tbPow_iff (pref := p₀ ++ [tb]) (rest := r₁)
                      (x := x) (Or.inr ⟨p₀, rfl⟩) (hw_eq ▸ hwb) hpb_lt
                    have h2 := sublist_tbPow_ta_tbPow_iff (pref := p₀ ++ [tb]) (rest := r₂)
                      (x := y) (Or.inr ⟨p₀, rfl⟩) (hw'_eq ▸ hw'b) hpb_lt
                    have hq := hquery_b ((p₀ ++ [tb]).count tb) (Nat.le_of_lt hpb_lt)
                    rw [hw_eq, hw'_eq, h1, h2] at hq
                    cases x <;> cases y <;> first | rfl | exact absurd hq (by decide)
              subst y
              have htail := ih (pref ++ [x]) r₁ r₂ hr₁ hr₂
                (by simpa [List.append_assoc] using hw_eq)
                (by simpa [List.append_assoc] using hw'_eq)
              exact congrArg (x :: ·) htail
  exact hrec (2 * k) [] w w' hlen hlen' rfl rfl

/-- Repaired Dress--Erdős reconstruction theorem for binary words of equal length `n`
satisfying `k + 1 ≤ n ≤ 2 * k`. -/
theorem prop_erdos_dress_erdos {k : ℕ} {w w' : List Bool}
    (hlen : w.length = w'.length) (hk : k + 1 ≤ w.length) (hupper : w.length ≤ 2 * k)
    (hspec : w.kSpectrum (k + 1) = w'.kSpectrum (k + 1)) :
    w = w' :=
  List.eq_of_succ_kSpectrum_eq_of_length_le hlen hk hupper hspec

end DressErdos

section BalancedConjecture

/-- The weakly-$0$-balanced $k$-spectrum of a binary word `w`:
$\mathrm{ScatFact}_k(w) \cap \Sigma_{\mathrm{wzb}}^k$. -/
@[expose] def strictlyBalancedSpectrum (w : List Bool) (k : ℕ) : Finset (List Bool) :=
  (w.kSpectrum k).filter isStrictlyBalanced

/-- Definitional unfolding of `strictlyBalancedSpectrum`. -/
lemma strictlyBalancedSpectrum_def (w : List Bool) (k : ℕ) :
    strictlyBalancedSpectrum w k = (w.kSpectrum k).filter isStrictlyBalanced :=
  rfl

/-- Membership characterization for `strictlyBalancedSpectrum`. -/
@[simp, grind =]
lemma mem_strictlyBalancedSpectrum_iff {u w : List Bool} {k : ℕ} :
    u ∈ strictlyBalancedSpectrum w k ↔ u <+ w ∧ u.length = k ∧ isStrictlyBalanced u := by
  simp [strictlyBalancedSpectrum_def, and_assoc]

/-- The strictly balanced word reconstruction conjecture: every strictly balanced word `w` of
length `2 * k` (`1 ≤ k`) is uniquely determined by `strictlyBalancedSpectrum w k'`, where
`k' = k + 1` for odd `k` and `k' = k + 2` for even `k`. -/
@[expose] def balancedReconstructionConjecture : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ w w' : List Bool,
    isStrictlyBalanced w → isStrictlyBalanced w' →
    w.length = 2 * k → w'.length = 2 * k →
    let k' := if Odd k then k + 1 else k + 2
    strictlyBalancedSpectrum w k' = strictlyBalancedSpectrum w' k' → w = w'

/-- Definitional unfolding of `balancedReconstructionConjecture`. -/
lemma balancedReconstructionConjecture_def :
    balancedReconstructionConjecture =
      (∀ k : ℕ, 1 ≤ k → ∀ w w' : List Bool,
        isStrictlyBalanced w → isStrictlyBalanced w' →
        w.length = 2 * k → w'.length = 2 * k →
        let k' := if Odd k then k + 1 else k + 2
        strictlyBalancedSpectrum w k' = strictlyBalancedSpectrum w' k' → w = w') :=
  rfl

end BalancedConjecture

section TwoBBlockWords

/-- The binary word $\mathtt{a}^i \mathtt{b}^j \mathtt{a}^\ell \mathtt{b}^{k-j}
\mathtt{a}^{k-i-\ell}$ with at most two $\mathtt{b}$-blocks. -/
@[expose] def twoBBlockWord (i j l k : ℕ) : List Bool :=
  taPow i ++ tbPow j ++ taPow l ++ tbPow (k - j) ++ taPow (k - i - l)

/-- Definitional unfolding of `twoBBlockWord`. -/
lemma twoBBlockWord_def (i j l k : ℕ) :
    twoBBlockWord i j l k =
      taPow i ++ tbPow j ++ taPow l ++ tbPow (k - j) ++ taPow (k - i - l) :=
  rfl

/-- Number of $\mathtt{a}$ occurrences in `twoBBlockWord i j l k` when `i + l ≤ k`. -/
lemma count_ta_twoBBlockWord {i j l k : ℕ} (hil : i + l ≤ k) :
    (twoBBlockWord i j l k).count ta = k := by
  simp only [twoBBlockWord_def, List.count_append, count_ta_taPow, count_ta_tbPow]
  omega

/-- Number of $\mathtt{b}$ occurrences in `twoBBlockWord i j l k` when `j ≤ k`. -/
lemma count_tb_twoBBlockWord {i j l k : ℕ} (hj : j ≤ k) :
    (twoBBlockWord i j l k).count tb = k := by
  simp only [twoBBlockWord_def, List.count_append, count_tb_taPow, count_tb_tbPow]
  omega

/-- Length of `twoBBlockWord i j l k` when `i + l ≤ k` and `j ≤ k`. -/
lemma length_twoBBlockWord {i j l k : ℕ} (hil : i + l ≤ k) (hj : j ≤ k) :
    (twoBBlockWord i j l k).length = 2 * k := by
  simp only [twoBBlockWord_def, List.length_append, length_taPow, length_tbPow]
  omega

/-- Strict balance of `twoBBlockWord i j l k` when `i + l ≤ k` and `j ≤ k`. -/
lemma isStrictlyBalanced_twoBBlockWord {i j l k : ℕ} (hil : i + l ≤ k) (hj : j ≤ k) :
    isStrictlyBalanced (twoBBlockWord i j l k) := by
  rw [isStrictlyBalanced_def, count_ta_twoBBlockWord hil, count_tb_twoBBlockWord hj]

private lemma sublist_left_of_count_zero {c : Bool} {x y p q : List Bool}
    (hsub : x ++ c :: y <+ p ++ q) (hq : q.count c = 0) :
    x ++ [c] <+ p := by
  rw [List.sublist_append_iff] at hsub
  obtain ⟨u₁, u₂, hu, hu₁, hu₂⟩ := hsub
  have hu₂_c : u₂.count c = 0 := by
    have := hu₂.count_le c
    omega
  have hu₁_len : x.length + 1 ≤ u₁.length := by
    by_contra hlt
    have hle : u₁.length ≤ x.length := by omega
    have hu₁_pref : u₁ <+: x :=
      List.prefix_of_prefix_length_le ⟨u₂, hu.symm⟩ (List.prefix_append x (c :: y)) hle
    obtain ⟨z, hz⟩ := hu₁_pref
    have hz_eq : z ++ (c :: y) = u₂ := by
      have : u₁ ++ (z ++ (c :: y)) = u₁ ++ u₂ := by
        rw [← List.append_assoc, hz, hu]
      exact List.append_cancel_left this
    have hc_mem : c ∈ u₂ := by
      rw [← hz_eq]
      simp
    have hc_pos : 0 < u₂.count c := List.count_pos_iff.mpr hc_mem
    omega
  have hpref : x ++ [c] <+: u₁ := by
    have h1 : x ++ [c] <+: x ++ c :: y := ⟨y, by simp⟩
    have h2 : u₁ <+: x ++ c :: y := ⟨u₂, hu.symm⟩
    exact List.prefix_of_prefix_length_le h1 h2 (by simpa using hu₁_len)
  exact hpref.sublist.trans hu₁

private lemma sublist_right_of_count_zero {c : Bool} {x y p q : List Bool}
    (hsub : x ++ c :: y <+ p ++ q) (hp : p.count c = 0) :
    c :: y <+ q := by
  rw [List.sublist_append_iff] at hsub
  obtain ⟨u₁, u₂, hu, hu₁, hu₂⟩ := hsub
  have hu₁_c : u₁.count c = 0 := by
    have := hu₁.count_le c
    omega
  have hu₁_le : u₁.length ≤ x.length := by
    by_contra hgt
    have hlt : x.length + 1 ≤ u₁.length := by omega
    have hpref : x ++ [c] <+: u₁ :=
      List.prefix_of_prefix_length_le ⟨y, by simp⟩ ⟨u₂, hu.symm⟩ (by simpa using hlt)
    have hc_mem : c ∈ u₁ := hpref.subset (by simp)
    have hc_pos : 0 < u₁.count c := List.count_pos_iff.mpr hc_mem
    omega
  have hu₁_pref : u₁ <+: x :=
    List.prefix_of_prefix_length_le ⟨u₂, hu.symm⟩ (List.prefix_append x (c :: y)) hu₁_le
  obtain ⟨z, hz⟩ := hu₁_pref
  have hz_eq : z ++ (c :: y) = u₂ := by
    have : u₁ ++ (z ++ (c :: y)) = u₁ ++ u₂ := by
      rw [← List.append_assoc, hz, hu]
    exact List.append_cancel_left this
  have hsub_u2 : c :: y <+ u₂ := by
    rw [← hz_eq]
    exact List.sublist_append_right z (c :: y)
  exact hsub_u2.trans hu₂

private lemma sublist_tb_taPow_of_split {a b c : ℕ} {u₁ u₂ : List Bool}
    (h : taPow a ++ tbPow b ++ taPow c = u₁ ++ u₂) (htb : 1 ≤ u₂.count tb) :
    tb :: taPow c <+ u₂ := by
  have hdrop : u₂ = (taPow a ++ tbPow b ++ taPow c).drop u₁.length := by
    have hd := congrArg (List.drop u₁.length) h
    simpa [List.drop_left] using hd.symm
  rw [hdrop]
  by_cases hle1 : u₁.length ≤ a
  · rw [List.append_assoc, List.drop_append_of_le_length (by simpa using hle1)]
    have hb1 : 1 ≤ b := by
      have hc := (congrArg (List.count tb) h).symm
      simp only [List.count_append, count_tb_taPow, count_tb_tbPow] at hc
      omega
    obtain ⟨b₀, rfl⟩ : ∃ b₀, b = b₀ + 1 := ⟨b - 1, by omega⟩
    have h1 : tb :: taPow c <+ tbPow (b₀ + 1) ++ taPow c := by
      rw [tbPow_succ, List.cons_append]
      exact (List.sublist_append_right (tbPow b₀) (taPow c)).cons_cons tb
    exact h1.trans (List.sublist_append_right _ _)
  · have hlt : u₁.length < a + b := by
      by_contra hge
      have hab : (taPow a ++ tbPow b).length ≤ u₁.length := by simp; omega
      have hu₂_eq : (taPow a ++ tbPow b ++ taPow c).drop u₁.length =
          (taPow c).drop (u₁.length - (taPow a ++ tbPow b).length) := by
        rw [List.drop_append, List.drop_eq_nil_of_le hab, List.nil_append]
      have htb0 : ((taPow c).drop (u₁.length - (taPow a ++ tbPow b).length)).count tb = 0 := by
        rw [taPow_def c, List.drop_replicate, List.count_replicate]
        simp
      rw [hdrop, hu₂_eq] at htb
      omega
    have ha : (taPow a).length ≤ u₁.length := by simp; omega
    have hb : u₁.length - (taPow a).length ≤ (tbPow b).length := by simp; omega
    have hdrop1 : (taPow a ++ tbPow b ++ taPow c).drop u₁.length =
        tbPow (a + b - u₁.length) ++ taPow c := by
      rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le ha, List.nil_append,
        List.drop_append, Nat.sub_eq_zero_of_le hb, List.drop_zero, length_taPow, tbPow_def b,
        List.drop_replicate, tbPow_def]
      congr 2
      omega
    rw [hdrop1]
    obtain ⟨m₀, hm₀⟩ : ∃ m₀, a + b - u₁.length = m₀ + 1 := ⟨a + b - u₁.length - 1, by omega⟩
    rw [hm₀, tbPow_succ, List.cons_append]
    exact (List.sublist_append_right (tbPow m₀) (taPow c)).cons_cons tb

private lemma threeBlock_ta_tb_ta_sublist_iff {a₁ b a₂ i m i' : ℕ} (hb : 1 ≤ b) :
    taPow a₁ ++ tbPow b ++ taPow a₂ <+ taPow i ++ tbPow m ++ taPow i' ↔
      a₁ ≤ i ∧ b ≤ m ∧ a₂ ≤ i' := by
  constructor
  · intro hsub
    obtain ⟨b₀, rfl⟩ : ∃ b₀, b = b₀ + 1 := ⟨b - 1, by omega⟩
    have hstep1 : tbPow (b₀ + 1) ++ taPow a₂ <+ tbPow m ++ taPow i' := by
      have hsub' : taPow a₁ ++ tb :: (tbPow b₀ ++ taPow a₂) <+
          taPow i ++ (tbPow m ++ taPow i') := by
        simpa [tbPow_succ, List.append_assoc] using hsub
      simpa [tbPow_succ, List.append_assoc] using
        sublist_right_of_count_zero hsub' (count_tb_taPow i)
    have hbm : b₀ + 1 ≤ m := by
      have hc := hstep1.count_le tb
      simp only [List.count_append, count_tb_tbPow, count_tb_taPow, Nat.add_zero] at hc
      exact hc
    have ha2 : a₂ ≤ i' := by
      have hc := hstep1.count_le ta
      simp only [List.count_append, count_ta_tbPow, count_ta_taPow, Nat.zero_add] at hc
      exact hc
    have ha1 : a₁ ≤ i := by
      have hrev := hsub.reverse
      have hl : (taPow a₁ ++ tbPow (b₀ + 1) ++ taPow a₂).reverse =
          taPow a₂ ++ tbPow (b₀ + 1) ++ taPow a₁ := by
        simp only [List.reverse_append, reverse_taPow, reverse_tbPow, List.append_assoc]
      have hr : (taPow i ++ tbPow m ++ taPow i').reverse =
          taPow i' ++ tbPow m ++ taPow i := by
        simp only [List.reverse_append, reverse_taPow, reverse_tbPow, List.append_assoc]
      rw [hl, hr] at hrev
      have hsub' : taPow a₂ ++ tb :: (tbPow b₀ ++ taPow a₁) <+
          taPow i' ++ (tbPow m ++ taPow i) := by
        simpa [tbPow_succ, List.append_assoc] using hrev
      have hstep1' := sublist_right_of_count_zero hsub' (count_tb_taPow i')
      have hc := hstep1'.count_le ta
      simp only [List.count_cons_of_ne tb_ne_ta, List.count_append, count_ta_tbPow,
        count_ta_taPow, Nat.zero_add] at hc
      exact hc
    exact ⟨ha1, hbm, ha2⟩
  · rintro ⟨ha1, hbm, ha2⟩
    have h1 : taPow a₁ <+ taPow i := sublist_taPow_iff.mpr ⟨a₁, ha1, rfl⟩
    have h2 : tbPow b <+ tbPow m := sublist_tbPow_iff.mpr ⟨b, hbm, rfl⟩
    have h3 : taPow a₂ <+ taPow i' := sublist_taPow_iff.mpr ⟨a₂, ha2, rfl⟩
    exact (h1.append h2).append h3

private lemma fiveBlock_sublist_iff {a₁ b₁ a₂ b₂ a₃ i j l j' i' : ℕ}
    (hb₁ : 1 ≤ b₁) (ha₂ : 1 ≤ a₂) (hb₂ : 1 ≤ b₂) :
    taPow a₁ ++ tbPow b₁ ++ taPow a₂ ++ tbPow b₂ ++ taPow a₃ <+
      taPow i ++ tbPow j ++ taPow l ++ tbPow j' ++ taPow i' ↔
      a₁ ≤ i ∧ b₁ ≤ j ∧ a₂ ≤ l ∧ b₂ ≤ j' ∧ a₃ ≤ i' := by
  constructor
  · intro hsub
    obtain ⟨b₁', rfl⟩ : ∃ b₁', b₁ = b₁' + 1 := ⟨b₁ - 1, by omega⟩
    obtain ⟨a₂', rfl⟩ : ∃ a₂', a₂ = a₂' + 1 := ⟨a₂ - 1, by omega⟩
    obtain ⟨b₂', rfl⟩ : ∃ b₂', b₂ = b₂' + 1 := ⟨b₂ - 1, by omega⟩
    have h1 : tbPow (b₁' + 1) ++ taPow (a₂' + 1) ++ tbPow (b₂' + 1) ++ taPow a₃ <+
        tbPow j ++ taPow l ++ tbPow j' ++ taPow i' := by
      have hsub' :
          taPow a₁ ++ tb :: (tbPow b₁' ++ taPow (a₂' + 1) ++ tbPow (b₂' + 1) ++ taPow a₃) <+
            taPow i ++ (tbPow j ++ taPow l ++ tbPow j' ++ taPow i') := by
        simpa [tbPow_succ, List.append_assoc] using hsub
      simpa [tbPow_succ, List.append_assoc] using
        sublist_right_of_count_zero hsub' (count_tb_taPow i)
    have h2 : taPow (a₂' + 1) ++ tbPow (b₂' + 1) ++ taPow a₃ <+
        taPow l ++ tbPow j' ++ taPow i' := by
      have h1' :
          tbPow (b₁' + 1) ++ ta :: (taPow a₂' ++ tbPow (b₂' + 1) ++ taPow a₃) <+
            tbPow j ++ (taPow l ++ tbPow j' ++ taPow i') := by
        simpa [taPow_succ, List.append_assoc] using h1
      simpa [taPow_succ, List.append_assoc] using
        sublist_right_of_count_zero h1' (count_ta_tbPow j)
    have h3 : tbPow (b₂' + 1) ++ taPow a₃ <+ tbPow j' ++ taPow i' := by
      have h2' :
          taPow (a₂' + 1) ++ tb :: (tbPow b₂' ++ taPow a₃) <+
            taPow l ++ (tbPow j' ++ taPow i') := by
        simpa [tbPow_succ, List.append_assoc] using h2
      simpa [tbPow_succ, List.append_assoc] using
        sublist_right_of_count_zero h2' (count_tb_taPow l)
    have hb2_le : b₂' + 1 ≤ j' := by
      have hc := h3.count_le tb
      simp only [List.count_append, count_tb_tbPow, count_tb_taPow, Nat.add_zero] at hc
      exact hc
    have ha3_le : a₃ ≤ i' := by
      have hc := h3.count_le ta
      simp only [List.count_append, count_ta_tbPow, count_ta_taPow, Nat.zero_add] at hc
      exact hc
    have ha2_le : a₂' + 1 ≤ l := by
      have h2' :
          taPow (a₂' + 1) ++ tb :: (tbPow b₂' ++ taPow a₃) <+
            (taPow l ++ tbPow j') ++ taPow i' := by
        simpa [tbPow_succ, List.append_assoc] using h2
      have hleft := sublist_left_of_count_zero h2' (count_tb_taPow i')
      have hc := hleft.count_le ta
      simp only [List.count_append, count_ta_taPow, List.count_singleton,
        beq_iff_eq, tb_ne_ta, ite_false, Nat.add_zero, count_ta_tbPow] at hc
      exact hc
    have hrev := hsub.reverse
    have hl : (taPow a₁ ++ tbPow (b₁' + 1) ++ taPow (a₂' + 1) ++ tbPow (b₂' + 1) ++
        taPow a₃).reverse =
        taPow a₃ ++ tbPow (b₂' + 1) ++ taPow (a₂' + 1) ++ tbPow (b₁' + 1) ++ taPow a₁ := by
      simp only [List.reverse_append, reverse_taPow, reverse_tbPow, List.append_assoc]
    have hr : (taPow i ++ tbPow j ++ taPow l ++ tbPow j' ++ taPow i').reverse =
        taPow i' ++ tbPow j' ++ taPow l ++ tbPow j ++ taPow i := by
      simp only [List.reverse_append, reverse_taPow, reverse_tbPow, List.append_assoc]
    rw [hl, hr] at hrev
    have h1r : tbPow (b₂' + 1) ++ taPow (a₂' + 1) ++ tbPow (b₁' + 1) ++ taPow a₁ <+
        tbPow j' ++ taPow l ++ tbPow j ++ taPow i := by
      have hrev' :
          taPow a₃ ++ tb :: (tbPow b₂' ++ taPow (a₂' + 1) ++ tbPow (b₁' + 1) ++ taPow a₁) <+
            taPow i' ++ (tbPow j' ++ taPow l ++ tbPow j ++ taPow i) := by
        simpa [tbPow_succ, List.append_assoc] using hrev
      simpa [tbPow_succ, List.append_assoc] using
        sublist_right_of_count_zero hrev' (count_tb_taPow i')
    have h2r : taPow (a₂' + 1) ++ tbPow (b₁' + 1) ++ taPow a₁ <+
        taPow l ++ tbPow j ++ taPow i := by
      have h1r' :
          tbPow (b₂' + 1) ++ ta :: (taPow a₂' ++ tbPow (b₁' + 1) ++ taPow a₁) <+
            tbPow j' ++ (taPow l ++ tbPow j ++ taPow i) := by
        simpa [taPow_succ, List.append_assoc] using h1r
      simpa [taPow_succ, List.append_assoc] using
        sublist_right_of_count_zero h1r' (count_ta_tbPow j')
    have h3r : tbPow (b₁' + 1) ++ taPow a₁ <+ tbPow j ++ taPow i := by
      have h2r' :
          taPow (a₂' + 1) ++ tb :: (tbPow b₁' ++ taPow a₁) <+
            taPow l ++ (tbPow j ++ taPow i) := by
        simpa [tbPow_succ, List.append_assoc] using h2r
      simpa [tbPow_succ, List.append_assoc] using
        sublist_right_of_count_zero h2r' (count_tb_taPow l)
    have hb1_le : b₁' + 1 ≤ j := by
      have hc := h3r.count_le tb
      simp only [List.count_append, count_tb_tbPow, count_tb_taPow, Nat.add_zero] at hc
      exact hc
    have ha1_le : a₁ ≤ i := by
      have hc := h3r.count_le ta
      simp only [List.count_append, count_ta_tbPow, count_ta_taPow, Nat.zero_add] at hc
      exact hc
    exact ⟨ha1_le, hb1_le, ha2_le, hb2_le, ha3_le⟩
  · rintro ⟨ha1, hb1, ha2, hb2, ha3⟩
    have h1 : taPow a₁ <+ taPow i := sublist_taPow_iff.mpr ⟨a₁, ha1, rfl⟩
    have h2 : tbPow b₁ <+ tbPow j := sublist_tbPow_iff.mpr ⟨b₁, hb1, rfl⟩
    have h3 : taPow a₂ <+ taPow l := sublist_taPow_iff.mpr ⟨a₂, ha2, rfl⟩
    have h4 : tbPow b₂ <+ tbPow j' := sublist_tbPow_iff.mpr ⟨b₂, hb2, rfl⟩
    have h5 : taPow a₃ <+ taPow i' := sublist_taPow_iff.mpr ⟨a₃, ha3, rfl⟩
    exact (((h1.append h2).append h3).append h4).append h5

private lemma twoBBlockWord_cases {k i j l : ℕ} (hil : i + l ≤ k) (hj : j ≤ k) :
    (∃ a ≤ k, twoBBlockWord i j l k = taPow a ++ tbPow k ++ taPow (k - a)) ∨
      (∃ i₀ j₀ l₀, 1 ≤ j₀ ∧ j₀ ≤ k - 1 ∧ 1 ≤ l₀ ∧ i₀ + l₀ ≤ k ∧
        twoBBlockWord i j l k = twoBBlockWord i₀ j₀ l₀ k) := by
  by_cases hj0 : j = 0
  · refine Or.inl ⟨i + l, hil, ?_⟩
    rw [twoBBlockWord_def, hj0, tbPow_zero, Nat.sub_zero, List.append_nil, List.append_assoc,
      List.append_assoc, ← List.append_assoc (taPow i) (taPow l), ← taPow_add]
    simp [Nat.sub_sub, List.append_assoc]
  · by_cases hjk : j = k
    · refine Or.inl ⟨i, by omega, ?_⟩
      rw [twoBBlockWord_def, hjk, Nat.sub_self, tbPow_zero, List.append_nil, List.append_assoc,
        List.append_assoc, ← taPow_add]
      have hl : l + (k - i - l) = k - i := by omega
      simp [hl, List.append_assoc]
    · by_cases hl0 : l = 0
      · refine Or.inl ⟨i, by omega, ?_⟩
        rw [twoBBlockWord_def, hl0, taPow_zero, Nat.sub_zero, List.append_nil,
          List.append_assoc (taPow i) (tbPow j), ← tbPow_add, Nat.add_sub_cancel' hj]
      · exact Or.inr ⟨i, j, l, by omega, by omega, by omega, hil, rfl⟩

private lemma exists_mem_strictlyBalancedSpectrum_fiveBlock {h k i j l : ℕ}
    {a₁ a₂ a₃ b₁ b₂ : ℕ} (ha : a₁ + a₂ + a₃ = h) (hb : b₁ + b₂ = h)
    (ha₁ : a₁ ≤ i) (ha₂ : a₂ ≤ l) (ha₃ : a₃ ≤ k - i - l)
    (hb₁ : b₁ ≤ j) (hb₂ : b₂ ≤ k - j) :
    taPow a₁ ++ tbPow b₁ ++ taPow a₂ ++ tbPow b₂ ++ taPow a₃ ∈
      strictlyBalancedSpectrum (twoBBlockWord i j l k) (2 * h) := by
  rw [mem_strictlyBalancedSpectrum_iff]
  have h1 : taPow a₁ <+ taPow i := sublist_taPow_iff.mpr ⟨a₁, ha₁, rfl⟩
  have h2 : tbPow b₁ <+ tbPow j := sublist_tbPow_iff.mpr ⟨b₁, hb₁, rfl⟩
  have h3 : taPow a₂ <+ taPow l := sublist_taPow_iff.mpr ⟨a₂, ha₂, rfl⟩
  have h4 : tbPow b₂ <+ tbPow (k - j) := sublist_tbPow_iff.mpr ⟨b₂, hb₂, rfl⟩
  have h5 : taPow a₃ <+ taPow (k - i - l) := sublist_taPow_iff.mpr ⟨a₃, ha₃, rfl⟩
  refine ⟨(((h1.append h2).append h3).append h4).append h5, ?_, ?_⟩
  · simp only [List.length_append, length_taPow, length_tbPow]
    omega
  · simp only [isStrictlyBalanced_def, List.count_append, count_ta_taPow, count_ta_tbPow,
      count_tb_taPow, count_tb_tbPow]
    omega

private lemma exists_tb_split {h k j : ℕ} (hh2 : 2 ≤ h) (hhk : h ≤ k)
    (hj1 : 1 ≤ j) (hjk : j ≤ k - 1) :
    ∃ s₁ s₂, 1 ≤ s₁ ∧ 1 ≤ s₂ ∧ s₁ + s₂ = h ∧ s₁ ≤ j ∧ s₂ ≤ k - j :=
  ⟨min j (h - 1), h - min j (h - 1), by omega, by omega, by omega, min_le_left _ _, by omega⟩

private lemma oneBBlock_eq_of_queries {h k a a' : ℕ} (hh1 : 1 ≤ h) (hhk : h ≤ k)
    (hk : k ≤ 2 * h - 1) (ha : a ≤ k) (ha' : a' ≤ k)
    (hq : ∀ p ≤ h,
      taPow p ++ tbPow h ++ taPow (h - p) ∈
        strictlyBalancedSpectrum (taPow a ++ tbPow k ++ taPow (k - a)) (2 * h) ↔
      taPow p ++ tbPow h ++ taPow (h - p) ∈
        strictlyBalancedSpectrum (taPow a' ++ tbPow k ++ taPow (k - a')) (2 * h)) :
    a = a' := by
  have hiff : ∀ (c p : ℕ), p ≤ h →
      (taPow p ++ tbPow h ++ taPow (h - p) ∈
        strictlyBalancedSpectrum (taPow c ++ tbPow k ++ taPow (k - c)) (2 * h) ↔
      p ≤ c ∧ h - p ≤ k - c) := by
    intro c p hp
    rw [mem_strictlyBalancedSpectrum_iff, threeBlock_ta_tb_ta_sublist_iff hh1]
    constructor
    · rintro ⟨⟨h1, _, h3⟩, _, _⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      refine ⟨⟨h1, hhk, h3⟩, ?_, ?_⟩
      · simp only [List.length_append, length_taPow, length_tbPow]; omega
      · simp only [isStrictlyBalanced_def, List.count_append, count_ta_taPow, count_ta_tbPow,
          count_tb_taPow, count_tb_tbPow]
        omega
  suffices hlt : ∀ c c', c ≤ k → c' ≤ k → c < c' →
      (∀ p ≤ h, (p ≤ c ∧ h - p ≤ k - c) ↔ (p ≤ c' ∧ h - p ≤ k - c')) → False by
    rcases Nat.lt_trichotomy a a' with h1 | rfl | h1
    · exact (hlt a a' ha ha' h1 fun p hp ↦ by
        rw [← hiff a p hp, ← hiff a' p hp, hq p hp]).elim
    · rfl
    · exact (hlt a' a ha' ha h1 fun p hp ↦ by
        rw [← hiff a' p hp, ← hiff a p hp, hq p hp]).elim
  intro c c' hc hc' hcc' hpeq
  by_cases hch : c < h
  · by_cases hbranch : h - c ≤ k - c'
    · have h1 := (hpeq (c + 1) (by omega)).mpr ⟨by omega, by omega⟩
      omega
    · have h1 := (hpeq c (by omega)).mp ⟨le_rfl, by omega⟩
      omega
  · by_cases hbranch : h - (k - c') ≤ c
    · have hp_le : h - (k - c' + 1) ≤ h := by omega
      have h1 := (hpeq (h - (k - c' + 1)) hp_le).mp ⟨by omega, by omega⟩
      omega
    · have hp_le : h - (k - c') ≤ h := by omega
      have h1 := (hpeq (h - (k - c')) hp_le).mpr ⟨by omega, by omega⟩
      omega

private lemma tbPow_taPow_mem_iff_of_twoBBlock {h k i j l : ℕ}
    (hh2 : 2 ≤ h) (hll : h ≤ l) (hki : k - i - l < h) :
    tbPow h ++ taPow h ∈ strictlyBalancedSpectrum (twoBBlockWord i j l k) (2 * h) ↔
      h ≤ j := by
  rw [mem_strictlyBalancedSpectrum_iff]
  constructor
  · rintro ⟨hsub, _, _⟩
    have hsplit : twoBBlockWord i j l k =
        (taPow i ++ tbPow j) ++ (taPow l ++ tbPow (k - j) ++ taPow (k - i - l)) := by
      simp [twoBBlockWord_def, List.append_assoc]
    rw [hsplit, List.sublist_append_iff] at hsub
    obtain ⟨u₁, u₂, hu, hu₁, hu₂⟩ := hsub
    by_cases htb2 : u₂.count tb = 0
    · have hsum_tb : u₁.count tb + u₂.count tb = h := by
        have hc := (congrArg (List.count tb) hu).symm
        simp only [List.count_append, count_tb_tbPow, count_tb_taPow, Nat.add_zero] at hc
        exact hc
      have hu₁_tb : u₁.count tb = h := by omega
      have hc := hu₁.count_le tb
      simp only [List.count_append, count_tb_taPow, count_tb_tbPow, Nat.zero_add] at hc
      omega
    · have hu' : taPow 0 ++ tbPow h ++ taPow h = u₁ ++ u₂ := by simpa [taPow_zero] using hu
      have htb_sub := sublist_tb_taPow_of_split hu' (by omega)
      have hsub_post := htb_sub.trans hu₂
      have hsub_post' : [] ++ tb :: taPow h <+
          taPow l ++ (tbPow (k - j) ++ taPow (k - i - l)) := by
        simpa [List.append_assoc] using hsub_post
      have hstep1 := sublist_right_of_count_zero hsub_post' (count_tb_taPow l)
      obtain ⟨h₀, rfl⟩ : ∃ h₀, h = h₀ + 1 := ⟨h - 1, by omega⟩
      have hstep1' : [tb] ++ ta :: taPow h₀ <+ tbPow (k - j) ++ taPow (k - i - l) := by
        simpa [taPow_succ] using hstep1
      have hstep2 := sublist_right_of_count_zero hstep1' (count_ta_tbPow (k - j))
      have hc := hstep2.count_le ta
      simp only [List.count_cons_self, count_ta_taPow] at hc
      omega
  · intro hhj
    refine ⟨?_, ?_, ?_⟩
    · have h1 : tbPow h <+ tbPow j := sublist_tbPow_iff.mpr ⟨h, hhj, rfl⟩
      have h2 : taPow h <+ taPow l := sublist_taPow_iff.mpr ⟨h, hll, rfl⟩
      have h12 : tbPow h ++ taPow h <+ tbPow j ++ taPow l := h1.append h2
      have hsub_w : tbPow j ++ taPow l <+ twoBBlockWord i j l k := by
        rw [twoBBlockWord_def]
        have ha : tbPow j ++ taPow l <+
            tbPow j ++ taPow l ++ tbPow (k - j) ++ taPow (k - i - l) :=
          (List.sublist_append_left _ _).trans (List.sublist_append_left _ _)
        exact ha.trans (by simp [List.append_assoc])
      exact h12.trans hsub_w
    · simp; omega
    · simp [isStrictlyBalanced_def]

private lemma ta_tbPow_ta_mem_twoBBlock_contra {h k i l r₂ : ℕ}
    (hh1 : 1 ≤ h) (hkl : k - i - l < r₂) (hr₂ : 1 ≤ r₂) :
    ¬ taPow (h - r₂) ++ tbPow h ++ taPow r₂ <+ twoBBlockWord i (h - 1) l k := by
  intro hsub
  have hsplit : twoBBlockWord i (h - 1) l k =
      (taPow i ++ tbPow (h - 1) ++ taPow l) ++ (tbPow (k - (h - 1)) ++ taPow (k - i - l)) := by
    simp [twoBBlockWord_def, List.append_assoc]
  rw [hsplit, List.sublist_append_iff] at hsub
  obtain ⟨u₁, u₂, hu, hu₁, hu₂⟩ := hsub
  have hu₁_tb : u₁.count tb ≤ h - 1 := by
    have hc := hu₁.count_le tb
    simp only [List.count_append, count_tb_taPow, count_tb_tbPow, Nat.zero_add, Nat.add_zero] at hc
    exact hc
  have hsum_tb : u₁.count tb + u₂.count tb = h := by
    have hc := (congrArg (List.count tb) hu).symm
    simp only [List.count_append, count_tb_taPow, count_tb_tbPow, Nat.zero_add, Nat.add_zero] at hc
    exact hc
  have htb_sub := sublist_tb_taPow_of_split hu (by omega)
  have hsub_post := htb_sub.trans hu₂
  obtain ⟨r₂', rfl⟩ : ∃ r₂', r₂ = r₂' + 1 := ⟨r₂ - 1, by omega⟩
  have hsub_post' : [tb] ++ ta :: taPow r₂' <+
      tbPow (k - (h - 1)) ++ taPow (k - i - l) := by
    simpa [taPow_succ] using hsub_post
  have hta := sublist_right_of_count_zero hsub_post' (count_ta_tbPow _)
  have hc := hta.count_le ta
  simp only [List.count_cons_self, count_ta_taPow] at hc
  omega

private lemma twoBBlock_largeL_eq {h k i j l i' j' l' : ℕ}
    (hh2 : 2 ≤ h) (hhk : h ≤ k) (hk : k ≤ 2 * h - 1)
    (hj1 : 1 ≤ j) (hjk : j ≤ k - 1) (hil : i + l ≤ k) (hll : h ≤ l)
    (hj'1 : 1 ≤ j') (hj'k : j' ≤ k - 1) (hi'l' : i' + l' ≤ k) (hl'l : h ≤ l')
    (hspec : strictlyBalancedSpectrum (twoBBlockWord i j l k) (2 * h) =
      strictlyBalancedSpectrum (twoBBlockWord i' j' l' k) (2 * h)) :
    i = i' ∧ j = j' ∧ l = l' := by
  have hi_eq : i = i' ∧ k - i - l = k - i' - l' := by
    have hfront_ub : ∀ c₂ d₁ e₁ m : ℕ,
        (∃ s₁ r s₂ r₂, 1 ≤ s₁ ∧ 1 ≤ r ∧ 1 ≤ s₂ ∧ s₁ + s₂ = h ∧ m + r + r₂ = h ∧
          taPow m ++ tbPow s₁ ++ taPow r ++ tbPow s₂ ++ taPow r₂ ∈
            strictlyBalancedSpectrum (twoBBlockWord e₁ d₁ c₂ k) (2 * h)) → m ≤ e₁ := by
      rintro c₂ d₁ e₁ m ⟨s₁, r, s₂, r₂, hs₁, hr, hs₂, _, _, hmem⟩
      rw [mem_strictlyBalancedSpectrum_iff, twoBBlockWord_def,
        fiveBlock_sublist_iff hs₁ hr hs₂] at hmem
      exact hmem.1.1
    have hfront_wit : ∀ c₂ d₁ e₁ : ℕ, 1 ≤ d₁ → d₁ ≤ k - 1 → e₁ + c₂ ≤ k → h ≤ c₂ →
        ∃ s₁ r s₂ r₂, 1 ≤ s₁ ∧ 1 ≤ r ∧ 1 ≤ s₂ ∧ s₁ + s₂ = h ∧ e₁ + r + r₂ = h ∧
          taPow e₁ ++ tbPow s₁ ++ taPow r ++ tbPow s₂ ++ taPow r₂ ∈
            strictlyBalancedSpectrum (twoBBlockWord e₁ d₁ c₂ k) (2 * h) := by
      intro c₂ d₁ e₁ hd1 hdk he hhc
      obtain ⟨s₁, s₂, hs₁, hs₂, hss, hsd₁, hsd₂⟩ := exists_tb_split hh2 hhk hd1 hdk
      let r := h - e₁ - (k - e₁ - c₂)
      refine ⟨s₁, r, s₂, k - e₁ - c₂, hs₁, by omega, hs₂, hss, by omega, ?_⟩
      exact exists_mem_strictlyBalancedSpectrum_fiveBlock (by omega) hss le_rfl (by omega)
        le_rfl hsd₁ hsd₂
    have hback_ub : ∀ c₂ d₁ e₁ m : ℕ,
        (∃ r₁ s₁ r s₂, 1 ≤ s₁ ∧ 1 ≤ r ∧ 1 ≤ s₂ ∧ s₁ + s₂ = h ∧ r₁ + r + m = h ∧
          taPow r₁ ++ tbPow s₁ ++ taPow r ++ tbPow s₂ ++ taPow m ∈
            strictlyBalancedSpectrum (twoBBlockWord e₁ d₁ c₂ k) (2 * h)) → m ≤ k - e₁ - c₂ := by
      rintro c₂ d₁ e₁ m ⟨r₁, s₁, r, s₂, hs₁, hr, hs₂, _, _, hmem⟩
      rw [mem_strictlyBalancedSpectrum_iff, twoBBlockWord_def,
        fiveBlock_sublist_iff hs₁ hr hs₂] at hmem
      exact hmem.1.2.2.2.2
    have hback_wit : ∀ c₂ d₁ e₁ : ℕ, 1 ≤ d₁ → d₁ ≤ k - 1 → e₁ + c₂ ≤ k → h ≤ c₂ →
        ∃ r₁ s₁ r s₂, 1 ≤ s₁ ∧ 1 ≤ r ∧ 1 ≤ s₂ ∧ s₁ + s₂ = h ∧ r₁ + r + (k - e₁ - c₂) = h ∧
          taPow r₁ ++ tbPow s₁ ++ taPow r ++ tbPow s₂ ++ taPow (k - e₁ - c₂) ∈
            strictlyBalancedSpectrum (twoBBlockWord e₁ d₁ c₂ k) (2 * h) := by
      intro c₂ d₁ e₁ hd1 hdk he hhc
      obtain ⟨s₁, s₂, hs₁, hs₂, hss, hsd₁, hsd₂⟩ := exists_tb_split hh2 hhk hd1 hdk
      let r := h - e₁ - (k - e₁ - c₂)
      refine ⟨e₁, s₁, r, s₂, hs₁, by omega, hs₂, hss, by omega, ?_⟩
      exact exists_mem_strictlyBalancedSpectrum_fiveBlock (by omega) hss le_rfl (by omega)
        le_rfl hsd₁ hsd₂
    have hi_le : i ≤ i' := by
      obtain ⟨s₁, r, s₂, r₂, hs₁, hr, hs₂, hss, hsum, hmem⟩ := hfront_wit l j i hj1 hjk hil hll
      rw [hspec] at hmem
      exact hfront_ub l' j' i' i ⟨s₁, r, s₂, r₂, hs₁, hr, hs₂, hss, hsum, hmem⟩
    have hi'_le : i' ≤ i := by
      obtain ⟨s₁, r, s₂, r₂, hs₁, hr, hs₂, hss, hsum, hmem⟩ :=
        hfront_wit l' j' i' hj'1 hj'k hi'l' hl'l
      rw [← hspec] at hmem
      exact hfront_ub l j i i' ⟨s₁, r, s₂, r₂, hs₁, hr, hs₂, hss, hsum, hmem⟩
    have hb_le : k - i - l ≤ k - i' - l' := by
      obtain ⟨r₁, s₁, r, s₂, hs₁, hr, hs₂, hss, hsum, hmem⟩ := hback_wit l j i hj1 hjk hil hll
      rw [hspec] at hmem
      exact hback_ub l' j' i' (k - i - l) ⟨r₁, s₁, r, s₂, hs₁, hr, hs₂, hss, hsum, hmem⟩
    have hb'_le : k - i' - l' ≤ k - i - l := by
      obtain ⟨r₁, s₁, r, s₂, hs₁, hr, hs₂, hss, hsum, hmem⟩ :=
        hback_wit l' j' i' hj'1 hj'k hi'l' hl'l
      rw [← hspec] at hmem
      exact hback_ub l j i (k - i' - l') ⟨r₁, s₁, r, s₂, hs₁, hr, hs₂, hss, hsum, hmem⟩
    omega
  have hl_eq : l = l' := by omega
  have hmid_eq : ∀ (c d e : ℕ), h ≤ c → ∀ m, 1 ≤ m → m ≤ h - 1 →
      (tbPow m ++ taPow h ++ tbPow (h - m) ∈
        strictlyBalancedSpectrum (twoBBlockWord e d c k) (2 * h) ↔
      m ≤ d ∧ h - m ≤ k - d) := by
    intro c d e hhc m hm1 hmh
    rw [mem_strictlyBalancedSpectrum_iff]
    have hsub_eq : tbPow m ++ taPow h ++ tbPow (h - m) =
        taPow 0 ++ tbPow m ++ taPow h ++ tbPow (h - m) ++ taPow 0 := by simp
    rw [hsub_eq, twoBBlockWord_def, fiveBlock_sublist_iff hm1 (by omega) (by omega)]
    constructor
    · rintro ⟨⟨_, hbm, _, hbm', _⟩, _, _⟩
      exact ⟨hbm, hbm'⟩
    · rintro ⟨hbm, hbm'⟩
      refine ⟨⟨Nat.zero_le _, hbm, hhc, hbm', Nat.zero_le _⟩, ?_, ?_⟩
      · simp only [List.length_append, length_taPow, length_tbPow]; omega
      · simp only [isStrictlyBalanced_def, List.count_append, count_ta_taPow, count_ta_tbPow,
          count_tb_taPow, count_tb_tbPow]
        omega
  have hj_lt_iff : j < h ↔ j' < h := by
    have h1 := tbPow_taPow_mem_iff_of_twoBBlock (h := h) (k := k) (i := i) (j := j) (l := l)
      hh2 hll (by omega)
    have h2 := tbPow_taPow_mem_iff_of_twoBBlock (h := h) (k := k) (i := i') (j := j') (l := l')
      hh2 hl'l (by omega)
    rw [hspec] at h1
    have h12 : h ≤ j ↔ h ≤ j' := h1.symm.trans h2
    omega
  have hj_eq : j = j' := by
    suffices hlt : ∀ d d', 1 ≤ d → d ≤ k - 1 → 1 ≤ d' → d' ≤ k - 1 → d < d' →
        (d < h ↔ d' < h) →
        (∀ m, 1 ≤ m → m ≤ h - 1 → (m ≤ d ∧ h - m ≤ k - d ↔ m ≤ d' ∧ h - m ≤ k - d')) →
        False by
      rcases Nat.lt_trichotomy j j' with hlt1 | rfl | hlt1
      · exact (hlt j j' hj1 hjk hj'1 hj'k hlt1 hj_lt_iff fun m hm1 hmh ↦ by
          rw [← hmid_eq l j i hll m hm1 hmh, ← hmid_eq l' j' i' hl'l m hm1 hmh, hspec]).elim
      · rfl
      · exact (hlt j' j hj'1 hj'k hj1 hjk hlt1 hj_lt_iff.symm fun m hm1 hmh ↦ by
          rw [← hmid_eq l' j' i' hl'l m hm1 hmh, ← hmid_eq l j i hll m hm1 hmh, hspec]).elim
    intro d d' hd1 hdk hd'1 hd'k hdd' hlt_iff hmeq
    by_cases hdh : d < h
    · have hd'h : d' < h := hlt_iff.mp hdh
      by_cases hbranch : h - d ≤ k - d'
      · have h1 := (hmeq (d + 1) (by omega) (by omega)).mpr ⟨by omega, by omega⟩
        omega
      · have h1 := (hmeq d hd1 (by omega)).mp ⟨le_rfl, by omega⟩
        omega
    · by_cases hbranch : h - (k - d') ≤ d
      · have hmem_le : 1 ≤ h - (k - d' + 1) ∧ h - (k - d' + 1) ≤ h - 1 := by omega
        have h1 := (hmeq (h - (k - d' + 1)) hmem_le.1 hmem_le.2).mp ⟨by omega, by omega⟩
        omega
      · have hmem_le : 1 ≤ h - (k - d') ∧ h - (k - d') ≤ h - 1 := by omega
        have h1 := (hmeq (h - (k - d')) hmem_le.1 hmem_le.2).mpr ⟨by omega, by omega⟩
        omega
  exact ⟨hi_eq.1, hj_eq, hl_eq⟩

private lemma twoBBlock_smallL_eq {h k i j l i' j' l' : ℕ}
    (hh2 : 2 ≤ h) (hhk : h ≤ k) (hk : k ≤ 2 * h - 1)
    (hj1 : 1 ≤ j) (hjk : j ≤ k - 1) (hl1 : 1 ≤ l) (hlh : l < h) (hil : i + l ≤ k)
    (hj'1 : 1 ≤ j') (hj'k : j' ≤ k - 1) (hl'1 : 1 ≤ l') (hl'h : l' < h) (hi'l' : i' + l' ≤ k)
    (hspec : strictlyBalancedSpectrum (twoBBlockWord i j l k) (2 * h) =
      strictlyBalancedSpectrum (twoBBlockWord i' j' l' k) (2 * h)) :
    i = i' ∧ j = j' ∧ l = l' := by
  have hl_ub : ∀ c₁ d₁ e₁ m : ℕ, 1 ≤ m →
      (∃ r₁ s₁ s₂ r₂, 1 ≤ s₁ ∧ 1 ≤ s₂ ∧ s₁ + s₂ = h ∧ r₁ + m + r₂ = h ∧
        taPow r₁ ++ tbPow s₁ ++ taPow m ++ tbPow s₂ ++ taPow r₂ ∈
          strictlyBalancedSpectrum (twoBBlockWord e₁ d₁ c₁ k) (2 * h)) → m ≤ c₁ := by
    rintro c₁ d₁ e₁ m hm1 ⟨r₁, s₁, s₂, r₂, hs₁, hs₂, _, _, hmem⟩
    rw [mem_strictlyBalancedSpectrum_iff, twoBBlockWord_def,
      fiveBlock_sublist_iff hs₁ hm1 hs₂] at hmem
    exact hmem.1.2.2.1
  have hl_wit : ∀ c₁ d₁ e₁ : ℕ, 1 ≤ d₁ → d₁ ≤ k - 1 → 1 ≤ c₁ → c₁ < h → e₁ + c₁ ≤ k →
      ∃ r₁ s₁ s₂ r₂, 1 ≤ s₁ ∧ 1 ≤ s₂ ∧ s₁ + s₂ = h ∧ r₁ + c₁ + r₂ = h ∧
        taPow r₁ ++ tbPow s₁ ++ taPow c₁ ++ tbPow s₂ ++ taPow r₂ ∈
          strictlyBalancedSpectrum (twoBBlockWord e₁ d₁ c₁ k) (2 * h) := by
    intro c₁ d₁ e₁ hd1 hdk hc1 hch he
    obtain ⟨s₁, s₂, hs₁, hs₂, hss, hsd1, hsd2⟩ := exists_tb_split hh2 hhk hd1 hdk
    let r₁ := min e₁ (h - c₁)
    let r₂ := h - c₁ - r₁
    refine ⟨r₁, s₁, s₂, r₂, hs₁, hs₂, hss, by omega, ?_⟩
    exact exists_mem_strictlyBalancedSpectrum_fiveBlock (by omega) hss (min_le_left _ _) le_rfl
      (by omega) hsd1 hsd2
  have hl_eq : l = l' := by
    apply le_antisymm
    · obtain ⟨r₁, s₁, s₂, r₂, hs₁, hs₂, hss, hsum, hmem⟩ := hl_wit l j i hj1 hjk hl1 hlh hil
      rw [hspec] at hmem
      exact hl_ub l' j' i' l hl1 ⟨r₁, s₁, s₂, r₂, hs₁, hs₂, hss, hsum, hmem⟩
    · obtain ⟨r₁, s₁, s₂, r₂, hs₁, hs₂, hss, hsum, hmem⟩ :=
        hl_wit l' j' i' hj'1 hj'k hl'1 hl'h hi'l'
      rw [← hspec] at hmem
      exact hl_ub l j i l' hl'1 ⟨r₁, s₁, s₂, r₂, hs₁, hs₂, hss, hsum, hmem⟩
  subst hl_eq
  have hi_front_ub : ∀ d₁ e₁ m : ℕ,
      (∃ s₁ r s₂ r₂, 1 ≤ s₁ ∧ 1 ≤ r ∧ 1 ≤ s₂ ∧ s₁ + s₂ = h ∧ m + r + r₂ = h ∧
        taPow m ++ tbPow s₁ ++ taPow r ++ tbPow s₂ ++ taPow r₂ ∈
          strictlyBalancedSpectrum (twoBBlockWord e₁ d₁ l k) (2 * h)) →
      m ≤ min e₁ (h - 1) := by
    rintro d₁ e₁ m ⟨s₁, r, s₂, r₂, hs₁, hr, hs₂, _, hsum, hmem⟩
    rw [mem_strictlyBalancedSpectrum_iff, twoBBlockWord_def,
      fiveBlock_sublist_iff hs₁ hr hs₂] at hmem
    omega
  have hi_front_wit : ∀ d₁ e₁ : ℕ, 1 ≤ d₁ → d₁ ≤ k - 1 → e₁ + l ≤ k →
      ∃ s₁ r s₂ r₂, 1 ≤ s₁ ∧ 1 ≤ r ∧ 1 ≤ s₂ ∧ s₁ + s₂ = h ∧ min e₁ (h - 1) + r + r₂ = h ∧
        taPow (min e₁ (h - 1)) ++ tbPow s₁ ++ taPow r ++ tbPow s₂ ++ taPow r₂ ∈
          strictlyBalancedSpectrum (twoBBlockWord e₁ d₁ l k) (2 * h) := by
    intro d₁ e₁ hd1 hdk he
    obtain ⟨s₁, s₂, hs₁, hs₂, hss, hsd1, hsd2⟩ := exists_tb_split hh2 hhk hd1 hdk
    let m := min e₁ (h - 1)
    let r := min l (h - m)
    let r₂ := h - m - r
    refine ⟨s₁, r, s₂, r₂, hs₁, by omega, hs₂, hss, by omega, ?_⟩
    exact exists_mem_strictlyBalancedSpectrum_fiveBlock (by omega) hss (min_le_left _ _)
      (min_le_left _ _) (by omega) hsd1 hsd2
  have hi_back_ub : ∀ d₁ e₁ m : ℕ,
      (∃ r₁ s₁ r s₂, 1 ≤ s₁ ∧ 1 ≤ r ∧ 1 ≤ s₂ ∧ s₁ + s₂ = h ∧ r₁ + r + m = h ∧
        taPow r₁ ++ tbPow s₁ ++ taPow r ++ tbPow s₂ ++ taPow m ∈
          strictlyBalancedSpectrum (twoBBlockWord e₁ d₁ l k) (2 * h)) →
      m ≤ min (k - e₁ - l) (h - 1) := by
    rintro d₁ e₁ m ⟨r₁, s₁, r, s₂, hs₁, hr, hs₂, _, hsum, hmem⟩
    rw [mem_strictlyBalancedSpectrum_iff, twoBBlockWord_def,
      fiveBlock_sublist_iff hs₁ hr hs₂] at hmem
    omega
  have hi_back_wit : ∀ d₁ e₁ : ℕ, 1 ≤ d₁ → d₁ ≤ k - 1 → e₁ + l ≤ k →
      ∃ r₁ s₁ r s₂, 1 ≤ s₁ ∧ 1 ≤ r ∧ 1 ≤ s₂ ∧ s₁ + s₂ = h ∧
        r₁ + r + min (k - e₁ - l) (h - 1) = h ∧
        taPow r₁ ++ tbPow s₁ ++ taPow r ++ tbPow s₂ ++ taPow (min (k - e₁ - l) (h - 1)) ∈
          strictlyBalancedSpectrum (twoBBlockWord e₁ d₁ l k) (2 * h) := by
    intro d₁ e₁ hd1 hdk he
    obtain ⟨s₁, s₂, hs₁, hs₂, hss, hsd1, hsd2⟩ := exists_tb_split hh2 hhk hd1 hdk
    let m := min (k - e₁ - l) (h - 1)
    let r := min l (h - m)
    let r₁ := h - m - r
    refine ⟨r₁, s₁, r, s₂, hs₁, by omega, hs₂, hss, by omega, ?_⟩
    exact exists_mem_strictlyBalancedSpectrum_fiveBlock (by omega) hss (by omega)
      (min_le_left _ _) (min_le_left _ _) hsd1 hsd2
  have hmin_i : min i (h - 1) = min i' (h - 1) := by
    apply le_antisymm
    · obtain ⟨s₁, r, s₂, r₂, hs₁, hr, hs₂, hss, hsum, hmem⟩ := hi_front_wit j i hj1 hjk hil
      rw [hspec] at hmem
      exact hi_front_ub j' i' (min i (h - 1)) ⟨s₁, r, s₂, r₂, hs₁, hr, hs₂, hss, hsum, hmem⟩
    · obtain ⟨s₁, r, s₂, r₂, hs₁, hr, hs₂, hss, hsum, hmem⟩ := hi_front_wit j' i' hj'1 hj'k hi'l'
      rw [← hspec] at hmem
      exact hi_front_ub j i (min i' (h - 1)) ⟨s₁, r, s₂, r₂, hs₁, hr, hs₂, hss, hsum, hmem⟩
  have hmin_i_back : min (k - i - l) (h - 1) = min (k - i' - l) (h - 1) := by
    apply le_antisymm
    · obtain ⟨r₁, s₁, r, s₂, hs₁, hr, hs₂, hss, hsum, hmem⟩ := hi_back_wit j i hj1 hjk hil
      rw [hspec] at hmem
      exact hi_back_ub j' i' (min (k - i - l) (h - 1))
        ⟨r₁, s₁, r, s₂, hs₁, hr, hs₂, hss, hsum, hmem⟩
    · obtain ⟨r₁, s₁, r, s₂, hs₁, hr, hs₂, hss, hsum, hmem⟩ := hi_back_wit j' i' hj'1 hj'k hi'l'
      rw [← hspec] at hmem
      exact hi_back_ub j i (min (k - i' - l) (h - 1))
        ⟨r₁, s₁, r, s₂, hs₁, hr, hs₂, hss, hsum, hmem⟩
  have hi_eq : i = i' := by omega
  subst hi_eq
  have hj_front_ub : ∀ d₁ m : ℕ, 1 ≤ m →
      (∃ r₁ r s₂ r₂, 1 ≤ r ∧ 1 ≤ s₂ ∧ m + s₂ = h ∧ r₁ + r + r₂ = h ∧
        taPow r₁ ++ tbPow m ++ taPow r ++ tbPow s₂ ++ taPow r₂ ∈
          strictlyBalancedSpectrum (twoBBlockWord i d₁ l k) (2 * h)) →
      m ≤ min d₁ (h - 1) := by
    rintro d₁ m hm1 ⟨r₁, r, s₂, r₂, hr, hs₂, hms, _, hmem⟩
    rw [mem_strictlyBalancedSpectrum_iff, twoBBlockWord_def,
      fiveBlock_sublist_iff hm1 hr hs₂] at hmem
    omega
  have hj_front_wit : ∀ d₁ : ℕ, 1 ≤ d₁ → d₁ ≤ k - 1 →
      ∃ r₁ r s₂ r₂, 1 ≤ r ∧ 1 ≤ s₂ ∧ min d₁ (h - 1) + s₂ = h ∧ r₁ + r + r₂ = h ∧
        taPow r₁ ++ tbPow (min d₁ (h - 1)) ++ taPow r ++ tbPow s₂ ++ taPow r₂ ∈
          strictlyBalancedSpectrum (twoBBlockWord i d₁ l k) (2 * h) := by
    intro d₁ hd1 hdk
    let m := min d₁ (h - 1)
    let r := l
    let r₁ := min i (h - r)
    let r₂ := h - r - r₁
    refine ⟨r₁, r, h - m, r₂, hl1, by omega, by omega, by omega, ?_⟩
    exact exists_mem_strictlyBalancedSpectrum_fiveBlock (by omega) (by omega)
      (min_le_left _ _) le_rfl (by omega) (min_le_left _ _) (by omega)
  have hj_back_ub : ∀ d₁ m : ℕ, 1 ≤ m →
      (∃ r₁ s₁ r r₂, 1 ≤ s₁ ∧ 1 ≤ r ∧ s₁ + m = h ∧ r₁ + r + r₂ = h ∧
        taPow r₁ ++ tbPow s₁ ++ taPow r ++ tbPow m ++ taPow r₂ ∈
          strictlyBalancedSpectrum (twoBBlockWord i d₁ l k) (2 * h)) →
      m ≤ min (k - d₁) (h - 1) := by
    rintro d₁ m hm1 ⟨r₁, s₁, r, r₂, hs₁, hr, hsm, _, hmem⟩
    rw [mem_strictlyBalancedSpectrum_iff, twoBBlockWord_def,
      fiveBlock_sublist_iff hs₁ hr hm1] at hmem
    omega
  have hj_back_wit : ∀ d₁ : ℕ, 1 ≤ d₁ → d₁ ≤ k - 1 →
      ∃ r₁ s₁ r r₂, 1 ≤ s₁ ∧ 1 ≤ r ∧ s₁ + min (k - d₁) (h - 1) = h ∧ r₁ + r + r₂ = h ∧
        taPow r₁ ++ tbPow s₁ ++ taPow r ++ tbPow (min (k - d₁) (h - 1)) ++ taPow r₂ ∈
          strictlyBalancedSpectrum (twoBBlockWord i d₁ l k) (2 * h) := by
    intro d₁ hd1 hdk
    let m := min (k - d₁) (h - 1)
    let r := l
    let r₁ := min i (h - r)
    let r₂ := h - r - r₁
    refine ⟨r₁, h - m, r, r₂, by omega, hl1, by omega, by omega, ?_⟩
    exact exists_mem_strictlyBalancedSpectrum_fiveBlock (by omega) (by omega)
      (min_le_left _ _) le_rfl (by omega) (by omega) (min_le_left _ _)
  have hmin_j : min j (h - 1) = min j' (h - 1) := by
    apply le_antisymm
    · obtain ⟨r₁, r, s₂, r₂, hr, hs₂, hms, hsum, hmem⟩ := hj_front_wit j hj1 hjk
      rw [hspec] at hmem
      exact hj_front_ub j' (min j (h - 1)) (by omega)
        ⟨r₁, r, s₂, r₂, hr, hs₂, hms, hsum, hmem⟩
    · obtain ⟨r₁, r, s₂, r₂, hr, hs₂, hms, hsum, hmem⟩ := hj_front_wit j' hj'1 hj'k
      rw [← hspec] at hmem
      exact hj_front_ub j (min j' (h - 1)) (by omega)
        ⟨r₁, r, s₂, r₂, hr, hs₂, hms, hsum, hmem⟩
  have hmin_j_back : min (k - j) (h - 1) = min (k - j') (h - 1) := by
    apply le_antisymm
    · obtain ⟨r₁, s₁, r, r₂, hs₁, hr, hsm, hsum, hmem⟩ := hj_back_wit j hj1 hjk
      rw [hspec] at hmem
      exact hj_back_ub j' (min (k - j) (h - 1)) (by omega)
        ⟨r₁, s₁, r, r₂, hs₁, hr, hsm, hsum, hmem⟩
    · obtain ⟨r₁, s₁, r, r₂, hs₁, hr, hsm, hsum, hmem⟩ := hj_back_wit j' hj'1 hj'k
      rw [← hspec] at hmem
      exact hj_back_ub j (min (k - j') (h - 1)) (by omega)
        ⟨r₁, s₁, r, r₂, hs₁, hr, hsm, hsum, hmem⟩
  by_cases hj_eq : j = j'
  · exact ⟨rfl, hj_eq, rfl⟩
  · have hodd_tie : k = 2 * h - 1 ∧ ((j = h ∧ j' = h - 1) ∨ (j = h - 1 ∧ j' = h)) := by
      omega
    have htie_left : ∀ j₁ j₂ : ℕ, j₁ = h → j₂ = h - 1 →
        strictlyBalancedSpectrum (twoBBlockWord i j₁ l k) (2 * h) =
        strictlyBalancedSpectrum (twoBBlockWord i j₂ l k) (2 * h) → False := by
      intro j₁ j₂ hj₁ hj₂ hs_eq
      rw [hj₁, hj₂] at hs_eq
      by_cases hki : k - i - l < h
      · let r₂ := min h (k - i)
        let u := taPow (h - r₂) ++ tbPow h ++ taPow r₂
        have hu_mem : u ∈ strictlyBalancedSpectrum (twoBBlockWord i h l k) (2 * h) := by
          rw [mem_strictlyBalancedSpectrum_iff]
          refine ⟨?_, ?_, ?_⟩
          · rw [twoBBlockWord_def]
            have hta1 : taPow (h - r₂) <+ taPow i :=
              sublist_taPow_iff.mpr ⟨h - r₂, by omega, rfl⟩
            have htb : tbPow h <+ tbPow h := List.Sublist.refl _
            have hta2 : taPow r₂ <+ taPow l ++ taPow (k - i - l) := by
              rw [← taPow_add]
              exact sublist_taPow_iff.mpr ⟨r₂, by omega, rfl⟩
            have hmid : tbPow h ++ taPow r₂ <+
                tbPow h ++ (taPow l ++ tbPow (k - h) ++ taPow (k - i - l)) := by
              have ha : taPow r₂ <+ taPow l ++ tbPow (k - h) ++ taPow (k - i - l) := by
                have hsplit : taPow l ++ taPow (k - i - l) <+
                    taPow l ++ tbPow (k - h) ++ taPow (k - i - l) := by
                  have hsub1 := (List.sublist_append_left (taPow l) (tbPow (k - h))).append
                    (List.Sublist.refl (taPow (k - i - l)))
                  simpa only [List.append_assoc] using hsub1
                exact hta2.trans hsplit
              simpa [List.append_assoc] using htb.append ha
            simpa [u, List.append_assoc] using hta1.append hmid
          · simp only [u, List.length_append, length_taPow, length_tbPow]; omega
          · simp only [u, isStrictlyBalanced_def, List.count_append, count_ta_taPow,
              count_ta_tbPow, count_tb_taPow, count_tb_tbPow]
            omega
        rw [hs_eq, mem_strictlyBalancedSpectrum_iff] at hu_mem
        exact ta_tbPow_ta_mem_twoBBlock_contra (by omega) (by omega) (by omega) hu_mem.1
      · have hil_lt : i < h := by omega
        let r₁ := min h (i + l)
        let u := taPow r₁ ++ tbPow h ++ taPow (h - r₁)
        have hu_mem : u ∈ strictlyBalancedSpectrum (twoBBlockWord i (h - 1) l k) (2 * h) := by
          rw [mem_strictlyBalancedSpectrum_iff]
          refine ⟨?_, ?_, ?_⟩
          · rw [twoBBlockWord_def]
            have hta1 : taPow r₁ <+ taPow i ++ tbPow (h - 1) ++ taPow l := by
              have hsub_a : taPow r₁ <+ taPow i ++ taPow l := by
                rw [← taPow_add]
                exact sublist_taPow_iff.mpr ⟨r₁, min_le_right _ _, rfl⟩
              have hsub_w : taPow i ++ taPow l <+ taPow i ++ tbPow (h - 1) ++ taPow l := by
                have hsub1 := (List.sublist_append_left (taPow i) (tbPow (h - 1))).append
                  (List.Sublist.refl (taPow l))
                simpa only [List.append_assoc] using hsub1
              exact hsub_a.trans hsub_w
            have htb : tbPow h <+ tbPow (k - (h - 1)) :=
              sublist_tbPow_iff.mpr ⟨h, by omega, rfl⟩
            have hta2 : taPow (h - r₁) <+ taPow (k - i - l) :=
              sublist_taPow_iff.mpr ⟨h - r₁, by omega, rfl⟩
            simpa [u, List.append_assoc] using (hta1.append htb).append hta2
          · simp only [u, List.length_append, length_taPow, length_tbPow]; omega
          · simp only [u, isStrictlyBalanced_def, List.count_append, count_ta_taPow,
              count_ta_tbPow, count_tb_taPow, count_tb_tbPow]
            omega
        rw [← hs_eq, mem_strictlyBalancedSpectrum_iff] at hu_mem
        have hrev_sub : u.reverse <+ (twoBBlockWord i h l k).reverse := hu_mem.1.reverse
        have hu_rev : u.reverse = taPow (h - r₁) ++ tbPow h ++ taPow r₁ := by
          simp [u, List.append_assoc]
        have hw_rev : (twoBBlockWord i h l k).reverse = twoBBlockWord (k - i - l) (h - 1) l k := by
          simp only [twoBBlockWord_def, List.reverse_append, reverse_taPow, reverse_tbPow]
          have hkh : k - h = h - 1 := by omega
          have hkh' : k - (h - 1) = h := by omega
          have hkil : k - (k - i - l) - l = i := by omega
          rw [hkh, hkh', hkil]
          simp [List.append_assoc]
        rw [hu_rev, hw_rev] at hrev_sub
        exact ta_tbPow_ta_mem_twoBBlock_contra (i := k - i - l) (l := l) (k := k)
          (by omega) (by omega) (by omega) hrev_sub
    rcases hodd_tie.2 with ⟨hj_h, hj'_h⟩ | ⟨hj_h, hj'_h⟩
    · rw [hj_h, hj'_h] at hspec
      exact (htie_left h (h - 1) rfl rfl hspec).elim
    · rw [hj_h, hj'_h] at hspec
      exact (htie_left h (h - 1) rfl rfl hspec.symm).elim

private lemma twoBBlockWord_eq_of_strictlyBalancedSpectrum_eq {h k i j l i' j' l' : ℕ}
    (hh2 : 2 ≤ h) (hhk : h ≤ k) (hk : k ≤ 2 * h - 1)
    (hil : i + l ≤ k) (hj : j ≤ k) (hi'l' : i' + l' ≤ k) (hj' : j' ≤ k)
    (hspec : strictlyBalancedSpectrum (twoBBlockWord i j l k) (2 * h) =
      strictlyBalancedSpectrum (twoBBlockWord i' j' l' k) (2 * h)) :
    twoBBlockWord i j l k = twoBBlockWord i' j' l' k := by
  have hnot_1block : ∀ a ≤ k,
      ¬ ∃ u ∈ strictlyBalancedSpectrum (taPow a ++ tbPow k ++ taPow (k - a)) (2 * h),
        [tb, ta, tb] <+ u := by
    intro a _ ⟨u, hu, htb⟩
    rw [mem_strictlyBalancedSpectrum_iff] at hu
    have hsub : [tb, ta, tb] <+ taPow a ++ tbPow k ++ taPow (k - a) := htb.trans hu.1
    have hsub' : taPow 0 ++ tbPow 1 ++ taPow 1 ++ tbPow 1 ++ taPow 0 <+
        taPow a ++ tbPow k ++ taPow 0 ++ tbPow 0 ++ taPow (k - a) := by
      simpa [taPow_zero, tbPow_zero, taPow_succ, tbPow_succ] using hsub
    rw [fiveBlock_sublist_iff le_rfl le_rfl le_rfl] at hsub'
    omega
  have hex_2block : ∀ i₀ j₀ l₀, 1 ≤ j₀ → j₀ ≤ k - 1 → 1 ≤ l₀ → i₀ + l₀ ≤ k →
      ∃ u ∈ strictlyBalancedSpectrum (twoBBlockWord i₀ j₀ l₀ k) (2 * h),
        [tb, ta, tb] <+ u := by
    intro i₀ j₀ l₀ hj01 hj0k hl01 hi0l0
    obtain ⟨s₁, s₂, hs₁, hs₂, hss, hsd1, hsd2⟩ := exists_tb_split hh2 hhk hj01 hj0k
    let a₂ := min l₀ h
    let a₁ := min i₀ (h - a₂)
    let a₃ := h - a₂ - a₁
    have ha₂_ge : 1 ≤ a₂ := by omega
    have ha₃_le : a₃ ≤ k - i₀ - l₀ := by omega
    let u := taPow a₁ ++ tbPow s₁ ++ taPow a₂ ++ tbPow s₂ ++ taPow a₃
    refine ⟨u, exists_mem_strictlyBalancedSpectrum_fiveBlock (by omega) hss (min_le_left _ _)
      (min_le_left _ _) ha₃_le hsd1 hsd2, ?_⟩
    have hsub : taPow 0 ++ tbPow 1 ++ taPow 1 ++ tbPow 1 ++ taPow 0 <+ u :=
      (fiveBlock_sublist_iff le_rfl le_rfl le_rfl).mpr
        ⟨Nat.zero_le _, hs₁, ha₂_ge, hs₂, Nat.zero_le _⟩
    simpa [taPow_zero, tbPow_zero, taPow_succ, tbPow_succ] using hsub
  rcases twoBBlockWord_cases hil hj with ⟨a, ha, hw⟩ | ⟨i₁, j₁, l₁, hj₁1, hj₁k, hl₁1, hi₁l₁, hw⟩ <;>
    rcases twoBBlockWord_cases hi'l' hj' with ⟨a', ha', hw'⟩ |
      ⟨i₂, j₂, l₂, hj₂1, hj₂k, hl₂1, hi₂l₂, hw'⟩
  · rw [hw, hw'] at hspec ⊢
    have hq : ∀ p ≤ h,
        taPow p ++ tbPow h ++ taPow (h - p) ∈
          strictlyBalancedSpectrum (taPow a ++ tbPow k ++ taPow (k - a)) (2 * h) ↔
        taPow p ++ tbPow h ++ taPow (h - p) ∈
          strictlyBalancedSpectrum (taPow a' ++ tbPow k ++ taPow (k - a')) (2 * h) := by
      intro p _
      rw [hspec]
    have ha_eq := oneBBlock_eq_of_queries (by omega) hhk hk ha ha' hq
    subst ha_eq
    rfl
  · rw [hw, hw'] at hspec
    obtain ⟨u, hu, htb⟩ := hex_2block i₂ j₂ l₂ hj₂1 hj₂k hl₂1 hi₂l₂
    rw [← hspec] at hu
    exact (hnot_1block a ha ⟨u, hu, htb⟩).elim
  · rw [hw, hw'] at hspec
    obtain ⟨u, hu, htb⟩ := hex_2block i₁ j₁ l₁ hj₁1 hj₁k hl₁1 hi₁l₁
    rw [hspec] at hu
    exact (hnot_1block a' ha' ⟨u, hu, htb⟩).elim
  · rw [hw, hw'] at hspec ⊢
    have hlarge_iff : ∀ c₁ d₁ e₁, 1 ≤ d₁ → d₁ ≤ k - 1 → 1 ≤ c₁ → e₁ + c₁ ≤ k →
        ((∃ s₁ s₂, 1 ≤ s₁ ∧ 1 ≤ s₂ ∧ s₁ + s₂ = h ∧
          tbPow s₁ ++ taPow h ++ tbPow s₂ ∈
            strictlyBalancedSpectrum (twoBBlockWord e₁ d₁ c₁ k) (2 * h)) ↔ h ≤ c₁) := by
      intro c₁ d₁ e₁ hd1 hdk hc1 he
      constructor
      · rintro ⟨s₁, s₂, hs₁, hs₂, _, hmem⟩
        rw [mem_strictlyBalancedSpectrum_iff] at hmem
        have hsub : taPow 0 ++ tbPow s₁ ++ taPow h ++ tbPow s₂ ++ taPow 0 <+
            twoBBlockWord e₁ d₁ c₁ k := by
          simpa [taPow_zero] using hmem.1
        rw [twoBBlockWord_def, fiveBlock_sublist_iff hs₁ (by omega) hs₂] at hsub
        exact hsub.2.2.1
      · intro hhc
        obtain ⟨s₁, s₂, hs₁, hs₂, hss, hsd1, hsd2⟩ := exists_tb_split hh2 hhk hd1 hdk
        refine ⟨s₁, s₂, hs₁, hs₂, hss, ?_⟩
        simpa [taPow_zero] using
          exists_mem_strictlyBalancedSpectrum_fiveBlock (by omega) hss (Nat.zero_le _) hhc
            (Nat.zero_le _) hsd1 hsd2
    have hhl_iff : h ≤ l₁ ↔ h ≤ l₂ := by
      rw [← hlarge_iff l₁ j₁ i₁ hj₁1 hj₁k hl₁1 hi₁l₁,
        ← hlarge_iff l₂ j₂ i₂ hj₂1 hj₂k hl₂1 hi₂l₂, hspec]
    by_cases hl1h : h ≤ l₁
    · have hl2h : h ≤ l₂ := hhl_iff.mp hl1h
      obtain ⟨rfl, rfl, rfl⟩ := twoBBlock_largeL_eq hh2 hhk hk hj₁1 hj₁k hi₁l₁ hl1h
        hj₂1 hj₂k hi₂l₂ hl2h hspec
      rfl
    · have hl2h : l₂ < h := by
        by_contra hge
        have hge' : h ≤ l₂ := by omega
        exact hl1h (hhl_iff.mpr hge')
      obtain ⟨rfl, rfl, rfl⟩ := twoBBlock_smallL_eq hh2 hhk hk hj₁1 hj₁k hl₁1 (by omega) hi₁l₁
        hj₂1 hj₂k hl₂1 hl2h hi₂l₂ hspec
      rfl

/-- Odd-$k$ reconstruction theorem for strictly balanced words with at most two
$\mathtt{b}$-blocks. -/
theorem propjoel_odd {k : ℕ} (hk : Odd k) {w w' : List Bool}
    (hw : w ∈ {u | isStrictlyBalanced u ∧ u.length = 2 * k ∧
      ∃ i j l, i + l ≤ k ∧ j ≤ k ∧ u = twoBBlockWord i j l k})
    (hw' : w' ∈ {u | isStrictlyBalanced u ∧ u.length = 2 * k ∧
      ∃ i j l, i + l ≤ k ∧ j ≤ k ∧ u = twoBBlockWord i j l k})
    (hspec : strictlyBalancedSpectrum w (k + 1) = strictlyBalancedSpectrum w' (k + 1)) :
    w = w' := by
  rcases hw with ⟨hw_sb, hw_len, i, j, l, hil, hj, rfl⟩
  rcases hw' with ⟨hw'_sb, hw'_len, i', j', l', hi'l', hj', rfl⟩
  by_cases hk1 : k = 1
  · subst hk1
    have hmem : twoBBlockWord i j l 1 ∈ strictlyBalancedSpectrum (twoBBlockWord i j l 1) 2 := by
      rw [mem_strictlyBalancedSpectrum_iff]
      exact ⟨List.Sublist.refl _, hw_len, hw_sb⟩
    rw [hspec, mem_strictlyBalancedSpectrum_iff] at hmem
    exact hmem.1.eq_of_length (by omega)
  · obtain ⟨r, hr⟩ := hk
    have hr1 : 1 ≤ r := by omega
    have h2r : k + 1 = 2 * (r + 1) := by omega
    rw [h2r] at hspec
    exact twoBBlockWord_eq_of_strictlyBalancedSpectrum_eq (h := r + 1) (k := k)
      (by omega) (by omega) (by omega) hil hj hi'l' hj' hspec

/-- Even-$k$ reconstruction theorem for strictly balanced words with at most two
$\mathtt{b}$-blocks. -/
theorem propjoel_even {k : ℕ} (hk : Even k) {w w' : List Bool}
    (hw : w ∈ {u | isStrictlyBalanced u ∧ u.length = 2 * k ∧
      ∃ i j l, i + l ≤ k ∧ j ≤ k ∧ u = twoBBlockWord i j l k})
    (hw' : w' ∈ {u | isStrictlyBalanced u ∧ u.length = 2 * k ∧
      ∃ i j l, i + l ≤ k ∧ j ≤ k ∧ u = twoBBlockWord i j l k})
    (hspec : strictlyBalancedSpectrum w (k + 2) = strictlyBalancedSpectrum w' (k + 2)) :
    w = w' := by
  rcases hw with ⟨hw_sb, hw_len, i, j, l, hil, hj, rfl⟩
  rcases hw' with ⟨hw'_sb, hw'_len, i', j', l', hi'l', hj', rfl⟩
  by_cases hk2 : k ≤ 2
  · have hlen_eq : (twoBBlockWord i j l k).length = (twoBBlockWord i' j' l' k).length := by
      omega
    rcases Nat.le_or_eq_of_le_succ hk2 with hk1 | rfl
    · have hk0 : k = 0 := by
        obtain ⟨r, rfl⟩ := hk
        omega
      subst hk0
      rw [List.length_eq_zero_iff.mp hw_len, List.length_eq_zero_iff.mp hw'_len]
    · have hmem : twoBBlockWord i j l 2 ∈ strictlyBalancedSpectrum (twoBBlockWord i j l 2) 4 := by
        rw [mem_strictlyBalancedSpectrum_iff]
        exact ⟨List.Sublist.refl _, hw_len, hw_sb⟩
      rw [hspec, mem_strictlyBalancedSpectrum_iff] at hmem
      exact hmem.1.eq_of_length hlen_eq
  · obtain ⟨r, hr⟩ := hk
    have hr2 : 2 ≤ r := by omega
    have h2r : k + 2 = 2 * (r + 1) := by omega
    rw [h2r] at hspec
    exact twoBBlockWord_eq_of_strictlyBalancedSpectrum_eq (h := r + 1) (k := k)
      (by omega) (by omega) (by omega) hil hj hi'l' hj' hspec

/-- Combined reconstruction theorem for strictly balanced words with at most two
$\mathtt{b}$-blocks, for both odd and even $k$. -/
theorem propjoel {k : ℕ} {w w' : List Bool}
    (hw : w ∈ {u | isStrictlyBalanced u ∧ u.length = 2 * k ∧
      ∃ i j l, i + l ≤ k ∧ j ≤ k ∧ u = twoBBlockWord i j l k})
    (hw' : w' ∈ {u | isStrictlyBalanced u ∧ u.length = 2 * k ∧
      ∃ i j l, i + l ≤ k ∧ j ≤ k ∧ u = twoBBlockWord i j l k})
    (hspec : let k' := if Odd k then k + 1 else k + 2
      strictlyBalancedSpectrum w k' = strictlyBalancedSpectrum w' k') :
    w = w' := by
  rcases Nat.even_or_odd k with hk | hk
  · have hno : ¬ Odd k := Nat.not_odd_iff_even.mpr hk
    simp only [hno, ite_false] at hspec
    exact propjoel_even hk hw hw' hspec
  · simp only [hk, ite_true] at hspec
    exact propjoel_odd hk hw hw' hspec

end TwoBBlockWords

section Examples

/-- Counterexample refuting the second symmetric-difference identity in `reconstruct.tex`:
for `w₂ = (tb :: ta :: []) ^ 3` and `w₃ = (ta :: tb :: []) ^ 2 ++ [tb, ta]`, the symmetric
difference of their strictly balanced `4`-spectra is `{taPow 2 ++ tbPow 2, tbPow 2 ++ taPow 2,
[tb, ta, ta, tb]}` rather than `{[tb, ta, ta, tb]}`. -/
theorem reconstruct_symmDiff_counterexample :
    let w₂ : List Bool := wordPow [tb, ta] 3
    let w₃ : List Bool := altPow 2 ++ [tb, ta]
    symmDiff (strictlyBalancedSpectrum w₂ 4) (strictlyBalancedSpectrum w₃ 4) ≠
        {[tb, ta, ta, tb]} ∧
      symmDiff (strictlyBalancedSpectrum w₂ 4) (strictlyBalancedSpectrum w₃ 4) =
        {taPow 2 ++ tbPow 2, tbPow 2 ++ taPow 2, [tb, ta, ta, tb]} := by
  decide

/-- Symmetric-difference example for strictly balanced `4`-spectra: for `w₁ = altPow 3`,
`w₂ = wordPow [tb, ta] 3`, and `w₃ = altPow 2 ++ [tb, ta]`, the symmetric difference between
`w₁` and `w₂` is `{taPow 2 ++ tbPow 2, tbPow 2 ++ taPow 2}` and between `w₁` and `w₃` is
`{[tb, ta, ta, tb]}`. -/
theorem reconstruct_symmDiff_example :
    let w₁ : List Bool := altPow 3
    let w₂ : List Bool := wordPow [tb, ta] 3
    let w₃ : List Bool := altPow 2 ++ [tb, ta]
    symmDiff (strictlyBalancedSpectrum w₁ 4) (strictlyBalancedSpectrum w₂ 4) =
        {taPow 2 ++ tbPow 2, tbPow 2 ++ taPow 2} ∧
      symmDiff (strictlyBalancedSpectrum w₁ 4) (strictlyBalancedSpectrum w₃ 4) =
        {[tb, ta, ta, tb]} := by
  decide

end Examples

end Papers.arxiv_1904_09125

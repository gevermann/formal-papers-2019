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

public import PaperLib.Combinatorics.Words.SubwordSpectrum

/-!
# Core Definitions and Symmetries for $k$-Spectra of Weakly-$c$-Balanced Binary Words

This module sets up the binary alphabet $\Sigma = \{\mathtt{a}, \mathtt{b}\}$ modeled by `Bool`
(`ta := false`, `tb := true`), word powers, alternating words, weakly-$c$-balanced and
weakly-$0$-balanced ($\Sigma_{\mathrm{wzb}}$, represented by `isStrictlyBalanced`) words,
reversal and letter-renaming symmetries, $\theta$-palindromes, and basic $k$-spectrum counting
lemmas used throughout the formalization of `arXiv:1904.09125v2`.

## Main declarations

- `Papers.arxiv_1904_09125.ta`, `Papers.arxiv_1904_09125.tb`: the binary letters
  $\mathtt{a}$ (`false`) and $\mathtt{b}$ (`true`).
- `Papers.arxiv_1904_09125.flipWord`: the renaming morphism $\overline{\cdot}$ swapping
  $\mathtt{a}$ and $\mathtt{b}$.
- `Papers.arxiv_1904_09125.wordPow`, `Papers.arxiv_1904_09125.taPow`,
  `Papers.arxiv_1904_09125.tbPow`, `Papers.arxiv_1904_09125.altPrefix`,
  `Papers.arxiv_1904_09125.altPow`, `Papers.arxiv_1904_09125.altChoices`: word powers,
  prefixes of $(\mathtt{a}\mathtt{b})^\omega$,
  and $\{\mathtt{a}\mathtt{b}, \mathtt{b}\mathtt{a}\}^k$.
- `Papers.arxiv_1904_09125.isCBalanced`, `Papers.arxiv_1904_09125.isStrictlyBalanced`:
  weakly-$c$-balanced and weakly-$0$-balanced ($\Sigma_{\mathrm{wzb}}$) words.
- `Papers.arxiv_1904_09125.EquivUpToRevFlip`, `Papers.arxiv_1904_09125.thetaPalindrome`:
  equivalence under reversal and renaming, and $\theta$-palindromes ($w^R = \overline{w}$).

## Source correspondence

Corresponds to Section 2 (`prelims.tex`) of `arXiv:1904.09125v2`
(*k-Spectra of weakly-c-Balanced Words*):
- `prelims.tex:6-25`: `ta`, `tb`, `wordPow`, `isCBalanced`, `isStrictlyBalanced`
- `prelims.tex:39-55` (Definition 1): `List.kSpectrum`, `List.fullKSpectrum`
  (from `SubwordSpectrum`)
- `prelims.tex:69-86`: `flipWord`, `EquivUpToRevFlip`, symmetry of `kSpectrum` under
  reversal and renaming.

## Formalization notes

None in this module. (See `## Formalization Notes` in `README.md` for paper-wide notes.)
-/

public section

namespace Papers.arxiv_1904_09125

open scoped List

/-- The binary letter $\mathtt{a}$, represented as `false : Bool`. -/
abbrev ta : Bool := Bool.false

/-- The binary letter $\mathtt{b}$, represented as `true : Bool`. -/
abbrev tb : Bool := Bool.true

lemma ta_ne_tb : ta ≠ tb := by decide

lemma tb_ne_ta : tb ≠ ta := by decide

lemma eq_ta_or_tb (x : Bool) : x = ta ∨ x = tb := by cases x <;> simp

lemma count_ta_add_count_tb (w : List Bool) : w.count ta + w.count tb = w.length := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    cases x <;> simp [ta, tb] at ih ⊢ <;> omega

lemma sublist_eq_of_count_eq {u w : List Bool} (hsub : u <+ w) (ha : u.count ta = w.count ta)
    (hb : u.count tb = w.count tb) : u = w := by
  refine hsub.eq_of_length ?_
  have := count_ta_add_count_tb u
  have := count_ta_add_count_tb w
  omega

section Flip

/-- The renaming morphism $\overline{\cdot}$ on binary words swapping $\mathtt{a}$ and
$\mathtt{b}$. -/
@[expose] def flipWord (w : List Bool) : List Bool :=
  w.map Bool.not

lemma flipWord_def (w : List Bool) : flipWord w = w.map Bool.not := rfl

@[simp, grind =] lemma flipWord_nil : flipWord [] = [] := rfl

@[simp, grind =] lemma flipWord_cons (x : Bool) (w : List Bool) :
    flipWord (x :: w) = (!x) :: flipWord w := rfl

@[simp, grind =] lemma flipWord_append (u v : List Bool) :
    flipWord (u ++ v) = flipWord u ++ flipWord v := List.map_append

@[simp, grind =] lemma length_flipWord (w : List Bool) : (flipWord w).length = w.length := by
  simp [flipWord_def]

@[simp, grind =] lemma flipWord_flipWord (w : List Bool) : flipWord (flipWord w) = w := by
  simp [flipWord_def, Function.comp_def]

lemma flipWord_injective : Function.Injective flipWord :=
  Function.LeftInverse.injective flipWord_flipWord

@[simp] lemma flipWord_inj {u w : List Bool} : flipWord u = flipWord w ↔ u = w :=
  flipWord_injective.eq_iff

@[simp, grind =] lemma flipWord_reverse (w : List Bool) :
    (flipWord w).reverse = flipWord w.reverse := by
  simp [flipWord_def, List.map_reverse]

@[simp, grind =] lemma count_ta_flipWord (w : List Bool) :
    (flipWord w).count ta = w.count tb := by
  induction w with
  | nil => simp
  | cons x xs ih => cases x <;> simp [ta, tb, ih]

@[simp, grind =] lemma count_tb_flipWord (w : List Bool) :
    (flipWord w).count tb = w.count ta := by
  induction w with
  | nil => simp
  | cons x xs ih => cases x <;> simp [ta, tb, ih]

@[simp, grind =] lemma sublist_flipWord_iff {u w : List Bool} :
    flipWord u <+ flipWord w ↔ u <+ w := by
  constructor
  · intro h
    have h' := h.map Bool.not
    simpa [flipWord_def, List.map_map, Function.comp_def] using h'
  · exact List.Sublist.map Bool.not

lemma kSpectrum_flipWord (w : List Bool) (k : ℕ) :
    (flipWord w).kSpectrum k = (w.kSpectrum k).image flipWord := by
  simpa only [show flipWord = List.map Bool.not from rfl] using List.kSpectrum_map Bool.not w k

@[simp] lemma card_kSpectrum_flipWord (w : List Bool) (k : ℕ) :
    ((flipWord w).kSpectrum k).card = (w.kSpectrum k).card := by
  have hnot_inj : Function.Injective Bool.not := fun a b h ↦ by cases a <;> cases b <;> simp_all
  simpa [flipWord_def] using List.card_kSpectrum_map_of_injective hnot_inj w k

end Flip

section Powers

/-- Word power $u^n$: $n$-fold concatenation of a binary word $u$. -/
@[expose] def wordPow (u : List Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => u ++ wordPow u n

lemma wordPow_def (u : List Bool) (n : ℕ) :
    wordPow u n = match n with | 0 => [] | m + 1 => u ++ wordPow u m := by
  cases n <;> rfl

@[simp, grind =] lemma wordPow_zero (u : List Bool) : wordPow u 0 = [] := rfl

@[simp, grind =] lemma wordPow_succ (u : List Bool) (n : ℕ) :
    wordPow u (n + 1) = u ++ wordPow u n := rfl

lemma wordPow_add (u : List Bool) (m n : ℕ) :
    wordPow u (m + n) = wordPow u m ++ wordPow u n := by
  induction m with
  | zero => simp
  | succ m ih => simp [Nat.succ_add, ih, List.append_assoc]

lemma wordPow_succ' (u : List Bool) (n : ℕ) :
    wordPow u (n + 1) = wordPow u n ++ u := by
  have := wordPow_add u n 1
  simpa [wordPow_succ, wordPow_zero] using this

@[simp, grind =] lemma length_wordPow (u : List Bool) (n : ℕ) :
    (wordPow u n).length = n * u.length := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, Nat.succ_mul, Nat.add_comm]

@[simp, grind =] lemma count_wordPow (u : List Bool) (n : ℕ) (x : Bool) :
    (wordPow u n).count x = n * u.count x := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, Nat.succ_mul, Nat.add_comm]

@[simp, grind =] lemma flipWord_wordPow (u : List Bool) (n : ℕ) :
    flipWord (wordPow u n) = wordPow (flipWord u) n := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

lemma reverse_wordPow (u : List Bool) (n : ℕ) :
    (wordPow u n).reverse = wordPow u.reverse n := by
  induction n with
  | zero => simp
  | succ n ih => rw [wordPow_succ, List.reverse_append, ih, wordPow_succ']

/-- The unary word $\mathtt{a}^n$. -/
@[expose] def taPow (n : ℕ) : List Bool := List.replicate n ta

/-- The unary word $\mathtt{b}^n$. -/
@[expose] def tbPow (n : ℕ) : List Bool := List.replicate n tb

lemma taPow_def (n : ℕ) : taPow n = List.replicate n ta := rfl

lemma tbPow_def (n : ℕ) : tbPow n = List.replicate n tb := rfl

@[simp, grind =] lemma taPow_zero : taPow 0 = [] := rfl

@[simp, grind =] lemma tbPow_zero : tbPow 0 = [] := rfl

@[simp, grind =] lemma taPow_succ (n : ℕ) : taPow (n + 1) = ta :: taPow n := rfl

@[simp, grind =] lemma tbPow_succ (n : ℕ) : tbPow (n + 1) = tb :: tbPow n := rfl

lemma taPow_add (m n : ℕ) : taPow (m + n) = taPow m ++ taPow n := by
  rw [taPow_def, taPow_def, taPow_def, List.replicate_add]

lemma tbPow_add (m n : ℕ) : tbPow (m + n) = tbPow m ++ tbPow n := by
  rw [tbPow_def, tbPow_def, tbPow_def, List.replicate_add]

@[simp, grind =] lemma length_taPow (n : ℕ) : (taPow n).length = n := List.length_replicate

@[simp, grind =] lemma length_tbPow (n : ℕ) : (tbPow n).length = n := List.length_replicate

@[simp, grind =] lemma count_ta_taPow (n : ℕ) : (taPow n).count ta = n := by simp [taPow_def]

@[simp, grind =] lemma count_tb_taPow (n : ℕ) : (taPow n).count tb = 0 := by
  simp [taPow_def, List.count_replicate, ta, tb]

@[simp, grind =] lemma count_tb_tbPow (n : ℕ) : (tbPow n).count tb = n := by simp [tbPow_def]

@[simp, grind =] lemma count_ta_tbPow (n : ℕ) : (tbPow n).count ta = 0 := by
  simp [tbPow_def, List.count_replicate, ta, tb]

@[simp, grind =] lemma reverse_taPow (n : ℕ) : (taPow n).reverse = taPow n :=
  List.reverse_replicate

@[simp, grind =] lemma reverse_tbPow (n : ℕ) : (tbPow n).reverse = tbPow n :=
  List.reverse_replicate

@[simp, grind =] lemma flipWord_taPow (n : ℕ) : flipWord (taPow n) = tbPow n := by
  simp [flipWord_def, taPow_def, tbPow_def, ta, tb]

@[simp, grind =] lemma flipWord_tbPow (n : ℕ) : flipWord (tbPow n) = taPow n := by
  simp [flipWord_def, taPow_def, tbPow_def, ta, tb]

lemma sublist_taPow_iff {u : List Bool} {n : ℕ} :
    u <+ taPow n ↔ ∃ k ≤ n, u = taPow k := by
  rw [taPow_def, List.sublist_replicate_iff]
  simp only [taPow_def]

lemma sublist_tbPow_iff {u : List Bool} {n : ℕ} :
    u <+ tbPow n ↔ ∃ k ≤ n, u = tbPow k := by
  rw [tbPow_def, List.sublist_replicate_iff]
  simp only [tbPow_def]

lemma taPow_sublist_iff {w : List Bool} {n : ℕ} :
    taPow n <+ w ↔ n ≤ w.count ta := by
  simpa [taPow_def] using List.replicate_sublist_iff (a := ta) (n := n) (l := w)

lemma tbPow_sublist_iff {w : List Bool} {n : ℕ} :
    tbPow n <+ w ↔ n ≤ w.count tb := by
  simpa [tbPow_def] using List.replicate_sublist_iff (a := tb) (n := n) (l := w)

lemma taPow_mem_kSpectrum_iff {w : List Bool} {k : ℕ} :
    taPow k ∈ w.kSpectrum k ↔ k ≤ w.count ta := by
  rw [List.mem_kSpectrum_iff, taPow_sublist_iff, length_taPow]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, rfl⟩⟩

lemma tbPow_mem_kSpectrum_iff {w : List Bool} {k : ℕ} :
    tbPow k ∈ w.kSpectrum k ↔ k ≤ w.count tb := by
  rw [List.mem_kSpectrum_iff, tbPow_sublist_iff, length_tbPow]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, rfl⟩⟩

lemma sublist_taPow_append_tbPow_iff {u : List Bool} {p q : ℕ} :
    u <+ taPow p ++ tbPow q ↔ ∃ r s, r ≤ p ∧ s ≤ q ∧ u = taPow r ++ tbPow s := by
  rw [List.sublist_append_iff]
  constructor
  · rintro ⟨u₁, u₂, hu, hu₁, hu₂⟩
    obtain ⟨r, hr, rfl⟩ := sublist_taPow_iff.mp hu₁
    obtain ⟨s, hs, rfl⟩ := sublist_tbPow_iff.mp hu₂
    exact ⟨r, s, hr, hs, hu⟩
  · rintro ⟨r, s, hr, hs, rfl⟩
    exact ⟨taPow r, tbPow s, rfl, sublist_taPow_iff.mpr ⟨r, hr, rfl⟩,
      sublist_tbPow_iff.mpr ⟨s, hs, rfl⟩⟩

lemma taPow_append_tbPow_inj {r₁ s₁ r₂ s₂ : ℕ}
    (h : taPow r₁ ++ tbPow s₁ = taPow r₂ ++ tbPow s₂) : r₁ = r₂ ∧ s₁ = s₂ := by
  have ha := congrArg (List.count ta) h
  have hb := congrArg (List.count tb) h
  simp only [List.count_append, count_ta_taPow, count_ta_tbPow, count_tb_taPow,
    count_tb_tbPow, Nat.add_zero, Nat.zero_add] at ha hb
  exact ⟨ha, hb⟩

lemma tbPow_append_taPow_inj {r₁ s₁ r₂ s₂ : ℕ}
    (h : tbPow r₁ ++ taPow s₁ = tbPow r₂ ++ taPow s₂) : r₁ = r₂ ∧ s₁ = s₂ := by
  have h' := congrArg flipWord h
  simp only [flipWord_append, flipWord_tbPow, flipWord_taPow] at h'
  exact taPow_append_tbPow_inj h'

/-- Exact description of `(taPow p ++ tbPow q).kSpectrum ℓ`. -/
lemma mem_kSpectrum_taPow_append_tbPow_iff {u : List Bool} {p q ℓ : ℕ} :
    u ∈ (taPow p ++ tbPow q).kSpectrum ℓ ↔
      ∃ r s, r ≤ p ∧ s ≤ q ∧ r + s = ℓ ∧ u = taPow r ++ tbPow s := by
  rw [List.mem_kSpectrum_iff, sublist_taPow_append_tbPow_iff]
  constructor
  · rintro ⟨⟨r, s, hr, hs, rfl⟩, hlen⟩
    simp only [List.length_append, length_taPow, length_tbPow] at hlen
    exact ⟨r, s, hr, hs, hlen, rfl⟩
  · rintro ⟨r, s, hr, hs, hrs, rfl⟩
    exact ⟨⟨r, s, hr, hs, rfl⟩, by simp [hrs]⟩

/-- For `p ≥ ℓ` and `q ≥ ℓ`, the `ℓ`-spectrum of `taPow p ++ tbPow q` has cardinality `ℓ + 1`. -/
lemma card_kSpectrum_taPow_append_tbPow {p q ℓ : ℕ} (hp : ℓ ≤ p) (hq : ℓ ≤ q) :
    ((taPow p ++ tbPow q).kSpectrum ℓ).card = ℓ + 1 := by
  let f : Fin (ℓ + 1) → List Bool := fun r ↦ taPow r.1 ++ tbPow (ℓ - r.1)
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ h
    ext
    exact (taPow_append_tbPow_inj h).1
  have himg : (taPow p ++ tbPow q).kSpectrum ℓ = Finset.univ.image f := by
    ext u
    rw [mem_kSpectrum_taPow_append_tbPow_iff, Finset.mem_image]
    constructor
    · rintro ⟨r, s, hr, hs, hrs, rfl⟩
      refine ⟨⟨r, by omega⟩, Finset.mem_univ _, ?_⟩
      simp [f, show s = ℓ - r by omega]
    · rintro ⟨r, _, rfl⟩
      exact ⟨r.1, ℓ - r.1, by omega, by omega, by omega, rfl⟩
  rw [himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

/-- For `k ≤ p` and `k ≤ q`, `tbPow q ++ taPow p` has `k`-spectrum of cardinality `k + 1`. -/
lemma card_kSpectrum_tbPow_append_taPow {p q ℓ : ℕ} (hp : ℓ ≤ p) (hq : ℓ ≤ q) :
    ((tbPow q ++ taPow p).kSpectrum ℓ).card = ℓ + 1 := by
  have hrev : (tbPow q ++ taPow p).reverse = taPow p ++ tbPow q := by simp
  rw [← List.card_kSpectrum_reverse, hrev, card_kSpectrum_taPow_append_tbPow hp hq]

end Powers

section Balanced

/-- A word $w \in \{\mathtt{a}, \mathtt{b}\}^*$ is weakly-$c$-balanced if $||w|_{\mathtt{a}} -
|w|_{\mathtt{b}}| = c$. -/
@[expose] def isCBalanced (c : ℕ) (w : List Bool) : Prop :=
  Int.natAbs ((w.count ta : ℤ) - (w.count tb : ℤ)) = c

lemma isCBalanced_def (c : ℕ) (w : List Bool) :
    isCBalanced c w = (Int.natAbs ((w.count ta : ℤ) - (w.count tb : ℤ)) = c) := rfl

instance instDecidableIsCBalanced (c : ℕ) (w : List Bool) : Decidable (isCBalanced c w) :=
  inferInstanceAs (Decidable (Int.natAbs ((w.count ta : ℤ) - (w.count tb : ℤ)) = c))

lemma isCBalanced_iff_counts {c : ℕ} {w : List Bool} :
    isCBalanced c w ↔ w.count ta = w.count tb + c ∨ w.count tb = w.count ta + c := by
  rw [isCBalanced_def]
  omega

@[simp] lemma isCBalanced_reverse (c : ℕ) (w : List Bool) :
    isCBalanced c w.reverse ↔ isCBalanced c w := by
  simp [isCBalanced_def]

@[simp] lemma isCBalanced_flipWord (c : ℕ) (w : List Bool) :
    isCBalanced c (flipWord w) ↔ isCBalanced c w := by
  rw [isCBalanced_def, isCBalanced_def, count_ta_flipWord, count_tb_flipWord]
  omega

/-- A word $w \in \{\mathtt{a}, \mathtt{b}\}^*$ is weakly-$0$-balanced
($w \in \Sigma_{\mathrm{wzb}}^*$,
called strictly balanced in v1) if $|w|_{\mathtt{a}} = |w|_{\mathtt{b}}$. -/
@[expose] def isStrictlyBalanced (w : List Bool) : Prop :=
  w.count ta = w.count tb

lemma isStrictlyBalanced_def (w : List Bool) :
    isStrictlyBalanced w = (w.count ta = w.count tb) := rfl

instance instDecidableIsStrictlyBalanced (w : List Bool) : Decidable (isStrictlyBalanced w) :=
  inferInstanceAs (Decidable (w.count ta = w.count tb))

@[simp] lemma isCBalanced_zero_iff_isStrictlyBalanced {w : List Bool} :
    isCBalanced 0 w ↔ isStrictlyBalanced w := by
  rw [isCBalanced_iff_counts, isStrictlyBalanced_def]
  omega

@[simp] lemma isStrictlyBalanced_reverse (w : List Bool) :
    isStrictlyBalanced w.reverse ↔ isStrictlyBalanced w := by
  simp [isStrictlyBalanced_def]

@[simp] lemma isStrictlyBalanced_flipWord (w : List Bool) :
    isStrictlyBalanced (flipWord w) ↔ isStrictlyBalanced w := by
  rw [isStrictlyBalanced_def, isStrictlyBalanced_def, count_ta_flipWord, count_tb_flipWord, eq_comm]

lemma length_of_isStrictlyBalanced {w : List Bool} (hw : isStrictlyBalanced w) :
    w.length = 2 * w.count ta := by
  have h1 := count_ta_add_count_tb w
  rw [isStrictlyBalanced_def] at hw
  omega

lemma counts_of_isStrictlyBalanced_length {w : List Bool} {k : ℕ}
    (hw : isStrictlyBalanced w) (hlen : w.length = 2 * k) :
    w.count ta = k ∧ w.count tb = k := by
  have h1 := count_ta_add_count_tb w
  rw [isStrictlyBalanced_def] at hw
  omega

lemma counts_of_isCBalanced_length {c k : ℕ} {w : List Bool} (hc : c ≤ k)
    (hw : isCBalanced c w) (hlen : w.length = 2 * k - c) :
    (w.count ta = k ∧ w.count tb = k - c) ∨ (w.count ta = k - c ∧ w.count tb = k) := by
  have hsum := count_ta_add_count_tb w
  rw [isCBalanced_iff_counts] at hw
  omega

end Balanced

section Alternating

/-- Prefix of length $n$ of the infinite alternating word $(\mathtt{a}\mathtt{b})^\omega$. -/
@[expose] def altPrefix (n : ℕ) : List Bool :=
  List.ofFn fun i : Fin n ↦ decide (i.1 % 2 = 1)

lemma altPrefix_def (n : ℕ) :
    altPrefix n = List.ofFn fun i : Fin n ↦ decide (i.1 % 2 = 1) := rfl

@[simp, grind =] lemma length_altPrefix (n : ℕ) : (altPrefix n).length = n := by
  simp [altPrefix_def]

@[simp, grind =] lemma altPrefix_zero : altPrefix 0 = [] := by
  simp [altPrefix_def]

lemma getElem_altPrefix {n i : ℕ} (hi : i < n) :
    (altPrefix n)[i]'(by simpa using hi) = decide (i % 2 = 1) := by
  simp [altPrefix_def]

lemma altPrefix_succ_eq_append (n : ℕ) :
    altPrefix (n + 1) = altPrefix n ++ [decide (n % 2 = 1)] := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [length_altPrefix] at hi₁
  by_cases h : i < n
  · rw [getElem_altPrefix (by omega), List.getElem_append_left (by simp [h]),
      getElem_altPrefix h]
  · have hin : i = n := by omega
    subst i
    rw [getElem_altPrefix (Nat.lt_succ_self _), List.getElem_append_right (by simp)]
    simp

/-- The strictly balanced alternating word $(\mathtt{a}\mathtt{b})^k$. -/
@[expose] def altPow (k : ℕ) : List Bool :=
  wordPow [ta, tb] k

lemma altPow_def (k : ℕ) : altPow k = wordPow [ta, tb] k := rfl

@[simp, grind =] lemma altPow_zero : altPow 0 = [] := rfl

@[simp, grind =] lemma altPow_succ (k : ℕ) : altPow (k + 1) = [ta, tb] ++ altPow k := rfl

lemma altPow_add (m n : ℕ) : altPow (m + n) = altPow m ++ altPow n :=
  wordPow_add _ m n

@[simp, grind =] lemma length_altPow (k : ℕ) : (altPow k).length = 2 * k := by
  simp [altPow_def, Nat.mul_comm]

@[simp, grind =] lemma count_ta_altPow (k : ℕ) : (altPow k).count ta = k := by
  simp [altPow_def, ta, tb]

@[simp, grind =] lemma count_tb_altPow (k : ℕ) : (altPow k).count tb = k := by
  simp [altPow_def, ta, tb]

lemma isStrictlyBalanced_altPow (k : ℕ) : isStrictlyBalanced (altPow k) := by
  simp [isStrictlyBalanced_def]

lemma altPrefix_two_mul (k : ℕ) : altPrefix (2 * k) = altPow k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, altPrefix_succ_eq_append, altPrefix_succ_eq_append, ih]
    conv_rhs => rw [altPow_def, wordPow_succ', ← altPow_def]
    have h0 : (2 * k) % 2 = 0 := by omega
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    simp [ta, tb, h0, h1, List.append_assoc]

lemma altPrefix_two_mul_add_one (k : ℕ) : altPrefix (2 * k + 1) = altPow k ++ [ta] := by
  rw [altPrefix_succ_eq_append, altPrefix_two_mul]
  have h0 : (2 * k) % 2 = 0 := by omega
  simp [ta, h0]

lemma altPrefix_adjacent_ne {n i : ℕ} (hi : i + 1 < n) :
    (altPrefix n)[i]'(by simp; omega) ≠ (altPrefix n)[i + 1]'(by simp; omega) := by
  rw [getElem_altPrefix (by omega), getElem_altPrefix hi]
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h, Nat.add_mod]

/-- The set $\{\mathtt{a}\mathtt{b}, \mathtt{b}\mathtt{a}\}^k$ of length-$2k$ words formed by $k$
blocks from $\{\mathtt{a}\mathtt{b}, \mathtt{b}\mathtt{a}\}$. -/
@[expose] def altChoices : ℕ → Finset (List Bool)
  | 0 => {[]}
  | k + 1 => (altChoices k).biUnion fun u ↦ {[ta, tb] ++ u, [tb, ta] ++ u}

lemma altChoices_zero : altChoices 0 = {[]} := rfl

lemma altChoices_succ (k : ℕ) :
    altChoices (k + 1) = (altChoices k).biUnion fun u ↦ {[ta, tb] ++ u, [tb, ta] ++ u} := rfl

lemma mem_altChoices_zero {u : List Bool} : u ∈ altChoices 0 ↔ u = [] :=
  Finset.mem_singleton

lemma mem_altChoices_succ {k : ℕ} {u : List Bool} :
    u ∈ altChoices (k + 1) ↔
      ∃ v ∈ altChoices k, u = [ta, tb] ++ v ∨ u = [tb, ta] ++ v := by
  simp [altChoices_succ]

lemma mem_altChoices_succ_right {k : ℕ} {u : List Bool} :
    u ∈ altChoices (k + 1) ↔
      ∃ v ∈ altChoices k, u = v ++ [ta, tb] ∨ u = v ++ [tb, ta] := by
  induction k generalizing u with
  | zero =>
    simp [mem_altChoices_succ, mem_altChoices_zero]
  | succ k ih =>
    rw [mem_altChoices_succ]
    constructor
    · rintro ⟨v, hv, rfl | rfl⟩
      · obtain ⟨w, hw, rfl | rfl⟩ := (ih (u := v)).mp hv
        · exact ⟨[ta, tb] ++ w, mem_altChoices_succ.mpr ⟨w, hw, Or.inl rfl⟩, Or.inl (by simp)⟩
        · exact ⟨[ta, tb] ++ w, mem_altChoices_succ.mpr ⟨w, hw, Or.inl rfl⟩, Or.inr (by simp)⟩
      · obtain ⟨w, hw, rfl | rfl⟩ := (ih (u := v)).mp hv
        · exact ⟨[tb, ta] ++ w, mem_altChoices_succ.mpr ⟨w, hw, Or.inr rfl⟩, Or.inl (by simp)⟩
        · exact ⟨[tb, ta] ++ w, mem_altChoices_succ.mpr ⟨w, hw, Or.inr rfl⟩, Or.inr (by simp)⟩
    · rintro ⟨v, hv, rfl | rfl⟩
      · obtain ⟨w, hw, rfl | rfl⟩ := mem_altChoices_succ.mp hv
        · exact ⟨w ++ [ta, tb], (ih (u := w ++ [ta, tb])).mpr ⟨w, hw, Or.inl rfl⟩,
            Or.inl (by simp)⟩
        · exact ⟨w ++ [ta, tb], (ih (u := w ++ [ta, tb])).mpr ⟨w, hw, Or.inl rfl⟩,
            Or.inr (by simp)⟩
      · obtain ⟨w, hw, rfl | rfl⟩ := mem_altChoices_succ.mp hv
        · exact ⟨w ++ [tb, ta], (ih (u := w ++ [tb, ta])).mpr ⟨w, hw, Or.inr rfl⟩,
            Or.inl (by simp)⟩
        · exact ⟨w ++ [tb, ta], (ih (u := w ++ [tb, ta])).mpr ⟨w, hw, Or.inr rfl⟩,
            Or.inr (by simp)⟩

lemma length_of_mem_altChoices {k : ℕ} {u : List Bool} (hu : u ∈ altChoices k) :
    u.length = 2 * k := by
  induction k generalizing u with
  | zero => simp [mem_altChoices_zero.mp hu]
  | succ k ih =>
    obtain ⟨v, hv, rfl | rfl⟩ := mem_altChoices_succ.mp hu <;>
      simp [ih hv, Nat.mul_succ]

lemma isStrictlyBalanced_of_mem_altChoices {k : ℕ} {u : List Bool} (hu : u ∈ altChoices k) :
    isStrictlyBalanced u := by
  induction k generalizing u with
  | zero => simp [mem_altChoices_zero.mp hu, isStrictlyBalanced_def]
  | succ k ih =>
    obtain ⟨v, hv, rfl | rfl⟩ := mem_altChoices_succ.mp hu <;>
      have hv' := ih hv <;> simp [isStrictlyBalanced_def] at hv' ⊢ <;> omega

lemma altPow_mem_altChoices (k : ℕ) : altPow k ∈ altChoices k := by
  induction k with
  | zero => exact mem_altChoices_zero.mpr rfl
  | succ k ih => exact mem_altChoices_succ.mpr ⟨altPow k, ih, Or.inl rfl⟩

lemma flipWord_mem_altChoices {k : ℕ} {u : List Bool} (hu : u ∈ altChoices k) :
    flipWord u ∈ altChoices k := by
  induction k generalizing u with
  | zero => simp [mem_altChoices_zero.mp hu, mem_altChoices_zero]
  | succ k ih =>
    obtain ⟨v, hv, rfl | rfl⟩ := mem_altChoices_succ.mp hu
    · exact mem_altChoices_succ.mpr ⟨flipWord v, ih hv, Or.inr (by simp [ta, tb])⟩
    · exact mem_altChoices_succ.mpr ⟨flipWord v, ih hv, Or.inl (by simp [ta, tb])⟩

lemma reverse_mem_altChoices {k : ℕ} {u : List Bool} (hu : u ∈ altChoices k) :
    u.reverse ∈ altChoices k := by
  induction k generalizing u with
  | zero => simp [mem_altChoices_zero.mp hu, mem_altChoices_zero]
  | succ k ih =>
    obtain ⟨v, hv, rfl | rfl⟩ := mem_altChoices_succ.mp hu
    · exact mem_altChoices_succ_right.mpr ⟨v.reverse, ih hv, Or.inr (by simp)⟩
    · exact mem_altChoices_succ_right.mpr ⟨v.reverse, ih hv, Or.inl (by simp)⟩

end Alternating

section Symmetries

/-- Two binary words are equivalent up to reversal and letter renaming ($\overline{\cdot}$). -/
@[expose] def EquivUpToRevFlip (w₁ w₂ : List Bool) : Prop :=
  w₂ = w₁ ∨ w₂ = w₁.reverse ∨ w₂ = flipWord w₁ ∨ w₂ = (flipWord w₁).reverse

lemma equivUpToRevFlip_def (w₁ w₂ : List Bool) :
    EquivUpToRevFlip w₁ w₂ =
      (w₂ = w₁ ∨ w₂ = w₁.reverse ∨ w₂ = flipWord w₁ ∨ w₂ = (flipWord w₁).reverse) := rfl

lemma equivUpToRevFlip_refl (w : List Bool) : EquivUpToRevFlip w w := Or.inl rfl

lemma equivUpToRevFlip_symm {w₁ w₂ : List Bool} (h : EquivUpToRevFlip w₁ w₂) :
    EquivUpToRevFlip w₂ w₁ := by
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (List.reverse_reverse _).symm)
  · exact Or.inr (Or.inr (Or.inl (flipWord_flipWord _).symm))
  · exact Or.inr (Or.inr (Or.inr (by simp)))

lemma equivUpToRevFlip_trans {w₁ w₂ w₃ : List Bool}
    (h₁ : EquivUpToRevFlip w₁ w₂) (h₂ : EquivUpToRevFlip w₂ w₃) :
    EquivUpToRevFlip w₁ w₃ := by
  rcases h₁ with rfl | rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl | rfl <;>
    simp only [EquivUpToRevFlip, List.reverse_reverse, flipWord_flipWord, flipWord_reverse] <;>
    tauto

lemma card_kSpectrum_eq_of_equivUpToRevFlip {w₁ w₂ : List Bool}
    (h : EquivUpToRevFlip w₁ w₂) (k : ℕ) :
    (w₁.kSpectrum k).card = (w₂.kSpectrum k).card := by
  rcases h with rfl | rfl | rfl | rfl <;> simp

lemma length_of_equivUpToRevFlip {w₁ w₂ : List Bool} (h : EquivUpToRevFlip w₁ w₂) :
    w₂.length = w₁.length := by
  rcases h with rfl | rfl | rfl | rfl <;> simp

lemma isCBalanced_of_equivUpToRevFlip {c : ℕ} {w₁ w₂ : List Bool}
    (h : EquivUpToRevFlip w₁ w₂) : isCBalanced c w₂ ↔ isCBalanced c w₁ := by
  rcases h with rfl | rfl | rfl | rfl <;> simp

lemma isStrictlyBalanced_of_equivUpToRevFlip {w₁ w₂ : List Bool}
    (h : EquivUpToRevFlip w₁ w₂) : isStrictlyBalanced w₂ ↔ isStrictlyBalanced w₁ := by
  rcases h with rfl | rfl | rfl | rfl <;> simp

lemma equivUpToRevFlip_starts_ta {w : List Bool} (hw : w ≠ []) :
    ∃ w', EquivUpToRevFlip w w' ∧ w'.head? = some ta := by
  cases h : w with
  | nil => exact (hw h).elim
  | cons x xs =>
    cases x
    · exact ⟨ta :: xs, equivUpToRevFlip_refl _, rfl⟩
    · refine ⟨flipWord (tb :: xs), Or.inr (Or.inr (Or.inl rfl)), ?_⟩
      simp [ta, tb]

/-- A binary word $w$ is a $\theta$-palindrome (with respect to the renaming antimorphism
$\theta(u) = \overline{u}^R$) if $w^R = \overline{w}$. -/
@[expose] def thetaPalindrome (w : List Bool) : Prop :=
  w.reverse = flipWord w

lemma thetaPalindrome_def (w : List Bool) :
    thetaPalindrome w = (w.reverse = flipWord w) := rfl

lemma isStrictlyBalanced_of_thetaPalindrome {w : List Bool} (h : thetaPalindrome w) :
    isStrictlyBalanced w := by
  have hc := congrArg (List.count ta) h
  simp only [List.count_reverse, count_ta_flipWord] at hc
  exact hc

end Symmetries

end Papers.arxiv_1904_09125

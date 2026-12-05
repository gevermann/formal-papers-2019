module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Titus Dose, "P-Optimal Proof Systems for
   Each NP-Set but no Complete Disjoint NP-Pairs Relative to an Oracle", lipics-mfcs-2019-47,
   DOI: https://doi.org/10.4230/LIPIcs.MFCS.2019.47. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2019_47.StageHistory
import Mathlib.Tactic.Linarith

/-!
# Query Closures and Claims 11–14

This module builds the technical machinery for the diagonalization step:
* `gamma`: runtime bound `(n ^ r + r) ^ (i + j) + i + j` and asymptotic choice of `n = p^k`;
* `lexKey`: MSB-first binary key for lexicographic minimality on fixed-length `PartialOracle`s;
* `extendLevel`: level-wise oracle extensions preserving `IsValid`;
* **Claim 11** (`claim11_1`, `claim11_2`): characterization of words in `u_z ∩ Σ^{>n}`;
* **Claim 12** (`claim12_general`): geometric length bounds on `Q_orig` and `Q_full` (where
  `Q_full` additionally closes under accepting `K`-computation paths, repairing the edge case in
  literal Claim 14);
* **Claim 13** (`claim13_conflict_at_n`): minimal conflicts occur at length `n`;
* **Repaired Claim 14** (`claim14_extend`): unified extension theorem covering both `(t_s, Q_orig)`
  and `(t_{s'-1}, Q_full)`.

## Main definitions

* `gamma`: runtime bound `(n ^ r + r) ^ (i + j) + i + j`.
* `lexKey`: MSB-first binary value for lexicographic minimality on fixed-length `PartialOracle`s.
* `queryClosureSeq`, `queryClosure`, `stepOrig`, `stepFull`: finite query closures `Q_orig`,
  `Q_full`.
* `QuerySetsConflict`: conflict predicate on query sets.

## Main results

* `claim11_1`, `claim11_2`: Claim 11.
* `claim12_general`: Claim 12 for both `Q_orig` and `Q_full`.
* `claim13_conflict_at_n`: Claim 13.
* `claim14_extend`: Repaired Claim 14.
-/

public section

namespace Papers.lipics_mfcs_2019_47

/-! ### Runtime bound `gamma` and asymptotic choice of `n = p^k` -/

/-- Upper bound `γ(n) = (n^r + r)^(i + j) + i + j` on the combined runtime of `F_r(0^n)` and
`M_i(F_r(0^n))` / `M_j(F_r(0^n))`. -/
def gamma (i j r n : ℕ) : ℕ := (n ^ r + r) ^ (i + j) + i + j

theorem gamma_eq (i j r n : ℕ) : gamma i j r n = (n ^ r + r) ^ (i + j) + i + j := by rfl

theorem poly_lt_two_pow_sub_three (c e : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, c * n ^ e < 2 ^ (n - 3) := by
  let B : ℕ := max 1 (c * (2 * e + 5) ^ e)
  refine ⟨(e + 1) * B + 3, fun n hn => ?_⟩
  let m : ℕ := (n - 3) / (e + 1)
  have hm_ge : B ≤ m := by
    have h1 : (e + 1) * B ≤ n - 3 := by omega
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos e)).mpr (by rw [mul_comm]; exact h1)
  have hm_pos : 1 ≤ m := le_trans (le_max_left _ _) hm_ge
  have hmul_le : (e + 1) * m ≤ n - 3 := Nat.mul_div_le (n - 3) (e + 1)
  have hlt_succ : n - 3 < (e + 1) * (m + 1) := by
    have hdiv := Nat.lt_div_mul_add (a := n - 3) (Nat.succ_pos e)
    change n - 3 < m * (e + 1) + (e + 1) at hdiv
    nlinarith
  have hn_le : n ≤ (2 * e + 5) * m := by
    have h3 : n ≤ (e + 1) * (m + 1) + 3 := by omega
    nlinarith
  have hpow_le : n ^ e ≤ (2 * e + 5) ^ e * m ^ e := by
    calc n ^ e ≤ ((2 * e + 5) * m) ^ e := Nat.pow_le_pow_left hn_le e
      _ = (2 * e + 5) ^ e * m ^ e := mul_pow _ _ _
  have hc_le : c * n ^ e ≤ B * m ^ e := by
    calc c * n ^ e ≤ c * ((2 * e + 5) ^ e * m ^ e) := Nat.mul_le_mul_left c hpow_le
      _ = (c * (2 * e + 5) ^ e) * m ^ e := by ring
      _ ≤ B * m ^ e := Nat.mul_le_mul_right _ (le_max_right _ _)
  have hB_lt : B < 2 ^ m := lt_of_le_of_lt hm_ge Nat.lt_two_pow_self
  have hm_pow : m ^ e ≤ 2 ^ (m * e) := by
    calc m ^ e ≤ (2 ^ m) ^ e := Nat.pow_le_pow_left (le_of_lt Nat.lt_two_pow_self) e
      _ = 2 ^ (m * e) := (pow_mul 2 m e).symm
  have hprod_lt : B * m ^ e < 2 ^ ((e + 1) * m) := by
    have hpos_me : 0 < 2 ^ (m * e) := Nat.two_pow_pos _
    calc B * m ^ e ≤ B * 2 ^ (m * e) := Nat.mul_le_mul_left B hm_pow
      _ < 2 ^ m * 2 ^ (m * e) := Nat.mul_lt_mul_of_pos_right hB_lt hpos_me
      _ = 2 ^ (m + m * e) := (pow_add 2 m (m * e)).symm
      _ = 2 ^ ((e + 1) * m) := by ring_nf
  exact lt_of_le_of_lt hc_le (lt_of_lt_of_le hprod_lt (Nat.pow_le_pow_right (by omega) hmul_le))

theorem exists_diag_len {i j r p : ℕ} (hr : 1 ≤ r) (hp : 3 ≤ p) (L : ℕ) :
    ∃ k ≥ 1,
      let n := p ^ k
      3 ≤ n ∧ L ≤ 2 ^ n - 1 ∧
      2 ^ (n + 1) * gamma i j r n < 2 ^ (2 * n - 2) := by
  let C : ℕ := 2 ^ (i + j) + i + j + 1
  let E : ℕ := r * (i + j)
  obtain ⟨N, hN⟩ := poly_lt_two_pow_sub_three C E
  let k : ℕ := max 1 (max N (max r (L + 1)))
  have hk1 : 1 ≤ k := le_max_left _ _
  have hkN : N ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
  have hkr : r ≤ k := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hkL : L + 1 ≤ k :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine ⟨k, hk1, ?_⟩
  dsimp only
  set n := p ^ k
  have hk_le_n : k ≤ n := le_of_lt (Nat.lt_pow_self (by omega : 1 < p))
  have hn3 : 3 ≤ n := le_trans hp (Nat.le_self_pow (by omega) p)
  have hL_le : L ≤ 2 ^ n - 1 := by
    have hlt : n < 2 ^ n := Nat.lt_two_pow_self
    omega
  have hnr : r ≤ n ^ r := le_trans (le_trans hkr hk_le_n) (Nat.le_self_pow (by omega) n)
  have hgamma_le : gamma i j r n ≤ C * n ^ E := by
    have h1 : n ^ r + r ≤ 2 * n ^ r := by omega
    have h2 : (n ^ r + r) ^ (i + j) ≤ 2 ^ (i + j) * n ^ E := by
      calc (n ^ r + r) ^ (i + j) ≤ (2 * n ^ r) ^ (i + j) := Nat.pow_le_pow_left h1 _
        _ = 2 ^ (i + j) * (n ^ r) ^ (i + j) := mul_pow _ _ _
        _ = 2 ^ (i + j) * n ^ E := by rw [← pow_mul]
    have h3 : 1 ≤ n ^ E := Nat.one_le_pow _ _ (by omega)
    unfold gamma C
    nlinarith
  have hlt_sub : gamma i j r n < 2 ^ (n - 3) :=
    lt_of_le_of_lt hgamma_le (hN n (le_trans hkN hk_le_n))
  have hmul : 2 ^ (n + 1) * gamma i j r n < 2 ^ (2 * n - 2) := by
    have h1 : 2 ^ (n + 1) * gamma i j r n < 2 ^ (n + 1) * 2 ^ (n - 3) :=
      Nat.mul_lt_mul_of_pos_left hlt_sub (Nat.two_pow_pos _)
    have hexp : (n + 1) + (n - 3) = 2 * n - 2 := by omega
    rwa [← pow_add, hexp] at h1
  exact ⟨hn3, hL_le, hmul⟩

theorem sum_runtime_le_gamma_left {i j r n : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hr : 1 ≤ r)
    (hn : 3 ≤ n) :
    (n ^ r + r) + ((n ^ r + r) ^ i + i) ≤ gamma i j r n := by
  set A := n ^ r + r
  have hA2 : 2 ≤ A := by
    have : n ≤ n ^ r := Nat.le_self_pow (by omega) n
    omega
  have hA1 : 1 ≤ A ^ i := Nat.one_le_pow _ _ (by omega)
  have hA_le_Ai : A ≤ A ^ i := Nat.le_self_pow (by omega) A
  have hpow : A + A ^ i ≤ A ^ (i + j) := by
    calc A + A ^ i ≤ 2 * A ^ i := by omega
      _ ≤ A * A ^ i := Nat.mul_le_mul_right _ hA2
      _ = A ^ (i + 1) := by rw [pow_succ']
      _ ≤ A ^ (i + j) := Nat.pow_le_pow_right (by omega) (by omega)
  change A + (A ^ i + i) ≤ A ^ (i + j) + i + j
  omega

theorem sum_runtime_le_gamma_right {i j r n : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hr : 1 ≤ r)
    (hn : 3 ≤ n) :
    (n ^ r + r) + ((n ^ r + r) ^ j + j) ≤ gamma i j r n := by
  have := sum_runtime_le_gamma_left hj hi hr hn
  unfold gamma at this ⊢
  rw [Nat.add_comm j i] at this
  omega

theorem lt_gamma {i j r n : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hr : 1 ≤ r) (hn : 3 ≤ n) :
    n < gamma i j r n := by
  have h := sum_runtime_le_gamma_left hi hj hr hn
  have hnr : n ≤ n ^ r := Nat.le_self_pow (by omega) n
  omega

/-! ### Lexicographic key `lexKey` and minimal fixed-length valid partial oracles -/

/-- MSB-first binary value of a bit list, giving lexicographic order on fixed-length partial
oracles. -/
def lexKey : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 2 ^ bs.length else 0) + lexKey bs

theorem lexKey_lt_two_pow (u : List Bool) : lexKey u < 2 ^ u.length := by
  induction u with
  | nil => simp [lexKey]
  | cons b bs ih =>
    simp only [lexKey, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

theorem lexKey_append (a b : List Bool) :
    lexKey (a ++ b) = lexKey a * 2 ^ b.length + lexKey b := by
  induction a with
  | nil => simp [lexKey]
  | cons x xs ih =>
    simp only [List.cons_append, lexKey, List.length_append, ih, pow_add]
    cases x
    · simp
    · simp; ring

/-- If `v` and `v'` have the same length, `v` extends `pref ++ [true]`, and `v'` extends
`pref ++ [false]`, then `lexKey v' < lexKey v`. -/
theorem lexKey_lt_of_prefix_false_true {pref v v' : PartialOracle}
    (hlen : v.length = v'.length)
    (hv : Extends (pref ++ [true]) v) (hv' : Extends (pref ++ [false]) v') :
    lexKey v' < lexKey v := by
  obtain ⟨s₁, rfl⟩ := extends_iff_prefix.mp hv
  obtain ⟨s₂, rfl⟩ := extends_iff_prefix.mp hv'
  have hs : s₁.length = s₂.length := by simp at hlen; omega
  simp only [List.append_assoc, List.singleton_append]
  rw [lexKey_append, lexKey_append]
  have h1 : lexKey (true :: s₁) = 2 ^ s₁.length + lexKey s₁ := by simp [lexKey]
  have h2 : lexKey (false :: s₂) = lexKey s₂ := by simp [lexKey]
  have hlt : lexKey s₂ < 2 ^ s₂.length := lexKey_lt_two_pow s₂
  simp only [List.length_cons, hs, h1, h2]
  omega

/-- Every nonempty predicate on fixed-length `PartialOracle`s has a `lexKey`-minimal element. -/
theorem exists_lexMin_of_len (L : ℕ) (P : PartialOracle → Prop)
    (hne : ∃ v : PartialOracle, v.length = L ∧ P v) :
    ∃ v : PartialOracle, v.length = L ∧ P v ∧
      ∀ v' : PartialOracle, v'.length = L → P v' → lexKey v ≤ lexKey v' := by
  classical
  let S : Finset (List Bool) := (wordsOfLength L).filter P
  have hSne : S.Nonempty := by
    obtain ⟨v, hvlen, hvP⟩ := hne
    exact ⟨v, Finset.mem_filter.mpr ⟨mem_wordsOfLength.mpr hvlen, hvP⟩⟩
  obtain ⟨v, hvS, hvmin⟩ := Finset.exists_min_image S lexKey hSne
  obtain ⟨hvL, hvP⟩ := Finset.mem_filter.mp hvS
  refine ⟨v, mem_wordsOfLength.mp hvL, hvP, fun v' hv'L hv'P => ?_⟩
  exact hvmin v' (Finset.mem_filter.mpr ⟨mem_wordsOfLength.mpr hv'L, hv'P⟩)

/-- Fundamental consequence of `lexKey`-minimality: if `α ∈ toOracle v` (`dyad α < v.length`),
no `v'` of length `v.length` satisfying `P` can extend `v.take (dyad α) ++ [false]`. -/
theorem not_exists_ext_false_of_lexMin {L : ℕ} {P : PartialOracle → Prop} {v : PartialOracle}
    (hvL : v.length = L)
    (hmin : ∀ v' : PartialOracle, v'.length = L → P v' → lexKey v ≤ lexKey v')
    {α : List Bool} (hα_lt : dyad α < v.length) (hα_mem : α ∈ toOracle v) :
    ¬∃ v' : PartialOracle, v'.length = L ∧ P v' ∧ Extends (v.take (dyad α) ++ [false]) v' := by
  rintro ⟨v', hv'L, hv'P, hv'_ext⟩
  have hbit : v[dyad α]'hα_lt = true := by
    rw [toOracle_mem_iff, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hα_lt] at hα_mem
    simpa using hα_mem
  have hv_ext : Extends (v.take (dyad α) ++ [true]) v := by
    rw [extends_iff_prefix]
    refine ⟨v.drop (dyad α + 1), ?_⟩
    rw [List.append_assoc, List.singleton_append, ← hbit, List.cons_getElem_drop_succ,
      List.take_append_drop]
  have hlt := lexKey_lt_of_prefix_false_true (hvL.trans hv'L.symm) hv_ext hv'_ext
  have hle := hmin v' hv'L hv'P
  omega

/-! ### Helper builders on `Σ^n` and `Σ^{p'^κ}` -/

/-- Build a length-`2^(m+1) - 1` extension of `w` (`w.length = 2^m - 1`) that equals `S` on words of
length `m` (each bit `dyadInv k ∈ S` for `2^m - 1 ≤ k < 2^(m+1) - 1`). -/
def extendLevel (w : PartialOracle) (m : ℕ) (S : Finset (List Bool)) :
    PartialOracle :=
  w ++ (List.range (2 ^ m)).map fun j => decide (dyadInv (2 ^ m - 1 + j) ∈ S)

theorem extends_extendLevel (w : PartialOracle) (m : ℕ) (S : Finset (List Bool)) :
    Extends w (extendLevel w m S) :=
  extends_append w _

theorem length_extendLevel {w : PartialOracle} {m : ℕ} (hw : w.length = 2 ^ m - 1)
    (S : Finset (List Bool)) :
    (extendLevel w m S).length = 2 ^ (m + 1) - 1 := by
  classical
  simp only [extendLevel, List.length_append, List.length_map, List.length_range, hw]
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
  omega

theorem mem_toOracle_extendLevel_of_length {w : PartialOracle} {m : ℕ}
    (hw : w.length = 2 ^ m - 1) (S : Finset (List Bool)) {q : List Bool} (hq : q.length = m) :
    q ∈ toOracle (extendLevel w m S) ↔ q ∈ S := by
  classical
  obtain ⟨hlo, hhi⟩ := (length_eq_iff_dyad_bounds q m).mp hq
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
  let j := dyad q - (2 ^ m - 1)
  have hj_lt : j < 2 ^ m := by omega
  have hdyad_eq : dyad q = w.length + j := by omega
  rw [toOracle_mem_iff, extendLevel, List.getD_eq_getElem?_getD, hdyad_eq,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have hlen_map : ((List.range (2 ^ m)).map fun k => decide (dyadInv (2 ^ m - 1 + k) ∈ S)).length =
      2 ^ m := by simp
  rw [List.getElem?_eq_getElem (by rw [hlen_map]; exact hj_lt)]
  simp only [List.getElem_map, List.getElem_range, Option.getD_some, decide_eq_true_eq]
  have hsum : 2 ^ m - 1 + j = dyad q := by omega
  rw [hsum, dyadInv_dyad]

theorem wordsAtLen_extendLevel {w : PartialOracle} {m : ℕ} (hw : w.length = 2 ^ m - 1)
    (S : Finset (List Bool)) (hS : ∀ q ∈ S, q.length = m) :
    wordsAtLen (extendLevel w m S) m = S := by
  ext q
  rw [mem_wordsAtLen]
  constructor
  · rintro ⟨hqlen, hqmem⟩
    exact (mem_toOracle_extendLevel_of_length hw S hqlen).mp hqmem
  · intro hqS
    have hqlen := hS q hqS
    exact ⟨hqlen, (mem_toOracle_extendLevel_of_length hw S hqlen).mpr hqS⟩

/-- Stepwise validity builder across `k` bits from a length-`2^m - 1` partial oracle. -/
theorem isValid_extendLevel_prefix {t : ReqTable} {w : PartialOracle} {m : ℕ}
    (hw : IsValid t w) (S : Finset (List Bool))
    (hstep : ∀ (j : ℕ), j < 2 ^ m →
      let cur := w ++ (List.range j).map fun l => decide (dyadInv (2 ^ m - 1 + l) ∈ S)
      IsValid t cur →
      IsValid t (cur ++ [decide (dyadInv (2 ^ m - 1 + j) ∈ S)])) :
    IsValid t (extendLevel w m S) := by
  classical
  have haux : ∀ k ≤ 2 ^ m,
      IsValid t (w ++ (List.range k).map fun l => decide (dyadInv (2 ^ m - 1 + l) ∈ S)) := by
    intro k hk
    induction k with
    | zero => simpa using hw
    | succ k ih =>
      have hk_lt : k < 2 ^ m := by omega
      have hprev := ih (le_of_lt hk_lt)
      have hnext := hstep k hk_lt hprev
      simpa [List.range_succ, List.map_append, List.append_assoc] using hnext
  simpa [extendLevel] using haux (2 ^ m) le_rfl

/-- Appending `{z}` at odd prime-power length `n = p^k` (`t.hasNegPrime p`) preserves
`t`-validity. -/
theorem isValid_extendLevel_singleton_primePow {t : ReqTable} {w : PartialOracle}
    {p k : ℕ} (hk : 1 ≤ k) (hp_kind : IsPrimeMod4One p ∨ IsPrimeMod4Three p)
    (hpt : t.hasNegPrime p) (hw_len : w.length = 2 ^ (p ^ k) - 1) (hw : IsValid t w)
    {z : List Bool} (hz : z.length = p ^ k) :
    IsValid t (extendLevel w (p ^ k) {z}) := by
  classical
  have hp_odd : p % 2 = 1 := by
    rcases hp_kind with h1 | h3
    · have := h1.mod_four; omega
    · have := h3.mod_four; omega
  have hp_prime : Nat.Prime p := by
    rcases hp_kind with h1 | h3
    · exact h1.prime
    · exact h3.prime
  apply isValid_extendLevel_prefix hw {z}
  intro j hj cur hcur
  have hcur_len : cur.length = 2 ^ (p ^ k) - 1 + j := by simp [cur, hw_len]
  have h1 : 1 ≤ 2 ^ (p ^ k) := Nat.one_le_two_pow
  have h2 : 2 ^ (p ^ k + 1) = 2 ^ (p ^ k) + 2 ^ (p ^ k) := by ring
  have hinv_len : (dyadInv cur.length).length = p ^ k := by
    rw [length_eq_iff_dyad_bounds, dyad_dyadInv]; omega
  have hwords_sub : ∀ q ∈ wordsAtLen cur (p ^ k), q = z ∧ dyad q < cur.length := by
    intro q hq
    obtain ⟨hqlen, hqmem⟩ := mem_wordsAtLen.mp hq
    have hq_lt : dyad q < cur.length := by
      by_contra hge
      exact toOracle_eq_false_of_le (Nat.le_of_not_lt hge) hqmem
    have hq_ge : w.length ≤ dyad q := by
      have := two_pow_sub_one_le_dyad q
      rw [hqlen] at this; omega
    rw [toOracle_mem_iff, List.getD_eq_getElem?_getD,
      List.getElem?_append_right hq_ge] at hqmem
    have hidx_lt : dyad q - w.length < j := by omega
    have hlen_m : ((List.range j).map fun l =>
        decide (dyadInv (2 ^ (p ^ k) - 1 + l) ∈ ({z} : Finset _))).length = j := by simp
    rw [List.getElem?_eq_getElem (by rw [hlen_m]; exact hidx_lt)] at hqmem
    simp only [List.getElem_map, List.getElem_range, Option.getD_some, decide_eq_true_eq,
      Finset.mem_singleton] at hqmem
    have hsum : 2 ^ (p ^ k) - 1 + (dyad q - w.length) = dyad q := by omega
    rw [hsum, dyadInv_dyad] at hqmem
    exact ⟨hqmem, hq_lt⟩
  by_cases hqz : dyadInv (2 ^ (p ^ k) - 1 + j) = z
  · simp only [Finset.mem_singleton, hqz, decide_true]
    have hempty : wordsAtLen cur (p ^ k) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      obtain ⟨hq_eq, hlt⟩ := hwords_sub q hq
      have hcur_eq : cur.length = dyad q := by rw [hcur_len, hq_eq, ← hqz, dyad_dyadInv]
      omega
    rcases hp_kind with h1p | h3p
    · exact (oneBitExt_d hcur h1p hpt hk hinv_len hempty).2
    · by_cases hrep : dyadInv cur.length = List.replicate (p ^ k) true
      · exact oneBitExt_c hcur h3p hpt hk hrep hempty
      · exact (oneBitExt_b hcur h3p hpt hk hinv_len hrep hempty).2
  · simp only [Finset.mem_singleton, hqz, decide_false]
    refine isValid_append_false_core hcur (fun i' j' p' _ hmem' hp'3 hv' k' hk' hrep => ?_)
      (fun i' x' _ _ _ heq =>
        claim7_codeword_ne_prime_pow i' x' _ hp_odd (by rw [← heq, hinv_len]))
    have hlen_eq : p ^ k = p' ^ k' := by rw [← hinv_len, hrep, List.length_replicate]
    obtain ⟨hp_eq, hk_eq⟩ := prime_pow_eq_iff hp_prime hp'3.prime hk hlen_eq
    subst p'; subst k'
    have hlt_z : dyad z < cur.length := by
      have hdyad_z_le : dyad z ≤ 2 ^ (p ^ k + 1) - 2 := by
        have := (length_eq_iff_dyad_bounds z (p ^ k)).mp hz; omega
      have hcur_eq : cur.length = 2 ^ (p ^ k + 1) - 2 := by
        have := congrArg dyad hrep
        rw [dyad_dyadInv, dyad_replicate_true] at this
        exact this
      have hne_dyad : dyad z ≠ cur.length := by
        intro heq
        apply hqz
        rw [← hcur_len, ← heq, dyadInv_dyad]
      omega
    have hz_mem : z ∈ wordsAtLen cur (p ^ k) := by
      rw [mem_wordsAtLen]
      refine ⟨hz, ?_⟩
      have hz_ge : w.length ≤ dyad z := by
        have := two_pow_sub_one_le_dyad z; rw [hz] at this; omega
      rw [toOracle_mem_iff, List.getD_eq_getElem?_getD, List.getElem?_append_right hz_ge]
      have hidx_lt : dyad z - w.length < j := by omega
      have hlen_m : ((List.range j).map fun l =>
          decide (dyadInv (2 ^ (p ^ k) - 1 + l) ∈ ({z} : Finset _))).length = j := by simp
      rw [List.getElem?_eq_getElem (by rw [hlen_m]; exact hidx_lt)]
      simp only [List.getElem_map, List.getElem_range, Option.getD_some, decide_eq_true_eq,
        Finset.mem_singleton]
      have hsum : 2 ^ (p ^ k) - 1 + (dyad z - w.length) = dyad z := by omega
      rw [hsum, dyadInv_dyad]
    have hset : wordsAtLen cur (p ^ k) = {z} := by
      ext q
      simp only [Finset.mem_singleton]
      exact ⟨fun hq => (hwords_sub q hq).1, fun hq => hq ▸ hz_mem⟩
    rw [hset, Finset.card_singleton]

/-- Appending `∅` at prime-power length `q^k` (`q ∈ ℙ₁`) preserves `t`-validity. -/
theorem isValid_extendLevel_empty_mod4One {t : ReqTable} {w : PartialOracle}
    {q k : ℕ} (hk : 1 ≤ k) (hq1 : IsPrimeMod4One q) (hqt : t.hasNegPrime q)
    (hw_len : w.length = 2 ^ (q ^ k) - 1) (hw : IsValid t w) :
    IsValid t (extendLevel w (q ^ k) ∅) := by
  classical
  apply isValid_extendLevel_prefix hw ∅
  intro j hj cur hcur
  have hcur_len : cur.length = 2 ^ (q ^ k) - 1 + j := by simp [cur, hw_len]
  have h1 : 1 ≤ 2 ^ (q ^ k) := Nat.one_le_two_pow
  have h2 : 2 ^ (q ^ k + 1) = 2 ^ (q ^ k) + 2 ^ (q ^ k) := by ring
  have hinv_len : (dyadInv cur.length).length = q ^ k := by
    rw [length_eq_iff_dyad_bounds, dyad_dyadInv]; omega
  have hempty : wordsAtLen cur (q ^ k) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hxlen, hxmem⟩ := mem_wordsAtLen.mp hx
    have hx_lt : dyad x < cur.length := by
      by_contra hge; exact toOracle_eq_false_of_le (Nat.le_of_not_lt hge) hxmem
    have hx_ge : w.length ≤ dyad x := by
      have := two_pow_sub_one_le_dyad x; rw [hxlen] at this; omega
    rw [toOracle_mem_iff, List.getD_eq_getElem?_getD, List.getElem?_append_right hx_ge] at hxmem
    have hidx_lt : dyad x - w.length < j := by omega
    have hlen_m : ((List.range j).map fun l =>
        decide (dyadInv (2 ^ (q ^ k) - 1 + l) ∈ (∅ : Finset _))).length = j := by simp
    rw [List.getElem?_eq_getElem (by rw [hlen_m]; exact hidx_lt)] at hxmem
    simp at hxmem
  simpa using (oneBitExt_d hcur hq1 hqt hk hinv_len hempty).1

/-- Appending any subset `S` at odd length `m` avoiding all `p'^k'` (`-p' ∈ ran(t)`) preserves
`t`-validity (Claim 10.2a). -/
theorem isValid_extendLevel_free_odd {t : ReqTable} {w : PartialOracle} {m : ℕ}
    (hodd : m % 2 = 1) (hnp : ∀ p k, t.hasNegPrime p → 1 ≤ k → m ≠ p ^ k)
    (hw_len : w.length = 2 ^ m - 1) (hw : IsValid t w) (S : Finset (List Bool)) :
    IsValid t (extendLevel w m S) := by
  classical
  apply isValid_extendLevel_prefix hw S
  intro j hj cur hcur
  have hcur_len : cur.length = 2 ^ m - 1 + j := by simp [cur, hw_len]
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
  have hinv_len : (dyadInv cur.length).length = m := by
    rw [length_eq_iff_dyad_bounds, dyad_dyadInv]; omega
  have hboth := oneBitExt_a hcur (by rw [hinv_len]; exact hodd)
    (fun p k hp hk => by rw [hinv_len]; exact hnp p k hp hk)
  cases decide (dyadInv (2 ^ m - 1 + j) ∈ S)
  · exact hboth.1
  · exact hboth.2

/-! ### Claim 11: characterization of `u_z ∩ Σ^{>n}` -/

/-- **Claim 11.1** (Dose, MFCS 2019): every word `α ∈ u_z ∩ Σ^{>n}` is either `1^{p'^κ}`
(`p' ∈ ℙ₃, -p' ∈ ran(t_s)`) or a codeword `c(i', x', y')` forced by V5 on `u_z`. -/
theorem claim11_1 {t : ReqTable} {w₀ u u_z : PartialOracle} {n γ : ℕ} {z α : List Bool}
    (hsound : SoundPosF t w₀) (hw₀ : Extends w₀ u)
    (hu_valid : IsValid t u) (hu_len : u.length = 2 ^ n - 1)
    (huz_ext : Extends u u_z) (huz_valid : IsValid t u_z)
    (huz_len : u_z.length = 2 ^ (γ + 1) - 1) (hz_len : z.length = n) (hz_mem : z ∈ toOracle u_z)
    (hmin : ∀ v : PartialOracle, v.length = 2 ^ (γ + 1) - 1 →
      (Extends u v ∧ IsValid t v ∧ z ∈ toOracle v) → lexKey u_z ≤ lexKey v)
    (hα_gt : n < α.length) (hα_le : α.length ≤ γ) (hα_mem : α ∈ toOracle u_z) :
    (∃ p' k', IsPrimeMod4Three p' ∧ t.hasNegPrime p' ∧ 1 ≤ k' ∧
        α = List.replicate (p' ^ k') true) ∨
      (∃ i' x', Sum.inl i' ∈ t.dom ∧ 0 < t.val (.inl i') ∧
        (t.val (.inl i')).toNat ≤ dyad α ∧ α = codeword i' x' (evalF (toOracle u_z) i' x')) := by
  have hα_ge_u : u.length ≤ dyad α := by
    have h1 := two_pow_sub_one_le_dyad α
    have h2 : 2 ^ n ≤ 2 ^ α.length := Nat.pow_le_pow_right (by omega) (le_of_lt hα_gt)
    omega
  have hα_lt_uz : dyad α < u_z.length := by
    have h1 := dyad_lt_two_pow_succ_sub_one α
    have h2 : 2 ^ (α.length + 1) ≤ 2 ^ (γ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hz_lt_α : dyad z < dyad α := dyad_lt_of_length_lt (by omega)
  let pref := u_z.take (dyad α)
  have hpref_len : pref.length = dyad α := List.length_take_of_le (le_of_lt hα_lt_uz)
  have hu_pref : Extends u pref := by
    obtain ⟨rest, hrest⟩ := extends_iff_prefix.mp huz_ext
    rw [extends_iff_prefix]
    refine ⟨rest.take (dyad α - u.length), ?_⟩
    dsimp only [pref]
    rw [← hrest, List.take_append, List.take_of_length_le hα_ge_u]
  have hpref_uz : Extends pref u_z := extends_iff_prefix.mpr (List.take_prefix _ _)
  have hpref_valid : IsValid t pref := IsValid.of_between hu_pref hpref_uz hu_valid huz_valid
  have hz_pref : z ∈ toOracle pref :=
    (toOracle_mem_iff_of_extends hpref_uz (by rw [hpref_len]; exact hz_lt_α)).mp hz_mem
  have hnot_false : ¬IsValid t (pref ++ [false]) := by
    intro hf
    have hlen_le : (pref ++ [false]).length ≤ 2 ^ (γ + 1) - 1 := by
      simp only [List.length_append, List.length_singleton, hpref_len]; omega
    obtain ⟨v', hv'_ext, hv'_len, hv'_valid⟩ :=
      exists_valid_ext_of_len hsound hf
        (extends_trans hw₀ (extends_trans hu_pref (extends_append pref [false]))) hlen_le
    have hv'_u : Extends u v' :=
      extends_trans hu_pref (extends_trans (extends_append pref [false]) hv'_ext)
    have hv'_z : z ∈ toOracle v' :=
      (toOracle_mem_iff_of_extends (extends_trans (extends_append pref [false]) hv'_ext)
        (by rw [hpref_len]; exact hz_lt_α)).mpr hz_pref
    exact not_exists_ext_false_of_lexMin huz_len hmin hα_lt_uz hα_mem
      ⟨v', hv'_len, ⟨hv'_u, hv'_valid, hv'_z⟩, hv'_ext⟩
  by_contra hneither
  push Not at hneither
  obtain ⟨hno1, hno2⟩ := hneither
  apply hnot_false
  refine isValid_append_false_core hpref_valid
    (fun i' j' p' hij hmem hp3 hv k' hk' hrep => ?_)
    (fun i' x' hmem hpos hlo heq => ?_)
  · rw [hpref_len, dyadInv_dyad] at hrep
    exact absurd hrep (hno1 p' k' hp3 (ReqTable.hasNegPrime_iff.mpr ⟨.inr (i', j'), hmem, hv⟩) hk')
  · rw [hpref_len, dyadInv_dyad] at heq
    have hdef_pref : TransducerDefined pref i' x' := by
      rw [transducerDefined_iff]
      intro q hq
      have hq_lt := dyad_query_lt_codeword (y := evalF (toOracle pref) i' x') hq
      rw [← heq, ← hpref_len] at hq_lt
      exact hq_lt
    have heval_eq : evalF (toOracle u_z) i' x' = evalF (toOracle pref) i' x' :=
      (transducerDefined_of_extends hdef_pref hpref_uz).2
    rw [← heval_eq] at heq
    exact hno2 i' x' hmem hpos (by rwa [← hpref_len]) heq

/-- **Claim 11.2** (Dose, MFCS 2019): for every `p' ∈ ℙ₃` with `-p' ∈ ran(t)` and `n < p'^k' ≤ γ`,
`u_z ∩ Σ^{p'^k'} = {1^{p'^k'}}`. -/
theorem claim11_2 {t : ReqTable} {w₀ u u_z : PartialOracle} {n γ : ℕ} {z : List Bool}
    (hsound : SoundPosF t w₀) (hw₀ : Extends w₀ u)
    (hu_valid : IsValid t u) (hu_len : u.length = 2 ^ n - 1)
    (huz_ext : Extends u u_z) (huz_valid : IsValid t u_z)
    (huz_len : u_z.length = 2 ^ (γ + 1) - 1) (hz_len : z.length = n) (hz_mem : z ∈ toOracle u_z)
    (hmin : ∀ v : PartialOracle, v.length = 2 ^ (γ + 1) - 1 →
      (Extends u v ∧ IsValid t v ∧ z ∈ toOracle v) → lexKey u_z ≤ lexKey v)
    {p' k' : ℕ} (hp'3 : IsPrimeMod4Three p') (hp't : t.hasNegPrime p') (hk' : 1 ≤ k')
    (hgt : n < p' ^ k') (hle : p' ^ k' ≤ γ) :
    wordsAtLen u_z (p' ^ k') = {List.replicate (p' ^ k') true} := by
  obtain ⟨i', j', hij', hmem', hv'⟩ := (ReqTable.isPrimeMod4Three_iff_offdiag hp'3).mp hp't
  have hlen_ge : 2 ^ (p' ^ k' + 1) - 1 ≤ u_z.length := by
    rw [huz_len]
    have hpow : 2 ^ (p' ^ k' + 1) ≤ 2 ^ (γ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hcard : (wordsAtLen u_z (p' ^ k')).card = 1 :=
    (huz_valid.v3 i' j' p' hij' hmem' hp'3 hv' k' hk').2 hlen_ge
  obtain ⟨α, hα_eq⟩ := Finset.card_eq_one.mp hcard
  have hα_mem : α ∈ wordsAtLen u_z (p' ^ k') := by rw [hα_eq]; exact Finset.mem_singleton_self α
  obtain ⟨hα_len, hα_O⟩ := mem_wordsAtLen.mp hα_mem
  have h11 := claim11_1 hsound hw₀ hu_valid hu_len huz_ext huz_valid huz_len hz_len hz_mem hmin
    (by omega) (by omega) hα_O
  rcases h11 with ⟨p'', k'', _, _, _, hrep⟩ | ⟨i'', x'', _, _, _, hcw⟩
  · have hlen_rep : p' ^ k' = p'' ^ k'' := by rw [← hα_len, hrep, List.length_replicate]
    rw [hα_eq, hrep, ← hlen_rep]
  · have hodd : p' % 2 = 1 := by have := hp'3.mod_four; omega
    exact absurd (by rw [← hcw, hα_len]) (claim7_codeword_ne_prime_pow i'' x'' _ hodd)

/-! ### Query closures `Q_orig`, `Q_full` and Claim 12 -/

/-- Sum of lengths of words in a finite set (`ℓ(S)`). -/
def sumWordLen (S : Finset (List Bool)) : ℕ := S.sum List.length

theorem sumWordLen_toFinset_le (L : List (List Bool)) :
    sumWordLen L.toFinset ≤ (L.map List.length).sum := by
  induction L with
  | nil => simp [sumWordLen]
  | cons a t ih =>
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons, sumWordLen] at ih ⊢
    by_cases h : a ∈ t.toFinset
    · rw [Finset.insert_eq_of_mem h]
      exact ih.trans (Nat.le_add_left _ _)
    · rw [Finset.sum_insert h]
      exact Nat.add_le_add_left ih _

theorem sumWordLen_filter_le (S : Finset (List Bool)) (p : List Bool → Prop) [DecidablePred p] :
    sumWordLen (S.filter p) ≤ sumWordLen S :=
  Finset.sum_le_sum_of_subset (Finset.filter_subset p S)

theorem sumWordLen_le_of_subset {A B : Finset (List Bool)} (h : A ⊆ B) :
    sumWordLen A ≤ sumWordLen B :=
  Finset.sum_le_sum_of_subset h

theorem single_le_sumWordLen {S : Finset (List Bool)} {q : List Bool} (hq : q ∈ S) :
    q.length ≤ sumWordLen S :=
  Finset.single_le_sum (f := List.length) (fun _ _ => Nat.zero_le _) hq

theorem sumWordLen_union_le (A B : Finset (List Bool)) :
    sumWordLen (A ∪ B) ≤ sumWordLen A + sumWordLen B := by
  classical
  calc sumWordLen (A ∪ B)
      ≤ sumWordLen (A ∪ B) + sumWordLen (A ∩ B) := Nat.le_add_right _ _
    _ = sumWordLen A + sumWordLen B := Finset.sum_union_inter

theorem sumWordLen_biUnion_le {α : Type*} (S : Finset α) (f : α → Finset (List Bool)) :
    sumWordLen (S.biUnion f) ≤ ∑ a ∈ S, sumWordLen (f a) := by
  classical
  induction S using Finset.induction with
  | empty => simp [sumWordLen]
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sumWordLen_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- Queries of length `≥ n` made by `F_{i'}^{u_z}(x')` when `α = codeword i' x' y'` (`1 ≤ i'`). -/
noncomputable def codewordChildrenF (u_z : PartialOracle) (n : ℕ) (α : List Bool) :
    Finset (List Bool) :=
  @dite _ (∃ i' x' y', 1 ≤ i' ∧ α = codeword i' x' y') (Classical.propDecidable _)
    (fun h =>
      let i' := Classical.choose h
      let x' := Classical.choose (Classical.choose_spec h)
      ((queriesF (toOracle u_z) i' x').filter fun q => decide (n ≤ q.length)).toFinset)
    (fun _ => ∅)

theorem codewordChildrenF_codeword (u_z : PartialOracle) (n : ℕ) {i' : ℕ} (hi' : 1 ≤ i')
    (x' y' : List Bool) :
    codewordChildrenF u_z n (codeword i' x' y') =
      ((queriesF (toOracle u_z) i' x').filter fun q => decide (n ≤ q.length)).toFinset := by
  classical
  have h : ∃ i'' x'' y'', 1 ≤ i'' ∧ codeword i' x' y' = codeword i'' x'' y'' :=
    ⟨i', x', y', hi', rfl⟩
  simp only [codewordChildrenF, h, ↓reduceDIte]
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
  obtain ⟨hi_eq, hx_eq, _⟩ := claim7_codeword_inj hspec.2
  congr 2
  exact congrArg₂ (queriesF (toOracle u_z)) hi_eq.symm hx_eq.symm

theorem mem_codewordChildrenF_length_ge {u_z : PartialOracle} {n : ℕ} {α q : List Bool}
    (hq : q ∈ codewordChildrenF u_z n α) : n ≤ q.length := by
  classical
  unfold codewordChildrenF at hq
  split_ifs at hq with h
  · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hq
    exact hq.2
  · exact absurd hq (Finset.notMem_empty _)

theorem mem_codewordChildrenF_iff {u_z : PartialOracle} {n : ℕ} {α q : List Bool} :
    q ∈ codewordChildrenF u_z n α ↔
      ∃ i' x' y', 1 ≤ i' ∧ α = codeword i' x' y' ∧
        q ∈ queriesF (toOracle u_z) i' x' ∧ n ≤ q.length := by
  classical
  constructor
  · intro hq
    unfold codewordChildrenF at hq
    split_ifs at hq with h
    · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hq
      have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
      exact ⟨_, _, _, hspec.1, hspec.2, hq.1, hq.2⟩
    · exact absurd hq (Finset.notMem_empty _)
  · rintro ⟨i', x', y', hi', rfl, hq, hqn⟩
    rw [codewordChildrenF_codeword u_z n hi' x' y']
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨hq, hqn⟩

/-- Queries of length `≥ n` along a chosen accepting `K`-computation path for `y'` when
`α = codeword i' x' y' ∈ u_z` and `y' ∈ K^{u_z}`. -/
noncomputable def codewordChildrenK (u_z : PartialOracle) (n : ℕ) (α : List Bool) :
    Finset (List Bool) :=
  @dite _ (∃ i' x' y', 1 ≤ i' ∧ α = codeword i' x' y' ∧
      α ∈ toOracle u_z ∧ y' ∈ K_lang (toOracle u_z)) (Classical.propDecidable _)
    (fun h =>
      let hyK := mem_K_lang_iff.mp
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).2.2.2
      let a := Classical.choose hyK
      let b := Classical.choose (Classical.choose_spec hyK)
      let d := Classical.choose (Classical.choose_spec (Classical.choose_spec hyK))
      let hacc := (acceptsWithin_iff _ _ _ _).mp
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hyK))).2.2
      let p := Classical.choose hacc
      ((pathQueriesWithin (toOracle u_z) a b d p).filter fun q => decide (n ≤ q.length)).toFinset)
    (fun _ => ∅)

theorem mem_codewordChildrenK_length_ge {u_z : PartialOracle} {n : ℕ} {α q : List Bool}
    (hq : q ∈ codewordChildrenK u_z n α) : n ≤ q.length := by
  classical
  unfold codewordChildrenK at hq
  split_ifs at hq with h
  · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hq
    exact hq.2
  · exact absurd hq (Finset.notMem_empty _)

theorem codewordChildrenK_spec {u_z : PartialOracle} {n i' : ℕ} {x' y' : List Bool}
    (hi' : 1 ≤ i') (hmem : codeword i' x' y' ∈ toOracle u_z) (hyK : y' ∈ K_lang (toOracle u_z)) :
    ∃ a b d p, 1 ≤ a ∧ y' = pair3 (List.replicate a false) (List.replicate b false) d ∧
      PathAcceptsWithin (toOracle u_z) a b d p ∧
      ∀ q ∈ pathQueriesWithin (toOracle u_z) a b d p, n ≤ q.length →
        q ∈ codewordChildrenK u_z n (codeword i' x' y') := by
  classical
  have h : ∃ i'' x'' y'', 1 ≤ i'' ∧ codeword i' x' y' = codeword i'' x'' y'' ∧
      codeword i' x' y' ∈ toOracle u_z ∧ y'' ∈ K_lang (toOracle u_z) :=
    ⟨i', x', y', hi', rfl, hmem, hyK⟩
  let hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
  have hy_eq : y' = Classical.choose (Classical.choose_spec (Classical.choose_spec h)) :=
    (claim7_codeword_inj hspec.2.1).2.2
  let hyK' := mem_K_lang_iff.mp hspec.2.2.2
  let a := Classical.choose hyK'
  let b := Classical.choose (Classical.choose_spec hyK')
  let d := Classical.choose (Classical.choose_spec (Classical.choose_spec hyK'))
  let hKspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hyK'))
  let hacc := (acceptsWithin_iff _ _ _ _).mp hKspec.2.2
  let p := Classical.choose hacc
  refine ⟨a, b, d, p, hKspec.1, hy_eq.trans hKspec.2.1, Classical.choose_spec hacc,
    fun q hq hqn => ?_⟩
  simp only [codewordChildrenK, h, ↓reduceDIte, List.mem_toFinset, List.mem_filter,
    decide_eq_true_eq]
  exact ⟨hq, hqn⟩

theorem two_mul_sumWordLen_childrenFK_le (u_z : PartialOracle) (n : ℕ) (α : List Bool) :
    2 * sumWordLen (codewordChildrenF u_z n α ∪ codewordChildrenK u_z n α) ≤ α.length := by
  classical
  have hF_le : ∀ i' x' y', 1 ≤ i' → α = codeword i' x' y' →
      sumWordLen (codewordChildrenF u_z n α) ≤ x'.length ^ i' + i' := by
    intro i' x' y' hi' rfl
    rw [codewordChildrenF_codeword u_z n hi' x' y']
    refine (sumWordLen_toFinset_le _).trans ?_
    have hsub : List.Sublist
        (((queriesF (toOracle u_z) i' x').filter fun q => decide (n ≤ q.length)).map List.length)
        ((queriesF (toOracle u_z) i' x').map List.length) :=
      (List.filter_sublist).map List.length
    exact (List.Sublist.sum_le_sum hsub fun _ _ => Nat.zero_le _).trans
      (sum_length_queriesF_le (toOracle u_z) i' x')
  have hK_le : ∀ i' x' y', 1 ≤ i' → α = codeword i' x' y' →
      sumWordLen (codewordChildrenK u_z n α) ≤ y'.length := by
    intro i' x' y' hi' hα
    unfold codewordChildrenK
    split_ifs with h
    · have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
      have hy_eq : y' = Classical.choose (Classical.choose_spec (Classical.choose_spec h)) :=
        (claim7_codeword_inj (hα.symm.trans hspec.2.1)).2.2
      let hyK' := mem_K_lang_iff.mp hspec.2.2.2
      let a := Classical.choose hyK'
      let b := Classical.choose (Classical.choose_spec hyK')
      let d := Classical.choose (Classical.choose_spec (Classical.choose_spec hyK'))
      let hKspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hyK'))
      let hacc := (acceptsWithin_iff _ _ _ _).mp hKspec.2.2
      let p := Classical.choose hacc
      have h1 : sumWordLen ((pathQueriesWithin (toOracle u_z) a b d p).filter
          fun q => decide (n ≤ q.length)).toFinset ≤ b := by
        refine (sumWordLen_toFinset_le _).trans ?_
        have hsub : List.Sublist
            (((pathQueriesWithin (toOracle u_z) a b d p).filter
              fun q => decide (n ≤ q.length)).map List.length)
            ((pathQueriesWithin (toOracle u_z) a b d p).map List.length) :=
          (List.filter_sublist).map List.length
        exact (List.Sublist.sum_le_sum hsub fun _ _ => Nat.zero_le _).trans
          (sum_length_pathQueriesWithin_le (toOracle u_z) a b d p)
      have hb_le : b ≤ y'.length := by
        have hlen := congrArg List.length (hy_eq.trans hKspec.2.1)
        rw [length_pair3] at hlen
        simp only [List.length_replicate] at hlen
        omega
      exact h1.trans hb_le
    · simp [sumWordLen]
  by_cases hcw : ∃ i' x' y', 1 ≤ i' ∧ α = codeword i' x' y'
  · obtain ⟨i', x', y', hi', rfl⟩ := hcw
    have h1 := sumWordLen_union_le (codewordChildrenF u_z n (codeword i' x' y'))
      (codewordChildrenK u_z n (codeword i' x' y'))
    have h2 := hF_le i' x' y' hi' rfl
    have h3 := hK_le i' x' y' hi' rfl
    have h4 := claim7_codeword_bounds i' x' y'
    omega
  · have hF0 : codewordChildrenF u_z n α = ∅ := by
      unfold codewordChildrenF; rw [dite_eq_right_of_eq_false (eq_false hcw)]
    have hK0 : codewordChildrenK u_z n α = ∅ := by
      have hn : ¬∃ i' x' y', 1 ≤ i' ∧ α = codeword i' x' y' ∧
          α ∈ toOracle u_z ∧ y' ∈ K_lang (toOracle u_z) :=
        fun ⟨i', x', y', hi', hα, _, _⟩ => hcw ⟨i', x', y', hi', hα⟩
      unfold codewordChildrenK; rw [dite_eq_right_of_eq_false (eq_false hn)]
    simp [hF0, hK0, sumWordLen]

/-- Iterative query closure `Q_m` starting from `U` with step function `step`. -/
def queryClosureSeq (step : List Bool → Finset (List Bool)) (U : Finset (List Bool)) :
    ℕ → Finset (List Bool)
  | 0 => U
  | m + 1 => (queryClosureSeq step U m).biUnion step

/-- Finite union `Q(U) = ⋃_{m ≤ γ} Q_m(U)`. -/
def queryClosure (step : List Bool → Finset (List Bool)) (γ : ℕ)
    (U : Finset (List Bool)) : Finset (List Bool) :=
  (Finset.range (γ + 1)).biUnion (queryClosureSeq step U)

theorem queryClosureSeq_zero (step : List Bool → Finset (List Bool)) (U : Finset (List Bool)) :
    queryClosureSeq step U 0 = U := by rfl

theorem mem_queryClosureSeq_succ {step : List Bool → Finset (List Bool)} {U : Finset (List Bool)}
    {m : ℕ} {q : List Bool} :
    q ∈ queryClosureSeq step U (m + 1) ↔ ∃ α ∈ queryClosureSeq step U m, q ∈ step α := by
  classical
  simp [queryClosureSeq]

theorem mem_queryClosure_iff {step : List Bool → Finset (List Bool)} {γ : ℕ}
    {U : Finset (List Bool)} {q : List Bool} :
    q ∈ queryClosure step γ U ↔ ∃ m < γ + 1, q ∈ queryClosureSeq step U m := by
  classical
  simp [queryClosure]

/-- Elementary geometric-series bound in `ℕ`: if `2 * a (m + 1) ≤ a m`, then
`(∑ m < K, a m) + 2 * a K ≤ 2 * a 0`. -/
theorem sum_halving_le (a : ℕ → ℕ) (h : ∀ m, 2 * a (m + 1) ≤ a m) (K : ℕ) :
    (∑ m ∈ Finset.range K, a m) + 2 * a K ≤ 2 * a 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hK := h K
    omega

theorem pow_two_mul_halving_le (a : ℕ → ℕ) (h : ∀ m, 2 * a (m + 1) ≤ a m) (m : ℕ) :
    2 ^ m * a m ≤ a 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    have hm := h m
    calc 2 * 2 ^ m * a (m + 1) = 2 ^ m * (2 * a (m + 1)) := by ring
      _ ≤ 2 ^ m * a m := Nat.mul_le_mul_left _ hm
      _ ≤ a 0 := ih

/-- **Claim 12** (general form for both `Q_orig` and `Q_full`):
`ℓ(Q(U)) ≤ 2 * ℓ(U) ≤ 2 * γ`, every `q ∈ Q(U)` has `n ≤ |q| ≤ γ`, `|Q(U)| ≤ 2 * γ`, and `Q(U)` is
closed under `step`. -/
theorem claim12_general {step : List Bool → Finset (List Bool)} {n γ : ℕ}
    {U : Finset (List Bool)} (hn : 1 ≤ n)
    (hU_len : ∀ q ∈ U, n ≤ q.length) (hU_sum : sumWordLen U ≤ γ)
    (hstep_len : ∀ α q, q ∈ step α → n ≤ q.length)
    (hstep_half : ∀ α, 2 * sumWordLen (step α) ≤ α.length) :
    (∀ m q, q ∈ queryClosureSeq step U m → n ≤ q.length) ∧
    (∀ m, 2 * sumWordLen (queryClosureSeq step U (m + 1)) ≤
      sumWordLen (queryClosureSeq step U m)) ∧
    sumWordLen (queryClosure step γ U) ≤ 2 * sumWordLen U ∧
    (∀ q ∈ queryClosure step γ U, n ≤ q.length ∧ q.length ≤ γ) ∧
    (queryClosure step γ U).card ≤ 2 * γ ∧
    (∀ q ∈ queryClosure step γ U, step q ⊆ queryClosure step γ U) := by
  classical
  have hseq_ge : ∀ m q, q ∈ queryClosureSeq step U m → n ≤ q.length := by
    intro m
    induction m with
    | zero => exact hU_len
    | succ m _ =>
      intro q hq
      obtain ⟨α, _, hqα⟩ := Finset.mem_biUnion.mp hq
      exact hstep_len α q hqα
  have hhalf : ∀ m, 2 * sumWordLen (queryClosureSeq step U (m + 1)) ≤
      sumWordLen (queryClosureSeq step U m) := by
    intro m
    have h1 := sumWordLen_biUnion_le (queryClosureSeq step U m) step
    have h2 : 2 * (queryClosureSeq step U m).sum (fun α => sumWordLen (step α)) ≤
        (queryClosureSeq step U m).sum List.length := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun α _ => hstep_half α
    exact (Nat.mul_le_mul_left 2 h1).trans h2
  have hsum_le : sumWordLen (queryClosure step γ U) ≤ 2 * sumWordLen U := by
    have h1 : sumWordLen (queryClosure step γ U) ≤
        ∑ m ∈ Finset.range (γ + 1), sumWordLen (queryClosureSeq step U m) :=
      sumWordLen_biUnion_le (Finset.range (γ + 1)) (queryClosureSeq step U)
    have h2 := sum_halving_le (fun m => sumWordLen (queryClosureSeq step U m)) hhalf (γ + 1)
    have h0 : queryClosureSeq step U 0 = U := rfl
    rw [h0] at h2
    omega
  have hq_bounds : ∀ q ∈ queryClosure step γ U, n ≤ q.length ∧ q.length ≤ γ := by
    intro q hq
    obtain ⟨m, _, hqm⟩ := Finset.mem_biUnion.mp hq
    refine ⟨hseq_ge m q hqm, ?_⟩
    have hle_seq : q.length ≤ sumWordLen (queryClosureSeq step U m) :=
      Finset.single_le_sum (f := List.length) (fun _ _ => Nat.zero_le _) hqm
    have hseq_le : sumWordLen (queryClosureSeq step U m) ≤ sumWordLen U := by
      have hpow := pow_two_mul_halving_le (fun k => sumWordLen (queryClosureSeq step U k)) hhalf m
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have h0 : queryClosureSeq step U 0 = U := rfl
      rw [h0] at hpow
      nlinarith
    exact hle_seq.trans (hseq_le.trans hU_sum)
  have hcard_le : (queryClosure step γ U).card ≤ 2 * γ := by
    have h1 : (queryClosure step γ U).card ≤ sumWordLen (queryClosure step γ U) := by
      calc (queryClosure step γ U).card
          = (queryClosure step γ U).sum (fun _ => 1) := by simp
        _ ≤ (queryClosure step γ U).sum List.length :=
            Finset.sum_le_sum fun q hq => le_trans hn (hq_bounds q hq).1
    omega
  have hzero_top : queryClosureSeq step U (γ + 1) = ∅ := by
    by_contra hne
    obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hq_pos : 1 ≤ sumWordLen (queryClosureSeq step U (γ + 1)) :=
      le_trans hn (le_trans (hseq_ge (γ + 1) q hq)
        (Finset.single_le_sum (f := List.length) (fun _ _ => Nat.zero_le _) hq))
    have hpow := pow_two_mul_halving_le (fun k => sumWordLen (queryClosureSeq step U k)) hhalf
      (γ + 1)
    have h0 : queryClosureSeq step U 0 = U := rfl
    rw [h0] at hpow
    have hlt : γ + 1 < 2 ^ (γ + 1) := Nat.lt_two_pow_self
    nlinarith
  have hclosed : ∀ q ∈ queryClosure step γ U, step q ⊆ queryClosure step γ U := by
    intro q hq x hx
    obtain ⟨m, hm, hqm⟩ := Finset.mem_biUnion.mp hq
    have hm_lt : m < γ + 1 := Finset.mem_range.mp hm
    have hx_succ : x ∈ queryClosureSeq step U (m + 1) :=
      Finset.mem_biUnion.mpr ⟨q, hqm, hx⟩
    by_cases hm_top : m + 1 < γ + 1
    · exact Finset.mem_biUnion.mpr ⟨m + 1, Finset.mem_range.mpr hm_top, hx_succ⟩
    · have hmeq : m + 1 = γ + 1 := by omega
      rw [hmeq, hzero_top] at hx_succ
      exact absurd hx_succ (Finset.notMem_empty _)
  exact ⟨hseq_ge, hhalf, hsum_le, hq_bounds, hcard_le, hclosed⟩

/-- `Q_orig(U)` step: only `F_{i'}`-queries of length `≥ n`. -/
noncomputable def stepOrig (u_z : PartialOracle) (n : ℕ) (α : List Bool) : Finset (List Bool) :=
  codewordChildrenF u_z n α

/-- `Q_full(U)` step: `F_{i'}`-queries AND `K`-computation queries of length `≥ n`. -/
noncomputable def stepFull (u_z : PartialOracle) (n : ℕ) (α : List Bool) : Finset (List Bool) :=
  codewordChildrenF u_z n α ∪ codewordChildrenK u_z n α

theorem stepOrig_eq (u_z : PartialOracle) (n : ℕ) (α : List Bool) :
    stepOrig u_z n α = codewordChildrenF u_z n α := by rfl

theorem mem_stepFull_iff {u_z : PartialOracle} {n : ℕ} {α q : List Bool} :
    q ∈ stepFull u_z n α ↔ q ∈ codewordChildrenF u_z n α ∨ q ∈ codewordChildrenK u_z n α := by
  classical
  simp [stepFull]

theorem two_mul_sumWordLen_stepOrig_le (u_z : PartialOracle) (n : ℕ) (α : List Bool) :
    2 * sumWordLen (stepOrig u_z n α) ≤ α.length := by
  classical
  have h1 := two_mul_sumWordLen_childrenFK_le u_z n α
  have h2 : sumWordLen (stepOrig u_z n α) ≤
      sumWordLen (codewordChildrenF u_z n α ∪ codewordChildrenK u_z n α) :=
    sumWordLen_le_of_subset Finset.subset_union_left
  exact (Nat.mul_le_mul_left 2 h2).trans h1

theorem two_mul_sumWordLen_stepFull_le (u_z : PartialOracle) (n : ℕ) (α : List Bool) :
    2 * sumWordLen (stepFull u_z n α) ≤ α.length :=
  two_mul_sumWordLen_childrenFK_le u_z n α

theorem queryClosure_orig_subset_full (u_z : PartialOracle) (n γ : ℕ) (U : Finset (List Bool)) :
    queryClosure (stepOrig u_z n) γ U ⊆ queryClosure (stepFull u_z n) γ U := by
  classical
  have hseq : ∀ m, queryClosureSeq (stepOrig u_z n) U m ⊆ queryClosureSeq (stepFull u_z n) U m := by
    intro m
    induction m with
    | zero => exact Finset.Subset.refl _
    | succ m ih =>
      intro q hq
      obtain ⟨α, hα, hqα⟩ := Finset.mem_biUnion.mp hq
      exact Finset.mem_biUnion.mpr ⟨α, ih hα, Finset.mem_union_left _ hqα⟩
  intro q hq
  obtain ⟨m, hm, hqm⟩ := Finset.mem_biUnion.mp hq
  exact Finset.mem_biUnion.mpr ⟨m, hm, hseq m hqm⟩

/-! ### Conflict predicate and Claim 13 -/

/-- Two query sets `Q₁, Q₂` conflict with respect to `u_z, u_{z'}` if they share a word in the
symmetric difference `u_z △ u_{z'}`. -/
def QuerySetsConflict (u_z u_z' : PartialOracle) (Q₁ Q₂ : Finset (List Bool)) : Prop :=
  ∃ α, α ∈ Q₁ ∧ α ∈ Q₂ ∧ ¬(α ∈ toOracle u_z ↔ α ∈ toOracle u_z')

theorem querySetsConflict_iff {u_z u_z' : PartialOracle} {Q₁ Q₂ : Finset (List Bool)} :
    QuerySetsConflict u_z u_z' Q₁ Q₂ ↔
      ∃ α, α ∈ Q₁ ∧ α ∈ Q₂ ∧ ¬(α ∈ toOracle u_z ↔ α ∈ toOracle u_z') := Iff.rfl

/-- **Claim 13** (Dose, MFCS 2019): if `Q₁, Q₂` are `F`-closed subsets of `{q | n ≤ |q| ≤ γ}` that
conflict wrt `u_z, u_{z'}`, then they conflict in a word of length `n`. -/
theorem claim13_conflict_at_n {t : ReqTable} {w₀ u u_z u_z' : PartialOracle} {n γ : ℕ}
    {z z' : List Bool} {Q₁ Q₂ : Finset (List Bool)}
    (hsound : SoundPosF t w₀) (hw₀ : Extends w₀ u)
    (hu_valid : IsValid t u) (hu_len : u.length = 2 ^ n - 1)
    (huz_ext : Extends u u_z) (huz_valid : IsValid t u_z)
    (huz_len : u_z.length = 2 ^ (γ + 1) - 1) (hz_len : z.length = n) (hz_mem : z ∈ toOracle u_z)
    (hmin_z : ∀ v : PartialOracle, v.length = 2 ^ (γ + 1) - 1 →
      (Extends u v ∧ IsValid t v ∧ z ∈ toOracle v) → lexKey u_z ≤ lexKey v)
    (huz'_ext : Extends u u_z') (huz'_valid : IsValid t u_z')
    (huz'_len : u_z'.length = 2 ^ (γ + 1) - 1) (hz'_len : z'.length = n)
    (hz'_mem : z' ∈ toOracle u_z')
    (hmin_z' : ∀ v : PartialOracle, v.length = 2 ^ (γ + 1) - 1 →
      (Extends u v ∧ IsValid t v ∧ z' ∈ toOracle v) → lexKey u_z' ≤ lexKey v)
    (hQ1_b : ∀ q ∈ Q₁, n ≤ q.length ∧ q.length ≤ γ)
    (hQ1_F : ∀ i' x' y', 1 ≤ i' → codeword i' x' y' ∈ Q₁ →
      ∀ q ∈ queriesF (toOracle u_z) i' x', n ≤ q.length → q ∈ Q₁)
    (hQ2_F : ∀ i' x' y', 1 ≤ i' → codeword i' x' y' ∈ Q₂ →
      ∀ q ∈ queriesF (toOracle u_z') i' x', n ≤ q.length → q ∈ Q₂)
    (hconf : QuerySetsConflict u_z u_z' Q₁ Q₂) :
    ∃ α, α.length = n ∧ α ∈ Q₁ ∧ α ∈ Q₂ ∧ ¬(α ∈ toOracle u_z ↔ α ∈ toOracle u_z') := by
  classical
  let C : Finset (List Bool) :=
    (Q₁ ∩ Q₂).filter fun α => ¬(α ∈ toOracle u_z ↔ α ∈ toOracle u_z')
  have hCne : C.Nonempty := by
    obtain ⟨α, h1, h2, hdiff⟩ := hconf
    exact ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨h1, h2⟩, hdiff⟩⟩
  obtain ⟨α, hαC, hαmin⟩ := Finset.exists_min_image C dyad hCne
  obtain ⟨hα12, hαdiff⟩ := Finset.mem_filter.mp hαC
  obtain ⟨hα1, hα2⟩ := Finset.mem_inter.mp hα12
  obtain ⟨hα_ge, hα_le⟩ := hQ1_b α hα1
  by_cases hα_eq : α.length = n
  · exact ⟨α, hα_eq, hα1, hα2, hαdiff⟩
  · exfalso
    have hα_gt : n < α.length := by omega
    have hsym : ∀ (ua ub : PartialOracle) (za zb : List Bool) (Qa Qb : Finset (List Bool)),
        Extends u ua → IsValid t ua → ua.length = 2 ^ (γ + 1) - 1 →
        za.length = n → za ∈ toOracle ua →
        (∀ v : PartialOracle, v.length = 2 ^ (γ + 1) - 1 →
          (Extends u v ∧ IsValid t v ∧ za ∈ toOracle v) → lexKey ua ≤ lexKey v) →
        Extends u ub → IsValid t ub → ub.length = 2 ^ (γ + 1) - 1 →
        zb.length = n → zb ∈ toOracle ub →
        (∀ v : PartialOracle, v.length = 2 ^ (γ + 1) - 1 →
          (Extends u v ∧ IsValid t v ∧ zb ∈ toOracle v) → lexKey ub ≤ lexKey v) →
        (∀ i' x' y', 1 ≤ i' → codeword i' x' y' ∈ Qa →
          ∀ q ∈ queriesF (toOracle ua) i' x', n ≤ q.length → q ∈ Qa) →
        (∀ i' x' y', 1 ≤ i' → codeword i' x' y' ∈ Qb →
          ∀ q ∈ queriesF (toOracle ub) i' x', n ≤ q.length → q ∈ Qb) →
        (∀ β, β ∈ Qa → β ∈ Qb → ¬(β ∈ toOracle ua ↔ β ∈ toOracle ub) → dyad α ≤ dyad β) →
        α ∈ Qa → α ∈ Qb → α ∈ toOracle ua → α ∉ toOracle ub → False := by
      intro ua ub za zb Qa Qb hua_ext hua_v hua_l hza_l hza_m hmin_a
        hub_ext hub_v hub_l hzb_l hzb_m hmin_b hQaF hQbF hminC hαa hαb hα_in hα_out
      have h11 := claim11_1 hsound hw₀ hu_valid hu_len hua_ext hua_v hua_l hza_l hza_m hmin_a
        hα_gt hα_le hα_in
      rcases h11 with ⟨p', k', hp'3, hp't, hk', rfl⟩ | ⟨i', x', hmem, hpos, hlo, hcw⟩
      · have h11_2 := claim11_2 hsound hw₀ hu_valid hu_len hub_ext hub_v hub_l hzb_l hzb_m hmin_b
          hp'3 hp't hk' (by simpa using hα_gt) (by simpa using hα_le)
        have hmem_b : List.replicate (p' ^ k') true ∈ wordsAtLen ub (p' ^ k') := by
          rw [h11_2]; exact Finset.mem_singleton_self _
        exact hα_out (mem_wordsAtLen.mp hmem_b).2
      · have hi' : 1 ≤ i' := t.key_pos (.inl i') hmem
        have hne_eval : evalF (toOracle ua) i' x' ≠ evalF (toOracle ub) i' x' := by
          intro heq
          have hα_lt_ub : dyad α < ub.length := by
            rw [hub_l]
            have h1 := dyad_lt_two_pow_succ_sub_one α
            have h2 : 2 ^ (α.length + 1) ≤ 2 ^ (γ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          rw [hcw, heq] at hlo hα_lt_ub hα_out
          exact hα_out (hub_v.v5 i' x' hmem hpos hlo hα_lt_ub)
        obtain ⟨β, hβa, hβb, hβdiff⟩ :=
          exists_common_diff_query_of_evalF_ne (Or.inl hne_eval)
        have hβ_ge : n ≤ β.length := by
          by_contra hlt
          have hβ_lt_u : dyad β < u.length := by
            rw [hu_len]; exact dyad_lt_two_pow_of_length_lt (by omega)
          have ha := toOracle_mem_iff_of_extends hua_ext hβ_lt_u
          have hb := toOracle_mem_iff_of_extends hub_ext hβ_lt_u
          exact hβdiff (ha.trans hb.symm)
        have hβ_Qa : β ∈ Qa := hQaF i' x' _ hi' (hcw ▸ hαa) β hβa hβ_ge
        have hβ_Qb : β ∈ Qb := hQbF i' x' _ hi' (hcw ▸ hαb) β hβb hβ_ge
        have hβ_lt : dyad β < dyad α := by rw [hcw]; exact dyad_query_lt_codeword hβa
        have hle := hminC β hβ_Qa hβ_Qb hβdiff
        omega
    by_cases hα_in : α ∈ toOracle u_z
    · have hα_out : α ∉ toOracle u_z' := fun h => hαdiff ⟨fun _ => h, fun _ => hα_in⟩
      exact hsym u_z u_z' z z' Q₁ Q₂ huz_ext huz_valid huz_len hz_len hz_mem hmin_z
        huz'_ext huz'_valid huz'_len hz'_len hz'_mem hmin_z' hQ1_F hQ2_F
        (fun β h1 h2 hd => hαmin β (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨h1, h2⟩, hd⟩))
        hα1 hα2 hα_in hα_out
    · have hα_in' : α ∈ toOracle u_z' := by
        by_contra hnot
        exact hαdiff ⟨fun h => absurd h hα_in, fun h => absurd h hnot⟩
      exact hsym u_z' u_z z' z Q₂ Q₁ huz'_ext huz'_valid huz'_len hz'_len hz'_mem hmin_z'
        huz_ext huz_valid huz_len hz_len hz_mem hmin_z hQ2_F hQ1_F
        (fun β h2 h1 hd =>
          hαmin β (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨h1, h2⟩, fun h => hd h.symm⟩))
        hα2 hα1 hα_in' hα_in

/-! ### Repaired Claim 14 (unified for `(t_s, Q_orig)` and `(t_{s'-1}, Q_full)`) -/

/-- **Repaired Claim 14** (unified extension theorem): for any base table `t_base` extending into
`t_s` with `SoundPosF t_base w_base` and non-conflicting closed query sets `Q₁, Q₂`, any
`t_base`-valid `v` of length `2^(n+1) - 1` agreeing with `u_z` on `Q₁` and `u_{z'}` on `Q₂`
extends to a `t_base`-valid `v'` of length `2^(γ+1) - 1` maintaining agreement on `Q₁` and `Q₂`. -/
theorem claim14_extend {t_base t_s : ReqTable} {w_base w₀ u u_z u_z' v : PartialOracle}
    {n γ : ℕ} {z z' : List Bool} {Q₁ Q₂ : Finset (List Bool)}
    (ht_ext : t_base.Extends t_s)
    (hsound_base : SoundPosF t_base w_base) (hw_base : Extends w_base u)
    (hsound_s : SoundPosF t_s w₀) (hw₀ : Extends w₀ u)
    (hu_valid : IsValid t_s u) (hu_len : u.length = 2 ^ n - 1)
    (hn_le : n ≤ γ)
    (huz_ext : Extends u u_z) (huz_valid : IsValid t_s u_z)
    (huz_len : u_z.length = 2 ^ (γ + 1) - 1) (hz_len : z.length = n) (hz_mem : z ∈ toOracle u_z)
    (hmin_z : ∀ w : PartialOracle, w.length = 2 ^ (γ + 1) - 1 →
      (Extends u w ∧ IsValid t_s w ∧ z ∈ toOracle w) → lexKey u_z ≤ lexKey w)
    (huz'_ext : Extends u u_z') (huz'_valid : IsValid t_s u_z')
    (huz'_len : u_z'.length = 2 ^ (γ + 1) - 1) (hz'_len : z'.length = n)
    (hz'_mem : z' ∈ toOracle u_z')
    (hmin_z' : ∀ w : PartialOracle, w.length = 2 ^ (γ + 1) - 1 →
      (Extends u w ∧ IsValid t_s w ∧ z' ∈ toOracle w) → lexKey u_z' ≤ lexKey w)
    (hQ1_F : ∀ i' x' y', 1 ≤ i' → codeword i' x' y' ∈ Q₁ →
      ∀ q ∈ queriesF (toOracle u_z) i' x', n ≤ q.length → q ∈ Q₁)
    (hQ2_F : ∀ i' x' y', 1 ≤ i' → codeword i' x' y' ∈ Q₂ →
      ∀ q ∈ queriesF (toOracle u_z') i' x', n ≤ q.length → q ∈ Q₂)
    (hQ1_K : ∀ i' x' y', 1 ≤ i' → n < (codeword i' x' y').length →
      codeword i' x' y' ∈ Q₁ → codeword i' x' y' ∈ toOracle u_z →
      (Sum.inl i' ∈ t_base.dom ∧ 0 < t_base.val (.inl i') ∧
          (t_base.val (.inl i')).toNat ≤ dyad (codeword i' x' y')) ∨
        ∃ a b d p, 1 ≤ a ∧ y' = pair3 (List.replicate a false) (List.replicate b false) d ∧
          PathAcceptsWithin (toOracle u_z) a b d p ∧
          ∀ q ∈ pathQueriesWithin (toOracle u_z) a b d p, n ≤ q.length → q ∈ Q₁)
    (hQ2_K : ∀ i' x' y', 1 ≤ i' → n < (codeword i' x' y').length →
      codeword i' x' y' ∈ Q₂ → codeword i' x' y' ∈ toOracle u_z' →
      (Sum.inl i' ∈ t_base.dom ∧ 0 < t_base.val (.inl i') ∧
          (t_base.val (.inl i')).toNat ≤ dyad (codeword i' x' y')) ∨
        ∃ a b d p, 1 ≤ a ∧ y' = pair3 (List.replicate a false) (List.replicate b false) d ∧
          PathAcceptsWithin (toOracle u_z') a b d p ∧
          ∀ q ∈ pathQueriesWithin (toOracle u_z') a b d p, n ≤ q.length → q ∈ Q₂)
    (hnc : ¬QuerySetsConflict u_z u_z' Q₁ Q₂)
    (hv_ext : Extends u v) (hv_len : v.length = 2 ^ (n + 1) - 1) (hv_valid : IsValid t_base v)
    (hv_ag1 : ∀ q ∈ Q₁, dyad q < v.length → (q ∈ toOracle v ↔ q ∈ toOracle u_z))
    (hv_ag2 : ∀ q ∈ Q₂, dyad q < v.length → (q ∈ toOracle v ↔ q ∈ toOracle u_z')) :
    ∃ v' : PartialOracle, Extends v v' ∧ v'.length = 2 ^ (γ + 1) - 1 ∧ IsValid t_base v' ∧
      (∀ q ∈ Q₁, dyad q < v'.length → (q ∈ toOracle v' ↔ q ∈ toOracle u_z)) ∧
      (∀ q ∈ Q₂, dyad q < v'.length → (q ∈ toOracle v' ↔ q ∈ toOracle u_z')) := by
  classical
  have hnc' : ∀ q ∈ Q₁, q ∈ Q₂ → (q ∈ toOracle u_z ↔ q ∈ toOracle u_z') := by
    intro q h1 h2
    by_contra hdiff
    exact hnc ⟨q, h1, h2, hdiff⟩
  -- Induct on the number of levels `d` above `n`, from `0` to `γ - n`.
  suffices hlev : ∀ d, n + d ≤ γ →
      ∃ w : PartialOracle, Extends v w ∧ w.length = 2 ^ (n + d + 1) - 1 ∧ IsValid t_base w ∧
        (∀ q ∈ Q₁, dyad q < w.length → (q ∈ toOracle w ↔ q ∈ toOracle u_z)) ∧
        (∀ q ∈ Q₂, dyad q < w.length → (q ∈ toOracle w ↔ q ∈ toOracle u_z')) by
    obtain ⟨v', hvv', hv'l, hv'v, ha1, ha2⟩ := hlev (γ - n) (by omega)
    have heq : n + (γ - n) + 1 = γ + 1 := by omega
    rw [heq] at hv'l
    exact ⟨v', hvv', hv'l, hv'v, ha1, ha2⟩
  intro d hd
  induction d with
  | zero => exact ⟨v, extends_refl v, by simpa using hv_len, hv_valid, hv_ag1, hv_ag2⟩
  | succ d ih =>
    obtain ⟨w, hvw, hw_len, hw_valid, hw_ag1, hw_ag2⟩ := ih (by omega)
    let m : ℕ := n + d + 1
    have hm_gt : n < m := by omega
    have hm_le : m ≤ γ := by omega
    have hwu : Extends u w := extends_trans hv_ext hvw
    by_cases hp3_base : ∃ p' k', IsPrimeMod4Three p' ∧ t_base.hasNegPrime p' ∧ 1 ≤ k' ∧ m = p' ^ k'
    · -- Case 1: `m = p'^k'` with `p' ∈ ℙ₃` and `-p' ∈ ran(t_base)` -> set `{1^m}`.
      obtain ⟨p', k', hp'3, hp't, hk', hm_eq⟩ := hp3_base
      have hp't_s : t_s.hasNegPrime p' := ReqTable.hasNegPrime_of_extends ht_ext hp't
      let w' := extendLevel w m {List.replicate m true}
      have hw_len_m : w.length = 2 ^ m - 1 := hw_len
      have hw'_valid : IsValid t_base w' := by
        dsimp only [w']
        rw [hm_eq] at hw_len_m ⊢
        exact isValid_extendLevel_singleton_primePow hk' (Or.inr hp'3) hp't hw_len_m hw_valid
          (List.length_replicate)
      have hw'_len : w'.length = 2 ^ (n + (d + 1) + 1) - 1 := by
        have h := length_extendLevel hw_len_m {List.replicate m true}
        have heq : m + 1 = n + (d + 1) + 1 := by omega
        rwa [heq] at h
      have h11z := claim11_2 hsound_s hw₀ hu_valid hu_len huz_ext huz_valid huz_len hz_len hz_mem
        hmin_z hp'3 hp't_s hk' (by omega) (by omega)
      have h11z' := claim11_2 hsound_s hw₀ hu_valid hu_len huz'_ext huz'_valid huz'_len hz'_len
        hz'_mem hmin_z' hp'3 hp't_s hk' (by omega) (by omega)
      have hag_lvl : ∀ (uz : PartialOracle),
          wordsAtLen uz (p' ^ k') = {List.replicate (p' ^ k') true} →
          ∀ q, q.length = m → (q ∈ toOracle w' ↔ q ∈ toOracle uz) := by
        intro uz hset q hql
        rw [mem_toOracle_extendLevel_of_length hw_len_m _ hql, Finset.mem_singleton]
        have hmem_iff : q ∈ wordsAtLen uz (p' ^ k') ↔ q = List.replicate m true := by
          rw [hset, Finset.mem_singleton, hm_eq]
        rw [← hmem_iff, mem_wordsAtLen]
        exact ⟨fun h => h.2, fun h => ⟨by rw [← hm_eq]; exact hql, h⟩⟩
      have hm_next : 2 ^ (n + (d + 1) + 1) = 2 ^ (m + 1) := by rfl
      refine ⟨w', extends_trans hvw (extends_extendLevel w m _), hw'_len, hw'_valid, ?_, ?_⟩
      · intro q hq1 hqlt
        by_cases hlt : dyad q < w.length
        · rw [toOracle_mem_iff_of_extends (extends_extendLevel w m _) hlt]
          exact hw_ag1 q hq1 hlt
        · have hql : q.length = m := by
            rw [length_eq_iff_dyad_bounds]
            rw [hw_len_m] at hlt
            rw [hw'_len, hm_next] at hqlt
            omega
          exact hag_lvl u_z h11z q hql
      · intro q hq2 hqlt
        by_cases hlt : dyad q < w.length
        · rw [toOracle_mem_iff_of_extends (extends_extendLevel w m _) hlt]
          exact hw_ag2 q hq2 hlt
        · have hql : q.length = m := by
            rw [length_eq_iff_dyad_bounds]
            rw [hw_len_m] at hlt
            rw [hw'_len, hm_next] at hqlt
            omega
          exact hag_lvl u_z' h11z' q hql
    · -- Case 2: `m` is NOT `p'^k'` for any `p' ∈ ℙ₃` with `-p' ∈ ran(t_base)` -> bit-by-bit!
      push Not at hp3_base
      have hstep_bits : ∀ j ≤ 2 ^ m,
          ∃ cur : PartialOracle, Extends w cur ∧ cur.length = 2 ^ m - 1 + j ∧ IsValid t_base cur ∧
            (∀ q ∈ Q₁, dyad q < cur.length → (q ∈ toOracle cur ↔ q ∈ toOracle u_z)) ∧
            (∀ q ∈ Q₂, dyad q < cur.length → (q ∈ toOracle cur ↔ q ∈ toOracle u_z')) := by
        intro j hj
        induction j with
        | zero => exact ⟨w, extends_refl w, by simpa using hw_len, hw_valid, hw_ag1, hw_ag2⟩
        | succ j ihj =>
          obtain ⟨cur, hwcur, hcur_len, hcur_valid, hcur_ag1, hcur_ag2⟩ := ihj (by omega)
          have hcur_u : Extends u cur := extends_trans hwu hwcur
          let α := dyadInv cur.length
          have hα_dyad : dyad α = cur.length := dyad_dyadInv cur.length
          have hα_len : α.length = m := by
            rw [length_eq_iff_dyad_bounds, hα_dyad]
            have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
            have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
            omega
          -- Agreement on `q` below `cur.length` when `(n ≤ |q| → q ∈ Q₁)`.
          have hag_under1 : ∀ q, dyad q < cur.length → (n ≤ q.length → q ∈ Q₁) →
              (q ∈ toOracle cur ↔ q ∈ toOracle u_z) := by
            intro q hqlt hqQ
            by_cases hqn : n ≤ q.length
            · exact hcur_ag1 q (hqQ hqn) hqlt
            · have hq_u : dyad q < u.length := by
                rw [hu_len]; exact dyad_lt_two_pow_of_length_lt (by omega)
              exact (toOracle_mem_iff_of_extends hcur_u hq_u).trans
                (toOracle_mem_iff_of_extends huz_ext hq_u).symm
          have hag_under2 : ∀ q, dyad q < cur.length → (n ≤ q.length → q ∈ Q₂) →
              (q ∈ toOracle cur ↔ q ∈ toOracle u_z') := by
            intro q hqlt hqQ
            by_cases hqn : n ≤ q.length
            · exact hcur_ag2 q (hqQ hqn) hqlt
            · have hq_u : dyad q < u.length := by
                rw [hu_len]; exact dyad_lt_two_pow_of_length_lt (by omega)
              exact (toOracle_mem_iff_of_extends hcur_u hq_u).trans
                (toOracle_mem_iff_of_extends huz'_ext hq_u).symm
          -- Helper: extend agreement to `cur ++ [b]` by checking only `q = α`.
          have hlift : ∀ (b : Bool),
              IsValid t_base (cur ++ [b]) →
              (α ∈ Q₁ → (b = true ↔ α ∈ toOracle u_z)) →
              (α ∈ Q₂ → (b = true ↔ α ∈ toOracle u_z')) →
              ∃ cur' : PartialOracle, Extends w cur' ∧ cur'.length = 2 ^ m - 1 + (j + 1) ∧
                IsValid t_base cur' ∧
                (∀ q ∈ Q₁, dyad q < cur'.length → (q ∈ toOracle cur' ↔ q ∈ toOracle u_z)) ∧
                (∀ q ∈ Q₂, dyad q < cur'.length → (q ∈ toOracle cur' ↔ q ∈ toOracle u_z')) := by
            intro b hb_v hb1 hb2
            refine ⟨cur ++ [b], extends_trans hwcur (extends_append cur [b]),
              by simp [hcur_len]; omega, hb_v, ?_, ?_⟩
            · intro q hq1 hqlt
              simp only [List.length_append, List.length_singleton] at hqlt
              by_cases hlt : dyad q < cur.length
              · rw [toOracle_mem_iff_of_extends (extends_append cur [b]) hlt]
                exact hcur_ag1 q hq1 hlt
              · have hqeq : q = α := by
                  have hdq : dyad q = cur.length := by omega
                  rw [← dyadInv_dyad q, hdq]
                subst hqeq
                rw [toOracle_mem_iff, hα_dyad]
                simpa [List.getD_eq_getElem?_getD] using hb1 hq1
            · intro q hq2 hqlt
              simp only [List.length_append, List.length_singleton] at hqlt
              by_cases hlt : dyad q < cur.length
              · rw [toOracle_mem_iff_of_extends (extends_append cur [b]) hlt]
                exact hcur_ag2 q hq2 hlt
              · have hqeq : q = α := by
                  have hdq : dyad q = cur.length := by omega
                  rw [← dyadInv_dyad q, hdq]
                subst hqeq
                rw [toOracle_mem_iff, hα_dyad]
                simpa [List.getD_eq_getElem?_getD] using hb2 hq2
          -- Subcase 2a: `α = 1^{p'^k'}` with `p' ∈ ℙ₃, t_s.hasNegPrime p'`.
          by_cases h2a : ∃ p' k', IsPrimeMod4Three p' ∧ t_s.hasNegPrime p' ∧ 1 ≤ k' ∧
              α = List.replicate (p' ^ k') true
          · obtain ⟨p', k', hp'3, hp't_s, hk', hα_rep⟩ := h2a
            have hm_eq : m = p' ^ k' := by rw [← hα_len, hα_rep, List.length_replicate]
            have hodd_m : m % 2 = 1 := by
              rw [hm_eq]; have := hp'3.mod_four
              have h1 := Nat.odd_iff.mpr (by omega : p' % 2 = 1)
              exact Nat.odd_iff.mp (Odd.pow h1)
            have hnp_base : ∀ q' l', t_base.hasNegPrime q' → 1 ≤ l' → m ≠ q' ^ l' := by
              intro q' l' hq't hl' heq
              have hq'0 : q' ≠ 0 := by
                intro h0; subst h0
                rw [zero_pow (by omega)] at heq
                omega
              rcases ReqTable.hasNegPrime_cases hq't hq'0 with ⟨hq'1, _⟩ | ⟨hq'3, _⟩
              · obtain ⟨hpq, _⟩ := prime_pow_eq_iff hp'3.prime hq'1.prime hk'
                  (hm_eq.symm.trans heq)
                exact hq'1.ne_mod4Three hp'3 hpq.symm
              · exact hp3_base q' l' hq'3 hq't hl' heq
            have hv_true : IsValid t_base (cur ++ [true]) :=
              (oneBitExt_a hcur_valid (by rw [hα_len]; exact hodd_m)
                (fun q' l' hq't hl' => by rw [hα_len]; exact hnp_base q' l' hq't hl')).2
            have h11z := claim11_2 hsound_s hw₀ hu_valid hu_len huz_ext huz_valid huz_len hz_len
              hz_mem hmin_z hp'3 hp't_s hk' (by omega) (by omega)
            have h11z' := claim11_2 hsound_s hw₀ hu_valid hu_len huz'_ext huz'_valid huz'_len
              hz'_len hz'_mem hmin_z' hp'3 hp't_s hk' (by omega) (by omega)
            have hmem_z : α ∈ toOracle u_z := by
              have : α ∈ wordsAtLen u_z (p' ^ k') := by
                rw [h11z, hα_rep]; exact Finset.mem_singleton_self _
              exact (mem_wordsAtLen.mp this).2
            have hmem_z' : α ∈ toOracle u_z' := by
              have : α ∈ wordsAtLen u_z' (p' ^ k') := by
                rw [h11z', hα_rep]; exact Finset.mem_singleton_self _
              exact (mem_wordsAtLen.mp this).2
            exact hlift true hv_true (fun _ => by simp [hmem_z]) (fun _ => by simp [hmem_z'])
          -- Subcase 2b: `α = c(i', x', F_{i'}^{cur}(x'))` forced by V5 of `t_base`.
          · by_cases h2b : ∃ i' x', Sum.inl i' ∈ t_base.dom ∧ 0 < t_base.val (.inl i') ∧
                (t_base.val (.inl i')).toNat ≤ cur.length ∧
                α = codeword i' x' (evalF (toOracle cur) i' x')
            · obtain ⟨i', x', hmem, hpos, hlo, hcw⟩ := h2b
              have hv_true : IsValid t_base (cur ++ [true]) :=
                (oneBitExt_e hsound_base hcur_valid (extends_trans hw_base hcur_u) hmem hpos hlo
                  hcw rfl).1
              have hi' : 1 ≤ i' := t_base.key_pos (.inl i') hmem
              have hmem_s : Sum.inl i' ∈ t_s.dom := ht_ext.dom_subset hmem
              have hval_s : t_s.val (.inl i') = t_base.val (.inl i') := ht_ext.val_eq hmem
              have hα_lt_z : dyad α < u_z.length := by
                rw [huz_len]
                exact lt_of_lt_of_le (dyad_lt_two_pow_succ_sub_one α)
                  (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) (by omega)) 1)
              have hα_lt_z' : dyad α < u_z'.length := by rw [huz'_len, ← huz_len]; exact hα_lt_z
              have hag_z : α ∈ Q₁ → α ∈ toOracle u_z := by
                intro hα1
                have heq : evalF (toOracle cur) i' x' = evalF (toOracle u_z) i' x' := by
                  refine (evalF_congr fun q hq => ?_).1
                  have hqlt : dyad q < cur.length := by
                    have hlt := dyad_query_lt_codeword (y := evalF (toOracle cur) i' x') hq
                    rw [← hcw, hα_dyad] at hlt
                    have h1 : q.length < α.length := by
                      have := length_mem_queriesF_le hq
                      have := claim7_codeword_bounds i' x' (evalF (toOracle cur) i' x')
                      rw [← hcw] at this; omega
                    exact hα_dyad ▸ dyad_lt_of_length_lt h1
                  exact hag_under1 q hqlt (hQ1_F i' x' _ hi' (hcw ▸ hα1) q hq)
                rw [hcw, heq] at hα_dyad hα_lt_z ⊢
                exact huz_valid.v5 i' x' hmem_s (by rw [hval_s]; exact hpos)
                  (by rw [hval_s, hα_dyad]; exact hlo) hα_lt_z
              have hag_z' : α ∈ Q₂ → α ∈ toOracle u_z' := by
                intro hα2
                have heq : evalF (toOracle cur) i' x' = evalF (toOracle u_z') i' x' := by
                  refine (evalF_congr fun q hq => ?_).1
                  have hqlt : dyad q < cur.length := by
                    have h1 : q.length < α.length := by
                      have := length_mem_queriesF_le hq
                      have := claim7_codeword_bounds i' x' (evalF (toOracle cur) i' x')
                      rw [← hcw] at this; omega
                    exact hα_dyad ▸ dyad_lt_of_length_lt h1
                  exact hag_under2 q hqlt (hQ2_F i' x' _ hi' (hcw ▸ hα2) q hq)
                rw [hcw, heq] at hα_dyad hα_lt_z' ⊢
                exact huz'_valid.v5 i' x' hmem_s (by rw [hval_s]; exact hpos)
                  (by rw [hval_s, hα_dyad]; exact hlo) hα_lt_z'
              exact hlift true hv_true (fun h => by simp [hag_z h]) (fun h => by simp [hag_z' h])
            -- Subcase 2c: `α = codeword i' x' y'` in `(Q₁ ∩ u_z) ∪ (Q₂ ∩ u_{z'})`.
            · by_cases h2c : ∃ i' x' y', 1 ≤ i' ∧ α = codeword i' x' y' ∧
                  ((α ∈ Q₁ ∧ α ∈ toOracle u_z) ∨ (α ∈ Q₂ ∧ α ∈ toOracle u_z'))
              · obtain ⟨i', x', y', hi', hcw, hside⟩ := h2c
                have hV1_side : ∀ (uz : PartialOracle) (Q : Finset (List Bool)),
                    IsValid t_s uz →
                    (∀ q, dyad q < cur.length → (n ≤ q.length → q ∈ Q) →
                      (q ∈ toOracle cur ↔ q ∈ toOracle uz)) →
                    (∀ q ∈ queriesF (toOracle uz) i' x', n ≤ q.length → q ∈ Q) →
                    (∀ hlen : n < (codeword i' x' y').length,
                      codeword i' x' y' ∈ Q → codeword i' x' y' ∈ toOracle uz →
                      (Sum.inl i' ∈ t_base.dom ∧ 0 < t_base.val (.inl i') ∧
                          (t_base.val (.inl i')).toNat ≤ dyad (codeword i' x' y')) ∨
                        ∃ a b d p, 1 ≤ a ∧
                          y' = pair3 (List.replicate a false) (List.replicate b false) d ∧
                          PathAcceptsWithin (toOracle uz) a b d p ∧
                          ∀ q ∈ pathQueriesWithin (toOracle uz) a b d p, n ≤ q.length → q ∈ Q) →
                    α ∈ Q → α ∈ toOracle uz →
                    evalF (toOracle (cur ++ [true])) i' x' = y' ∧
                      y' ∈ K_lang (toOracle (cur ++ [true])) := by
                  intro uz Q huz_v hag_u hQF hQK hαQ hα_in
                  obtain ⟨heval_uz, _⟩ := huz_v.v1 i' x' y' hi' (hcw ▸ hα_in)
                  have heval_cur : evalF (toOracle cur) i' x' = y' := by
                    rw [← heval_uz]
                    refine (evalF_congr fun q hq => ?_).1
                    have hqlt : dyad q < cur.length := by
                      rw [← hα_dyad, hcw]; exact dyad_query_lt_codeword hq
                    exact hag_u q hqlt (hQF q hq)
                  have heval_cur1 : evalF (toOracle (cur ++ [true])) i' x' = y' := by
                    rw [← heval_uz]
                    refine (evalF_congr fun q hq => ?_).1
                    have hqlt : dyad q < cur.length := by
                      rw [← hα_dyad, hcw]; exact dyad_query_lt_codeword hq
                    rw [toOracle_mem_iff_of_extends (extends_append cur [true]) hqlt]
                    exact hag_u q hqlt (hQF q hq)
                  rcases hQK (by rw [← hcw, hα_len]; exact hm_gt) (hcw ▸ hαQ) (hcw ▸ hα_in) with
                    ⟨hmem_b, hpos_b, hlo_b⟩ | ⟨a, b, d, p, ha1, hy_eq, hpath, hpathQ⟩
                  · exfalso
                    exact h2b ⟨i', x', hmem_b, hpos_b, by rwa [← hcw, hα_dyad] at hlo_b,
                      by rw [heval_cur]; exact hcw⟩
                  · refine ⟨heval_cur1, mem_K_lang_iff.mpr
                      ⟨a, b, d, ha1, hy_eq, (acceptsWithin_iff _ _ _ _).mpr ⟨p, ?_⟩⟩⟩
                    refine (pathAcceptsWithin_congr fun q hq => ?_).1.mpr hpath
                    have hq_len : q.length < α.length := by
                      have h1 := length_mem_pathQueriesWithin_le hq
                      have h2 : b < y'.length := by
                        rw [hy_eq, length_pair3]; simp; omega
                      have h3 := claim7_codeword_bounds i' x' y'
                      rw [← hcw] at h3; omega
                    have hqlt : dyad q < cur.length := hα_dyad ▸ dyad_lt_of_length_lt hq_len
                    rw [toOracle_mem_iff_of_extends (extends_append cur [true]) hqlt]
                    exact hag_u q hqlt (hpathQ q hq)
                have hV1 : evalF (toOracle (cur ++ [true])) i' x' = y' ∧
                    y' ∈ K_lang (toOracle (cur ++ [true])) := by
                  rcases hside with ⟨h1, hm1⟩ | ⟨h2, hm2⟩
                  · exact hV1_side u_z Q₁ huz_valid hag_under1
                      (hQ1_F i' x' y' hi' (hcw ▸ h1)) (hQ1_K i' x' y' hi') h1 hm1
                  · exact hV1_side u_z' Q₂ huz'_valid hag_under2
                      (hQ2_F i' x' y' hi' (hcw ▸ h2)) (hQ2_K i' x' y' hi') h2 hm2
                have hv_true : IsValid t_base (cur ++ [true]) := by
                  refine isValid_append_true_core hcur_valid
                    (fun i'' x'' y'' _ heq => ?_)
                    (fun _ _ p' _ _ hp'3 _ k' _ hlen =>
                      absurd (by rw [← hcw]; exact hlen)
                        (claim7_codeword_ne_prime_pow i' x' y' (by have := hp'3.mod_four; omega)))
                    (fun _ q' _ hq'1 _ k' _ hlen =>
                      absurd (by rw [← hcw]; exact hlen)
                        (claim7_codeword_ne_prime_pow i' x' y' (by have := hq'1.mod_four; omega)))
                  obtain ⟨rfl, rfl, rfl⟩ := claim7_codeword_inj (hcw.symm.trans heq)
                  exact hV1
                refine hlift true hv_true ?_ ?_
                · intro hα1
                  rcases hside with ⟨_, hm1⟩ | ⟨h2, hm2⟩
                  · simp [hm1]
                  · simp [(hnc' α hα1 h2).mpr hm2]
                · intro hα2
                  rcases hside with ⟨h1, hm1⟩ | ⟨_, hm2⟩
                  · simp [(hnc' α h1 hα2).mp hm1]
                  · simp [hm2]
              -- Subcase 2d: otherwise append `false`!
              · have hv_false : IsValid t_base (cur ++ [false]) := by
                  refine isValid_append_false_core hcur_valid
                    (fun i' j' p' _ hmem hp'3 hv k' hk' hrep => ?_)
                    (fun i' x' hmem hpos hlo heq =>
                      h2b ⟨i', x', hmem, hpos, hlo, heq⟩)
                  have hm_eq : m = p' ^ k' := by
                    change α = List.replicate (p' ^ k') true at hrep
                    rw [← hα_len, hrep, List.length_replicate]
                  exact absurd hm_eq (hp3_base p' k' hp'3
                    (ReqTable.hasNegPrime_iff.mpr ⟨.inr (i', j'), hmem, hv⟩) hk')
                have hnot1 : α ∈ Q₁ → α ∉ toOracle u_z := by
                  intro hα1 hmem_z
                  rcases claim11_1 hsound_s hw₀ hu_valid hu_len huz_ext huz_valid huz_len hz_len
                    hz_mem hmin_z (by omega) (by omega) hmem_z with
                    ⟨p', k', hp'3, hp't, hk', hrep⟩ | ⟨i', x', hmem_i, _, _, hcw⟩
                  · exact h2a ⟨p', k', hp'3, hp't, hk', hrep⟩
                  · exact h2c ⟨i', x', evalF (toOracle u_z) i' x', t_s.key_pos (.inl i') hmem_i,
                      hcw, Or.inl ⟨hα1, hmem_z⟩⟩
                have hnot2 : α ∈ Q₂ → α ∉ toOracle u_z' := by
                  intro hα2 hmem_z'
                  rcases claim11_1 hsound_s hw₀ hu_valid hu_len huz'_ext huz'_valid huz'_len
                    hz'_len hz'_mem hmin_z' (by omega) (by omega) hmem_z' with
                    ⟨p', k', hp'3, hp't, hk', hrep⟩ | ⟨i', x', hmem_i, _, _, hcw⟩
                  · exact h2a ⟨p', k', hp'3, hp't, hk', hrep⟩
                  · exact h2c ⟨i', x', evalF (toOracle u_z') i' x', t_s.key_pos (.inl i') hmem_i,
                      hcw, Or.inr ⟨hα2, hmem_z'⟩⟩
                exact hlift false hv_false (fun h => by simp [hnot1 h]) (fun h => by simp [hnot2 h])
      obtain ⟨w', hww', hw'_len, hw'_valid, hw'_ag1, hw'_ag2⟩ := hstep_bits (2 ^ m) le_rfl
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have h2 : 2 ^ (n + (d + 1) + 1) = 2 ^ m + 2 ^ m := by
        have heq : n + (d + 1) + 1 = m + 1 := by omega
        rw [heq]; ring
      refine ⟨w', extends_trans hvw hww', by omega, hw'_valid, hw'_ag1, hw'_ag2⟩


end Papers.lipics_mfcs_2019_47

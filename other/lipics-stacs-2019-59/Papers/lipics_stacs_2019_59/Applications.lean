module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Watson, "A ZPP ${ }^{\text {NP
   }[1]}$ Lifting Theorem", lipics-stacs-2019-59, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.59. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2019_59.ApplicationsUS
public import Papers.lipics_stacs_2019_59.Lifting

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Communication Complexity Applications (Theorem 3)

This module combines the `CautiousBPP^{NP[1]}` lifting theorem (`theorem2_cautious`) with the query
lower bounds and communication upper bounds of Sections 5.1 and 5.2 (`ApplicationsMA`,
`ApplicationsUS`) to prove **Theorem 3**:

1. `theorem3_ma` (Theorem 3(i)): `MA^{cc} ∩ coMA^{cc} ⊄ ZPP^{NP[1]cc}`.
2. `theorem3_us` (Theorem 3(ii)): `US^{cc} ∩ coUS^{cc} ⊄ ZPP^{NP[1]cc}`.
-/

namespace Papers.lipics_stacs_2019_59

/-! ### Elementary helpers -/

private theorem exists_le_of_iInf_nat_le {α : Sort*} (f : α → ℕ) {c : ℕ}
    (h : (⨅ a, (f a : ℕ∞)) ≤ (c : ℕ∞)) : ∃ a, f a ≤ c := by
  by_contra hnot
  push Not at hnot
  have hge : ((c + 1 : ℕ) : ℕ∞) ≤ ⨅ a, (f a : ℕ∞) :=
    le_iInf fun a => by exact_mod_cast hnot a
  have hle : ((c + 1 : ℕ) : ℕ∞) ≤ (c : ℕ∞) := hge.trans h
  have : c + 1 ≤ c := by exact_mod_cast hle
  omega

private theorem exists_poly_lt_two_pow (C d a b : ℕ) :
    ∃ i : ℕ, C * (a * i + b) ^ d < 2 ^ i := by
  let K := C * (a * (d + 1) + b) ^ d
  let t := K + 1
  refine ⟨(d + 1) * t, ?_⟩
  have ht1 : 1 ≤ t := Nat.succ_le_succ (Nat.zero_le K)
  have hlin : a * ((d + 1) * t) + b ≤ (a * (d + 1) + b) * t := by
    have hb : b ≤ b * t := Nat.le_mul_of_pos_right b ht1
    have hmul : (a * (d + 1) + b) * t = a * ((d + 1) * t) + b * t := by ring
    omega
  have hpow1 : (a * ((d + 1) * t) + b) ^ d ≤ (a * (d + 1) + b) ^ d * t ^ d := by
    calc (a * ((d + 1) * t) + b) ^ d
        ≤ ((a * (d + 1) + b) * t) ^ d := Nat.pow_le_pow_left hlin d
      _ = (a * (d + 1) + b) ^ d * t ^ d := Nat.mul_pow _ _ d
  have hstep1 : C * (a * ((d + 1) * t) + b) ^ d ≤ K * t ^ d := by
    calc C * (a * ((d + 1) * t) + b) ^ d
        ≤ C * ((a * (d + 1) + b) ^ d * t ^ d) := Nat.mul_le_mul_left C hpow1
      _ = K * t ^ d := by dsimp only [K]; ring
  have ht_lt : t < 2 ^ t := Nat.lt_two_pow_self
  have hK_lt : K < 2 ^ t := lt_of_lt_of_le (Nat.lt_succ_self K) ht_lt.le
  have htd_le : t ^ d ≤ (2 ^ t) ^ d := Nat.pow_le_pow_left ht_lt.le d
  have hpos : 0 < (2 ^ t) ^ d := by positivity
  calc C * (a * ((d + 1) * t) + b) ^ d
      ≤ K * t ^ d := hstep1
    _ ≤ K * (2 ^ t) ^ d := Nat.mul_le_mul_left K htd_le
    _ < 2 ^ t * (2 ^ t) ^ d := Nat.mul_lt_mul_of_pos_right hK_lt hpos
    _ = (2 ^ t) ^ (d + 1) := (pow_succ' (2 ^ t) d).symm
    _ = 2 ^ ((d + 1) * t) := by rw [← pow_mul, mul_comm]

private theorem log_two_pow_add_two {k : ℕ} (hk : 2 ≤ k) :
    Nat.log 2 (2 ^ k + 2) = k := by
  have hge : 2 ^ k ≤ 2 ^ k + 2 := Nat.le_add_right _ _
  have h2lt : 2 < 2 ^ k := by
    calc 2 < 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hlt : 2 ^ k + 2 < 2 ^ (k + 1) := by
    rw [pow_succ']; omega
  exact le_antisymm
    (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by positivity)).mpr hlt))
    ((Nat.le_log_iff_pow_le (by norm_num) (by positivity)).mpr hge)

/-! ### Theorem 3(i): `MA^{cc} ∩ coMA^{cc} ⊄ ZPP^{NP[1]cc}` -/

section Theorem3MA

/-- Parameter `ℓ_i = 2^(i + 5)` for the `MA ∩ coMA` separation family. -/
@[expose] public def maEll (i : ℕ) : ℕ := 2 ^ (i + 5)

/-- Outer dimension `n_i = 2 * ℓ_i^2 = 2^(2i + 11)` (`≥ 2048 ≥ 1024`). -/
@[expose] public def maN (i : ℕ) : ℕ := 2 * maEll i * maEll i

/-- Gadget size `m_i = n_i^30`. -/
@[expose] public def maM (i : ℕ) : ℕ := (maN i) ^ 30

private theorem maN_eq_pow (i : ℕ) : maN i = 2 ^ (2 * i + 11) := by
  unfold maN maEll
  calc 2 * 2 ^ (i + 5) * 2 ^ (i + 5)
      = 2 ^ 1 * 2 ^ (i + 5) * 2 ^ (i + 5) := by ring
    _ = 2 ^ (1 + (i + 5) + (i + 5)) := by rw [← pow_add, ← pow_add]
    _ = 2 ^ (2 * i + 11) := congrArg (2 ^ ·) (by omega)

private theorem maM_eq_pow (i : ℕ) : maM i = 2 ^ (60 * i + 330) := by
  unfold maM
  rw [maN_eq_pow, ← pow_mul]
  exact congrArg (2 ^ ·) (by omega)

private theorem maN_ge_1024 (i : ℕ) : 1024 ≤ maN i := by
  rw [maN_eq_pow]
  calc 1024 ≤ 2 ^ 11 := by norm_num
    _ ≤ 2 ^ (2 * i + 11) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The explicit lifted family separating `MA^{cc} ∩ coMA^{cc}` from `ZPP^{NP[1]cc}`:
`F_i = maSepFn (2^(i+5)) ∘ IND_{m_i}^{n_i}` with `m_i = n_i^30`. -/
@[expose] public def maFamily : TwoPartyFamily where
  size i := maN i * maM i
  X i := Fin (maN i) → Fin (maM i)
  Y i := Fin (maN i) → Fin (maM i) → Bool
  fn i := composeInd (m := maM i) (maSepFn (maEll i))

private theorem maFamily_size_eq (i : ℕ) : maFamily.size i = 2 ^ (62 * i + 341) := by
  change maN i * maM i = 2 ^ (62 * i + 341)
  rw [maN_eq_pow, maM_eq_pow, ← pow_add]
  exact congrArg (2 ^ ·) (by omega)

private theorem maFamily_log_size (i : ℕ) :
    Nat.log 2 (maFamily.size i + 2) = 62 * i + 341 := by
  rw [maFamily_size_eq]
  exact log_two_pow_add_two (by omega)

private theorem maFamily_in_MACC : InMACC maFamily := by
  refine ⟨1, 2, fun i => ?_⟩
  have hdt : maDT (maSepFn (maEll i)) ≤ ((i + 6 : ℕ) : ℕ∞) := by
    have h := maDT_maSepFn_le (d := i + 5) (by omega)
    have heq : (i + 5 + 1 : ℕ) = i + 6 := by omega
    rw [heq] at h
    exact h
  obtain ⟨⟨T, hT⟩, hTcost⟩ := exists_le_of_iInf_nat_le
    (fun S : {S : MADT (maN i) // S.Solves (maSepFn (maEll i))} => S.1.cost) hdt
  have hcc : maCC (maFamily.fn i) ≤ ((Nat.clog 2 (maM i) + 1) * T.cost : ℕ) :=
    maCC_composeInd_le (m := maM i) (maSepFn (maEll i)) T hT
  refine hcc.trans ?_
  have hclog : Nat.clog 2 (maM i) = 60 * i + 330 := by
    rw [maM_eq_pow, Nat.clog_pow _ _ (by norm_num)]
  have hlog : Nat.log 2 (maFamily.size i + 2) = 62 * i + 341 := maFamily_log_size i
  have hnat : (Nat.clog 2 (maM i) + 1) * T.cost ≤
      1 * (Nat.log 2 (maFamily.size i + 2) + 1) ^ 2 := by
    rw [hclog, hlog]
    have hmul : (60 * i + 330 + 1) * T.cost ≤ (60 * i + 331) * (i + 6) :=
      Nat.mul_le_mul_left _ hTcost
    nlinarith
  exact_mod_cast hnat

private theorem maFamily_in_CoMACC : InCoMACC maFamily := by
  refine ⟨1, 2, fun i => ?_⟩
  have hdt : maDT (complPartial (maSepFn (maEll i))) ≤ ((i + 6 : ℕ) : ℕ∞) := by
    have h := maDT_compl_maSepFn_le (d := i + 5) (by omega)
    have heq : (i + 5 + 1 : ℕ) = i + 6 := by omega
    rw [heq] at h
    exact h
  obtain ⟨⟨T, hT⟩, hTcost⟩ := exists_le_of_iInf_nat_le
    (fun S : {S : MADT (maN i) // S.Solves (complPartial (maSepFn (maEll i)))} => S.1.cost) hdt
  have hcc : maCC (complTwoParty (maFamily.fn i)) ≤ ((Nat.clog 2 (maM i) + 1) * T.cost : ℕ) := by
    change maCC (complTwoParty (composeInd (m := maM i) (maSepFn (maEll i)))) ≤ _
    rw [complTwoParty_composeInd]
    exact maCC_composeInd_le (m := maM i) (complPartial (maSepFn (maEll i))) T hT
  refine hcc.trans ?_
  have hclog : Nat.clog 2 (maM i) = 60 * i + 330 := by
    rw [maM_eq_pow, Nat.clog_pow _ _ (by norm_num)]
  have hlog : Nat.log 2 (maFamily.size i + 2) = 62 * i + 341 := maFamily_log_size i
  have hnat : (Nat.clog 2 (maM i) + 1) * T.cost ≤
      1 * (Nat.log 2 (maFamily.size i + 2) + 1) ^ 2 := by
    rw [hclog, hlog]
    have hmul : (60 * i + 330 + 1) * T.cost ≤ (60 * i + 331) * (i + 6) :=
      Nat.mul_le_mul_left _ hTcost
    nlinarith
  exact_mod_cast hnat

private theorem maFamily_not_in_ZPPNP1CC : ¬ InZPPNP1CC maFamily := by
  rintro ⟨C, d, hbound⟩
  obtain ⟨i, hi⟩ := exists_poly_lt_two_pow (500 * C) d 62 342
  have hdt_ge : ((maEll i / 2 : ℕ) : ℕ∞) ≤ cautiousBPPNP1DT (maSepFn (maEll i)) :=
    cautiousBPPNP1DT_maSepFn_ge (by unfold maEll; exact Nat.one_le_two_pow)
  have h2i_le : (2 ^ i : ℕ) ≤ maEll i / 2 := by
    unfold maEll
    have h1 : 2 ^ (i + 5) = 2 ^ i * 32 := by rw [pow_add]; norm_num
    omega
  have hlog_ge : 1 ≤ Nat.log 2 (maN i) := by
    rw [maN_eq_pow, Nat.log_pow (by norm_num)]; omega
  have hlift := (theorem2_cautious (maN_ge_1024 i) (rfl : maM i = (maN i) ^ 30)
    (maSepFn (maEll i))).2
  have hle : ((2 ^ i : ℕ) : ℕ∞) ≤ ((500 * C * (62 * i + 342) ^ d : ℕ) : ℕ∞) := by
    calc ((2 ^ i : ℕ) : ℕ∞)
        = (1 : ℕ∞) * ((2 ^ i : ℕ) : ℕ∞) := (one_mul _).symm
      _ ≤ ((Nat.log 2 (maN i) : ℕ) : ℕ∞) * ((maEll i / 2 : ℕ) : ℕ∞) :=
          mul_le_mul (by exact_mod_cast hlog_ge) (by exact_mod_cast h2i_le) zero_le zero_le
      _ ≤ ((Nat.log 2 (maN i) : ℕ) : ℕ∞) * cautiousBPPNP1DT (maSepFn (maEll i)) := by gcongr
      _ ≤ (500 : ℕ∞) * cautiousBPPNP1CC (maFamily.fn i) := hlift
      _ ≤ (500 : ℕ∞) * zppNP1CC (maFamily.fn i) := by
          gcongr; exact cautiousBPPNP1CC_le_zppNP1CC (maFamily.fn i)
      _ ≤ (500 : ℕ∞) * ((C * (Nat.log 2 (maFamily.size i + 2) + 1) ^ d : ℕ) : ℕ∞) := by
          gcongr; exact hbound i
      _ = ((500 * C * (62 * i + 342) ^ d : ℕ) : ℕ∞) := by
          rw [maFamily_log_size]
          have h500 : (500 : ℕ∞) = ((500 : ℕ) : ℕ∞) := rfl
          rw [h500, ← Nat.cast_mul, ← mul_assoc]
  have hnat : 2 ^ i ≤ 500 * C * (62 * i + 342) ^ d := by exact_mod_cast hle
  omega

/-- **Theorem 3(i)**: `MA^{cc} ∩ coMA^{cc} ⊄ ZPP^{NP[1]cc}`. -/
public theorem theorem3_ma :
    ∃ F : TwoPartyFamily, InMACC F ∧ InCoMACC F ∧ ¬ InZPPNP1CC F :=
  ⟨maFamily, maFamily_in_MACC, maFamily_in_CoMACC, maFamily_not_in_ZPPNP1CC⟩

end Theorem3MA

/-! ### Theorem 3(ii): `US^{cc} ∩ coUS^{cc} ⊄ ZPP^{NP[1]cc}` -/

section Theorem3US

/-- Parameter `k_i = 2^(i + 10)` for the `US ∩ coUS` separation family. -/
public abbrev usK (i : ℕ) : ℕ := 2 ^ (i + 10)

/-- Outer dimension `n_i = 2 * k_i = 2^(i + 11)` (`≥ 2048 ≥ 1024`). -/
public abbrev usN (i : ℕ) : ℕ := 2 * usK i

/-- Gadget size `m_i = n_i^30`. -/
@[expose] public def usM (i : ℕ) : ℕ := (usN i) ^ 30

private theorem usN_eq_pow (i : ℕ) : usN i = 2 ^ (i + 11) := by
  calc 2 * 2 ^ (i + 10) = 2 ^ 1 * 2 ^ (i + 10) := by ring
    _ = 2 ^ (1 + (i + 10)) := (pow_add 2 _ _).symm
    _ = 2 ^ (i + 11) := congrArg (2 ^ ·) (by omega)

private theorem usM_eq_pow (i : ℕ) : usM i = 2 ^ (30 * i + 330) := by
  unfold usM
  rw [usN_eq_pow, ← pow_mul]
  exact congrArg (2 ^ ·) (by omega)

private theorem usN_ge_1024 (i : ℕ) : 1024 ≤ usN i := by
  rw [usN_eq_pow]
  calc 1024 ≤ 2 ^ 11 := by norm_num
    _ ≤ 2 ^ (i + 11) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The explicit lifted family separating `US^{cc} ∩ coUS^{cc}` from `ZPP^{NP[1]cc}`:
`F_i = usSepFn (2^(i+10)) ∘ IND_{m_i}^{n_i}` with `m_i = n_i^30`. -/
@[expose] public def usFamily : TwoPartyFamily where
  size i := usN i * usM i
  X i := Fin (2 * 2 ^ (i + 10)) → Fin (usM i)
  Y i := Fin (2 * 2 ^ (i + 10)) → Fin (usM i) → Bool
  fn i := composeInd (m := usM i) (usSepFn (2 ^ (i + 10)))

private theorem usFamily_size_eq (i : ℕ) : usFamily.size i = 2 ^ (31 * i + 341) := by
  change usN i * usM i = 2 ^ (31 * i + 341)
  rw [usN_eq_pow, usM_eq_pow, ← pow_add]
  exact congrArg (2 ^ ·) (by omega)

private theorem usFamily_log_size (i : ℕ) :
    Nat.log 2 (usFamily.size i + 2) = 31 * i + 341 := by
  rw [usFamily_size_eq]
  exact log_two_pow_add_two (by omega)

private theorem usFamily_in_USCC : InUSCC usFamily := by
  refine ⟨1, 1, fun i => ?_⟩
  have hcc : usCC (usFamily.fn i) ≤ ((i + 10 + Nat.clog 2 (usM i) : ℕ) : ℕ∞) := by
    dsimp only [usFamily]
    exact usCC_composeInd_usSepFn_le (i + 10) (usM i)
  refine hcc.trans ?_
  have hclog : Nat.clog 2 (usM i) = 30 * i + 330 := by
    rw [usM_eq_pow, Nat.clog_pow _ _ (by norm_num)]
  have hlog : Nat.log 2 (usFamily.size i + 2) = 31 * i + 341 := usFamily_log_size i
  have hnat : i + 10 + Nat.clog 2 (usM i) ≤ 1 * (Nat.log 2 (usFamily.size i + 2) + 1) ^ 1 := by
    rw [hclog, hlog, pow_one]; omega
  exact_mod_cast hnat

private theorem usFamily_in_CoUSCC : InCoUSCC usFamily := by
  refine ⟨1, 1, fun i => ?_⟩
  have hcc : usCC (complTwoParty (usFamily.fn i)) ≤ ((i + 10 + Nat.clog 2 (usM i) : ℕ) : ℕ∞) := by
    dsimp only [usFamily]
    exact usCC_compl_composeInd_usSepFn_le (i + 10) (usM i)
  refine hcc.trans ?_
  have hclog : Nat.clog 2 (usM i) = 30 * i + 330 := by
    rw [usM_eq_pow, Nat.clog_pow _ _ (by norm_num)]
  have hlog : Nat.log 2 (usFamily.size i + 2) = 31 * i + 341 := usFamily_log_size i
  have hnat : i + 10 + Nat.clog 2 (usM i) ≤ 1 * (Nat.log 2 (usFamily.size i + 2) + 1) ^ 1 := by
    rw [hclog, hlog, pow_one]; omega
  exact_mod_cast hnat

private theorem usFamily_not_in_ZPPNP1CC : ¬ InZPPNP1CC usFamily := by
  rintro ⟨C, d, hbound⟩
  obtain ⟨i, hi⟩ := exists_poly_lt_two_pow (500 * C) d 31 342
  have hk2 : 2 ≤ 2 ^ (i + 10) := by
    calc 2 ≤ 2 ^ 10 := by norm_num
      _ ≤ 2 ^ (i + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hdt_ge : (((2 ^ (i + 10) - 1) / 64 : ℕ) : ℕ∞) ≤ cautiousBPPNP1DT (usSepFn (2 ^ (i + 10))) :=
    cautiousBPPNP1DT_usSepFn_ge hk2
  have h2i_le : 2 ^ i ≤ (2 ^ (i + 10) - 1) / 64 := by
    have h1 : 2 ^ (i + 10) = 2 ^ i * 1024 := by rw [pow_add]; norm_num
    have h2 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
    omega
  have hlog_ge : 1 ≤ Nat.log 2 (2 * 2 ^ (i + 10)) := by
    change 1 ≤ Nat.log 2 (usN i)
    rw [usN_eq_pow, Nat.log_pow (by norm_num)]; omega
  have hlift := (theorem2_cautious (usN_ge_1024 i) (rfl : usM i = (2 * 2 ^ (i + 10)) ^ 30)
    (usSepFn (2 ^ (i + 10)))).2
  have hbi : zppNP1CC (composeInd (m := usM i) (usSepFn (2 ^ (i + 10)))) ≤
      ((C * (Nat.log 2 (usFamily.size i + 2) + 1) ^ d : ℕ) : ℕ∞) := by
    have h := hbound i
    dsimp only [usFamily] at h
    exact h
  have hle : ((2 ^ i : ℕ) : ℕ∞) ≤ ((500 * C * (31 * i + 342) ^ d : ℕ) : ℕ∞) := by
    calc ((2 ^ i : ℕ) : ℕ∞)
        = (1 : ℕ∞) * ((2 ^ i : ℕ) : ℕ∞) := (one_mul _).symm
      _ ≤ ((Nat.log 2 (2 * 2 ^ (i + 10)) : ℕ) : ℕ∞) * (((2 ^ (i + 10) - 1) / 64 : ℕ) : ℕ∞) :=
          mul_le_mul (by exact_mod_cast hlog_ge) (by exact_mod_cast h2i_le) zero_le zero_le
      _ ≤ ((Nat.log 2 (2 * 2 ^ (i + 10)) : ℕ) : ℕ∞) *
            cautiousBPPNP1DT (usSepFn (2 ^ (i + 10))) := by gcongr
      _ ≤ (500 : ℕ∞) * cautiousBPPNP1CC (composeInd (m := usM i) (usSepFn (2 ^ (i + 10)))) := hlift
      _ ≤ (500 : ℕ∞) * zppNP1CC (composeInd (m := usM i) (usSepFn (2 ^ (i + 10)))) := by
          gcongr; exact cautiousBPPNP1CC_le_zppNP1CC _
      _ ≤ (500 : ℕ∞) * ((C * (Nat.log 2 (usFamily.size i + 2) + 1) ^ d : ℕ) : ℕ∞) := by
          gcongr
      _ = ((500 * C * (31 * i + 342) ^ d : ℕ) : ℕ∞) := by
          rw [usFamily_log_size]
          have h500 : (500 : ℕ∞) = ((500 : ℕ) : ℕ∞) := rfl
          rw [h500, ← Nat.cast_mul, ← mul_assoc]
  have hnat : 2 ^ i ≤ 500 * C * (31 * i + 342) ^ d := by exact_mod_cast hle
  omega

/-- **Theorem 3(ii)**: `US^{cc} ∩ coUS^{cc} ⊄ ZPP^{NP[1]cc}`. -/
public theorem theorem3_us :
    ∃ F : TwoPartyFamily, InUSCC F ∧ InCoUSCC F ∧ ¬ InZPPNP1CC F :=
  ⟨usFamily, usFamily_in_USCC, usFamily_in_CoUSCC, usFamily_not_in_ZPPNP1CC⟩

end Theorem3US

end Papers.lipics_stacs_2019_59

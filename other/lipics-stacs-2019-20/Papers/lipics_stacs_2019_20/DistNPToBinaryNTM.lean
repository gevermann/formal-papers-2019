module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Cook and Turlough Neary,
   "Average-Case Completeness in Tag Systems", lipics-stacs-2019-20, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.20. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2019_20.HalfTapeMultiSimProof
public import Papers.lipics_stacs_2019_20.BlockTapeSimProof
public import Papers.lipics_stacs_2019_20.ConciseEncoding
public import Papers.lipics_stacs_2019_20.TuringSimulationProof
public import CslibFrontier.Computability.Complexity.Classes.AverageCase.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Tactic.PolyTime

/-!
# Unconditional Gurevich Longevity-Guard Reduction from `DistNP` and Polytime Encodings

This module establishes two core ingredients for Theorem 13:

1. **Unconditional Gurevich longevity-guard reduction** (`gurevich_longevity_guard_reduction`):
   For every distributional problem `P ∈ Cslib.Complexity.DistNP`, we construct an explicit
   single-tape binary nondeterministic Turing machine `M : BinaryNTM`, a longevity guard
   `l : List Bool → ℕ`, a polynomial-time injective encoding `w_enc : List Bool → List Bool`,
   and a polynomial `B : Polynomial ℕ` such that:
   - `M.HasLongevityGuard l` (on every `u : List Bool`, if `M` halts on `u`, it halts within
     `l u` steps),
   - `l (w_enc x) = B.eval x.length` for every `x`,
   - `M.HaltsWithin (w_enc x) (l (w_enc x)) ↔ x ∈ P.lang`,
   - `1 ≤ (w_enc x).length ≤ 15 * x.length + 12`,
   - `(2 : ℝ≥0∞) ^ (w_enc x).length * P.ens.dist x.length x ≤ poly(|x|)` (distributional
     domination).
2. **Polynomial-time computability of the concise encoding and step bound**:
   `padK_polyTime`, `totalL_polyTime`, `conciseEncodeBits_polyTime`, and `combBound_polyTime`.
-/

public section

namespace Papers.lipics_stacs_2019_20

open scoped ENNReal
open Turing.MultiTapeTM Cslib.Complexity Cslib.Complexity.BoundedHalting
  Cslib.Kolmogorov.DescriptionMethod

/-! ## 1. Unconditional Gurevich Longevity-Guard Reduction from `DistNP` -/

private theorem computes_unique_output {k : ℕ} {State : Type}
    (tm : Turing.MultiTapeTM k Bool State) {w out₁ out₂ : List Bool}
    (h₁ : tm.Computes w out₁) (h₂ : tm.Computes w out₂) : out₁ = out₂ := by
  obtain ⟨t₁, hh₁, ho₁⟩ := h₁
  obtain ⟨t₂, hh₂, ho₂⟩ := h₂
  rcases le_total t₁ t₂ with hle | hle
  · rw [← ho₁, ← ho₂, tm.runFrom_eq_of_halt _ hle hh₁]
  · rw [← ho₁, ← ho₂, tm.runFrom_eq_of_halt _ hle hh₂]

private def gurevichZTag (num den : List Bool → ℕ) (x : List Bool) : List Bool :=
  frame (lenWord x.length) ++ BoundedHalting.code num den x

private def gurevichVerifier (num den : List Bool → ℕ) (q : Polynomial ℕ)
    (V : List Bool × List Bool → Bool) (zv : List Bool × List Bool) : Bool :=
  decide (zv.1 = gurevichZTag num den (unframe zv.2)) &&
    decide ((dropFrame zv.2).length = q.eval (unframe zv.2).length) &&
    V (unframe zv.2, dropFrame zv.2)

private theorem gurevichZTag_polyTime {num den : List Bool → ℕ}
    (hnum : ComputableInPolyTime num encBits encNat)
    (hden : ComputableInPolyTime den encBits encNat) :
    ComputableInPolyTime (gurevichZTag num den) encBits encBits := by
  have hl : ComputableInPolyTime (fun x => frame (lenWord x.length)) encBits encBits :=
    (ComputableInPolyTime.bitsFrame encBits).comp
      (lenWord_polyTime.comp ComputableInPolyTime.length_bits)
  exact ComputableInPolyTime.bitsAppend hl (code_polyTime hnum hden)

private theorem gurevichVerifier_polyTime {num den : List Bool → ℕ}
    (hnum : ComputableInPolyTime num encBits encNat)
    (hden : ComputableInPolyTime den encBits encNat) (q : Polynomial ℕ)
    {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTime V (encPair encBits encBits) encBool) :
    ComputableInPolyTime (gurevichVerifier num den q V) (encPair encBits encBits) encBool := by
  have hx := ComputableInPolyTime.unframe.comp (ComputableInPolyTime.snd encBits encBits)
  have hw := ComputableInPolyTime.dropFrame.comp (ComputableInPolyTime.snd encBits encBits)
  exact ComputableInPolyTime.bool_and'
    (.bool_and'
      (.decide_eq' (ComputableInPolyTime.fst encBits encBits)
        ((gurevichZTag_polyTime hnum hden).comp hx))
      (.decide_eq' (ComputableInPolyTime.length_bits.comp hw)
        ((ComputableInPolyTime.unary_eval q).comp (ComputableInPolyTime.length_bits.comp hx))))
    (hV.comp (hx.prod hw))

private theorem wenc_polyTime {num den : List Bool → ℕ}
    (hnum : ComputableInPolyTime num encBits encNat)
    (hden : ComputableInPolyTime den encBits encNat) :
    ComputableInPolyTime
      (fun x => frame (gurevichZTag num den x).length.bits ++ gurevichZTag num den x)
      encBits encBits := by
  have hcode : ComputableInPolyTime (gurevichZTag num den) encBits encBits :=
    gurevichZTag_polyTime hnum hden
  have hlenU : ComputableInPolyTime (fun x => (gurevichZTag num den x).length) encBits encUnary :=
    ComputableInPolyTime.length_bits.comp hcode
  have hbits : ComputableInPolyTime (fun x => (gurevichZTag num den x).length.bits)
      encBits encBits :=
    (ComputableInPolyTime.natBits.comp ComputableInPolyTime.unary_to_binary).comp hlenU
  have hfr : ComputableInPolyTime (fun x => frame (gurevichZTag num den x).length.bits)
      encBits encBits :=
    (ComputableInPolyTime.bitsFrame encBits).comp hbits
  exact ComputableInPolyTime.bitsAppend hfr hcode

private theorem two_pow_size_le (m : ℕ) : 2 ^ m.size ≤ 2 * m + 1 := by
  by_cases hm : m = 0
  · simp [hm]
  · have hpos : 0 < m.size := Nat.size_pos.mpr (Nat.pos_of_ne_zero hm)
    have hlt : m.size - 1 < m.size := Nat.sub_lt hpos Nat.one_pos
    have hle : 2 ^ (m.size - 1) ≤ m := Nat.lt_size.mp hlt
    have heq : m.size = (m.size - 1) + 1 := (Nat.sub_add_cancel hpos).symm
    rw [heq, pow_succ]
    omega

/-- **Unconditional Gurevich longevity-guard reduction from `DistNP`**:
Every distributional problem `P ∈ Cslib.Complexity.DistNP` reduces via a polynomial-time
injective encoding `w_enc` (with `1 ≤ |w_enc x| ≤ 15|x| + 12` and distributional weight bound
`2^{|w_enc x|} · D_{|x|}(x) ≤ poly(|x|)`) to bounded halting of a single-tape binary
nondeterministic Turing machine `M : BinaryNTM` equipped with a longevity guard `l` satisfying
`l (w_enc x) = B.eval x.length` for a polynomial `B`. -/
theorem gurevich_longevity_guard_reduction {P : DistProblem} (hP : P ∈ DistNP) :
    ∃ (M : BinaryNTM) (l : List Bool → ℕ) (w_enc : List Bool → List Bool) (B : Polynomial ℕ),
      M.HasLongevityGuard l ∧
      (∀ x, l (w_enc x) = B.eval x.length) ∧
      (∀ x : List Bool, x.length ≤ B.eval x.length) ∧
      (∀ x, M.HaltsWithin (w_enc x) (l (w_enc x)) ↔ x ∈ P.lang) ∧
      (∀ x, 1 ≤ (w_enc x).length) ∧
      (∀ x, (w_enc x).length ≤ 15 * x.length + 12) ∧
      Function.Injective w_enc ∧
      ComputableInPolyTime w_enc encBits encBits ∧
      (∀ x, (2 : ℝ≥0∞) ^ (w_enc x).length * P.ens.dist x.length x ≤
        ((64 * (10 * x.length + 7) ^ 2 * (6 * x.length + 5) ^ 2 *
          (2 * x.length + 1) ^ 4 : ℕ) : ℝ≥0∞)) := by
  classical
  obtain ⟨⟨q, V, hVpoly, hVer⟩, num, den, hnum, hden, hden0, hcdf⟩ := mem_DistNP.mp hP
  obtain ⟨T, s_sp, hT, -, k, State, hfin, tm, htm⟩ :=
    gurevichVerifier_polyTime hnum hden q hVpoly
  let _ : Fintype State := Fintype.ofFinite State
  obtain ⟨cT, dT, hTle⟩ := Cslib.polynomiallyBounded_iff_le.mp hT
  let H := multiSimH tm
  let M : BinaryNTM := halfToBinaryNTM H
  let w_enc (x : List Bool) : List Bool :=
    frame (gurevichZTag num den x).length.bits ++ gurevichZTag num den x
  -- Half-tape longevity bound as a function of raw input `u`
  let hBound (u : List Bool) : ℕ :=
    let b := (extractLenInfo u).1.length
    let z := (extractZ u).length
    let xLen := Cslib.BitString.binaryValue (unframe (extractZ u))
    let vLen := 2 * xLen + 1 + q.eval xLen
    let inLen := 2 * z + 1 + vLen
    let tBd := cT * (inLen + 1) ^ dT
    (b + 1) * (2 * b + 5) + z * (2 * b + 4 * z + 12) + (2 * b + 4 * z + 2 * vLen + 17) +
      (tBd * (4 * (b + 2 * z + vLen + 4 + tBd) + 2) + 1)
  let l0 (u : List Bool) : ℕ := 80 * (blockWidth (SimCell k) + 1) * (hBound u + 1) ^ 2
  -- Polynomial upper bound `B` on `l0 (w_enc x)`
  let zP : Polynomial ℕ := Polynomial.C 5 * Polynomial.X + Polynomial.C 3
  let vP : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + q
  let inP : Polynomial ℕ := Polynomial.C 2 * zP + Polynomial.C 1 + vP
  let tP : Polynomial ℕ := Polynomial.C cT * (inP + Polynomial.C 1) ^ dT
  let hP_poly : Polynomial ℕ :=
    (zP + Polynomial.C 1) * (Polynomial.C 2 * zP + Polynomial.C 5) +
    zP * (Polynomial.C 6 * zP + Polynomial.C 12) +
    (Polynomial.C 6 * zP + Polynomial.C 2 * vP + Polynomial.C 17) +
    (tP * (Polynomial.C 4 * (Polynomial.C 3 * zP + vP + Polynomial.C 4 + tP) +
      Polynomial.C 2) + Polynomial.C 1)
  let B : Polynomial ℕ :=
    Polynomial.C (80 * (blockWidth (SimCell k) + 1)) * (hP_poly + Polynomial.C 1) ^ 2
  let l (u : List Bool) : ℕ :=
    max (l0 u) (B.eval (Cslib.BitString.binaryValue (unframe (extractZ u))))
  have hzTag_len : ∀ x, (gurevichZTag num den x).length ≤ 5 * x.length + 3 := by
    intro x
    have h1 := length_code_le hcdf hden0 x
    have h2 := Nat.size_le_self x.length
    simp only [gurevichZTag, List.length_append, length_frame, length_lenWord]
    omega
  have hzTag_inj : Function.Injective (gurevichZTag num den) := fun x x' h =>
    code_injective hcdf hden0 (frame_append_inj h).2
  -- Step 1: `H` has longevity guard `hBound`
  have hH_lg : H.HasLongevityGuard hBound := by
    intro u hH
    obtain ⟨v, hcomp⟩ := multiSimH_backward tm u hH
    have hpair_v : frame (extractZ u) ++ v = encPair encBits encBits (extractZ u, v) := by
      simp [encPair_apply]
    rw [hpair_v] at hcomp
    have hcomp_ver : tm.Computes (encPair encBits encBits (extractZ u, v))
        (encBool (gurevichVerifier num den q V (extractZ u, v))) :=
      (htm (extractZ u, v)).1
    have hout_eq : [true] = encBool (gurevichVerifier num den q V (extractZ u, v)) :=
      computes_unique_output tm hcomp hcomp_ver
    have hver_true : gurevichVerifier num den q V (extractZ u, v) = true := by
      cases hv : gurevichVerifier num den q V (extractZ u, v)
      · rw [hv] at hout_eq; simp [encBool_apply] at hout_eq
      · rfl
    simp only [gurevichVerifier, Bool.and_eq_true, decide_eq_true_eq] at hver_true
    obtain ⟨⟨hz_eq, hw_len⟩, hV_true⟩ := hver_true
    let x₀ := unframe v
    let w₀ := dropFrame v
    let v' := frame x₀ ++ w₀
    have hv'_ver : gurevichVerifier num den q V (extractZ u, v') = true := by
      simp only [gurevichVerifier, v', unframe_frame_append, dropFrame_frame_append,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hz_eq, hw_len⟩, hV_true⟩
    have hxLen_eq : Cslib.BitString.binaryValue (unframe (extractZ u)) = x₀.length := by
      rw [hz_eq, gurevichZTag, unframe_frame_append, binaryValue_lenWord]
    have hv'_len : v'.length = 2 * x₀.length + 1 + q.eval x₀.length := by
      dsimp only [v']
      rw [List.length_append, length_frame, show w₀.length = q.eval x₀.length from hw_len]
    have hpair_v' : frame (extractZ u) ++ v' = encPair encBits encBits (extractZ u, v') := by
      simp [encPair_apply]
    have htm_v' := htm (extractZ u, v')
    rw [hv'_ver] at htm_v'
    have hT_le : T (encPair encBits encBits (extractZ u, v')).length ≤
        cT * (2 * (extractZ u).length + 1 + (2 * x₀.length + 1 + q.eval x₀.length) + 1) ^ dT := by
      have hlen_in : (encPair encBits encBits (extractZ u, v')).length =
          2 * (extractZ u).length + 1 + (2 * x₀.length + 1 + q.eval x₀.length) := by
        simp [encPair_apply, length_frame, hv'_len]
      rw [hlen_in]
      exact hTle _
    obtain ⟨hhalt_t, hout_t⟩ := htm_v'.runFrom_of_le hT_le
    rw [← hpair_v'] at hhalt_t hout_t
    have hfwd := multiSimH_forward tm u v'
      (cT * (2 * (extractZ u).length + 1 + (2 * x₀.length + 1 + q.eval x₀.length) + 1) ^ dT)
      hhalt_t (by simpa [encBool_apply] using hout_t)
    simpa only [hBound, hxLen_eq, hv'_len] using hfwd
  -- Step 2: `M` has longevity guard `l0` and hence `l`
  have hM_lg0 : M.HasLongevityGuard l0 := halfToBinaryNTM_longevity H hH_lg
  have hM_lg : M.HasLongevityGuard l := by
    intro u hu
    obtain ⟨t, ht, hht⟩ := hM_lg0 u hu
    exact ⟨t, le_trans ht (le_max_left _ _), hht⟩
  -- Step 3: On `u = w_enc x`, `l0 (w_enc x) ≤ B.eval x.length`, so `l (w_enc x) = B.eval x.length`
  have hl0_le_B : ∀ x, l0 (w_enc x) ≤ B.eval x.length := by
    intro x
    have hcode_le : (gurevichZTag num den x).length ≤ 5 * x.length + 3 := hzTag_len x
    have hb_eq : (extractLenInfo (w_enc x)).1 = (gurevichZTag num den x).length.bits :=
      congrArg Prod.fst (extractLenInfo_wenc (gurevichZTag num den x))
    have hz_eq : extractZ (w_enc x) = gurevichZTag num den x :=
      extractZ_wenc (gurevichZTag num den x)
    have hb_le : (extractLenInfo (w_enc x)).1.length ≤ 5 * x.length + 3 := by
      rw [hb_eq, Nat.size_eq_bits_len]
      exact le_trans (Nat.size_le_self _) hcode_le
    have hz_le : (extractZ (w_enc x)).length ≤ 5 * x.length + 3 := by
      rw [hz_eq]; exact hcode_le
    have hxLen : Cslib.BitString.binaryValue (unframe (extractZ (w_enc x))) = x.length := by
      rw [hz_eq, gurevichZTag, unframe_frame_append, binaryValue_lenWord]
    have hB_eval : B.eval x.length =
        80 * (blockWidth (SimCell k) + 1) * (hP_poly.eval x.length + 1) ^ 2 := by
      simp [B]
    have hh_le : hBound (w_enc x) ≤ hP_poly.eval x.length := by
      dsimp only [hBound]
      rw [hxLen]
      set b := (extractLenInfo (w_enc x)).1.length
      set z := (extractZ (w_enc x)).length
      set zp := zP.eval x.length
      set vp := vP.eval x.length
      set inp := inP.eval x.length
      set tp := tP.eval x.length
      have hzp : zp = 5 * x.length + 3 := by simp [zp, zP]
      have hvp : vp = 2 * x.length + 1 + q.eval x.length := by simp [vp, vP]
      have hinp : inp = 2 * zp + 1 + vp := by simp [inp, inP, zp, vp]
      have htp : tp = cT * (inp + 1) ^ dT := by simp [tp, tP, inp]
      have hhp : hP_poly.eval x.length =
          (zp + 1) * (2 * zp + 5) + zp * (6 * zp + 12) + (6 * zp + 2 * vp + 17) +
          (tp * (4 * (3 * zp + vp + 4 + tp) + 2) + 1) := by
        simp [hP_poly, zp, vp, tp]
      rw [hhp]
      have hb_le' : b ≤ zp := by omega
      have hz_le' : z ≤ zp := by omega
      have hin_le : 2 * z + 1 + (2 * x.length + 1 + q.eval x.length) ≤ inp := by omega
      have ht_le : cT * (2 * z + 1 + (2 * x.length + 1 + q.eval x.length) + 1) ^ dT ≤ tp := by
        rw [htp]
        exact Nat.mul_le_mul_left cT (Nat.pow_le_pow_left (by omega) dT)
      have h1 : (b + 1) * (2 * b + 5) ≤ (zp + 1) * (2 * zp + 5) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h2 : z * (2 * b + 4 * z + 12) ≤ zp * (6 * zp + 12) :=
        Nat.mul_le_mul hz_le' (by omega)
      have h3 : 2 * b + 4 * z + 2 * (2 * x.length + 1 + q.eval x.length) + 17 ≤
          6 * zp + 2 * vp + 17 := by omega
      have h4 : cT * (2 * z + 1 + (2 * x.length + 1 + q.eval x.length) + 1) ^ dT *
          (4 * (b + 2 * z + (2 * x.length + 1 + q.eval x.length) + 4 +
            cT * (2 * z + 1 + (2 * x.length + 1 + q.eval x.length) + 1) ^ dT) + 2) ≤
          tp * (4 * (3 * zp + vp + 4 + tp) + 2) :=
        Nat.mul_le_mul ht_le (by omega)
      omega
    rw [hB_eval]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have hl_eq : ∀ x, l (w_enc x) = B.eval x.length := by
    intro x
    have hxLen : Cslib.BitString.binaryValue (unframe (extractZ (w_enc x))) = x.length := by
      rw [extractZ_wenc, gurevichZTag, unframe_frame_append, binaryValue_lenWord]
    dsimp only [l]
    rw [hxLen]
    exact max_eq_right (hl0_le_B x)
  -- Step 4: Correctness `M.HaltsWithin (w_enc x) (l (w_enc x)) ↔ x ∈ P.lang`
  have hcorr : ∀ x, M.HaltsWithin (w_enc x) (l (w_enc x)) ↔ x ∈ P.lang := by
    intro x
    have hiff_halts : M.HaltsWithin (w_enc x) (l (w_enc x)) ↔ H.Halts (w_enc x) := by
      rw [← halfToBinaryNTM_halts_iff H (w_enc x)]
      exact ⟨fun ⟨t, _, ht⟩ => ⟨t, ht⟩, hM_lg (w_enc x)⟩
    rw [hiff_halts]
    constructor
    · intro hH
      obtain ⟨v, hcomp⟩ := multiSimH_backward tm (w_enc x) hH
      rw [extractZ_wenc] at hcomp
      have hpair_v : frame (gurevichZTag num den x) ++ v =
          encPair encBits encBits (gurevichZTag num den x, v) := by
        simp [encPair_apply]
      rw [hpair_v] at hcomp
      have hout_eq := computes_unique_output tm hcomp (htm (gurevichZTag num den x, v)).1
      have hver : gurevichVerifier num den q V (gurevichZTag num den x, v) = true := by
        cases hv : gurevichVerifier num den q V (gurevichZTag num den x, v)
        · rw [hv] at hout_eq; simp [encBool_apply] at hout_eq
        · rfl
      simp only [gurevichVerifier, Bool.and_eq_true, decide_eq_true_eq] at hver
      obtain ⟨⟨hz_eq, hw_len⟩, hV_true⟩ := hver
      have hx_eq : x = unframe v := hzTag_inj hz_eq
      rw [hx_eq]
      exact (hVer (unframe v)).mpr ⟨dropFrame v, by simpa [encBits_apply] using hw_len, hV_true⟩
    · intro hx
      obtain ⟨w, hw_len, hVw⟩ := (hVer x).mp hx
      simp only [encBits_apply] at hw_len
      let v := frame x ++ w
      have hver : gurevichVerifier num den q V (gurevichZTag num den x, v) = true := by
        simp only [gurevichVerifier, v, unframe_frame_append, dropFrame_frame_append,
          Bool.and_eq_true, decide_eq_true_eq, true_and]
        exact ⟨hw_len, hVw⟩
      have htm_v := htm (gurevichZTag num den x, v)
      rw [hver] at htm_v
      obtain ⟨hhalt, hout⟩ := htm_v.runFrom_of_le le_rfl
      have hpair_v : encPair encBits encBits (gurevichZTag num den x, v) =
          frame (extractZ (w_enc x)) ++ v := by
        rw [extractZ_wenc]; simp [encPair_apply]
      rw [hpair_v] at hhalt hout
      obtain ⟨s, _, hs⟩ := multiSimH_forward tm (w_enc x) v _ hhalt
        (by simpa [encBool_apply] using hout)
      exact ⟨s, hs⟩
  -- Step 5: Length, injectivity, polytime, and distributional domination of `w_enc`
  have hB_ge_len : ∀ x : List Bool, x.length ≤ B.eval x.length := by
    intro x
    have h1 : x.length ≤ hP_poly.eval x.length := by
      simp [hP_poly, zP]; omega
    have h2 : B.eval x.length =
        80 * (blockWidth (SimCell k) + 1) * (hP_poly.eval x.length + 1) ^ 2 := by
      simp [B]
    rw [h2]
    have h3 : hP_poly.eval x.length ≤ (hP_poly.eval x.length + 1) ^ 2 := by nlinarith
    have h4 : (hP_poly.eval x.length + 1) ^ 2 ≤
        80 * (blockWidth (SimCell k) + 1) * (hP_poly.eval x.length + 1) ^ 2 :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hlen_pos : ∀ x, 1 ≤ (w_enc x).length := by
    intro x; simp [w_enc, length_frame]; omega
  have hlen_le : ∀ x, (w_enc x).length ≤ 15 * x.length + 12 := by
    intro x
    have h1 := hzTag_len x
    have h2 : (gurevichZTag num den x).length.bits.length ≤ (gurevichZTag num den x).length := by
      rw [Nat.size_eq_bits_len]; exact Nat.size_le_self _
    simp only [w_enc, List.length_append, length_frame]; omega
  have hinj : Function.Injective w_enc := fun x x' h => hzTag_inj (frame_append_inj h).2
  have hdom : ∀ x, (2 : ℝ≥0∞) ^ (w_enc x).length * P.ens.dist x.length x ≤
      ((64 * (10 * x.length + 7) ^ 2 * (6 * x.length + 5) ^ 2 *
        (2 * x.length + 1) ^ 4 : ℕ) : ℝ≥0∞) := by
    intro x
    have hlen_w : (w_enc x).length =
        2 * (gurevichZTag num den x).length.size + 2 * x.length.size + 2 +
          (BoundedHalting.code num den x).length := by
      simp only [w_enc, gurevichZTag, List.length_append, length_frame, length_lenWord,
        Nat.size_eq_bits_len]
      omega
    have hcode_le_hdr : (BoundedHalting.code num den x).length ≤
        (header [] (BoundedHalting.code num den x)).length := by
      simp only [length_header]; omega
    have hpow_code : (2 : ℝ≥0∞) ^ (BoundedHalting.code num den x).length ≤
        (2 : ℝ≥0∞) ^ (header [] (BoundedHalting.code num den x)).length := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hcode_le_hdr
    have h1 : 2 ^ (2 * (gurevichZTag num den x).length.size) ≤ (10 * x.length + 7) ^ 2 := by
      rw [pow_mul']
      have hz := hzTag_len x
      exact Nat.pow_le_pow_left ((two_pow_size_le _).trans (by omega)) 2
    have h2 : 2 ^ (2 * x.length.size) ≤ (2 * x.length + 1) ^ 2 := by
      rw [pow_mul']
      exact Nat.pow_le_pow_left (two_pow_size_le _) 2
    have hpref_nat : 2 ^ (2 * (gurevichZTag num den x).length.size + 2 * x.length.size + 2) ≤
        4 * (10 * x.length + 7) ^ 2 * (2 * x.length + 1) ^ 2 := by
      calc 2 ^ (2 * (gurevichZTag num den x).length.size + 2 * x.length.size + 2)
          = 4 * 2 ^ (2 * (gurevichZTag num den x).length.size) * 2 ^ (2 * x.length.size) := by
            rw [pow_add, pow_add]; ring
        _ ≤ 4 * (10 * x.length + 7) ^ 2 * (2 * x.length + 1) ^ 2 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 4 h1) h2
    have hpref : (2 : ℝ≥0∞) ^ (2 * (gurevichZTag num den x).length.size + 2 * x.length.size + 2) ≤
        ((4 * (10 * x.length + 7) ^ 2 * (2 * x.length + 1) ^ 2 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast hpref_nat
    have hhdr := two_pow_length_header_code_mul_le hcdf hden0 [] x
    rw [hlen_w, pow_add, mul_assoc]
    calc (2 : ℝ≥0∞) ^ (2 * (gurevichZTag num den x).length.size + 2 * x.length.size + 2) *
          ((2 : ℝ≥0∞) ^ (BoundedHalting.code num den x).length * P.ens.dist x.length x)
        ≤ ((4 * (10 * x.length + 7) ^ 2 * (2 * x.length + 1) ^ 2 : ℕ) : ℝ≥0∞) *
          ((2 : ℝ≥0∞) ^ (header [] (BoundedHalting.code num den x)).length *
            P.ens.dist x.length x) :=
          mul_le_mul' hpref (mul_le_mul_of_nonneg_right hpow_code zero_le)
      _ ≤ ((4 * (10 * x.length + 7) ^ 2 * (2 * x.length + 1) ^ 2 : ℕ) : ℝ≥0∞) *
          ((2 ^ (2 * ([] : List Bool).length + 4) * (6 * x.length + 5) ^ 2 *
            (2 * x.length + 1) ^ 2 : ℕ) : ℝ≥0∞) :=
          mul_le_mul_of_nonneg_left hhdr zero_le
      _ = ((64 * (10 * x.length + 7) ^ 2 * (6 * x.length + 5) ^ 2 *
            (2 * x.length + 1) ^ 4 : ℕ) : ℝ≥0∞) := by
          norm_cast; simp; ring
  exact ⟨M, l, w_enc, B, hM_lg, hl_eq, hB_ge_len, hcorr, hlen_pos, hlen_le, hinj,
    wenc_polyTime hnum hden, hdom⟩

/-! ## 2. Polynomial-Time Computability of Concise Encoding and Combined Bound -/

/-- `ceilLog2` is polynomial-time computable in unary. -/
theorem ceilLog2_polyTime : ComputableInPolyTime ceilLog2 encUnary encUnary :=
  ComputableInPolyTime.binary_clog_two.comp ComputableInPolyTime.unary_to_binary

/-- `extraC` is polynomial-time computable in unary. -/
theorem extraC_polyTime : ComputableInPolyTime extraC encUnary encUnary := by
  have h1 : ComputableInPolyTime (fun n => 2 ^ ceilLog2 n) encUnary encNat :=
    ComputableInPolyTime.binary_two_pow.comp ceilLog2_polyTime
  have h2 : ComputableInPolyTime (fun n => n + ceilLog2 n) encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add.comp (.prod .id' ceilLog2_polyTime))
  have hcond : ComputableInPolyTime (fun n => decide (2 ^ ceilLog2 n < n + ceilLog2 n))
      encUnary encBool :=
    ComputableInPolyTime.binary_lt' h1 h2
  exact hcond.ite_decide (.const 1) (.const 0)

/-- `padK` is polynomial-time computable in unary. -/
theorem padK_polyTime : ComputableInPolyTime padK encUnary encUnary := by
  have hsum : ComputableInPolyTime (fun n => ceilLog2 n + extraC n) encUnary encUnary :=
    ComputableInPolyTime.unary_add.comp (.prod ceilLog2_polyTime extraC_polyTime)
  have hcond : ComputableInPolyTime (fun n => decide (1 ≤ ceilLog2 n + extraC n))
      encUnary encBool :=
    ComputableInPolyTime.unary_le.comp (.prod (.const 1) hsum)
  have hite := hcond.ite_decide hsum (.const 1)
  convert hite using 1
  funext n; simp only [padK_val]; split_ifs <;> omega

/-- `totalL` is polynomial-time computable in unary. -/
theorem totalL_polyTime : ComputableInPolyTime totalL encUnary encUnary :=
  ComputableInPolyTime.unary_add.comp (.prod .id' padK_polyTime)

/-- `isExtraIdx` is polynomial-time computable from unary `(K, i)`. -/
theorem isExtraIdx_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => isExtraIdx p.1 p.2)
      (encPair encUnary encUnary) encBool := by
  let encA := encPair encUnary encUnary
  have htest : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => decide (p.1.2 = 2 ^ p.2))
      (encPair encA encUnary) encBool :=
    ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd encUnary encUnary).comp
          (ComputableInPolyTime.fst encA encUnary)))
      (ComputableInPolyTime.binary_two_pow.comp (ComputableInPolyTime.snd encA encUnary))
  exact ComputableInPolyTime.anyWithInput
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary encUnary)) htest

/-- `countExtraBelow` is polynomial-time computable from unary `(K, i)`. -/
theorem countExtraBelow_polyTime :
    ComputableInPolyTime (fun p : ℕ × ℕ => countExtraBelow p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  have htest : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × ℕ => decide (2 ^ p.2 < p.1.2))
      (encPair (encPair encUnary encUnary) encUnary) encBool :=
    ComputableInPolyTime.binary_lt'
      (ComputableInPolyTime.binary_two_pow.comp
        (ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary))
      (ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.snd encUnary encUnary).comp
          (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary)))
  have hfilt := ComputableInPolyTime.filterWithInput
    (test := fun (a : ℕ × ℕ) (b : ℕ) => decide (2 ^ b < a.2))
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst encUnary encUnary)) htest
  exact (ComputableInPolyTime.length_list encUnary).comp hfilt

/-- `dataBitAt` is polynomial-time computable. -/
theorem dataBitAt_polyTime :
    ComputableInPolyTime (fun p : List Bool × (ℕ × ℕ) => dataBitAt p.1 p.2.1 p.2.2)
      (encPair encBits (encPair encUnary encUnary)) encBool := by
  let encU2 := encPair encUnary encUnary
  have hidx : ComputableInPolyTime
      (fun p : List Bool × (ℕ × ℕ) => p.2.2 - countExtraBelow p.2.1 p.2.2)
      (encPair encBits encU2) encUnary :=
    ComputableInPolyTime.unary_sub.comp
      (.prod ((ComputableInPolyTime.snd encUnary encUnary).comp
        (ComputableInPolyTime.snd encBits encU2))
        (countExtraBelow_polyTime.comp (ComputableInPolyTime.snd encBits encU2)))
  exact ComputableInPolyTime.bitsGetDWithInput (ComputableInPolyTime.fst encBits encU2) hidx false

/-- `markedDataOnes` is polynomial-time computable from `(w, k)`. -/
theorem markedDataOnes_polyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ => markedDataOnes p.1 p.2)
      (encPair encBits encUnary) encUnary := by
  let encA := encPair encBits encUnary
  let encB := encPair encA encUnary
  have hL : ComputableInPolyTime (fun p : List Bool × ℕ => List.range (totalL p.1.length))
      encA (encList encUnary) :=
    ComputableInPolyTime.range.comp
      (totalL_polyTime.comp
        (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst encBits encUnary)))
  have hi_bin : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => q.2) encB encNat :=
    ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encA encUnary)
  have hq12 : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => q.1.2) encB encUnary :=
    (ComputableInPolyTime.snd encBits encUnary).comp (ComputableInPolyTime.fst encA encUnary)
  have hq11 : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => q.1.1) encB encBits :=
    (ComputableInPolyTime.fst encBits encUnary).comp (ComputableInPolyTime.fst encA encUnary)
  have hpowk : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => 2 ^ q.1.2) encB encNat :=
    ComputableInPolyTime.binary_two_pow.comp hq12
  have hpowk1 : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => 2 ^ (q.1.2 + 1))
      encB encNat :=
    ComputableInPolyTime.binary_two_pow.comp
      (ComputableInPolyTime.unary_add.comp (.prod hq12 (.const 1)))
  have hc1 : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × ℕ => decide (q.2 % 2 ^ (q.1.2 + 1) = 2 ^ q.1.2))
      encB encBool :=
    ComputableInPolyTime.decide_eq' (ComputableInPolyTime.binary_mod' hi_bin hpowk1) hpowk
  have hc2 : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × ℕ => decide (q.2 ≠ 2 ^ q.1.2)) encB encBool := by
    have h := ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_eq' hi_bin hpowk)
    have heq : (fun q : (List Bool × ℕ) × ℕ => decide (q.2 ≠ 2 ^ q.1.2)) =
        (fun b => !b) ∘ (fun q : (List Bool × ℕ) × ℕ => decide (q.2 = 2 ^ q.1.2)) := by
      funext q; simp
    rw [heq]; exact h
  have hK : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => padK q.1.1.length)
      encB encUnary :=
    padK_polyTime.comp (ComputableInPolyTime.length_bits.comp hq11)
  have hc3 : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × ℕ => decide (dataBitAt q.1.1 (padK q.1.1.length) q.2 = true))
      encB encBool := by
    have h := dataBitAt_polyTime.comp
      (.prod hq11 (.prod hK (ComputableInPolyTime.snd encA encUnary)))
    have heq :
        (fun q : (List Bool × ℕ) × ℕ => decide (dataBitAt q.1.1 (padK q.1.1.length) q.2 = true)) =
        (fun p : List Bool × (ℕ × ℕ) => dataBitAt p.1 p.2.1 p.2.2) ∘
          (fun q : (List Bool × ℕ) × ℕ => (q.1.1, (padK q.1.1.length, q.2))) := by
      funext q; simp
    rw [heq]; exact h
  have htest : ComputableInPolyTime
      (fun q : (List Bool × ℕ) × ℕ =>
        decide (q.2 % 2 ^ (q.1.2 + 1) = 2 ^ q.1.2 ∧ q.2 ≠ 2 ^ q.1.2 ∧
          dataBitAt q.1.1 (padK q.1.1.length) q.2 = true))
      encB encBool := by
    have h := ComputableInPolyTime.bool_and' hc1 (ComputableInPolyTime.bool_and' hc2 hc3)
    have heq :
        (fun q : (List Bool × ℕ) × ℕ =>
          decide (q.2 % 2 ^ (q.1.2 + 1) = 2 ^ q.1.2 ∧ q.2 ≠ 2 ^ q.1.2 ∧
            dataBitAt q.1.1 (padK q.1.1.length) q.2 = true)) =
        (fun q : (List Bool × ℕ) × ℕ =>
          decide (q.2 % 2 ^ (q.1.2 + 1) = 2 ^ q.1.2) &&
            (decide (q.2 ≠ 2 ^ q.1.2) &&
              decide (dataBitAt q.1.1 (padK q.1.1.length) q.2 = true))) := by
      funext q; simp [Bool.decide_and]
    rw [heq]; exact h
  exact (ComputableInPolyTime.length_list encUnary).comp
    (ComputableInPolyTime.filterWithInput hL htest)

/-- `parityBit` is polynomial-time computable from `(w, k)`. -/
theorem parityBit_polyTime :
    ComputableInPolyTime (fun p : List Bool × ℕ => parityBit p.1 p.2)
      (encPair encBits encUnary) encBool := by
  let encA := encPair encBits encUnary
  have hL_bin : ComputableInPolyTime (fun p : List Bool × ℕ => totalL p.1.length) encA encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (totalL_polyTime.comp
        (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst encBits encUnary)))
  have hpowk : ComputableInPolyTime (fun p : List Bool × ℕ => 2 ^ p.2) encA encNat :=
    ComputableInPolyTime.binary_two_pow.comp (ComputableInPolyTime.snd encBits encUnary)
  have hunm : ComputableInPolyTime (fun p : List Bool × ℕ => unmarkedCount (totalL p.1.length) p.2)
      encA encNat :=
    ComputableInPolyTime.binary_div'
      (ComputableInPolyTime.binary_sub'
        (ComputableInPolyTime.binary_add' hL_bin hpowk) (.const 1))
      hpowk
  have hmd : ComputableInPolyTime (fun p : List Bool × ℕ => markedDataOnes p.1 p.2) encA encNat :=
    ComputableInPolyTime.unary_to_binary.comp markedDataOnes_polyTime
  have hK1 : ComputableInPolyTime (fun p : List Bool × ℕ => padK p.1.length - 1) encA encUnary :=
    ComputableInPolyTime.unary_sub.comp
      (.prod (padK_polyTime.comp
        (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst encBits encUnary)))
        (.const 1))
  have htgt : ComputableInPolyTime
      (fun p : List Bool × ℕ => if p.2 = padK p.1.length - 1 then 1 else 0) encA encNat :=
    (ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd encBits encUnary) hK1).ite_decide
      (.const 1) (.const 0)
  have hsum : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        unmarkedCount (totalL p.1.length) p.2 + markedDataOnes p.1 p.2 +
          if p.2 = padK p.1.length - 1 then 1 else 0) encA encNat :=
    ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add' hunm hmd) htgt
  exact ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.binary_mod' hsum (.const 2)) (.const 1)

private def encodeBitU (w : List Bool) (i : ℕ) : Bool :=
  (isExtraIdx (padK w.length) i && parityBit w (ceilLog2 i)) ||
    (!isExtraIdx (padK w.length) i && dataBitAt w (padK w.length) i)

private theorem encodeBitU_polyTime :
    ComputableInPolyTime (fun q : List Bool × ℕ => encodeBitU q.1 q.2)
      (encPair encBits encUnary) encBool := by
  have hfst := ComputableInPolyTime.fst encBits encUnary
  have hsnd := ComputableInPolyTime.snd encBits encUnary
  have hK := padK_polyTime.comp (ComputableInPolyTime.length_bits.comp hfst)
  have hcond := isExtraIdx_polyTime.comp (hK.prod hsnd)
  have hpar := parityBit_polyTime.comp (hfst.prod (ceilLog2_polyTime.comp hsnd))
  have hdat := dataBitAt_polyTime.comp (hfst.prod (hK.prod hsnd))
  have hnot := ComputableInPolyTime.bool_not.comp hcond
  have hcomb := ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.bool_and' hcond hpar)
    (ComputableInPolyTime.bool_and' hnot hdat)
  have heq : (fun q : List Bool × ℕ => encodeBitU q.1 q.2) =
      fun q =>
        ((((fun p : ℕ × ℕ => isExtraIdx p.1 p.2) ∘
            fun a : List Bool × ℕ => ((padK ∘ List.length ∘ Prod.fst) a, a.2)) q &&
          ((fun p : List Bool × ℕ => parityBit p.1 p.2) ∘
            fun a : List Bool × ℕ => (a.1, (ceilLog2 ∘ Prod.snd) a)) q) ||
        (((fun b => !b) ∘ (fun p : ℕ × ℕ => isExtraIdx p.1 p.2) ∘
            fun a : List Bool × ℕ => ((padK ∘ List.length ∘ Prod.fst) a, a.2)) q &&
          ((fun p : List Bool × (ℕ × ℕ) => dataBitAt p.1 p.2.1 p.2.2) ∘
            fun a : List Bool × ℕ => (a.1, ((padK ∘ List.length ∘ Prod.fst) a, a.2))) q)) := by
    funext q
    simp only [encodeBitU, Function.comp_apply]
  rw [heq]
  exact hcomb

/-- `encodeBitsU` is polynomial-time computable. -/
theorem encodeBitsU_polyTime : ComputableInPolyTime encodeBitsU encBits encBits := by
  have hlist : ComputableInPolyTime (fun w : List Bool => List.range (totalL w.length))
      encBits (encList encUnary) :=
    ComputableInPolyTime.range.comp (totalL_polyTime.comp ComputableInPolyTime.length_bits)
  have hmap : ComputableInPolyTime
      (fun w : List Bool => (List.range (totalL w.length)).map (encodeBitU w)) encBits encBits :=
    ComputableInPolyTime.mapToBitsWithInput (f := encodeBitU) hlist encodeBitU_polyTime
  have heq : encodeBitsU =
      fun w : List Bool => (List.range (totalL w.length)).map (encodeBitU w) := by
    funext w
    rw [encodeBitsU_val]
    refine List.map_congr_left fun i _ => ?_
    by_cases hex : isExtraIdx (padK w.length) i = true
    · obtain ⟨j, _, rfl⟩ := (isExtraIdx_iff _ _).mp hex
      have hlog : Nat.log 2 (2 ^ j) = j := Nat.log_pow (by omega) j
      have hclog : ceilLog2 (2 ^ j) = j := by
        rw [ceilLog2_val]; exact Nat.clog_pow 2 j (by omega)
      simp only [encodeBitU, hex, ↓reduceIte, hlog, hclog, Bool.true_and, Bool.not_true,
        Bool.false_and, Bool.or_false]
    · have hf : isExtraIdx (padK w.length) i = false := Bool.eq_false_iff.mpr hex
      simp only [encodeBitU, hf, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.not_false,
        Bool.true_and, Bool.false_or]
  rw [heq]
  exact hmap

/-- `conciseEncodeBits` is polynomial-time computable. -/
theorem conciseEncodeBits_polyTime :
    ComputableInPolyTime (fun p : List Bool × List Bool => conciseEncodeBits p.1 p.2)
      (encPair encBits encBits) encBits := by
  let encA := encPair encBits encBits
  let encBB := encPair encBool encBool
  have hu : ComputableInPolyTime (fun p : List Bool × List Bool => encodeBitsU p.1)
      encA (encList encBool) :=
    ComputableInPolyTime.bitsToList.comp
      (encodeBitsU_polyTime.comp (ComputableInPolyTime.fst encBits encBits))
  have hs : ComputableInPolyTime (fun p : List Bool × List Bool => p.2)
      encA (encList encBool) :=
    ComputableInPolyTime.bitsToList.comp (ComputableInPolyTime.snd encBits encBits)
  have hzip : ComputableInPolyTime (fun p : List Bool × List Bool => (encodeBitsU p.1).zip p.2)
      encA (encList encBB) :=
    (ComputableInPolyTime.zip encBool encBool).comp (.prod hu hs)
  have hboolBits : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits :=
    ComputableInPolyTime.of_eq (f := fun b : Bool => [b]) (fun _ => rfl)
  have hpairBits : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × (Bool × Bool) => [q.2.1, q.2.2])
      (encPair encA encBB) encBits := by
    have hb1 : ComputableInPolyTime (fun q : (List Bool × List Bool) × (Bool × Bool) => [q.2.1])
        (encPair encA encBB) encBits :=
      hboolBits.comp
        ((ComputableInPolyTime.fst encBool encBool).comp (ComputableInPolyTime.snd encA encBB))
    have hb2 : ComputableInPolyTime (fun q : (List Bool × List Bool) × (Bool × Bool) => [q.2.2])
        (encPair encA encBB) encBits :=
      hboolBits.comp
        ((ComputableInPolyTime.snd encBool encBool).comp (ComputableInPolyTime.snd encA encBB))
    exact ComputableInPolyTime.bitsAppend hb1 hb2
  exact ComputableInPolyTime.flatMapToBitsWithInput hzip hpairBits

/-- `combBound Q` is polynomial-time computable in unary `(n, t)`. -/
theorem combBound_polyTime (Q : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => combBound Q p.1 p.2)
      (encPair encUnary encUnary) encUnary := by
  let encA := encPair encUnary encUnary
  have hn : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) encA encUnary :=
    ComputableInPolyTime.fst encUnary encUnary
  have ht : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) encA encUnary :=
    ComputableInPolyTime.snd encUnary encUnary
  have hK : ComputableInPolyTime (fun p : ℕ × ℕ => padK p.1) encA encUnary :=
    padK_polyTime.comp hn
  have hL : ComputableInPolyTime (fun p : ℕ × ℕ => totalL p.1) encA encUnary :=
    totalL_polyTime.comp hn
  have hK1 : ComputableInPolyTime (fun p : ℕ × ℕ => padK p.1 + 1) encA encUnary :=
    ComputableInPolyTime.unary_add.comp (.prod hK (.const 1))
  have hK2 : ComputableInPolyTime (fun p : ℕ × ℕ => padK p.1 + 2) encA encUnary :=
    ComputableInPolyTime.unary_add.comp (.prod hK (.const 2))
  have hpowK_bin : ComputableInPolyTime (fun p : ℕ × ℕ => 2 ^ padK p.1) encA encNat :=
    ComputableInPolyTime.binary_two_pow.comp hK
  have hpowK_bd : ComputableInPolyTime (fun p : ℕ × ℕ => 2 * totalL p.1 + 2) encA encUnary :=
    ComputableInPolyTime.unary_add.comp
      (.prod (ComputableInPolyTime.unary_mul.comp (.prod (.const 2) hL)) (.const 2))
  have hpowK_u : ComputableInPolyTime (fun p : ℕ × ℕ => 2 ^ padK p.1) encA encUnary :=
    ComputableInPolyTime.binary_to_unary_bounded hpowK_bin hpowK_bd fun p => by
      by_cases hp0 : p.1 = 0
      · simp [hp0, padK_val, totalL_val, ceilLog2_val, extraC_val]
      · have hlt := two_pow_padK_lt_two_mul_totalL (show 1 ≤ p.1 by omega)
        omega
  have hpow_u : ComputableInPolyTime (fun p : ℕ × ℕ => 2 ^ (padK p.1 + 1)) encA encUnary := by
    have h := ComputableInPolyTime.unary_mul.comp (.prod (.const 2) hpowK_u)
    have heq : (fun p : ℕ × ℕ => 2 ^ (padK p.1 + 1)) =
        (fun q : ℕ × ℕ => q.1 * q.2) ∘ (fun p : ℕ × ℕ => (2, 2 ^ padK p.1)) := by
      funext p; simp only [Function.comp_apply, pow_succ, mul_comm]
    rw [heq]; exact h
  have hB : ComputableInPolyTime
      (fun p : ℕ × ℕ => 2 ^ (padK p.1 + 1) + 2 * (p.1 + p.2 + 1)) encA encUnary := by
    have hnt1 : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + p.2 + 1) encA encUnary :=
      ComputableInPolyTime.unary_add.comp
        (.prod (ComputableInPolyTime.unary_add.comp (.prod hn ht)) (.const 1))
    exact ComputableInPolyTime.unary_add.comp
      (.prod hpow_u (ComputableInPolyTime.unary_mul.comp (.prod (.const 2) hnt1)))
  have hclogB : ComputableInPolyTime
      (fun p : ℕ × ℕ => Nat.clog 2 (2 ^ (padK p.1 + 1) + 2 * (p.1 + p.2 + 1) + 1)) encA encUnary :=
    ceilLog2_polyTime.comp (ComputableInPolyTime.unary_add.comp (.prod hB (.const 1)))
  have hterm1 : ComputableInPolyTime (fun p : ℕ × ℕ => 30 * totalL p.1 * (padK p.1 + 1))
      encA encUnary :=
    ComputableInPolyTime.unary_mul.comp
      (.prod (ComputableInPolyTime.unary_mul.comp (.prod (.const 30) hL)) hK1)
  have hterm2 : ComputableInPolyTime
      (fun p : ℕ × ℕ => 10 * (p.1 + 2 ^ padK p.1 + 4) * (padK p.1 + 2)) encA encUnary :=
    ComputableInPolyTime.unary_mul.comp
      (.prod (ComputableInPolyTime.unary_mul.comp (.prod (.const 10)
        (ComputableInPolyTime.unary_add.comp
          (.prod (ComputableInPolyTime.unary_add.comp (.prod hn hpowK_u)) (.const 4))))) hK2)
  have hterm3 : ComputableInPolyTime
      (fun p : ℕ × ℕ => p.2 * ((4 * Q + 45) *
        (2 ^ (padK p.1 + 1) + 2 * (p.1 + p.2 + 1) + 4) *
        (Nat.clog 2 (2 ^ (padK p.1 + 1) + 2 * (p.1 + p.2 + 1) + 1) + 4) + 1))
      encA encUnary :=
    ComputableInPolyTime.unary_mul.comp (.prod ht
      (ComputableInPolyTime.unary_add.comp (.prod
        (ComputableInPolyTime.unary_mul.comp (.prod
          (ComputableInPolyTime.unary_mul.comp (.prod (.const (4 * Q + 45))
            (ComputableInPolyTime.unary_add.comp (.prod hB (.const 4)))))
          (ComputableInPolyTime.unary_add.comp (.prod hclogB (.const 4)))))
        (.const 1))))
  have htot := ComputableInPolyTime.unary_add.comp
    (.prod hterm1 (ComputableInPolyTime.unary_add.comp (.prod hterm2 hterm3)))
  have heq : (fun p : ℕ × ℕ => combBound Q p.1 p.2) =
      (fun q : ℕ × ℕ => q.1 + q.2) ∘ fun p : ℕ × ℕ =>
        (30 * totalL p.1 * (padK p.1 + 1),
          ((fun q : ℕ × ℕ => q.1 + q.2) ∘ fun p : ℕ × ℕ =>
            (10 * (p.1 + 2 ^ padK p.1 + 4) * (padK p.1 + 2),
              p.2 * ((4 * Q + 45) *
                (2 ^ (padK p.1 + 1) + 2 * (p.1 + p.2 + 1) + 4) *
                (Nat.clog 2 (2 ^ (padK p.1 + 1) + 2 * (p.1 + p.2 + 1) + 1) + 4) + 1))) p) := by
    funext p
    simp only [Function.comp_apply, combBound_val, tmSimBound_val]
  rw [heq]
  exact htot

end Papers.lipics_stacs_2019_20

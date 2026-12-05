module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oswin Aichholzer, Matias Korman, Yoshio
   Okamoto, Irene Parada, Daniel Perz, André van Renssen, Birgit Vogtenhuber, "Graphs with large
   total angular resolution", arXiv:1908.06504, https://arxiv.org/abs/1908.06504. Original paper
   copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1908_06504.HardnessGrid

/-!
# Decoded Vertex Tags and Forward Drawing Coordinates for `tarGraphCore`

Defines the structured vertex type `FwdVert`, geometric scales, clause-path routing functions,
explicit `(L₁, L₂)` triangular-grid coordinates `fvCoord`/`fvY`/`fwdCoord`, and `YBucket` /
`fvVarAB` tags for the forward NP-hardness embedding (Section 3 and Appendix E of
`arXiv:1908.06504`), together with their abstraction-preserving equation APIs.

## Main definitions

- `FwdVert`, `fvToNat`, `FwdVert.Valid`, `decodeVert`: decoded vertex tags of `tarGraphCore φ`.
- `varScale`, `varVal`, `kStar`, `pathRole`, `pathVar`, `pathPol`, `pathRight`, `macroUnit`,
  `pathT`: explicit geometric scales and clause-path routing.
- `fvCoord`, `fvY`, `fwdCoord`: explicit `(L₁, L₂)` coordinates on the triangular grid.
- `YBucket`, `fvYBucket`, `fvVarAB`: horizontal bucket tags and local variable-gadget grid indices.

## Main results

- `decodeVert_fvToNat`, `fvToNat_injective`, `decodeVert_of_mem`: vertex decoding bijections.
- `varScale_pos`, `varScale_mul_bound`, `varScale_step_bound`, `varScale_strictAnti`: geometric
  scale separation.
- `pathRole_inj`, `pathVar_lt`, `pathVar_ne_of_ne`, `pathRight_of_role_zero`: routing invariants.
- Constructor equation APIs for `FwdVert.Valid`, `fvCoord`, `fvY`, `fvYBucket`, and `fvVarAB`.
-/

public section

namespace Papers.arxiv_1908_06504

open Function
open Cslib.Complexity Cslib.Logic.PL

section ForwardCoordinateDefs

/-- Decoded vertex tags of `tarGraphCore φ`. -/
inductive FwdVert where
  | botLo (r : ℕ)
  | botHi (r : ℕ)
  | clRungL (j : ℕ)
  | clRungR (j : ℕ)
  | clCenter (j : ℕ)
  | clVert (j : ℕ)
  | topLo (r : ℕ)
  | topHi (r : ℕ)
  | varL (i h : ℕ)
  | varR (i h : ℕ)
  | varMid (i h : ℕ)
  | varPos (i h : ℕ)
  | varNeg (i h : ℕ)
  | varApex (i : ℕ)
  | connL (i : ℕ)
  | connR (i : ℕ)
  | pathM1 (j k : ℕ)
  | pathM2 (j k : ℕ)
  deriving DecidableEq

/-- Encoding of `FwdVert` back into the `ℕ` vertex labels of `tarGraphCore`. -/
@[expose] def fvToNat : FwdVert → ℕ
  | .botLo r => botLo r
  | .botHi r => botHi r
  | .clRungL j => Nat.pair 2 (Nat.pair j 0)
  | .clRungR j => Nat.pair 2 (Nat.pair j 1)
  | .clCenter j => clCenter j
  | .clVert j => clVert j
  | .topLo r => topLo r
  | .topHi r => topHi r
  | .varL i h => varL i h
  | .varR i h => varR i h
  | .varMid i h => varMid i h
  | .varPos i h => varPos i h
  | .varNeg i h => varNeg i h
  | .varApex i => varApex i
  | .connL i => connL i
  | .connR i => connR i
  | .pathM1 j k => pathM1 j k
  | .pathM2 j k => pathM2 j k

/-- Validity range predicate for a decoded vertex of `tarGraphCore φ`. -/
@[expose] def FwdVert.Valid (φ : CNF ℕ) : FwdVert → Prop
  | .botLo r => r ≤ frameSpan φ.vars.length φ.length
  | .botHi r => r ≤ frameSpan φ.vars.length φ.length
  | .clRungL j => 0 < j ∧ j < φ.length
  | .clRungR j => 0 < j ∧ j < φ.length
  | .clCenter j => j < φ.length
  | .clVert j => j < φ.length
  | .topLo r => r ≤ frameSpan φ.vars.length φ.length
  | .topHi r => r ≤ frameSpan φ.vars.length φ.length
  | .varL i h => i < φ.vars.length ∧ h ≤ φ.length + 2
  | .varR i h => i < φ.vars.length ∧ h ≤ φ.length + 2
  | .varMid i h => i < φ.vars.length ∧ h < φ.length + 2
  | .varPos i h => i < φ.vars.length ∧ h < φ.length + 2
  | .varNeg i h => i < φ.vars.length ∧ h < φ.length + 2
  | .varApex i => i < φ.vars.length
  | .connL i => i < φ.vars.length
  | .connR i => i < φ.vars.length
  | .pathM1 j k => j < φ.length ∧ k < 3
  | .pathM2 j k => j < φ.length ∧ k < 3

theorem FwdVert.valid_botLo_iff (φ : CNF ℕ) (r : ℕ) :
    FwdVert.Valid φ (.botLo r) ↔ r ≤ frameSpan φ.vars.length φ.length := Iff.rfl

theorem FwdVert.valid_botHi_iff (φ : CNF ℕ) (r : ℕ) :
    FwdVert.Valid φ (.botHi r) ↔ r ≤ frameSpan φ.vars.length φ.length := Iff.rfl

theorem FwdVert.valid_clRungL_iff (φ : CNF ℕ) (j : ℕ) :
    FwdVert.Valid φ (.clRungL j) ↔ 0 < j ∧ j < φ.length := Iff.rfl

theorem FwdVert.valid_clRungR_iff (φ : CNF ℕ) (j : ℕ) :
    FwdVert.Valid φ (.clRungR j) ↔ 0 < j ∧ j < φ.length := Iff.rfl

theorem FwdVert.valid_clCenter_iff (φ : CNF ℕ) (j : ℕ) :
    FwdVert.Valid φ (.clCenter j) ↔ j < φ.length := Iff.rfl

theorem FwdVert.valid_clVert_iff (φ : CNF ℕ) (j : ℕ) :
    FwdVert.Valid φ (.clVert j) ↔ j < φ.length := Iff.rfl

theorem FwdVert.valid_topLo_iff (φ : CNF ℕ) (r : ℕ) :
    FwdVert.Valid φ (.topLo r) ↔ r ≤ frameSpan φ.vars.length φ.length := Iff.rfl

theorem FwdVert.valid_topHi_iff (φ : CNF ℕ) (r : ℕ) :
    FwdVert.Valid φ (.topHi r) ↔ r ≤ frameSpan φ.vars.length φ.length := Iff.rfl

theorem FwdVert.valid_varL_iff (φ : CNF ℕ) (i h : ℕ) :
    FwdVert.Valid φ (.varL i h) ↔ i < φ.vars.length ∧ h ≤ φ.length + 2 := Iff.rfl

theorem FwdVert.valid_varR_iff (φ : CNF ℕ) (i h : ℕ) :
    FwdVert.Valid φ (.varR i h) ↔ i < φ.vars.length ∧ h ≤ φ.length + 2 := Iff.rfl

theorem FwdVert.valid_varMid_iff (φ : CNF ℕ) (i h : ℕ) :
    FwdVert.Valid φ (.varMid i h) ↔ i < φ.vars.length ∧ h < φ.length + 2 := Iff.rfl

theorem FwdVert.valid_varPos_iff (φ : CNF ℕ) (i h : ℕ) :
    FwdVert.Valid φ (.varPos i h) ↔ i < φ.vars.length ∧ h < φ.length + 2 := Iff.rfl

theorem FwdVert.valid_varNeg_iff (φ : CNF ℕ) (i h : ℕ) :
    FwdVert.Valid φ (.varNeg i h) ↔ i < φ.vars.length ∧ h < φ.length + 2 := Iff.rfl

theorem FwdVert.valid_varApex_iff (φ : CNF ℕ) (i : ℕ) :
    FwdVert.Valid φ (.varApex i) ↔ i < φ.vars.length := Iff.rfl

theorem FwdVert.valid_connL_iff (φ : CNF ℕ) (i : ℕ) :
    FwdVert.Valid φ (.connL i) ↔ i < φ.vars.length := Iff.rfl

theorem FwdVert.valid_connR_iff (φ : CNF ℕ) (i : ℕ) :
    FwdVert.Valid φ (.connR i) ↔ i < φ.vars.length := Iff.rfl

theorem FwdVert.valid_pathM1_iff (φ : CNF ℕ) (j k : ℕ) :
    FwdVert.Valid φ (.pathM1 j k) ↔ j < φ.length ∧ k < 3 := Iff.rfl

theorem FwdVert.valid_pathM2_iff (φ : CNF ℕ) (j k : ℕ) :
    FwdVert.Valid φ (.pathM2 j k) ↔ j < φ.length ∧ k < 3 := Iff.rfl

/-- Canonical decoder from `ℕ` vertex labels back to `Option FwdVert`. -/
@[expose] def decodeVert (v : ℕ) : Option FwdVert :=
  let p := Nat.unpair v
  match p.1 with
  | 0 => some (.botLo p.2)
  | 1 => some (.botHi p.2)
  | 2 =>
    let q := Nat.unpair p.2
    match q.2 with
    | 0 => some (.clRungL q.1)
    | 1 => some (.clRungR q.1)
    | _ => none
  | 3 =>
    let q := Nat.unpair p.2
    match q.2 with
    | 0 => some (.clCenter q.1)
    | 1 => some (.clVert q.1)
    | _ => none
  | 4 => some (.topLo p.2)
  | 5 => some (.topHi p.2)
  | 6 =>
    let q := Nat.unpair p.2
    let r := Nat.unpair q.2
    match r.2 with
    | 0 => some (.varL q.1 r.1)
    | 1 => some (.varR q.1 r.1)
    | 2 => some (.varMid q.1 r.1)
    | 3 => some (.varPos q.1 r.1)
    | 4 => some (.varNeg q.1 r.1)
    | 5 => if r.1 = 0 then some (.varApex q.1) else none
    | _ => none
  | 7 =>
    let q := Nat.unpair p.2
    match q.2 with
    | 0 => some (.connL q.1)
    | 1 => some (.connR q.1)
    | _ => none
  | 8 =>
    let q := Nat.unpair p.2
    let r := Nat.unpair q.2
    match r.2 with
    | 0 => some (.pathM1 q.1 r.1)
    | 1 => some (.pathM2 q.1 r.1)
    | _ => none
  | _ => none

theorem decodeVert_fvToNat (fv : FwdVert) : decodeVert (fvToNat fv) = some fv := by
  cases fv <;> simp [decodeVert, fvToNat]

theorem fvToNat_injective : Injective fvToNat := fun a b h ↦ by
  have h1 := congrArg decodeVert h
  rw [decodeVert_fvToNat, decodeVert_fvToNat] at h1
  exact Option.some.inj h1

/-- Decoding helper for `clRungL` at all `0 ≤ j ≤ m`. -/
@[expose] def clRungLFV (n m j : ℕ) : FwdVert :=
  if j = 0 then .botHi (frameSpan n m - 1)
  else if j = m then .topLo (frameSpan n m - 1)
  else .clRungL j

/-- Decoding helper for `clRungR` at all `0 ≤ j ≤ m`. -/
@[expose] def clRungRFV (n m j : ℕ) : FwdVert :=
  if j = 0 then .botHi (frameSpan n m)
  else if j = m then .topLo (frameSpan n m)
  else .clRungR j

theorem clRungLFV_eq_ite (n m j : ℕ) :
    clRungLFV n m j =
      if j = 0 then .botHi (frameSpan n m - 1)
      else if j = m then .topLo (frameSpan n m - 1)
      else .clRungL j := rfl

theorem clRungRFV_eq_ite (n m j : ℕ) :
    clRungRFV n m j =
      if j = 0 then .botHi (frameSpan n m)
      else if j = m then .topLo (frameSpan n m)
      else .clRungR j := rfl

theorem clRungLFV_fvToNat (n m j : ℕ) :
    fvToNat (clRungLFV n m j) = clRungL (frameSpan n m) m j := by
  rw [clRungL_eq_ite]
  unfold clRungLFV
  split_ifs <;> rfl

theorem clRungRFV_fvToNat (n m j : ℕ) :
    fvToNat (clRungRFV n m j) = clRungR (frameSpan n m) m j := by
  rw [clRungR_eq_ite]
  unfold clRungRFV
  split_ifs <;> rfl

theorem clRungLFV_valid {φ : CNF ℕ} {j : ℕ} (hj : j ≤ φ.length) :
    (clRungLFV φ.vars.length φ.length j).Valid φ := by
  unfold clRungLFV
  split_ifs with h0 hm
  · dsimp only [FwdVert.Valid]; omega
  · dsimp only [FwdVert.Valid]; omega
  · exact ⟨by omega, by omega⟩

theorem clRungRFV_valid {φ : CNF ℕ} {j : ℕ} (hj : j ≤ φ.length) :
    (clRungRFV φ.vars.length φ.length j).Valid φ := by
  unfold clRungRFV
  split_ifs with h0 hm
  · exact le_rfl
  · exact le_rfl
  · exact ⟨by omega, by omega⟩

/-- Decoding helper for `litVert i j pol`. -/
@[expose] def litVertFV (i j : ℕ) (pol : Bool) : FwdVert :=
  if pol then .varPos i (j + 1) else .varNeg i (j + 1)

theorem litVertFV_fvToNat (i j : ℕ) (pol : Bool) :
    fvToNat (litVertFV i j pol) = litVert i j pol := by
  cases pol <;> rfl

theorem litVertFV_valid {φ : CNF ℕ} {i j : ℕ} (hi : i < φ.vars.length) (hj : j < φ.length)
    (pol : Bool) : (litVertFV i j pol).Valid φ := by
  cases pol <;> exact ⟨hi, by omega⟩

/-- Every vertex in `(tarGraphCore φ).vertices` decodes to a valid `FwdVert`. -/
theorem decodeVert_of_mem {φ : CNF ℕ} (hvalid : φ.IsExactThreeDistinct) {v : ℕ}
    (hv : v ∈ (tarGraphCore φ).vertices) :
    ∃ fv : FwdVert, fv.Valid φ ∧ fvToNat fv = v := by
  rw [tarGraphCore_vertices_eq, List.mem_append, List.mem_append,
    mem_tarFrameVerts_iff, mem_tarVarVerts_iff, mem_tarPathVerts_iff] at hv
  rcases hv with (((⟨r, hr, h⟩ | ⟨j, hj, h⟩ | ⟨j, hj, h⟩) | ⟨i, hi, h⟩) | ⟨d, hd, h⟩)
  · rcases h with rfl | rfl | rfl | rfl
    · exact ⟨.botLo r, by dsimp only [FwdVert.Valid]; omega, rfl⟩
    · exact ⟨.botHi r, by dsimp only [FwdVert.Valid]; omega, rfl⟩
    · exact ⟨.topLo r, by dsimp only [FwdVert.Valid]; omega, rfl⟩
    · exact ⟨.topHi r, by dsimp only [FwdVert.Valid]; omega, rfl⟩
  · rcases h with rfl | rfl
    · exact ⟨.clCenter j, hj, rfl⟩
    · exact ⟨.clVert j, hj, rfl⟩
  · rcases h with rfl | rfl
    · exact ⟨clRungLFV φ.vars.length φ.length j, clRungLFV_valid hj.le, clRungLFV_fvToNat _ _ _⟩
    · exact ⟨clRungRFV φ.vars.length φ.length j, clRungRFV_valid hj.le, clRungRFV_fvToNat _ _ _⟩
  · rcases h with (rfl | rfl | rfl) | ⟨h', hh', rfl | rfl⟩ | ⟨h', hh', rfl | rfl | rfl⟩
    · exact ⟨.varApex i, hi, rfl⟩
    · exact ⟨.connL i, hi, rfl⟩
    · exact ⟨.connR i, hi, rfl⟩
    · exact ⟨.varL i h', ⟨hi, by omega⟩, rfl⟩
    · exact ⟨.varR i h', ⟨hi, by omega⟩, rfl⟩
    · exact ⟨.varMid i h', ⟨hi, hh'⟩, rfl⟩
    · exact ⟨.varPos i h', ⟨hi, hh'⟩, rfl⟩
    · exact ⟨.varNeg i h', ⟨hi, hh'⟩, rfl⟩
  · rcases d with ⟨⟨j, k⟩, ⟨i, pol⟩⟩
    obtain ⟨hj, hk, _, _⟩ := mem_clauseLitLinks.mp hd
    have hlen3 : φ[j].length = 3 := (hvalid _ (List.getElem_mem hj)).1
    rcases h with rfl | rfl
    · exact ⟨.pathM1 j k, ⟨hj, by omega⟩, rfl⟩
    · exact ⟨.pathM2 j k, ⟨hj, by omega⟩, rfl⟩

/-! ### Explicit geometric scales and clause-path routing -/

/-- Strictly decreasing per-variable scale `s_i = (1 / (10 * (m + 3))) ^ (i + 1)`. -/
@[expose] noncomputable def varScale (m i : ℕ) : ℝ :=
  (1 / (10 * ((m + 3 : ℕ) : ℝ))) ^ (i + 1)

theorem varScale_pos (m i : ℕ) : 0 < varScale m i := by
  unfold varScale; positivity

theorem varScale_mul_bound (m i : ℕ) :
    ((m + 3 : ℕ) : ℝ) * varScale m i ≤ 1 / 10 := by
  unfold varScale
  have hB : (1 : ℝ) ≤ 10 * ((m + 3 : ℕ) : ℝ) := by
    have : (3 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ m + 3 by omega)
    linarith
  have hinv_le1 : 1 / (10 * ((m + 3 : ℕ) : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact hB
  have hpow : (1 / (10 * ((m + 3 : ℕ) : ℝ))) ^ (i + 1) ≤ 1 / (10 * ((m + 3 : ℕ) : ℝ)) := by
    rw [pow_succ]
    have hle : (1 / (10 * ((m + 3 : ℕ) : ℝ))) ^ i ≤ 1 := pow_le_one₀ (by positivity) hinv_le1
    have hpos : 0 < 1 / (10 * ((m + 3 : ℕ) : ℝ)) := by positivity
    nlinarith
  have hm3 : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by positivity
  calc ((m + 3 : ℕ) : ℝ) * (1 / (10 * ((m + 3 : ℕ) : ℝ))) ^ (i + 1)
      ≤ ((m + 3 : ℕ) : ℝ) * (1 / (10 * ((m + 3 : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow hm3.le
    _ = 1 / 10 := by field_simp [hm3.ne']

theorem varScale_step_bound {m i₁ i₂ : ℕ} (hlt : i₁ < i₂) :
    ((m + 3 : ℕ) : ℝ) * varScale m i₂ ≤ (1 / 10) * varScale m i₁ := by
  unfold varScale
  have hB : (1 : ℝ) ≤ 10 * ((m + 3 : ℕ) : ℝ) := by
    have : (3 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ m + 3 by omega)
    linarith
  have hinv_le1 : 1 / (10 * ((m + 3 : ℕ) : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact hB
  have hsplit : i₂ + 1 = (i₁ + 1) + ((i₂ - i₁ - 1) + 1) := by omega
  rw [hsplit, pow_add, pow_succ]
  have hpow1 : (1 / (10 * ((m + 3 : ℕ) : ℝ))) ^ (i₂ - i₁ - 1) ≤ 1 :=
    pow_le_one₀ (by positivity) hinv_le1
  have hpos_a : 0 < (1 / (10 * ((m + 3 : ℕ) : ℝ))) ^ (i₁ + 1) := by positivity
  have hpos_b : 0 < 1 / (10 * ((m + 3 : ℕ) : ℝ)) := by positivity
  have hm3 : (0 : ℝ) < ((m + 3 : ℕ) : ℝ) := by positivity
  have h1 : (1 / (10 * ((m + 3 : ℕ) : ℝ))) ^ (i₂ - i₁ - 1) *
      (1 / (10 * ((m + 3 : ℕ) : ℝ))) ≤ 1 / (10 * ((m + 3 : ℕ) : ℝ)) := by nlinarith
  have h2 : ((m + 3 : ℕ) : ℝ) *
      ((1 / (10 * ((m + 3 : ℕ) : ℝ))) ^ (i₁ + 1) *
        ((1 / (10 * ((m + 3 : ℕ) : ℝ))) ^ (i₂ - i₁ - 1) * (1 / (10 * ((m + 3 : ℕ) : ℝ))))) ≤
      ((m + 3 : ℕ) : ℝ) *
        ((1 / (10 * ((m + 3 : ℕ) : ℝ))) ^ (i₁ + 1) * (1 / (10 * ((m + 3 : ℕ) : ℝ)))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hpos_a.le) hm3.le
  calc _ ≤ _ := h2
    _ = (1 / 10) * (1 / (10 * ((m + 3 : ℕ) : ℝ))) ^ (i₁ + 1) := by field_simp [hm3.ne']

theorem varScale_strictAnti (m : ℕ) : StrictAnti (varScale m) := by
  intro i₁ i₂ hlt
  have h1 := varScale_step_bound (m := m) hlt
  have hm3 : (3 : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ m + 3 by omega)
  have hp1 := varScale_pos m i₁
  have hp2 := varScale_pos m i₂
  nlinarith

/-- Truth value of the `i`-th variable in `φ.vars` under assignment `σ`. -/
@[expose] def varVal (φ : CNF ℕ) (σ : ℕ → Bool) (i : ℕ) : Bool :=
  σ (φ.vars.getD i 0)

/-- Index `k* ∈ {0, 1, 2}` of a satisfied literal in clause `j`. -/
@[expose] def kStar (φ : CNF ℕ) (σ : ℕ → Bool) (j : ℕ) : ℕ :=
  let cl := φ.getD j []
  if (cl.getD 0 (0, false)).2 == σ (cl.getD 0 (0, false)).1 then 0
  else if (cl.getD 1 (0, false)).2 == σ (cl.getD 1 (0, false)).1 then 1
  else 2

/-- Path routing role of literal `k ∈ {0, 1, 2}` in clause `j`:
`0` = east (`k*`), `1` = upper (`k₊`), `2` = lower (`k₋`). -/
@[expose] def pathRole (φ : CNF ℕ) (σ : ℕ → Bool) (j k : ℕ) : Fin 3 :=
  let ks := kStar φ σ j
  if k = ks then 0
  else if (ks = 0 ∧ k = 1) ∨ (ks ≠ 0 ∧ k = 0) then 1
  else 2

theorem pathRole_cases (φ : CNF ℕ) (σ : ℕ → Bool) (j k : ℕ) :
    pathRole φ σ j k = 0 ∨ pathRole φ σ j k = 1 ∨ pathRole φ σ j k = 2 := by
  rcases hr : pathRole φ σ j k with ⟨r, hrlt⟩
  interval_cases r <;> simp

/-- Variable index `i` of literal `(j, k)` in `φ`. -/
@[expose] def pathVar (φ : CNF ℕ) (j k : ℕ) : ℕ :=
  φ.vars.idxOf ((φ.getD j []).getD k (0, false)).1

/-- Polarity of literal `(j, k)` in `φ`. -/
@[expose] def pathPol (φ : CNF ℕ) (j k : ℕ) : Bool :=
  ((φ.getD j []).getD k (0, false)).2

/-- Whether literal `(j, k)` is satisfied by `σ` (hence right-facing in its variable gadget). -/
@[expose] def pathRight (φ : CNF ℕ) (σ : ℕ → Bool) (j k : ℕ) : Bool :=
  varVal φ σ (pathVar φ j k) == pathPol φ j k

theorem pathVar_eq_idxOf (φ : CNF ℕ) (j k : ℕ) :
    pathVar φ j k = φ.vars.idxOf ((φ.getD j []).getD k (0, false)).1 := rfl

theorem pathPol_eq_snd (φ : CNF ℕ) (j k : ℕ) :
    pathPol φ j k = ((φ.getD j []).getD k (0, false)).2 := rfl

theorem pathRight_eq_beq (φ : CNF ℕ) (σ : ℕ → Bool) (j k : ℕ) :
    pathRight φ σ j k = (varVal φ σ (pathVar φ j k) == pathPol φ j k) := rfl

/-- Macro-scale spacing unit `M = 100 * (K + m + 10)`. -/
@[expose] noncomputable def macroUnit (n m : ℕ) : ℝ :=
  100 * ((frameSpan n m + m + 10 : ℕ) : ℝ)

theorem macroUnit_ge (n m : ℕ) :
    (100 : ℝ) * ((frameSpan n m : ℝ) + (m : ℝ) + 10) ≤ macroUnit n m := by
  unfold macroUnit; push_cast; linarith

/-- Path extension length `t_{j, k} = M * (3 * j + k + 1)`. -/
@[expose] noncomputable def pathT (n m j k : ℕ) : ℝ :=
  macroUnit n m * ((3 * j + k + 1 : ℕ) : ℝ)

theorem pathT_eq_mul (n m j k : ℕ) :
    pathT n m j k = macroUnit n m * ((3 * j + k + 1 : ℕ) : ℝ) := rfl

theorem pathT_ge_macro (n m j k : ℕ) :
    (100 : ℝ) * ((frameSpan n m : ℝ) + (m : ℝ) + 10) ≤ pathT n m j k := by
  have hM_ge := macroUnit_ge n m
  have hM0 : 0 ≤ macroUnit n m := by
    linarith only [hM_ge, Nat.cast_nonneg (α := ℝ) (frameSpan n m), Nat.cast_nonneg (α := ℝ) m]
  have hidx : (1 : ℝ) ≤ ((3 * j + k + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ 3 * j + k + 1)
  rw [pathT_eq_mul]
  exact hM_ge.trans (le_mul_of_one_le_right hM0 hidx)

theorem pathRole_inj {φ : CNF ℕ} {σ : ℕ → Bool} {j k₁ k₂ : ℕ}
    (hk1 : k₁ < 3) (hk2 : k₂ < 3)
    (heq : pathRole φ σ j k₁ = pathRole φ σ j k₂) : k₁ = k₂ := by
  have hks : kStar φ σ j = 0 ∨ kStar φ σ j = 1 ∨ kStar φ σ j = 2 := by
    dsimp only [kStar]; split_ifs <;> simp
  dsimp only [pathRole] at heq
  rcases hks with hks | hks | hks <;> rw [hks] at heq <;>
    (have h1 : k₁ = 0 ∨ k₁ = 1 ∨ k₁ = 2 := by omega) <;>
    (have h2 : k₂ = 0 ∨ k₂ = 1 ∨ k₂ = 2 := by omega) <;>
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
    simp_all

theorem pathVar_lt {φ : CNF ℕ} (hvalid : φ.IsExactThreeDistinct) {j k : ℕ}
    (hj : j < φ.length) (hk : k < 3) : pathVar φ j k < φ.vars.length := by
  have hlen3 : φ[j].length = 3 := (hvalid _ (List.getElem_mem hj)).1
  have hget : (φ.getD j []).getD k (0, false) = φ[j][k]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, hj, show k < φ[j].length by omega]
  unfold pathVar
  rw [hget]
  exact List.idxOf_lt_length_iff.mpr (CNF.mem_vars.mpr
    ⟨φ[j], List.getElem_mem hj, (φ[j][k]'(by omega)).2, List.getElem_mem (by omega)⟩)

theorem pathVar_getElem {φ : CNF ℕ} (hvalid : φ.IsExactThreeDistinct) {j k : ℕ}
    (hj : j < φ.length) (hk : k < 3) :
    φ.vars.getD (pathVar φ j k) 0 =
      (φ[j][k]'(by have := (hvalid _ (List.getElem_mem hj)).1; omega)).1 := by
  have hlen3 : φ[j].length = 3 := (hvalid _ (List.getElem_mem hj)).1
  have hget : (φ.getD j []).getD k (0, false) = φ[j][k]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, hj, show k < φ[j].length by omega]
  have hlt := pathVar_lt hvalid hj hk
  have hmem : (φ[j][k]'(by omega)).1 ∈ φ.vars := CNF.mem_vars.mpr
    ⟨φ[j], List.getElem_mem hj, (φ[j][k]'(by omega)).2, List.getElem_mem (by omega)⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  simp only [Option.getD_some, pathVar, hget]
  exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)

theorem pathVar_ne_of_ne {φ : CNF ℕ} (hvalid : φ.IsExactThreeDistinct) {j k₁ k₂ : ℕ}
    (hj : j < φ.length) (hk1 : k₁ < 3) (hk2 : k₂ < 3) (hne : k₁ ≠ k₂) :
    pathVar φ j k₁ ≠ pathVar φ j k₂ := by
  intro heq
  have h1 := pathVar_getElem hvalid hj hk1
  have h2 := pathVar_getElem hvalid hj hk2
  rw [heq] at h1
  have hvar_eq : (φ[j][k₁]'(by have := (hvalid _ (List.getElem_mem hj)).1; omega)).1 =
      (φ[j][k₂]'(by have := (hvalid _ (List.getElem_mem hj)).1; omega)).1 := h1.symm.trans h2
  have hnd : (φ[j].map Prod.fst).Nodup := (hvalid _ (List.getElem_mem hj)).2
  have hlen3 : φ[j].length = 3 := (hvalid _ (List.getElem_mem hj)).1
  have hidx : (⟨k₁, by simp [hlen3]; omega⟩ : Fin (φ[j].map Prod.fst).length) =
      ⟨k₂, by simp [hlen3]; omega⟩ :=
    List.nodup_iff_injective_getElem.mp hnd (by simpa using hvar_eq)
  exact hne (congrArg Fin.val hidx)

theorem pathRight_of_role_zero {φ : CNF ℕ} {σ : ℕ → Bool}
    (hvalid : φ.IsExactThreeDistinct) (hsat : φ.eval σ = true)
    {j k : ℕ} (hj : j < φ.length) (hk : k < 3) (hrole : pathRole φ σ j k = 0) :
    pathRight φ σ j k = true := by
  have hks : k = kStar φ σ j := by
    dsimp only [pathRole] at hrole
    split_ifs at hrole with h1 h2
    · exact h1
    · exact absurd hrole (by decide)
    · exact absurd hrole (by decide)
  subst hks
  have hlen3 : φ[j].length = 3 := (hvalid _ (List.getElem_mem hj)).1
  rw [CNF.eval_eq_true_iff] at hsat
  have hcl_sat : φ[j].eval σ = true := hsat φ[j] (List.getElem_mem hj)
  rw [Clause.eval_eq_true_iff] at hcl_sat
  obtain ⟨l, hl_mem, hl_sat⟩ := hcl_sat
  obtain ⟨k0, hk0, rfl⟩ := List.mem_iff_getElem.mp hl_mem
  have hget : ∀ r (hr : r < 3), (φ.getD j []).getD r (0, false) = φ[j][r]'(by omega) :=
    fun r hr ↦ by
    simp [List.getD_eq_getElem?_getD, hj, show r < φ[j].length by omega]
  have hsat_r : ∀ r (hr : r < 3),
      ((φ.getD j []).getD r (0, false)).2 = σ ((φ.getD j []).getD r (0, false)).1 →
      pathRight φ σ j r = true := fun r hr h ↦ by
    unfold pathRight varVal pathPol
    rw [pathVar_getElem hvalid hj hr, hget r hr] at *
    simp [h]
  have hk0_eq : (φ[j][k0]'hk0).2 = σ (φ[j][k0]'hk0).1 := by
    simpa [Literal.eval, beq_iff_eq, eq_comm] using hl_sat
  dsimp only [kStar]
  split_ifs with h0 h1
  · exact hsat_r 0 (by omega) (beq_iff_eq.mp h0)
  · exact hsat_r 1 (by omega) (beq_iff_eq.mp h1)
  · have hk0_2 : k0 = 2 := by
      have h0' : (φ[j][0]'(by omega)).2 ≠ σ (φ[j][0]'(by omega)).1 := by
        rw [← hget 0 (by omega)]; exact fun h ↦ h0 (beq_iff_eq.mpr h)
      have h1' : (φ[j][1]'(by omega)).2 ≠ σ (φ[j][1]'(by omega)).1 := by
        rw [← hget 1 (by omega)]; exact fun h ↦ h1 (beq_iff_eq.mpr h)
      have : k0 = 0 ∨ k0 = 1 ∨ k0 = 2 := by omega
      rcases this with rfl | rfl | rfl
      · exact (h0' hk0_eq).elim
      · exact (h1' hk0_eq).elim
      · rfl
    subst hk0_2
    exact hsat_r 2 (by omega) (by rw [hget 2 (by omega)]; exact hk0_eq)

/-! ### Explicit `(L₁, L₂)` coordinate formulas on `FwdVert` -/

/-- Explicit `(L₁, L₂)` coordinates of every `FwdVert`. -/
@[expose] noncomputable def fvCoord (φ : CNF ℕ) (σ : ℕ → Bool) : FwdVert → ℝ × ℝ
  | .botLo r => ((r : ℝ), (r : ℝ))
  | .botHi r => ((r : ℝ), (r : ℝ) + 1)
  | .clRungL j =>
      let K : ℝ := (frameSpan φ.vars.length φ.length : ℝ)
      (K - 1 - (j : ℝ), K + (j : ℝ))
  | .clRungR j =>
      let K : ℝ := (frameSpan φ.vars.length φ.length : ℝ)
      (K - (j : ℝ), K + 1 + (j : ℝ))
  | .clCenter j =>
      let K : ℝ := (frameSpan φ.vars.length φ.length : ℝ)
      (K - 1 - (j : ℝ), K + 1 + (j : ℝ))
  | .clVert j =>
      let K : ℝ := (frameSpan φ.vars.length φ.length : ℝ)
      (K - (j : ℝ), K + 2 + (j : ℝ))
  | .topLo r =>
      let m : ℝ := (φ.length : ℝ)
      ((r : ℝ) - m, (r : ℝ) + 1 + m)
  | .topHi r =>
      let m : ℝ := (φ.length : ℝ)
      ((r : ℝ) - 1 - m, (r : ℝ) + 1 + m)
  | .varL i h =>
      let s := varScale φ.length i
      if varVal φ σ i then
        ((i : ℝ) + 1 - ((h : ℝ) + 1) * s, (i : ℝ) + 2 + (h : ℝ) * s)
      else
        ((i : ℝ) + 1 - (h : ℝ) * s, (i : ℝ) + 2 + ((h : ℝ) + 1) * s)
  | .varR i h =>
      let s := varScale φ.length i
      if varVal φ σ i then
        ((i : ℝ) + 1 - (h : ℝ) * s, (i : ℝ) + 2 + ((h : ℝ) + 1) * s)
      else
        ((i : ℝ) + 1 - ((h : ℝ) + 1) * s, (i : ℝ) + 2 + (h : ℝ) * s)
  | .varMid i h =>
      let s := varScale φ.length i
      ((i : ℝ) + 1 - ((h : ℝ) + 1) * s, (i : ℝ) + 2 + ((h : ℝ) + 1) * s)
  | .varPos i h =>
      let s := varScale φ.length i
      if varVal φ σ i then
        ((i : ℝ) + 1 - (h : ℝ) * s, (i : ℝ) + 2 + ((h : ℝ) + 2) * s)
      else
        ((i : ℝ) + 1 - ((h : ℝ) + 2) * s, (i : ℝ) + 2 + (h : ℝ) * s)
  | .varNeg i h =>
      let s := varScale φ.length i
      if varVal φ σ i then
        ((i : ℝ) + 1 - ((h : ℝ) + 2) * s, (i : ℝ) + 2 + (h : ℝ) * s)
      else
        ((i : ℝ) + 1 - (h : ℝ) * s, (i : ℝ) + 2 + ((h : ℝ) + 2) * s)
  | .varApex i =>
      let s := varScale φ.length i
      let H1 : ℝ := ((φ.length + 3 : ℕ) : ℝ)
      ((i : ℝ) + 1 - H1 * s, (i : ℝ) + 2 + H1 * s)
  | .connL i =>
      let s := varScale φ.length i
      let m : ℝ := (φ.length : ℝ)
      let H1 : ℝ := ((φ.length + 3 : ℕ) : ℝ)
      ((i : ℝ) + 1 - m, (i : ℝ) + 2 + H1 * s)
  | .connR i =>
      let s := varScale φ.length i
      let m : ℝ := (φ.length : ℝ)
      let H1 : ℝ := ((φ.length + 3 : ℕ) : ℝ)
      ((i : ℝ) + 1 - H1 * s, (i : ℝ) + 2 + m)
  | .pathM1 j k =>
      let K : ℝ := (frameSpan φ.vars.length φ.length : ℝ)
      let t := pathT φ.vars.length φ.length j k
      match pathRole φ σ j k with
      | 0 => (K - (j : ℝ) + t, K + 2 + (j : ℝ) + t)
      | 1 => (K - (j : ℝ), K + 2 + (j : ℝ) + t)
      | 2 => (K - (j : ℝ) + t, K + 2 + (j : ℝ))
  | .pathM2 j k =>
      let K : ℝ := (frameSpan φ.vars.length φ.length : ℝ)
      let t := pathT φ.vars.length φ.length j k
      let i := pathVar φ j k
      let s := varScale φ.length i
      match pathRole φ σ j k with
      | 0 =>
          let l2 := K + 2 + (j : ℝ) + t
          let yV := 1 / 2 + ((j : ℝ) + 2) * s
          (l2 - 2 * yV, l2)
      | 1 =>
          let y1 := (j : ℝ) + 1 + t / 2
          if pathRight φ σ j k then
            let l1V := (i : ℝ) + 1 - ((j : ℝ) + 1) * s
            (l1V, l1V + 2 * y1)
          else
            let l2V := (i : ℝ) + 2 + ((j : ℝ) + 1) * s
            (l2V - 2 * y1, l2V)
      | 2 =>
          let y1 := (j : ℝ) + 1 - t / 2
          if pathRight φ σ j k then
            let l2V := (i : ℝ) + 2 + ((j : ℝ) + 3) * s
            (l2V - 2 * y1, l2V)
          else
            let l1V := (i : ℝ) + 1 - ((j : ℝ) + 3) * s
            (l1V, l1V + 2 * y1)

@[simp] theorem fvCoord_botLo (φ : CNF ℕ) (σ : ℕ → Bool) (r : ℕ) :
    fvCoord φ σ (.botLo r) = ((r : ℝ), (r : ℝ)) := rfl

@[simp] theorem fvCoord_botHi (φ : CNF ℕ) (σ : ℕ → Bool) (r : ℕ) :
    fvCoord φ σ (.botHi r) = ((r : ℝ), (r : ℝ) + 1) := rfl

@[simp] theorem fvCoord_clRungL (φ : CNF ℕ) (σ : ℕ → Bool) (j : ℕ) :
    fvCoord φ σ (.clRungL j) =
      ((frameSpan φ.vars.length φ.length : ℝ) - 1 - (j : ℝ),
       (frameSpan φ.vars.length φ.length : ℝ) + (j : ℝ)) := rfl

@[simp] theorem fvCoord_clRungR (φ : CNF ℕ) (σ : ℕ → Bool) (j : ℕ) :
    fvCoord φ σ (.clRungR j) =
      ((frameSpan φ.vars.length φ.length : ℝ) - (j : ℝ),
       (frameSpan φ.vars.length φ.length : ℝ) + 1 + (j : ℝ)) := rfl

@[simp] theorem fvCoord_clCenter (φ : CNF ℕ) (σ : ℕ → Bool) (j : ℕ) :
    fvCoord φ σ (.clCenter j) =
      ((frameSpan φ.vars.length φ.length : ℝ) - 1 - (j : ℝ),
       (frameSpan φ.vars.length φ.length : ℝ) + 1 + (j : ℝ)) := rfl

@[simp] theorem fvCoord_clVert (φ : CNF ℕ) (σ : ℕ → Bool) (j : ℕ) :
    fvCoord φ σ (.clVert j) =
      ((frameSpan φ.vars.length φ.length : ℝ) - (j : ℝ),
       (frameSpan φ.vars.length φ.length : ℝ) + 2 + (j : ℝ)) := rfl

@[simp] theorem fvCoord_topLo (φ : CNF ℕ) (σ : ℕ → Bool) (r : ℕ) :
    fvCoord φ σ (.topLo r) = ((r : ℝ) - (φ.length : ℝ), (r : ℝ) + 1 + (φ.length : ℝ)) := rfl

@[simp] theorem fvCoord_topHi (φ : CNF ℕ) (σ : ℕ → Bool) (r : ℕ) :
    fvCoord φ σ (.topHi r) = ((r : ℝ) - 1 - (φ.length : ℝ), (r : ℝ) + 1 + (φ.length : ℝ)) := rfl

@[simp] theorem fvCoord_varL (φ : CNF ℕ) (σ : ℕ → Bool) (i h : ℕ) :
    fvCoord φ σ (.varL i h) =
      if varVal φ σ i then
        ((i : ℝ) + 1 - ((h : ℝ) + 1) * varScale φ.length i,
         (i : ℝ) + 2 + (h : ℝ) * varScale φ.length i)
      else
        ((i : ℝ) + 1 - (h : ℝ) * varScale φ.length i,
         (i : ℝ) + 2 + ((h : ℝ) + 1) * varScale φ.length i) := rfl

@[simp] theorem fvCoord_varR (φ : CNF ℕ) (σ : ℕ → Bool) (i h : ℕ) :
    fvCoord φ σ (.varR i h) =
      if varVal φ σ i then
        ((i : ℝ) + 1 - (h : ℝ) * varScale φ.length i,
         (i : ℝ) + 2 + ((h : ℝ) + 1) * varScale φ.length i)
      else
        ((i : ℝ) + 1 - ((h : ℝ) + 1) * varScale φ.length i,
         (i : ℝ) + 2 + (h : ℝ) * varScale φ.length i) := rfl

@[simp] theorem fvCoord_varMid (φ : CNF ℕ) (σ : ℕ → Bool) (i h : ℕ) :
    fvCoord φ σ (.varMid i h) =
      ((i : ℝ) + 1 - ((h : ℝ) + 1) * varScale φ.length i,
       (i : ℝ) + 2 + ((h : ℝ) + 1) * varScale φ.length i) := rfl

@[simp] theorem fvCoord_varPos (φ : CNF ℕ) (σ : ℕ → Bool) (i h : ℕ) :
    fvCoord φ σ (.varPos i h) =
      if varVal φ σ i then
        ((i : ℝ) + 1 - (h : ℝ) * varScale φ.length i,
         (i : ℝ) + 2 + ((h : ℝ) + 2) * varScale φ.length i)
      else
        ((i : ℝ) + 1 - ((h : ℝ) + 2) * varScale φ.length i,
         (i : ℝ) + 2 + (h : ℝ) * varScale φ.length i) := rfl

@[simp] theorem fvCoord_varNeg (φ : CNF ℕ) (σ : ℕ → Bool) (i h : ℕ) :
    fvCoord φ σ (.varNeg i h) =
      if varVal φ σ i then
        ((i : ℝ) + 1 - ((h : ℝ) + 2) * varScale φ.length i,
         (i : ℝ) + 2 + (h : ℝ) * varScale φ.length i)
      else
        ((i : ℝ) + 1 - (h : ℝ) * varScale φ.length i,
         (i : ℝ) + 2 + ((h : ℝ) + 2) * varScale φ.length i) := rfl

@[simp] theorem fvCoord_varApex (φ : CNF ℕ) (σ : ℕ → Bool) (i : ℕ) :
    fvCoord φ σ (.varApex i) =
      ((i : ℝ) + 1 - ((φ.length + 3 : ℕ) : ℝ) * varScale φ.length i,
       (i : ℝ) + 2 + ((φ.length + 3 : ℕ) : ℝ) * varScale φ.length i) := rfl

@[simp] theorem fvCoord_connL (φ : CNF ℕ) (σ : ℕ → Bool) (i : ℕ) :
    fvCoord φ σ (.connL i) =
      ((i : ℝ) + 1 - (φ.length : ℝ),
       (i : ℝ) + 2 + ((φ.length + 3 : ℕ) : ℝ) * varScale φ.length i) := rfl

@[simp] theorem fvCoord_connR (φ : CNF ℕ) (σ : ℕ → Bool) (i : ℕ) :
    fvCoord φ σ (.connR i) =
      ((i : ℝ) + 1 - ((φ.length + 3 : ℕ) : ℝ) * varScale φ.length i,
       (i : ℝ) + 2 + (φ.length : ℝ)) := rfl

@[simp] theorem fvCoord_pathM1_role0 {φ : CNF ℕ} {σ : ℕ → Bool} {j k : ℕ}
    (hr : pathRole φ σ j k = 0) :
    fvCoord φ σ (.pathM1 j k) =
      ((frameSpan φ.vars.length φ.length : ℝ) - (j : ℝ) + pathT φ.vars.length φ.length j k,
       (frameSpan φ.vars.length φ.length : ℝ) + 2 + (j : ℝ) +
         pathT φ.vars.length φ.length j k) := by
  simp [fvCoord, hr]

@[simp] theorem fvCoord_pathM1_role1 {φ : CNF ℕ} {σ : ℕ → Bool} {j k : ℕ}
    (hr : pathRole φ σ j k = 1) :
    fvCoord φ σ (.pathM1 j k) =
      ((frameSpan φ.vars.length φ.length : ℝ) - (j : ℝ),
       (frameSpan φ.vars.length φ.length : ℝ) + 2 + (j : ℝ) +
         pathT φ.vars.length φ.length j k) := by
  simp [fvCoord, hr]

@[simp] theorem fvCoord_pathM1_role2 {φ : CNF ℕ} {σ : ℕ → Bool} {j k : ℕ}
    (hr : pathRole φ σ j k = 2) :
    fvCoord φ σ (.pathM1 j k) =
      ((frameSpan φ.vars.length φ.length : ℝ) - (j : ℝ) + pathT φ.vars.length φ.length j k,
       (frameSpan φ.vars.length φ.length : ℝ) + 2 + (j : ℝ)) := by
  simp [fvCoord, hr]

@[simp] theorem fvCoord_pathM2_role0 {φ : CNF ℕ} {σ : ℕ → Bool} {j k : ℕ}
    (hr : pathRole φ σ j k = 0) :
    fvCoord φ σ (.pathM2 j k) =
      ((frameSpan φ.vars.length φ.length : ℝ) + 2 + (j : ℝ) + pathT φ.vars.length φ.length j k -
         2 * (1 / 2 + ((j : ℝ) + 2) * varScale φ.length (pathVar φ j k)),
       (frameSpan φ.vars.length φ.length : ℝ) + 2 + (j : ℝ) +
         pathT φ.vars.length φ.length j k) := by
  simp [fvCoord, hr]

@[simp] theorem fvCoord_pathM2_role1 {φ : CNF ℕ} {σ : ℕ → Bool} {j k : ℕ}
    (hr : pathRole φ σ j k = 1) :
    fvCoord φ σ (.pathM2 j k) =
      if pathRight φ σ j k then
        ((pathVar φ j k : ℝ) + 1 - ((j : ℝ) + 1) * varScale φ.length (pathVar φ j k),
         (pathVar φ j k : ℝ) + 1 - ((j : ℝ) + 1) * varScale φ.length (pathVar φ j k) +
           2 * ((j : ℝ) + 1 + pathT φ.vars.length φ.length j k / 2))
      else
        ((pathVar φ j k : ℝ) + 2 + ((j : ℝ) + 1) * varScale φ.length (pathVar φ j k) -
           2 * ((j : ℝ) + 1 + pathT φ.vars.length φ.length j k / 2),
         (pathVar φ j k : ℝ) + 2 + ((j : ℝ) + 1) * varScale φ.length (pathVar φ j k)) := by
  simp [fvCoord, hr]

@[simp] theorem fvCoord_pathM2_role2 {φ : CNF ℕ} {σ : ℕ → Bool} {j k : ℕ}
    (hr : pathRole φ σ j k = 2) :
    fvCoord φ σ (.pathM2 j k) =
      if pathRight φ σ j k then
        ((pathVar φ j k : ℝ) + 2 + ((j : ℝ) + 3) * varScale φ.length (pathVar φ j k) -
           2 * ((j : ℝ) + 1 - pathT φ.vars.length φ.length j k / 2),
         (pathVar φ j k : ℝ) + 2 + ((j : ℝ) + 3) * varScale φ.length (pathVar φ j k))
      else
        ((pathVar φ j k : ℝ) + 1 - ((j : ℝ) + 3) * varScale φ.length (pathVar φ j k),
         (pathVar φ j k : ℝ) + 1 - ((j : ℝ) + 3) * varScale φ.length (pathVar φ j k) +
           2 * ((j : ℝ) + 1 - pathT φ.vars.length φ.length j k / 2)) := by
  simp [fvCoord, hr]

/-- Normalized `y`-coordinate `(L₂ - L₁) / 2` of `fvCoord`. -/
@[expose] noncomputable def fvY (φ : CNF ℕ) (σ : ℕ → Bool) (fv : FwdVert) : ℝ :=
  ((fvCoord φ σ fv).2 - (fvCoord φ σ fv).1) / 2

theorem fvY_eq_half_sub (φ : CNF ℕ) (σ : ℕ → Bool) (fv : FwdVert) :
    fvY φ σ fv = ((fvCoord φ σ fv).2 - (fvCoord φ σ fv).1) / 2 := rfl

/-- Coordinate assignment on `{v // v ∈ (tarGraphCore φ).vertices}` via `decodeVert`. -/
@[expose] noncomputable def fwdCoord (φ : CNF ℕ) (σ : ℕ → Bool)
    (v : {v // v ∈ (tarGraphCore φ).vertices}) : ℝ × ℝ :=
  match decodeVert v.1 with
  | some fv => fvCoord φ σ fv
  | none => (0, 0)

theorem fwdCoord_fvToNat (φ : CNF ℕ) (σ : ℕ → Bool) (fv : FwdVert)
    (hv : fvToNat fv ∈ (tarGraphCore φ).vertices) :
    fwdCoord φ σ ⟨fvToNat fv, hv⟩ = fvCoord φ σ fv := by
  simp [fwdCoord, decodeVert_fvToNat]

/-- Uniform coordinate equations for `clRungLFV` and `clRungRFV` at all `0 ≤ j ≤ m`. -/
theorem fvCoord_clRungLFV (φ : CNF ℕ) (σ : ℕ → Bool) {j : ℕ} (hj : j ≤ φ.length) :
    fvCoord φ σ (clRungLFV φ.vars.length φ.length j) =
      ((frameSpan φ.vars.length φ.length : ℝ) - 1 - (j : ℝ),
       (frameSpan φ.vars.length φ.length : ℝ) + (j : ℝ)) := by
  have hK : 1 ≤ frameSpan φ.vars.length φ.length := by rw [frameSpan_eq_add]; omega
  unfold clRungLFV
  split_ifs with h0 hm
  · subst h0; simp only [fvCoord, Nat.cast_sub hK, Nat.cast_one, Nat.cast_zero]; ext <;> ring
  · subst hm; simp only [fvCoord, Nat.cast_sub hK, Nat.cast_one]; ext <;> ring
  · rfl

theorem fvCoord_clRungRFV (φ : CNF ℕ) (σ : ℕ → Bool) {j : ℕ} (hj : j ≤ φ.length) :
    fvCoord φ σ (clRungRFV φ.vars.length φ.length j) =
      ((frameSpan φ.vars.length φ.length : ℝ) - (j : ℝ),
       (frameSpan φ.vars.length φ.length : ℝ) + 1 + (j : ℝ)) := by
  unfold clRungRFV
  split_ifs with h0 hm
  · subst h0; simp only [fvCoord, Nat.cast_zero]; ext <;> ring
  · subst hm; simp only [fvCoord]
  · rfl

theorem fvCoord_litVertFV (φ : CNF ℕ) (σ : ℕ → Bool) (i j : ℕ) (pol : Bool) :
    fvCoord φ σ (litVertFV i j pol) =
      let s := varScale φ.length i
      if (varVal φ σ i == pol) then
        ((i : ℝ) + 1 - ((j : ℝ) + 1) * s, (i : ℝ) + 2 + ((j : ℝ) + 3) * s)
      else
        ((i : ℝ) + 1 - ((j : ℝ) + 3) * s, (i : ℝ) + 2 + ((j : ℝ) + 1) * s) := by
  unfold litVertFV
  cases hval : varVal φ σ i <;> cases pol <;>
    (simp only [fvCoord, hval, ↓reduceIte, Bool.false_eq_true, beq_self_eq_true,
      beq_iff_eq, Bool.true_eq_false, Nat.cast_add, Nat.cast_one];
     ext <;> ring)

/-! ### `YBucket` and local variable-gadget coordinates `fvVarAB` -/

/-- Coarse `y`-bucket tag of every `FwdVert`:
- `0`: frame half-integers `y ∈ [0, m + 1]` (`2y ∈ ℕ`)
- `1 i`: gadget `i` band `y ∈ [1/2 + s_i/2, 1/2 + (m+3)s_i] ⊂ (1/2, 0.6]`
- `2 i`: connector `i` height `y = (m + 1 + (m + 3)s_i) / 2`
- `3 (j, k)`: upper macro band `y = j + 1 + t_{j,k}/2 > M/2`
- `4 (j, k)`: lower macro band `y = j + 1 - t_{j,k}/2 < -M/2 + m` -/
inductive YBucket where
  | frame
  | var (i : ℕ)
  | conn (i : ℕ)
  | up (j k : ℕ)
  | down (j k : ℕ)
  deriving DecidableEq

/-- Canonical `YBucket` assigned to each `FwdVert`. -/
@[expose] def fvYBucket (φ : CNF ℕ) (σ : ℕ → Bool) : FwdVert → YBucket
  | .botLo _ | .botHi _ | .clRungL _ | .clRungR _ | .clCenter _ | .clVert _ | .topLo _ | .topHi _ =>
      .frame
  | .varL i _ | .varR i _ | .varMid i _ | .varPos i _ | .varNeg i _ | .varApex i => .var i
  | .connL i | .connR i => .conn i
  | .pathM1 j k =>
      match pathRole φ σ j k with
      | 0 => .frame
      | 1 => .up j k
      | 2 => .down j k
  | .pathM2 j k =>
      match pathRole φ σ j k with
      | 0 => .var (pathVar φ j k)
      | 1 => .up j k
      | 2 => .down j k

@[simp] theorem fvYBucket_botLo (φ : CNF ℕ) (σ : ℕ → Bool) (r : ℕ) :
    fvYBucket φ σ (.botLo r) = .frame := rfl

@[simp] theorem fvYBucket_botHi (φ : CNF ℕ) (σ : ℕ → Bool) (r : ℕ) :
    fvYBucket φ σ (.botHi r) = .frame := rfl

@[simp] theorem fvYBucket_clRungL (φ : CNF ℕ) (σ : ℕ → Bool) (j : ℕ) :
    fvYBucket φ σ (.clRungL j) = .frame := rfl

@[simp] theorem fvYBucket_clRungR (φ : CNF ℕ) (σ : ℕ → Bool) (j : ℕ) :
    fvYBucket φ σ (.clRungR j) = .frame := rfl

@[simp] theorem fvYBucket_clCenter (φ : CNF ℕ) (σ : ℕ → Bool) (j : ℕ) :
    fvYBucket φ σ (.clCenter j) = .frame := rfl

@[simp] theorem fvYBucket_clVert (φ : CNF ℕ) (σ : ℕ → Bool) (j : ℕ) :
    fvYBucket φ σ (.clVert j) = .frame := rfl

@[simp] theorem fvYBucket_topLo (φ : CNF ℕ) (σ : ℕ → Bool) (r : ℕ) :
    fvYBucket φ σ (.topLo r) = .frame := rfl

@[simp] theorem fvYBucket_topHi (φ : CNF ℕ) (σ : ℕ → Bool) (r : ℕ) :
    fvYBucket φ σ (.topHi r) = .frame := rfl

@[simp] theorem fvYBucket_varL (φ : CNF ℕ) (σ : ℕ → Bool) (i h : ℕ) :
    fvYBucket φ σ (.varL i h) = .var i := rfl

@[simp] theorem fvYBucket_varR (φ : CNF ℕ) (σ : ℕ → Bool) (i h : ℕ) :
    fvYBucket φ σ (.varR i h) = .var i := rfl

@[simp] theorem fvYBucket_varMid (φ : CNF ℕ) (σ : ℕ → Bool) (i h : ℕ) :
    fvYBucket φ σ (.varMid i h) = .var i := rfl

@[simp] theorem fvYBucket_varPos (φ : CNF ℕ) (σ : ℕ → Bool) (i h : ℕ) :
    fvYBucket φ σ (.varPos i h) = .var i := rfl

@[simp] theorem fvYBucket_varNeg (φ : CNF ℕ) (σ : ℕ → Bool) (i h : ℕ) :
    fvYBucket φ σ (.varNeg i h) = .var i := rfl

@[simp] theorem fvYBucket_varApex (φ : CNF ℕ) (σ : ℕ → Bool) (i : ℕ) :
    fvYBucket φ σ (.varApex i) = .var i := rfl

@[simp] theorem fvYBucket_connL (φ : CNF ℕ) (σ : ℕ → Bool) (i : ℕ) :
    fvYBucket φ σ (.connL i) = .conn i := rfl

@[simp] theorem fvYBucket_connR (φ : CNF ℕ) (σ : ℕ → Bool) (i : ℕ) :
    fvYBucket φ σ (.connR i) = .conn i := rfl

@[simp] theorem fvYBucket_pathM1_role0 {φ : CNF ℕ} {σ : ℕ → Bool} {j k : ℕ}
    (hr : pathRole φ σ j k = 0) : fvYBucket φ σ (.pathM1 j k) = .frame := by
  simp [fvYBucket, hr]

@[simp] theorem fvYBucket_pathM1_role1 {φ : CNF ℕ} {σ : ℕ → Bool} {j k : ℕ}
    (hr : pathRole φ σ j k = 1) : fvYBucket φ σ (.pathM1 j k) = .up j k := by
  simp [fvYBucket, hr]

@[simp] theorem fvYBucket_pathM1_role2 {φ : CNF ℕ} {σ : ℕ → Bool} {j k : ℕ}
    (hr : pathRole φ σ j k = 2) : fvYBucket φ σ (.pathM1 j k) = .down j k := by
  simp [fvYBucket, hr]

@[simp] theorem fvYBucket_pathM2_role0 {φ : CNF ℕ} {σ : ℕ → Bool} {j k : ℕ}
    (hr : pathRole φ σ j k = 0) : fvYBucket φ σ (.pathM2 j k) = .var (pathVar φ j k) := by
  simp [fvYBucket, hr]

@[simp] theorem fvYBucket_pathM2_role1 {φ : CNF ℕ} {σ : ℕ → Bool} {j k : ℕ}
    (hr : pathRole φ σ j k = 1) : fvYBucket φ σ (.pathM2 j k) = .up j k := by
  simp [fvYBucket, hr]

@[simp] theorem fvYBucket_pathM2_role2 {φ : CNF ℕ} {σ : ℕ → Bool} {j k : ℕ}
    (hr : pathRole φ σ j k = 2) : fvYBucket φ σ (.pathM2 j k) = .down j k := by
  simp [fvYBucket, hr]

/-- Local integer grid coordinates `(a, b)` inside variable gadget `i`, satisfying
`L₁ = i + 1 - a * s_i` and `L₂ = i + 2 + b * s_i`. -/
@[expose] def fvVarAB (φ : CNF ℕ) (σ : ℕ → Bool) (i : ℕ) : FwdVert → Option (ℕ × ℕ)
  | .varL i' h =>
      if i' = i then some (if varVal φ σ i then (h + 1, h) else (h, h + 1)) else none
  | .varR i' h =>
      if i' = i then some (if varVal φ σ i then (h, h + 1) else (h + 1, h)) else none
  | .varMid i' h => if i' = i then some (h + 1, h + 1) else none
  | .varPos i' h =>
      if i' = i then some (if varVal φ σ i then (h, h + 2) else (h + 2, h)) else none
  | .varNeg i' h =>
      if i' = i then some (if varVal φ σ i then (h + 2, h) else (h, h + 2)) else none
  | .varApex i' => if i' = i then some (φ.length + 3, φ.length + 3) else none
  | _ => none

@[simp] theorem fvVarAB_botLo (φ : CNF ℕ) (σ : ℕ → Bool) (i r : ℕ) :
    fvVarAB φ σ i (.botLo r) = none := rfl

@[simp] theorem fvVarAB_botHi (φ : CNF ℕ) (σ : ℕ → Bool) (i r : ℕ) :
    fvVarAB φ σ i (.botHi r) = none := rfl

@[simp] theorem fvVarAB_clRungL (φ : CNF ℕ) (σ : ℕ → Bool) (i j : ℕ) :
    fvVarAB φ σ i (.clRungL j) = none := rfl

@[simp] theorem fvVarAB_clRungR (φ : CNF ℕ) (σ : ℕ → Bool) (i j : ℕ) :
    fvVarAB φ σ i (.clRungR j) = none := rfl

@[simp] theorem fvVarAB_clCenter (φ : CNF ℕ) (σ : ℕ → Bool) (i j : ℕ) :
    fvVarAB φ σ i (.clCenter j) = none := rfl

@[simp] theorem fvVarAB_clVert (φ : CNF ℕ) (σ : ℕ → Bool) (i j : ℕ) :
    fvVarAB φ σ i (.clVert j) = none := rfl

@[simp] theorem fvVarAB_topLo (φ : CNF ℕ) (σ : ℕ → Bool) (i r : ℕ) :
    fvVarAB φ σ i (.topLo r) = none := rfl

@[simp] theorem fvVarAB_topHi (φ : CNF ℕ) (σ : ℕ → Bool) (i r : ℕ) :
    fvVarAB φ σ i (.topHi r) = none := rfl

@[simp] theorem fvVarAB_varL (φ : CNF ℕ) (σ : ℕ → Bool) (i i' h : ℕ) :
    fvVarAB φ σ i (.varL i' h) =
      if i' = i then some (if varVal φ σ i then (h + 1, h) else (h, h + 1)) else none := rfl

@[simp] theorem fvVarAB_varR (φ : CNF ℕ) (σ : ℕ → Bool) (i i' h : ℕ) :
    fvVarAB φ σ i (.varR i' h) =
      if i' = i then some (if varVal φ σ i then (h, h + 1) else (h + 1, h)) else none := rfl

@[simp] theorem fvVarAB_varMid (φ : CNF ℕ) (σ : ℕ → Bool) (i i' h : ℕ) :
    fvVarAB φ σ i (.varMid i' h) = if i' = i then some (h + 1, h + 1) else none := rfl

@[simp] theorem fvVarAB_varPos (φ : CNF ℕ) (σ : ℕ → Bool) (i i' h : ℕ) :
    fvVarAB φ σ i (.varPos i' h) =
      if i' = i then some (if varVal φ σ i then (h, h + 2) else (h + 2, h)) else none := rfl

@[simp] theorem fvVarAB_varNeg (φ : CNF ℕ) (σ : ℕ → Bool) (i i' h : ℕ) :
    fvVarAB φ σ i (.varNeg i' h) =
      if i' = i then some (if varVal φ σ i then (h + 2, h) else (h, h + 2)) else none := rfl

@[simp] theorem fvVarAB_varApex (φ : CNF ℕ) (σ : ℕ → Bool) (i i' : ℕ) :
    fvVarAB φ σ i (.varApex i') =
      if i' = i then some (φ.length + 3, φ.length + 3) else none := rfl

@[simp] theorem fvVarAB_connL (φ : CNF ℕ) (σ : ℕ → Bool) (i i' : ℕ) :
    fvVarAB φ σ i (.connL i') = none := rfl

@[simp] theorem fvVarAB_connR (φ : CNF ℕ) (σ : ℕ → Bool) (i i' : ℕ) :
    fvVarAB φ σ i (.connR i') = none := rfl

@[simp] theorem fvVarAB_pathM1 (φ : CNF ℕ) (σ : ℕ → Bool) (i j k : ℕ) :
    fvVarAB φ σ i (.pathM1 j k) = none := rfl

@[simp] theorem fvVarAB_pathM2 (φ : CNF ℕ) (σ : ℕ → Bool) (i j k : ℕ) :
    fvVarAB φ σ i (.pathM2 j k) = none := rfl

end ForwardCoordinateDefs

end Papers.arxiv_1908_06504

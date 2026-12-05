module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bläser and Christian Engels,
   "Parameterized Valiant's Classes", lipics-ipec-2019-3, DOI:
   https://doi.org/10.4230/LIPIcs.IPEC.2019.3. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ipec_2019_3.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Collapse Theorem: `VFPT ≠ VW[t] → VP ≠ VNP`

Formalizes **Theorem 6.4** (and the accompanying remark for arbitrary levels `t` of the
`VW`-hierarchy): over every commutative ring `K`, if `VNP K ⊆ VP K` (in particular, if
`VP K = VNP K`), then `VFPT K = VW K t` for every `t : ℕ`.

The proof works over arbitrary commutative rings without division or interpolation by:
1. Establishing Strassen single-variable degree extraction (`exists_circuit_finSuccCoeff`):
   from a binary arithmetic circuit of size `s` computing `P(T, X_0, …, X_{m-1})`, tracking
   coefficients of `T^0, …, T^d` at every wire yields a circuit of size `O(s * (d + 1)^2)`
   computing `[T^k] P(T, X)`.
2. Simulating any polynomial-size unbounded-fan-in arithmetic circuit `c_n(X, Y)` by a
   polynomial-size binary circuit, multiplying by `∏_j (T * Y_j + 1 - Y_j)`, and summing over
   `Y ∈ {0, 1}^{q(n)}` to obtain a `VNP` family whose `[T^k]` coefficient is `weightKBooleanSum`.
-/

public section

namespace Papers.lipics_ipec_2019_3

open Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

universe u

/-! ### Strassen single-variable coefficient extraction -/

section StrassenExtraction

variable {K : Type u} [CommSemiring K]

/-- Coefficient of `X 0 ^ r` in `P : MvPolynomial (Fin (m + 1)) K`, viewed as a polynomial in the
remaining `m` variables `X 1, …, X m`. -/
@[expose] noncomputable def finSuccCoeff {m : ℕ} (r : ℕ) (P : MvPolynomial (Fin (m + 1)) K) :
    MvPolynomial (Fin m) K :=
  (MvPolynomial.finSuccEquiv K m P).coeff r

private theorem finSuccCoeff_add {m : ℕ} (r : ℕ) (P Q : MvPolynomial (Fin (m + 1)) K) :
    finSuccCoeff r (P + Q) = finSuccCoeff r P + finSuccCoeff r Q := by
  simp [finSuccCoeff]

private theorem finSuccCoeff_mul {m : ℕ} (r : ℕ) (P Q : MvPolynomial (Fin (m + 1)) K) :
    finSuccCoeff r (P * Q) =
      ∑ j ∈ Finset.range (r + 1), finSuccCoeff j P * finSuccCoeff (r - j) Q := by
  simp only [finSuccCoeff, map_mul, Polynomial.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => ((MvPolynomial.finSuccEquiv K m) P).coeff a *
      ((MvPolynomial.finSuccEquiv K m) Q).coeff b) r

private theorem finSuccCoeff_C {m : ℕ} (r : ℕ) (a : K) :
    finSuccCoeff (m := m) r (C a) = if r = 0 then C a else 0 := by
  rw [finSuccCoeff, finSuccEquiv_apply, eval₂Hom_C, RingHom.comp_apply, Polynomial.coeff_C]

private theorem finSuccCoeff_X_zero {m : ℕ} (r : ℕ) :
    finSuccCoeff (K := K) (m := m) r (X 0) = if r = 1 then 1 else 0 := by
  simp only [finSuccCoeff, finSuccEquiv_X_zero, Polynomial.coeff_X]
  split_ifs with h1 h2 <;> simp_all

private theorem finSuccCoeff_X_succ {m : ℕ} (r : ℕ) (i : Fin m) :
    finSuccCoeff (K := K) (m := m) r (X i.succ) = if r = 0 then X i else 0 := by
  simp only [finSuccCoeff, finSuccEquiv_X_succ, Polynomial.coeff_C]

/-- Helper: build a binary addition tree in a program for a `Fin len`-indexed family of wires. -/
private theorem append_sum_wires {m g : ℕ} (p : Program (arithSignature K) m g)
    (w0 : Wire m g) (hw0 : p.trace (arithInterpretationWith K C) X w0 = 0) :
    ∀ (len : ℕ) (ws : Fin len → Wire m g),
      ∃ (G : ℕ) (q : Program (arithSignature K) m G) (lift : Wire m g → Wire m G)
        (wOut : Wire m G),
        G ≤ g + len ∧
        (∀ u, q.trace (arithInterpretationWith K C) X (lift u) =
          p.trace (arithInterpretationWith K C) X u) ∧
        q.trace (arithInterpretationWith K C) X wOut =
          ∑ i : Fin len, p.trace (arithInterpretationWith K C) X (ws i) := by
  intro len
  induction len with
  | zero =>
    intro _
    exact ⟨g, p, id, w0, le_rfl, fun _ => rfl, by simp [hw0]⟩
  | succ k ih =>
    intro ws
    obtain ⟨G, q, lift, wPrev, hG, hlift, hwPrev⟩ := ih (fun i => ws i.castSucc)
    let lAdd : Line (arithSignature K) m G := ⟨.add, ![wPrev, lift (ws (Fin.last k))]⟩
    refine ⟨G + 1, q.gate lAdd, fun u => (lift u).castSucc, .gate (Fin.last G), by omega,
      fun u => by rw [Program.trace_gate_castSucc, hlift], ?_⟩
    rw [Program.trace_gate_last, Fin.sum_univ_castSucc]
    simp [lAdd, arithInterpretationWith, hwPrev, hlift]

/-- Strassen single-variable degree extraction: given an arithmetic circuit `c` on `m + 1`
variables computing `P(T, X_0, …, X_{m-1})` and a target degree `d`, for every `r ≤ d` there is
a circuit on `m` variables of size at most `c.size * (2 * (d + 1) ^ 2 + 1) + 2` computing
`finSuccCoeff r P`. -/
theorem exists_circuit_finSuccCoeff {m : ℕ} (c : Circuit (arithSignature K) (m + 1) 1) (d : ℕ) :
    ∀ r ≤ d, ∃ c' : Circuit (arithSignature K) m 1,
      c'.polynomial 0 = finSuccCoeff r (c.polynomial 0) ∧
      c'.size ≤ c.size * (2 * (d + 1) ^ 2 + 1) + 2 := by
  have hprog : ∀ {g : ℕ} (p : Program (arithSignature K) (m + 1) g),
      ∃ (G : ℕ) (q : Program (arithSignature K) m G)
        (w0 w1 : Wire m G) (φ : Wire (m + 1) g → Fin (d + 1) → Wire m G),
        q.trace (arithInterpretationWith K C) X w0 = 0 ∧
        q.trace (arithInterpretationWith K C) X w1 = 1 ∧
        (∀ w (r : Fin (d + 1)),
          q.trace (arithInterpretationWith K C) X (φ w r) =
            finSuccCoeff r.val (p.trace (arithInterpretationWith K C) X w)) ∧
        G ≤ g * (2 * (d + 1) ^ 2 + 1) + 2 := by
    intro g p
    induction p with
    | empty =>
      let q0 : Program (arithSignature K) m 0 := .empty
      let q1 := q0.gate ⟨.const 0, Fin.elim0⟩
      let q2 := q1.gate ⟨.const 1, Fin.elim0⟩
      let w0 : Wire m 2 := .gate 0
      let w1 : Wire m 2 := .gate 1
      have hw0 : q2.trace (arithInterpretationWith K C) X w0 = 0 := by
        change q2.trace (arithInterpretationWith K C) X (Wire.gate (Fin.last 0)).castSucc = 0
        rw [Program.trace_gate_castSucc, Program.trace_gate_last]
        simp [arithInterpretationWith]
      have hw1 : q2.trace (arithInterpretationWith K C) X w1 = 1 := by
        change q2.trace (arithInterpretationWith K C) X (Wire.gate (Fin.last 1)) = 1
        rw [Program.trace_gate_last]
        simp [arithInterpretationWith]
      let φ : Wire (m + 1) 0 → Fin (d + 1) → Wire m 2 := fun w r =>
        match w with
        | .input i =>
            Fin.cases (if r.val = 1 then w1 else w0) (fun j => if r.val = 0 then .input j else w0) i
        | .gate j => j.elim0
      refine ⟨2, q2, w0, w1, φ, hw0, hw1, fun w r => ?_, by simp⟩
      cases w with
      | gate j => exact j.elim0
      | input i =>
        induction i using Fin.cases with
        | zero =>
          simp only [φ, Fin.cases_zero, Program.trace_input, finSuccCoeff_X_zero]
          split_ifs <;> simp [hw0, hw1]
        | succ j =>
          simp only [φ, Fin.cases_succ, Program.trace_input, finSuccCoeff_X_succ]
          split_ifs <;> simp [hw0]
    | @gate k p line ih =>
      obtain ⟨G, q, w0, w1, φ, hw0, hw1, hφ, hG⟩ := ih
      have hstep : ∃ (G' : ℕ) (q' : Program (arithSignature K) m G')
          (lift : Wire m G → Wire m G') (wNew : Fin (d + 1) → Wire m G'),
          G' ≤ G + (2 * (d + 1) ^ 2 + 1) ∧
          (∀ u, q'.trace (arithInterpretationWith K C) X (lift u) =
            q.trace (arithInterpretationWith K C) X u) ∧
          (∀ r : Fin (d + 1),
            q'.trace (arithInterpretationWith K C) X (wNew r) =
              finSuccCoeff r.val
                ((p.gate line).trace (arithInterpretationWith K C) X (.gate (Fin.last k)))) := by
        rcases line with ⟨op, wires⟩
        cases op with
        | const a =>
          let lC : Line (arithSignature K) m G := ⟨.const a, Fin.elim0⟩
          refine ⟨G + 1, q.gate lC, Wire.castSucc,
            fun r => if r.val = 0 then .gate (Fin.last G) else w0.castSucc,
            by omega, fun u => Program.trace_gate_castSucc _ _ _ _ _, fun r => ?_⟩
          rw [Program.trace_gate_last]
          simp only [arithInterpretationWith, finSuccCoeff_C]
          split_ifs with hr
          · rw [Program.trace_gate_last]
            rfl
          · rw [Program.trace_gate_castSucc, hw0]
        | add =>
          have hAdd : ∀ (len : ℕ), len ≤ d + 1 →
              ∃ (G' : ℕ) (q' : Program (arithSignature K) m G')
                (lift : Wire m G → Wire m G') (wNew : Fin len → Wire m G'),
                G' ≤ G + len ∧
                (∀ u, q'.trace (arithInterpretationWith K C) X (lift u) =
                  q.trace (arithInterpretationWith K C) X u) ∧
                (∀ r : Fin len,
                  q'.trace (arithInterpretationWith K C) X (wNew r) =
                    finSuccCoeff r.val
                      (p.trace (arithInterpretationWith K C) X (wires 0) +
                        p.trace (arithInterpretationWith K C) X (wires 1))) := by
            intro len
            induction len with
            | zero =>
              intro _
              exact ⟨G, q, id, Fin.elim0, le_rfl, fun _ => rfl, fun r => r.elim0⟩
            | succ l ihl =>
              intro hle
              obtain ⟨G₁, q₁, lift₁, wPrev, hG₁, hlift₁, hwPrev⟩ := ihl (by omega)
              let rLast : Fin (d + 1) := ⟨l, by omega⟩
              let lAdd : Line (arithSignature K) m G₁ :=
                ⟨.add, ![lift₁ (φ (wires 0) rLast), lift₁ (φ (wires 1) rLast)]⟩
              refine ⟨G₁ + 1, q₁.gate lAdd, fun u => (lift₁ u).castSucc,
                Fin.snoc (fun i => (wPrev i).castSucc) (.gate (Fin.last G₁)),
                by omega, fun u => by rw [Program.trace_gate_castSucc, hlift₁], fun r => ?_⟩
              induction r using Fin.lastCases with
              | last =>
                simp only [Fin.snoc_last, Program.trace_gate_last, lAdd, arithInterpretationWith,
                  Matrix.cons_val_zero, Matrix.cons_val_one, hlift₁, hφ, finSuccCoeff_add]
                rfl
              | cast j =>
                simp only [Fin.snoc_castSucc, Program.trace_gate_castSucc]
                exact hwPrev j
          obtain ⟨G', q', lift, wNew, hG', hlift, hwNew⟩ := hAdd (d + 1) le_rfl
          refine ⟨G', q', lift, wNew, by nlinarith, hlift, fun r => ?_⟩
          rw [Program.trace_gate_last]
          simpa [arithInterpretationWith] using hwNew r
        | mul =>
          have hMul : ∀ (len : ℕ), len ≤ d + 1 →
              ∃ (G' : ℕ) (q' : Program (arithSignature K) m G')
                (lift : Wire m G → Wire m G') (wNew : Fin len → Wire m G'),
                G' ≤ G + len * (2 * (d + 1)) ∧
                (∀ u, q'.trace (arithInterpretationWith K C) X (lift u) =
                  q.trace (arithInterpretationWith K C) X u) ∧
                (∀ r : Fin len,
                  q'.trace (arithInterpretationWith K C) X (wNew r) =
                    finSuccCoeff r.val
                      (p.trace (arithInterpretationWith K C) X (wires 0) *
                        p.trace (arithInterpretationWith K C) X (wires 1))) := by
            intro len
            induction len with
            | zero =>
              intro _
              exact ⟨G, q, id, Fin.elim0, by simp, fun _ => rfl, fun r => r.elim0⟩
            | succ l ihl =>
              intro hle
              obtain ⟨G₁, q₁, lift₁, wPrev, hG₁, hlift₁, hwPrev⟩ := ihl (by omega)
              have hProds : ∀ (t : ℕ), t ≤ l + 1 →
                  ∃ (G₂ : ℕ) (q₂ : Program (arithSignature K) m G₂)
                    (lift₂ : Wire m G₁ → Wire m G₂) (prods : Fin t → Wire m G₂),
                    G₂ ≤ G₁ + t ∧
                    (∀ u, q₂.trace (arithInterpretationWith K C) X (lift₂ u) =
                      q₁.trace (arithInterpretationWith K C) X u) ∧
                    (∀ j : Fin t,
                      q₂.trace (arithInterpretationWith K C) X (prods j) =
                        finSuccCoeff j.val (p.trace (arithInterpretationWith K C) X (wires 0)) *
                          finSuccCoeff (l - j.val)
                            (p.trace (arithInterpretationWith K C) X (wires 1))) := by
                intro t
                induction t with
                | zero =>
                  intro _
                  exact ⟨G₁, q₁, id, Fin.elim0, le_rfl, fun _ => rfl, fun j => j.elim0⟩
                | succ s ihs =>
                  intro hs
                  obtain ⟨Ga, qa, lifta, prodsA, hGa, hlifta, hprodsA⟩ := ihs (by omega)
                  let jFin : Fin (d + 1) := ⟨s, by omega⟩
                  let kFin : Fin (d + 1) := ⟨l - s, by omega⟩
                  let lMul : Line (arithSignature K) m Ga :=
                    ⟨.mul, ![lifta (lift₁ (φ (wires 0) jFin)), lifta (lift₁ (φ (wires 1) kFin))]⟩
                  refine ⟨Ga + 1, qa.gate lMul, fun u => (lifta u).castSucc,
                    Fin.snoc (fun i => (prodsA i).castSucc) (.gate (Fin.last Ga)),
                    by omega, fun u => by rw [Program.trace_gate_castSucc, hlifta], fun j => ?_⟩
                  induction j using Fin.lastCases with
                  | last =>
                    simp only [Fin.snoc_last, Program.trace_gate_last, lMul,
                      arithInterpretationWith, Matrix.cons_val_zero, Matrix.cons_val_one,
                      hlifta, hlift₁, hφ]
                    rfl
                  | cast j' =>
                    simp only [Fin.snoc_castSucc, Program.trace_gate_castSucc]
                    exact hprodsA j'
              obtain ⟨G₂, q₂, lift₂, prods, hG₂, hlift₂, hprods⟩ := hProds (l + 1) le_rfl
              obtain ⟨G₃, q₃, lift₃, wSum, hG₃, hlift₃, hwSum⟩ :=
                append_sum_wires q₂ (lift₂ (lift₁ w0))
                  (by rw [hlift₂, hlift₁, hw0]) (l + 1) prods
              refine ⟨G₃, q₃, fun u => lift₃ (lift₂ (lift₁ u)),
                Fin.snoc (fun i => lift₃ (lift₂ (wPrev i))) wSum, ?_,
                fun u => by rw [hlift₃, hlift₂, hlift₁], fun r => ?_⟩
              · have : (l + 1) * (2 * (d + 1)) = l * (2 * (d + 1)) + 2 * (d + 1) := by ring
                omega
              · induction r using Fin.lastCases with
                | last =>
                  simp only [Fin.snoc_last, hwSum, Fin.val_last, finSuccCoeff_mul]
                  rw [← Fin.sum_univ_eq_sum_range]
                  exact Finset.sum_congr rfl fun j _ => hprods j
                | cast j =>
                  simp only [Fin.snoc_castSucc, hlift₃, hlift₂]
                  exact hwPrev j
          obtain ⟨G', q', lift, wNew, hG', hlift, hwNew⟩ := hMul (d + 1) le_rfl
          refine ⟨G', q', lift, wNew, ?_, hlift, fun r => ?_⟩
          · have : (d + 1) * (2 * (d + 1)) = 2 * (d + 1) ^ 2 := by ring
            omega
          · rw [Program.trace_gate_last]
            simpa [arithInterpretationWith] using hwNew r
      obtain ⟨G', q', lift, wNew, hG', hlift, hwNew⟩ := hstep
      let φ' : Wire (m + 1) (k + 1) → Fin (d + 1) → Wire m G' := fun w r =>
        match w with
        | .input i => lift (φ (.input i) r)
        | .gate j =>
            if hjl : j = Fin.last k then wNew r
            else lift (φ (.gate ⟨j.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
              (fun h => hjl (Fin.ext h))⟩) r)
      refine ⟨G', q', lift w0, lift w1, φ',
        by rw [hlift, hw0], by rw [hlift, hw1], fun w r => ?_, ?_⟩
      · cases w with
        | input i =>
          simp only [φ', hlift, hφ, Program.trace_input]
        | gate j =>
          induction j using Fin.lastCases with
          | last =>
            simp only [φ', ↓reduceDIte]
            exact hwNew r
          | cast j' =>
            have hne : j'.castSucc ≠ Fin.last k := Fin.castSucc_ne_last j'
            simp only [φ', hne, ↓reduceDIte, hlift, hφ]
            have hcs : (p.gate line).trace (arithInterpretationWith K C) X (Wire.gate j'.castSucc) =
                p.trace (arithInterpretationWith K C) X (Wire.gate j') :=
              Program.trace_gate_castSucc p line (arithInterpretationWith K C) X (Wire.gate j')
            rw [hcs]
            rfl
      · have : (k + 1) * (2 * (d + 1) ^ 2 + 1) =
            k * (2 * (d + 1) ^ 2 + 1) + (2 * (d + 1) ^ 2 + 1) := by ring
        omega
  intro r hr
  obtain ⟨G, q, _, _, φ, _, _, hφ, hG⟩ := hprog c.program
  refine ⟨⟨q, fun _ => φ (c.outputs 0) ⟨r, Nat.lt_succ_of_le hr⟩⟩, ?_, hG⟩
  simpa [Circuit.polynomial, Circuit.eval] using hφ (c.outputs 0) ⟨r, Nat.lt_succ_of_le hr⟩

end StrassenExtraction

/-! ### Simulating unbounded-fan-in circuits by binary arithmetic circuits -/

section UnboundedSimulation

variable {K : Type u} [CommRing K]

/-- Helper: combine a `Fin len` vector of wires with binary `+` or `*` gates in `≤ len` gates. -/
private theorem append_fold_binop {m g : ℕ} (p : Program (arithSignature K) m g)
    (op : ArithOp K) (wNeutral : Wire m g) :
    ∀ (len : ℕ) (ws : Fin len → Wire m g),
      ∃ (G : ℕ) (q : Program (arithSignature K) m G) (lift : Wire m g → Wire m G)
        (wOut : Wire m G),
        G ≤ g + len ∧
        (∀ u, q.trace (arithInterpretationWith K C) X (lift u) =
          p.trace (arithInterpretationWith K C) X u) ∧
        (op = .add → p.trace (arithInterpretationWith K C) X wNeutral = 0 →
          q.trace (arithInterpretationWith K C) X wOut =
            ∑ i : Fin len, p.trace (arithInterpretationWith K C) X (ws i)) ∧
        (op = .mul → p.trace (arithInterpretationWith K C) X wNeutral = 1 →
          q.trace (arithInterpretationWith K C) X wOut =
            ∏ i : Fin len, p.trace (arithInterpretationWith K C) X (ws i)) := by
  intro len
  induction len with
  | zero =>
    intro _
    exact ⟨g, p, id, wNeutral, le_rfl, fun _ => rfl,
      fun _ h0 => by simp [h0], fun _ h1 => by simp [h1]⟩
  | succ k ih =>
    intro ws
    obtain ⟨G, q, lift, wPrev, hG, hlift, hAdd, hMul⟩ := ih (fun i => ws i.castSucc)
    cases op with
    | add =>
      let l : Line (arithSignature K) m G := ⟨.add, ![wPrev, lift (ws (Fin.last k))]⟩
      refine ⟨G + 1, q.gate l, fun u => (lift u).castSucc, .gate (Fin.last G), by omega,
        fun u => by rw [Program.trace_gate_castSucc, hlift],
        fun _ h0 => by
          rw [Program.trace_gate_last, Fin.sum_univ_castSucc]
          simp [l, arithInterpretationWith, hAdd rfl h0, hlift],
        (fun h => by cases h)⟩
    | mul =>
      let l : Line (arithSignature K) m G := ⟨.mul, ![wPrev, lift (ws (Fin.last k))]⟩
      refine ⟨G + 1, q.gate l, fun u => (lift u).castSucc, .gate (Fin.last G), by omega,
        fun u => by rw [Program.trace_gate_castSucc, hlift],
        (fun h => by cases h),
        fun _ h1 => by
          rw [Program.trace_gate_last, Fin.prod_univ_castSucc]
          simp [l, arithInterpretationWith, hMul rfl h1, hlift]⟩
    | const a =>
      exact ⟨g, p, id, wNeutral, by omega, fun _ => rfl,
        (fun h => by cases h), (fun h => by cases h)⟩

/-- Every unbounded-fan-in arithmetic circuit `c` can be simulated by a standard binary arithmetic
circuit of size at most `unboundedSize c + 2`. -/
theorem exists_binary_circuit_of_unbounded {m : ℕ}
    (c : Circuit (unboundedArithSignature K) m 1) :
    ∃ d : Circuit (arithSignature K) m 1,
      d.polynomial 0 = unboundedPolynomial c 0 ∧ d.size ≤ unboundedSize c + 2 := by
  have hprog : ∀ {g : ℕ} (p : Program (unboundedArithSignature K) m g),
      ∃ (G : ℕ) (q : Program (arithSignature K) m G)
        (w0 w1 : Wire m G) (φ : Wire m g → Wire m G),
        q.trace (arithInterpretationWith K C) X w0 = 0 ∧
        q.trace (arithInterpretationWith K C) X w1 = 1 ∧
        (∀ w, q.trace (arithInterpretationWith K C) X (φ w) =
          p.trace (unboundedArithInterpWith C) X w) ∧
        G ≤ (∑ idx : Fin g, ((p.lines idx).op.arity + 1)) + 2 := by
    intro g p
    induction p with
    | empty =>
      let q0 : Program (arithSignature K) m 0 := .empty
      let q1 := q0.gate ⟨.const 0, Fin.elim0⟩
      let q2 := q1.gate ⟨.const 1, Fin.elim0⟩
      refine ⟨2, q2, .gate 0, .gate 1,
        fun w => match w with | .input i => .input i | .gate j => j.elim0, ?_, ?_,
        fun w => by cases w with | input i => simp | gate j => exact j.elim0, by simp⟩
      · change q2.trace (arithInterpretationWith K C) X (Wire.gate (Fin.last 0)).castSucc = 0
        rw [Program.trace_gate_castSucc, Program.trace_gate_last]
        simp [arithInterpretationWith]
      · change q2.trace (arithInterpretationWith K C) X (Wire.gate (Fin.last 1)) = 1
        rw [Program.trace_gate_last]
        simp [arithInterpretationWith]
    | @gate k p line ih =>
      obtain ⟨G, q, w0, w1, φ, hw0, hw1, hφ, hG⟩ := ih
      have hstep : ∃ (G' : ℕ) (q' : Program (arithSignature K) m G')
          (lift : Wire m G → Wire m G') (wOut : Wire m G'),
          G' ≤ G + (line.op.arity + 1) ∧
          (∀ u, q'.trace (arithInterpretationWith K C) X (lift u) =
            q.trace (arithInterpretationWith K C) X u) ∧
          q'.trace (arithInterpretationWith K C) X wOut =
            (p.gate line).trace (unboundedArithInterpWith C) X (.gate (Fin.last k)) := by
        rcases line with ⟨op, wires⟩
        cases op with
        | const a =>
          let lC : Line (arithSignature K) m G := ⟨.const a, Fin.elim0⟩
          refine ⟨G + 1, q.gate lC, Wire.castSucc, .gate (Fin.last G),
            by simp,
            fun u => Program.trace_gate_castSucc _ _ _ _ _, ?_⟩
          rw [Program.trace_gate_last, Program.trace_gate_last]
          rfl
        | add a =>
          obtain ⟨G', q', lift, wOut, hG', hlift, hAdd, _⟩ :=
            append_fold_binop q .add w0 a (fun i => φ (wires i))
          refine ⟨G', q', lift, wOut, by
            have := UnboundedArithOp.arity_add (K := K) a; simp; omega, hlift, ?_⟩
          rw [hAdd rfl hw0, Program.trace_gate_last]
          simp [hφ]
        | mul a =>
          obtain ⟨G', q', lift, wOut, hG', hlift, _, hMul⟩ :=
            append_fold_binop q .mul w1 a (fun i => φ (wires i))
          refine ⟨G', q', lift, wOut, by
            have := UnboundedArithOp.arity_mul (K := K) a; simp; omega, hlift, ?_⟩
          rw [hMul rfl hw1, Program.trace_gate_last]
          simp [hφ]
      obtain ⟨G', q', lift, wOut, hG', hlift, hwOut⟩ := hstep
      let φ' : Wire m (k + 1) → Wire m G' := fun w =>
        match w with
        | .input i => lift (φ (.input i))
        | .gate j =>
            if hjl : j = Fin.last k then wOut
            else lift (φ (.gate ⟨j.val, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt)
              (fun h => hjl (Fin.ext h))⟩))
      refine ⟨G', q', lift w0, lift w1, φ',
        by rw [hlift, hw0], by rw [hlift, hw1], fun w => ?_, ?_⟩
      · cases w with
        | input i => simp [φ', hlift, hφ]
        | gate j =>
          induction j using Fin.lastCases with
          | last => simpa [φ'] using hwOut
          | cast j' =>
            have hne : j'.castSucc ≠ Fin.last k := Fin.castSucc_ne_last j'
            simp only [φ', hne, ↓reduceDIte, hlift, hφ]
            have hcs : (p.gate line).trace (unboundedArithInterpWith C) X (Wire.gate j'.castSucc) =
                p.trace (unboundedArithInterpWith C) X (Wire.gate j') :=
              Program.trace_gate_castSucc p line (unboundedArithInterpWith C) X (Wire.gate j')
            rw [hcs]
            rfl
      · rw [Fin.sum_univ_castSucc]
        simp only [Program.lines_gate_castSucc, Program.lines_gate_last, Line.mapWires_op]
        omega
  obtain ⟨G, q, _, _, φ, _, _, hφ, hG⟩ := hprog c.program
  refine ⟨⟨q, fun _ => φ (c.outputs 0)⟩, ?_, hG⟩
  simpa [Circuit.polynomial, Circuit.eval, unboundedPolynomial_eq_eval] using hφ (c.outputs 0)

end UnboundedSimulation

/-! ### Theorem 6.4: `VP = VNP → VFPT = VW[t]` and `VFPT ≠ VW[1] → VP ≠ VNP` -/

section CollapseTheorem

variable {K : Type u} [CommRing K]

/-- Weight-tagging multiplier `∏_{j : Fin q} (T * Y_j + 1 - Y_j)` on `(p + 1) + q` variables,
where `T = X 0` and `Y_j = X ((p + 1) + j)`. -/
private noncomputable def weightTagPoly (p q : ℕ) : MvPolynomial (Fin ((p + 1) + q)) K :=
  ∏ j : Fin q,
    (X (Fin.castAdd q (0 : Fin (p + 1))) * X (Fin.natAdd (p + 1) j) +
      1 - X (Fin.natAdd (p + 1) j))

/-- Shift variables of `Fin (p + q)` into `Fin ((p + 1) + q)` by inserting `T` at index `0`. -/
private def shiftVarMap (p q : ℕ) : Fin (p + q) → Fin ((p + 1) + q) :=
  Fin.addCases (fun i => Fin.castAdd q i.succ) (fun j => Fin.natAdd (p + 1) j)

/-- Helper: substituting `e : Fin q → Bool` into `weightTagPoly p q` produces `X 0 ^ (weight e)`. -/
private theorem projection_weightTagPoly (p q : ℕ) (e : Fin q → Bool) :
    projection (booleanAssignment (n := p + 1) e) (weightTagPoly (K := K) p q) =
      X (0 : Fin (p + 1)) ^ (Finset.univ.filter fun j => e j = true).card := by
  unfold weightTagPoly
  rw [map_prod]
  have hterm : ∀ j : Fin q,
      projection (K := K) (booleanAssignment (n := p + 1) e)
        (X (Fin.castAdd q (0 : Fin (p + 1))) * X (Fin.natAdd (p + 1) j) +
          1 - X (Fin.natAdd (p + 1) j)) =
      if e j = true then X (0 : Fin (p + 1)) else 1 := fun j => by
    rw [map_sub, map_add, map_mul, map_one, projection_X, projection_X]
    simp only [booleanAssignment, Fin.append_left, Fin.append_right, Sum.elim_inl, Sum.elim_inr]
    cases hej : e j <;> simp
  rw [Finset.prod_congr rfl fun j _ => hterm j, Finset.prod_ite, Finset.prod_const_one, mul_one,
    Finset.prod_const]

/-- Helper: substituting `e : Fin q → Bool` into `rename (shiftVarMap p q) P` lifts
`projection (booleanAssignment e) P` into `Fin (p + 1)` via `Fin.succ`. -/
private theorem projection_rename_shiftVarMap {p q : ℕ} (e : Fin q → Bool)
    (P : MvPolynomial (Fin (p + q)) K) :
    projection (booleanAssignment (n := p + 1) e) (rename (shiftVarMap p q) P) =
      rename Fin.succ (projection (booleanAssignment (n := p) e) P) := by
  change ((projection (booleanAssignment e)).comp (rename (shiftVarMap p q))) P =
    ((rename Fin.succ).comp (projection (booleanAssignment e))) P
  congr 1
  apply algHom_ext
  intro idx
  induction idx using Fin.addCases with
  | left i =>
    simp [shiftVarMap, booleanAssignment]
  | right j =>
    cases e j <;> simp [shiftVarMap, booleanAssignment]

/-- Extracting the `[T^k]` coefficient from `booleanSum q (rename shiftVarMap P * weightTagPoly)`
recovers `weightKBooleanSum q k P` identically! -/
private theorem finSuccCoeff_booleanSum_weightTag {p q : ℕ} (k : ℕ)
    (P : MvPolynomial (Fin (p + q)) K) :
    finSuccCoeff k
      (booleanSum q (rename (shiftVarMap p q) P * weightTagPoly (K := K) p q)) =
      weightKBooleanSum q k P := by
  classical
  rw [booleanSum, finSuccCoeff, map_sum, ← Polynomial.lcoeff_apply, map_sum]
  have hterm : ∀ e : Fin q → Bool,
      Polynomial.lcoeff (MvPolynomial (Fin p) K) k
        ((MvPolynomial.finSuccEquiv K p)
          (projection (booleanAssignment e)
            (rename (shiftVarMap p q) P * weightTagPoly (K := K) p q))) =
      if (Finset.univ.filter fun j => e j = true).card = k then
        projection (booleanAssignment e) P
      else 0 := fun e => by
    rw [Polynomial.lcoeff_apply, map_mul, projection_rename_shiftVarMap, projection_weightTagPoly,
      map_mul, map_pow, finSuccEquiv_X_zero]
    have hC : MvPolynomial.finSuccEquiv K p (rename Fin.succ (projection (booleanAssignment e) P)) =
        Polynomial.C (projection (booleanAssignment e) P) := by
      change ((MvPolynomial.finSuccEquiv K p).toAlgHom.comp (rename Fin.succ))
          (projection (booleanAssignment e) P) =
        (Polynomial.CAlgHom (R := K) (A := MvPolynomial (Fin p) K))
          (projection (booleanAssignment e) P)
      congr 1
      apply algHom_ext
      intro i
      simp [finSuccEquiv_X_succ]
    rw [hC, Polynomial.coeff_C_mul_X_pow]
    split_ifs with h1 h2 <;> simp_all
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  rfl

/-- **Collapse Theorem (general `t`)**: over every commutative ring `K`, if `VNP K ⊆ VP K`
(in particular if `VP K = VNP K`), then `VFPT K = VW K t` for every `t : ℕ`. -/
theorem VFPT_eq_VW_of_VNP_subset_VP (hCollapse : VNP K ⊆ VP K) (t : ℕ) :
    VFPT K = VW K t := by
  classical
  refine Set.Subset.antisymm ?_ ?_
  · rw [VFPT_eq_VW_zero]
    induction t with
    | zero => exact Set.Subset.rfl
    | succ t ih => exact ih.trans (VW_subset_VW_succ t)
  · rintro f ⟨hfP, p, q, d, c, hp, hq, hcSize, hcDeg, hcDepth, hcWeft, hsubst⟩
    let G : PolynomialFamily K :=
      { vars := fun n => (p n + 1) + q n
        poly := fun n =>
          rename (shiftVarMap (p n) (q n)) (unboundedPolynomial (c n) 0) *
            weightTagPoly (K := K) (p n) (q n) }
    let F : PolynomialFamily K :=
      { vars := fun n => p n + 1
        poly := fun n => booleanSum (q n) (G.poly n) }
    have hG_VP : G ∈ VP K := by
      have hGvars : PolynomiallyBounded G.vars := by
        change PolynomiallyBounded (fun n => (p n + 1) + q n)
        exact (hp.add (PolynomiallyBounded.const 1)).add hq
      have hGdeg : PolynomiallyBounded (fun n => (G.poly n).totalDegree) := by
        have hpoly : PolynomiallyBounded
            (fun n => (unboundedPolynomial (c n) 0).totalDegree + 2 * q n) := by
          fun_prop
        refine hpoly.mono_of_le fun n => ?_
        dsimp only
        refine (totalDegree_mul _ _).trans ?_
        have h1 : (rename (shiftVarMap (p n) (q n)) (unboundedPolynomial (c n) 0)).totalDegree ≤
            (unboundedPolynomial (c n) 0).totalDegree := by
          have : rename (shiftVarMap (p n) (q n)) (unboundedPolynomial (c n) 0) =
              projection (fun i => Sum.inl (shiftVarMap (p n) (q n) i))
                (unboundedPolynomial (c n) 0) := by
            congr 1; apply algHom_ext; intro i; simp
          rw [this]
          exact totalDegree_projection_le _ _
        have h2 : (weightTagPoly (K := K) (p n) (q n)).totalDegree ≤ 2 * q n := by
          unfold weightTagPoly
          refine (totalDegree_finsetProd _ _).trans ?_
          calc ∑ j : Fin (q n), _
              ≤ ∑ _j : Fin (q n), 2 := Finset.sum_le_sum fun j _ => by
                rw [sub_eq_add_neg]
                refine (totalDegree_add _ _).trans (max_le ?_ ?_)
                · refine (totalDegree_add _ _).trans (max_le ?_ (by simp))
                  refine (totalDegree_mul _ _).trans ?_
                  have hx1 := totalDegree_X_le (R := K) (Fin.castAdd (q n) (0 : Fin (p n + 1)))
                  have hx2 := totalDegree_X_le (R := K) (Fin.natAdd (p n + 1) j)
                  omega
                · rw [show (-X (Fin.natAdd (p n + 1) j) :
                      MvPolynomial (Fin ((p n + 1) + q n)) K) =
                      C (-1 : K) * X (Fin.natAdd (p n + 1) j) by simp]
                  refine (totalDegree_mul _ _).trans ?_
                  have hx := totalDegree_X_le (R := K) (Fin.natAdd (p n + 1) j)
                  rw [totalDegree_C]
                  omega
            _ = q n * 2 := by simp
            _ = 2 * q n := mul_comm _ _
        omega
      have hGcw : ∀ n, ComputedWithin (G.poly n)
          ((5 * (unboundedSize (c n) + 2 + (p n + q n))) + (14 * q n + 1) + 1) := by
        intro n
        obtain ⟨dc, hdcPoly, hdcSize⟩ := exists_binary_circuit_of_unbounded (c n)
        have hbase : ComputedWithin (unboundedPolynomial (c n) 0)
            (unboundedSize (c n) + 2 + (p n + q n)) :=
          ⟨p n + q n, id, dc, by omega, by rw [rename_id, AlgHom.id_apply, hdcPoly]⟩
        have hren : ComputedWithin
            (rename (shiftVarMap (p n) (q n)) (unboundedPolynomial (c n) 0))
            (5 * (unboundedSize (c n) + 2 + (p n + q n))) := by
          have hpr : IsProjection
              (rename (shiftVarMap (p n) (q n)) (unboundedPolynomial (c n) 0))
              (unboundedPolynomial (c n) 0) := by
            refine ⟨fun i => Sum.inl (shiftVarMap (p n) (q n) i), ?_⟩
            change (projection _) _ = (rename _) _
            congr 1; apply algHom_ext; intro i; simp
          exact hbase.of_isAffineProjection hpr.isAffineProjection
        have htag : ComputedWithin (weightTagPoly (K := K) (p n) (q n)) (14 * q n + 1) := by
          unfold weightTagPoly
          have hfac : ∀ j ∈ (Finset.univ : Finset (Fin (q n))),
              ComputedWithin
                (X (Fin.castAdd (q n) (0 : Fin (p n + 1))) * X (Fin.natAdd (p n + 1) j) +
                  1 - X (Fin.natAdd (p n + 1) j) :
                    MvPolynomial (Fin ((p n + 1) + q n)) K) 13 := by
            intro j _
            have hmul : ComputedWithin
                (X (Fin.castAdd (q n) (0 : Fin (p n + 1))) * X (Fin.natAdd (p n + 1) j) :
                  MvPolynomial (Fin ((p n + 1) + q n)) K) 3 :=
              (computedWithin_X _).mul (computedWithin_X _)
            have hadd1 : ComputedWithin
                (X (Fin.castAdd (q n) (0 : Fin (p n + 1))) * X (Fin.natAdd (p n + 1) j) + 1 :
                  MvPolynomial (Fin ((p n + 1) + q n)) K) 5 := by
              rw [← map_one (C : K →+* MvPolynomial (Fin ((p n + 1) + q n)) K)]
              exact hmul.add (computedWithin_C 1)
            have hneg : ComputedWithin
                (-X (Fin.natAdd (p n + 1) j) : MvPolynomial (Fin ((p n + 1) + q n)) K) 3 := by
              rw [show (-X (Fin.natAdd (p n + 1) j) : MvPolynomial (Fin ((p n + 1) + q n)) K) =
                  C (-1 : K) * X (Fin.natAdd (p n + 1) j) by simp]
              exact (computedWithin_C (-1)).mul (computedWithin_X _)
            rw [sub_eq_add_neg]
            exact (hadd1.add hneg).mono (by omega)
          refine (ComputedWithin.prod Finset.univ hfac).mono ?_
          simp only [Finset.card_univ, Fintype.card_fin]
          omega
        exact hren.mul htag
      have hGcirc : ∀ n, ∃ circ : Circuit (arithSignature K) (G.vars n) 1,
          circ.polynomial 0 = G.poly n ∧
          circ.size ≤
            5 * (unboundedSize (c n) + 2 + (p n + q n)) + (14 * q n + 1) + 1 + G.vars n := by
        intro n
        obtain ⟨k, φ, ck, hk, hpoly⟩ := hGcw n
        refine ⟨ck.comp (Circuit.wiring _ φ), ?_, ?_⟩
        · rw [Circuit.polynomial, Circuit.eval_comp]
          have heq : (ck.eval (arithInterpretationWith K C)
              ((Circuit.wiring (arithSignature K) φ).eval (arithInterpretationWith K C) X)) 0 =
              rename φ (ck.polynomial 0) := by
            rw [rename_eq_aeval, Circuit.aeval_polynomial_mvPolynomial]
            congr 1
          rw [heq, hpoly]
        · rw [Circuit.size_comp, Circuit.size_wiring]
          omega
      choose cG hcGPoly hcGSize using hGcirc
      refine ⟨⟨hGvars, hGdeg⟩, cG, ?_, hcGPoly⟩
      have hpoly : PolynomiallyBounded
          (fun n => 5 * (unboundedSize (c n) + 2 + (p n + q n)) + (14 * q n + 1) + 1 +
            ((p n + 1) + q n)) := by
        fun_prop
      exact hpoly.mono_of_le hcGSize
    have hF_VNP : F ∈ VNP K := ⟨q, G.poly, hG_VP, fun _ => rfl⟩
    have hF_VP : F ∈ VP K := hCollapse hF_VNP
    obtain ⟨_, cF, hcFSize, hcFPoly⟩ := hF_VP
    let gFam : ParamPolynomialFamily K :=
      weightKSumFamily p q fun n => unboundedPolynomial (c n) 0
    have hgP : gFam.IsParamPFamily := by
      refine ⟨hp, fun m => (Finset.range (m + 1)).sup
          (fun n => (unboundedPolynomial (c n) 0).totalDegree), ?_, fun n k => ?_⟩
      · obtain ⟨C₀, D₀, hCD⟩ := polynomiallyBounded_iff_le.1 hcDeg
        refine PolynomiallyBounded.of_forall_le C₀ D₀ fun m => Finset.sup_le fun i hi => ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact (hCD i).trans (Nat.mul_le_mul_left C₀ (Nat.pow_le_pow_left (by omega) D₀))
      · refine (totalDegree_finsetSum_le fun e _ => totalDegree_projection_le _ _).trans ?_
        exact Finset.le_sup (f := fun i => (unboundedPolynomial (c i) 0).totalDegree)
          (Finset.mem_range.mpr (by omega))
    have hgCirc : ∀ n k, ∃ circ : Circuit (arithSignature K) (p n) 1,
        circ.polynomial 0 = gFam.poly n k ∧
        circ.size ≤ (cF n).size * (2 * (q n + 1) ^ 2 + 1) + 2 := by
      intro n k
      by_cases hk : k ≤ q n
      · obtain ⟨c', hc'Poly, hc'Size⟩ :=
          exists_circuit_finSuccCoeff (m := p n) (cF n) (q n) k hk
        refine ⟨c', ?_, hc'Size⟩
        rw [hc'Poly, hcFPoly n]
        exact finSuccCoeff_booleanSum_weightTag k (unboundedPolynomial (c n) 0)
      · refine ⟨Circuit.oneGate (.const 0) Fin.elim0, ?_, by simp⟩
        simp only [Circuit.polynomial, Circuit.eval_oneGate, arithInterpretationWith, map_zero,
          gFam, weightKSumFamily_poly]
        symm
        rw [weightKBooleanSum_eq_sum]
        refine Finset.sum_eq_zero fun e he => ?_
        rw [mem_weightKVectors_iff] at he
        have hle : (Finset.univ.filter fun j : Fin (q n) => e j = true).card ≤ q n := by
          simpa using (Finset.univ.filter fun j : Fin (q n) => e j = true).card_le_univ
        omega
    choose cg hcgPoly hcgSize using hgCirc
    have hgVFPT : gFam ∈ VFPT K := by
      refine ⟨hgP, cg, ?_, hcgPoly⟩
      have hpoly : PolynomiallyBounded
          (fun n => (cF n).size * (2 * (q n + 1) ^ 2 + 1) + 2) := by
        fun_prop
      exact (FptBounded.of_poly hpoly).mono_of_le hcgSize
    exact VFPT.of_isFptSubstitution hgVFPT hfP hsubst

/-- **Theorem 6.4**: If `VFPT ≠ VW[1]`, then `VP ≠ VNP`. -/
theorem VP_ne_VNP_of_VFPT_ne_VW_one (h : VFPT K ≠ VW K 1) : VP K ≠ VNP K := by
  intro hEq
  exact h (VFPT_eq_VW_of_VNP_subset_VP (hEq ▸ Set.Subset.rfl) 1)

/-- Generalization of **Theorem 6.4**: for any level `t`, if `VFPT ≠ VW[t]`, then `VP ≠ VNP`. -/
theorem VP_ne_VNP_of_VFPT_ne_VW {t : ℕ} (h : VFPT K ≠ VW K t) : VP K ≠ VNP K := by
  intro hEq
  exact h (VFPT_eq_VW_of_VNP_subset_VP (hEq ▸ Set.Subset.rfl) t)

end CollapseTheorem

end Papers.lipics_ipec_2019_3

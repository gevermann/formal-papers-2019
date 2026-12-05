module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Craig Gidney, Austin G. Fowler, "Flexible
   layout of surface code computations using AutoCCZ states", arXiv:1905.08916,
   https://arxiv.org/abs/1905.08916. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1905_08916.Defs
public import Papers.arxiv_1905_08916.CCZFactory
public import Papers.arxiv_1905_08916.CuccaroAdder
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Clifford-Limited QROM Table Lookups, Multi-CNOT Fusion, and `R _ L _ L _ R` Double-Access Layout

Formalizes Section 6 (`sec:lookup`, `fig:lookup-layout`, `main.tex:520-582`) of Craig Gidney and
Austin G. Fowler, *"Flexible layout of surface code computations using AutoCCZ states"*
(`arXiv:1905.08916`).

## Main definitions

* `Papers.arxiv_1905_08916.multiControlCNOTCircuit`, `parityOfControls`: a sequence of
  single-control CNOTs sharing a common target wire and their combined Boolean control parity
  (`main.tex:534-535`).
* `Papers.arxiv_1905_08916.multiTargetCNOTCircuit`, `qromLookupGate`: multi-target CNOT
  fan-out and the unitary QROM lookup operator `|a, out⟩ ↦ |a, out ⊕ T a⟩` (`main.tex:524-527`).
* `Papers.arxiv_1905_08916.singleSidedCNOTRate`, `doubleSidedCNOTRate`: surface-code CNOT
  throughput bounds (`main.tex:529-542`).
* `Papers.arxiv_1905_08916.LookupRowKind`, `lookupTile`, `tiledLookupRow`: the tiled
  `R _ L _ L _ R` row-interleaving floor plan (`fig:lookup-layout`, `main.tex:547-550`).

## Main results

* `Papers.arxiv_1905_08916.eval_multiControlCNOT_ket`,
  `Papers.arxiv_1905_08916.multiControlCNOT_eq_hadamard_pauliZProduct_hadamard`: multiple
  single-control CNOTs targeting the same qubit fuse into a single generalized CNOT controlled by
  the Pauli-`Z` product of all individual controls (`main.tex:534-535`).
* `Papers.arxiv_1905_08916.eval_multiTargetCNOT_ket`, `qromLookupGate_eval_ket`: exact
  semantics of multi-target CNOTs and QROM table lookup.
* `Papers.arxiv_1905_08916.paper_singleSidedCNOTRate`, `paper_doubleSidedCNOTRate`,
  `paper_lookup_still_clifford_limited`: at `d = 27`, `tCycle = 1 μs`, `tReact = 10 μs`,
  double-sided access doubles the CNOT rate from `≈ 37 kHz` (`1000/27 kHz`) to `≈ 74 kHz`
  (`2000/27 kHz`), remaining strictly below the `100 kHz` reaction limit (`main.tex:532, 540`).
* `Papers.arxiv_1905_08916.tiledLookup_every_L_has_two_disjoint_access_sides`: in the
  `R _ L _ L _ R` tiling of arbitrary size `7 * N`, every lookup output row `L` is adjacent to
  both an inner access row and an outer access row, with disjoint inner/outer access sets
  (`main.tex:547-550`).
-/

public section

namespace Papers.arxiv_1905_08916

open Cslib.Quantum Finset

/-! ### Multi-CNOT Fusion into a Pauli-Product Controlled NOT (`main.tex:534-535`) -/

/-- Boolean parity `⨁ c ∈ cs, x c` of a list of control wires. -/
def parityOfControls {n : ℕ} (cs : List (Fin n)) (x : Fin n → Bool) : Bool :=
  cs.foldl (fun acc c ↦ acc ^^ x c) false

private theorem foldl_parity_init {n : ℕ} (cs : List (Fin n)) (x : Fin n → Bool) (init : Bool) :
    cs.foldl (fun acc c ↦ acc ^^ x c) init = (init ^^ parityOfControls cs x) := by
  unfold parityOfControls
  induction cs generalizing init with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (init ^^ x c), ih (x c), Bool.xor_assoc]

/-- Sequence of single-control single-target CNOT gates all targeting the same qubit `t`
(`main.tex:535`). -/
noncomputable def multiControlCNOTCircuit {n : ℕ} (t : Fin n) :
    (cs : List (Fin n)) → (∀ c ∈ cs, c ≠ t) → Circuit n
  | [], _ => []
  | c :: cs, h =>
    placedGate2 Gate.cnot c t (h c (List.mem_cons_self ..)) ::
      multiControlCNOTCircuit t cs (fun c' hc' ↦ h c' (List.mem_cons_of_mem c hc'))

/-- **Multi-CNOT fusion on computational basis states (`main.tex:535`)**: executing any sequence
of single-control CNOTs targeting qubit `t` evaluates to a single generalized CNOT controlled by
the parity `parityOfControls cs x` of all control qubits. -/
theorem eval_multiControlCNOT_ket {n : ℕ} (t : Fin n) (cs : List (Fin n)) (h : ∀ c ∈ cs, c ≠ t)
    (x : Fin n → Bool) :
    Circuit.eval (multiControlCNOTCircuit t cs h) (ket x) =
      ket (Function.update x t (x t ^^ parityOfControls cs x)) := by
  induction cs generalizing x with
  | nil =>
    simp [multiControlCNOTCircuit, parityOfControls]
  | cons c cs ih =>
    have hct : c ≠ t := h c (List.mem_cons_self ..)
    have htail : ∀ c' ∈ cs, c' ≠ t := fun c' hc' ↦ h c' (List.mem_cons_of_mem c hc')
    rw [multiControlCNOTCircuit, Circuit.eval_cons, eval_placedCNOT_ket, ih htail]
    congr 1
    have hpar_upd : parityOfControls cs (Function.update x t (x t ^^ x c)) =
        parityOfControls cs x := by
      unfold parityOfControls
      suffices ∀ (l : List (Fin n)) (hl : ∀ c' ∈ l, c' ≠ t) (init : Bool),
          l.foldl (fun acc j ↦ acc ^^ Function.update x t (x t ^^ x c) j) init =
            l.foldl (fun acc j ↦ acc ^^ x j) init from this cs htail false
      intro l hl init
      induction l generalizing init with
      | nil => rfl
      | cons a l ihl =>
        have hat : a ≠ t := hl a (List.mem_cons_self ..)
        simp only [List.foldl_cons, Function.update_of_ne hat]
        exact ihl (fun b hb ↦ hl b (List.mem_cons_of_mem a hb)) _
    rw [hpar_upd]
    funext j
    by_cases hj : j = t
    · rcases hj with rfl
      simp only [Function.update_self, parityOfControls, List.foldl_cons, Bool.false_xor]
      rw [Bool.xor_assoc]
      exact congrArg (x j ^^ ·) (foldl_parity_init cs x (x c)).symm
    · simp [hj]

/-- General state-vector action of `multiControlCNOTCircuit t cs h`. -/
theorem eval_multiControlCNOT_apply {n : ℕ} (t : Fin n) (cs : List (Fin n)) (h : ∀ c ∈ cs, c ≠ t)
    (ψ : Qubits n) (y : Fin n → Bool) :
    (Circuit.eval (multiControlCNOTCircuit t cs h) ψ).ofLp y =
      ψ.ofLp (Function.update y t (y t ^^ parityOfControls cs y)) := by
  have hpar_upd (x : Fin n → Bool) (b : Bool) :
      parityOfControls cs (Function.update x t b) = parityOfControls cs x := by
    unfold parityOfControls
    suffices ∀ (l : List (Fin n)) (hl : ∀ c' ∈ l, c' ≠ t) (init : Bool),
        l.foldl (fun acc j ↦ acc ^^ Function.update x t b j) init =
          l.foldl (fun acc j ↦ acc ^^ x j) init from this cs h false
    intro l hl init
    induction l generalizing init with
    | nil => rfl
    | cons a l ihl =>
      have hat : a ≠ t := hl a (List.mem_cons_self ..)
      simp only [List.foldl_cons, Function.update_of_ne hat]
      exact ihl (fun b' hb' ↦ hl b' (List.mem_cons_of_mem a hb')) _
  rw [← sum_smul_ket ψ, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  have hterm (x : Fin n → Bool) :
      (Circuit.eval (multiControlCNOTCircuit t cs h) (ψ.ofLp x • ket x)).ofLp y =
        if x = Function.update y t (y t ^^ parityOfControls cs y) then ψ.ofLp x else 0 := by
    rw [map_smul, eval_multiControlCNOT_ket, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      ket_apply]
    have hiff : y = Function.update x t (x t ^^ parityOfControls cs x) ↔
        x = Function.update y t (y t ^^ parityOfControls cs y) := by
      constructor
      · intro hy
        rw [hy]
        funext j
        by_cases hj : j = t
        · subst hj
          simp [hpar_upd]
        · simp [hj]
      · intro hx
        rw [hx]
        funext j
        by_cases hj : j = t
        · subst hj
          simp [hpar_upd]
        · simp [hj]
    rw [if_congr hiff rfl rfl]
    split_ifs <;> simp
  simp_rw [hterm]
  simp

/-- **Pauli-product controlled-NOT conjugacy (`main.tex:535`)**: conjugating the target qubit `t`
by Hadamard turns `multiControlCNOTCircuit t cs h` into the diagonal gate
`diagPhaseGate (fun x ↦ parityOfControls cs x && x t)`, whose phase is controlled by the
Pauli-`Z` product `⨂ c ∈ cs, Z_c`. -/
theorem multiControlCNOT_eq_hadamard_pauliZProduct_hadamard {n : ℕ} (t : Fin n)
    (cs : List (Fin n)) (h : ∀ c ∈ cs, c ≠ t) (ψ : Qubits n) :
    (placedGate1 Gate.hadamard t).eval
        (unitaryEquiv (diagPhaseGate (fun x ↦ parityOfControls cs x && x t))
          ((placedGate1 Gate.hadamard t).eval ψ)) =
      Circuit.eval (multiControlCNOTCircuit t cs h) ψ := by
  have hs2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hpar_upd (y : Fin n → Bool) (b : Bool) :
      parityOfControls cs (Function.update y t b) = parityOfControls cs y := by
    unfold parityOfControls
    suffices ∀ (l : List (Fin n)) (hl : ∀ c' ∈ l, c' ≠ t) (init : Bool),
        l.foldl (fun acc j ↦ acc ^^ Function.update y t b j) init =
          l.foldl (fun acc j ↦ acc ^^ y j) init from this cs h false
    intro l hl init
    induction l generalizing init with
    | nil => rfl
    | cons a l ihl =>
      have hat : a ≠ t := hl a (List.mem_cons_self ..)
      simp only [List.foldl_cons, Function.update_of_ne hat]
      exact ihl (fun b' hb' ↦ hl b' (List.mem_cons_of_mem a hb')) _
  ext y
  rw [eval_placedHadamard_apply, unitaryEquiv_diagPhaseGate_apply,
    unitaryEquiv_diagPhaseGate_apply, eval_placedHadamard_apply, eval_placedHadamard_apply,
    eval_multiControlCNOT_apply]
  have hff : Function.update (Function.update y t false) t false = Function.update y t false := by
    funext j; by_cases hj : j = t <;> simp [hj]
  have hft : Function.update (Function.update y t false) t true = Function.update y t true := by
    funext j; by_cases hj : j = t <;> simp [hj]
  have htf : Function.update (Function.update y t true) t false = Function.update y t false := by
    funext j; by_cases hj : j = t <;> simp [hj]
  have htt : Function.update (Function.update y t true) t true = Function.update y t true := by
    funext j; by_cases hj : j = t <;> simp [hj]
  have hself : Function.update y t (y t) = y := Function.update_eq_self t y
  rw [hpar_upd y false, hpar_upd y true, Function.update_self, Function.update_self,
    hff, hft, htf, htt]
  cases hp : parityOfControls cs y <;> cases hyt : y t <;>
    simp only [Bool.and_false, Bool.and_true, Bool.xor_false, Bool.xor_true, Bool.not_false,
      Bool.not_true, phaseSign_false, phaseSign_true, one_mul, neg_one_mul]
  all_goals
    rw [hyt] at hself
    rw [hself]
    ring_nf
    rw [hs2]
    ring

/-! ### Multi-Target CNOT Fan-Out and QROM Table Lookup (`main.tex:524-527, 536`) -/

/-- A single-control multi-target CNOT fanning out from control qubit `c` to every target in `ts`
(`main.tex:526`). -/
noncomputable def multiTargetCNOTCircuit {n : ℕ} (c : Fin n) :
    (ts : List (Fin n)) → (∀ t ∈ ts, c ≠ t) → Circuit n
  | [], _ => []
  | t :: ts, h =>
    placedGate2 Gate.cnot c t (h t (List.mem_cons_self ..)) ::
      multiTargetCNOTCircuit c ts (fun t' ht' ↦ h t' (List.mem_cons_of_mem t ht'))

/-- Exact computational-basis action of a multi-target CNOT on distinct target wires `ts`: flips
each `t ∈ ts` iff `x c = true` and leaves all other wires unchanged. -/
theorem eval_multiTargetCNOT_ket {n : ℕ} (c : Fin n) (ts : List (Fin n))
    (h : ∀ t ∈ ts, c ≠ t) (hnodup : ts.Nodup) (x : Fin n → Bool) :
    Circuit.eval (multiTargetCNOTCircuit c ts h) (ket x) =
      ket (fun j ↦ if j ∈ ts then (x j ^^ x c) else x j) := by
  induction ts generalizing x with
  | nil =>
    simp [multiTargetCNOTCircuit]
  | cons t ts ih =>
    have hct : c ≠ t := h t (List.mem_cons_self ..)
    have htail : ∀ t' ∈ ts, c ≠ t' := fun t' ht' ↦ h t' (List.mem_cons_of_mem t ht')
    rw [List.nodup_cons] at hnodup
    obtain ⟨ht_notmem, hnodup_ts⟩ := hnodup
    rw [multiTargetCNOTCircuit, Circuit.eval_cons, eval_placedCNOT_ket, ih htail hnodup_ts]
    congr 1
    funext j
    by_cases hjt : j = t
    · subst hjt
      simp [ht_notmem]
    · simp only [List.mem_cons, hjt, false_or, Function.update_of_ne hjt,
        Function.update_of_ne hct]

/-- The unitary QROM table-lookup operator on `k + m` qubits for any classical table
`T : (Fin k → Bool) → (Fin m → Bool)`: maps `|a, out⟩ ↦ |a, out ⊕ T a⟩` (`main.tex:524-527`). -/
noncomputable def qromLookupGate {k m : ℕ} (T : (Fin k → Bool) → (Fin m → Bool)) : Gate (k + m) :=
  Gate.ofInvolutive
    (fun x i ↦
      if hi : i.val < k then x i
      else x i ^^ T (fun a ↦ x ⟨a.val, by omega⟩) ⟨i.val - k, by omega⟩)
    (by
      intro x
      funext i
      by_cases hi : i.val < k
      · simp [hi]
      · simp only [hi, ↓reduceDIte]
        have haddr : (fun a : Fin k ↦
            if h : a.val < k then x ⟨a.val, by omega⟩
            else x ⟨a.val, by omega⟩ ^^
              T (fun b ↦ x ⟨b.val, by omega⟩) ⟨a.val - k, by omega⟩) =
            (fun a : Fin k ↦ x ⟨a.val, by omega⟩) := by
          funext a
          simp [a.isLt]
        rw [haddr]
        simp)

/-- Computational-basis action of `qromLookupGate T`: preserves the `k`-bit address register and
XORs `T(addr)` into the `m`-bit output register. -/
theorem qromLookupGate_eval_ket {k m : ℕ} (T : (Fin k → Bool) → (Fin m → Bool))
    (x : Fin (k + m) → Bool) :
    unitaryEquiv (qromLookupGate T) (ket x) =
      ket (fun i ↦
        if hi : i.val < k then x i
        else x i ^^ T (fun a ↦ x ⟨a.val, by omega⟩) ⟨i.val - k, by omega⟩) := by
  ext y
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single x (fun z _ hz ↦ by simp [ket_apply, hz]) (by simp)]
  simp only [ket_apply, ↓reduceIte, mul_one]
  dsimp only [qromLookupGate, Gate.ofInvolutive]
  rw [Gate.ofPerm_apply]
  rfl

/-- **Non-uniform control obstruction in QROM (`main.tex:536`)**: when two output bits `j₁, j₂`
of a lookup table `T` have distinct address-support sets (`∃ a, T a j₁ ≠ T a j₂`), no single
shared control predicate `p : (Fin k → Bool) → Bool` can simultaneously drive both output bits. -/
theorem qrom_nonuniform_control_obstruction {k m : ℕ}
    (T : (Fin k → Bool) → (Fin m → Bool)) {j₁ j₂ : Fin m}
    (hdiff : ∃ a : Fin k → Bool, T a j₁ ≠ T a j₂) :
    ¬ ∃ p : (Fin k → Bool) → Bool, ∀ a, T a j₁ = p a ∧ T a j₂ = p a := by
  rintro ⟨p, hp⟩
  obtain ⟨a, ha⟩ := hdiff
  obtain ⟨h1, h2⟩ := hp a
  exact ha (h1.trans h2.symm)

/-! ### Single-Sided vs. Double-Sided CNOT Access Rates (`main.tex:529-542`) -/

/-- Maximum CNOT rate `(d * tCycle)⁻¹` for a logical qubit with single-sided access
(`main.tex:530-532`). -/
noncomputable def singleSidedCNOTRate (d : ℕ) (tCycle : ℝ) : ℝ :=
  ((d : ℝ) * tCycle)⁻¹

/-- Maximum CNOT rate `2 * (d * tCycle)⁻¹` achieved by alternating multi-target CNOTs across two
accessible sides of every lookup qubit (`main.tex:538-540`). -/
noncomputable def doubleSidedCNOTRate (d : ℕ) (tCycle : ℝ) : ℝ :=
  2 * singleSidedCNOTRate d tCycle

/-- Two-sided access strictly doubles the achievable CNOT rate for all `d > 0`, `tCycle > 0`
(`main.tex:540`). -/
theorem doubleSidedCNOTRate_gt_single {d : ℕ} {tCycle : ℝ} (hd : 0 < d) (htc : 0 < tCycle) :
    singleSidedCNOTRate d tCycle < doubleSidedCNOTRate d tCycle := by
  have hpos : 0 < singleSidedCNOTRate d tCycle := by
    unfold singleSidedCNOTRate
    positivity
  unfold doubleSidedCNOTRate
  linarith

/-- At `d = 27`, `tCycle = 1 μs`, single-sided CNOT access yields `1000000 / 27` Hz (`≈ 37 kHz`,
`main.tex:532`). -/
theorem paper_singleSidedCNOTRate :
    singleSidedCNOTRate 27 paperCycleTime = 1000000 / 27 ∧
      37037 < singleSidedCNOTRate 27 paperCycleTime ∧
      singleSidedCNOTRate 27 paperCycleTime < 37038 := by
  have heq : singleSidedCNOTRate 27 paperCycleTime = 1000000 / 27 := by
    rw [singleSidedCNOTRate, paperCycleTime_eq]
    norm_num
  rw [heq]
  exact ⟨rfl, by norm_num, by norm_num⟩

/-- At `d = 27`, `tCycle = 1 μs`, double-sided CNOT access yields `2000000 / 27` Hz (`≈ 74 kHz`,
`main.tex:540`). -/
theorem paper_doubleSidedCNOTRate :
    doubleSidedCNOTRate 27 paperCycleTime = 2000000 / 27 ∧
      74074 < doubleSidedCNOTRate 27 paperCycleTime ∧
      doubleSidedCNOTRate 27 paperCycleTime < 74075 := by
  have heq : doubleSidedCNOTRate 27 paperCycleTime = 2000000 / 27 := by
    rw [doubleSidedCNOTRate, singleSidedCNOTRate, paperCycleTime_eq]
    norm_num
  rw [heq]
  exact ⟨rfl, by norm_num, by norm_num⟩

/-- Even with double-sided access (`≈ 74 kHz`), the table lookup remains strictly below the
`100 kHz` reaction-limited rate (`main.tex:115, 540`). -/
theorem paper_lookup_still_clifford_limited :
    doubleSidedCNOTRate 27 paperCycleTime < reactionRate paperReactionTime := by
  rw [paper_doubleSidedCNOTRate.1, paper_reactionRate_eq]
  norm_num

/-! ### Tiled `R _ L _ L _ R` Row-Interleaving Floor Plan (`fig:lookup-layout`, `main.tex:547`) -/

/-- Row roles in the tiled double-access lookup layout `R _ L _ L _ R` (`main.tex:547-550`). -/
inductive LookupRowKind
  /-- `R`: existing data register row not involved in the lookup. -/
  | existingData
  /-- `L`: lookup output register row targeted by multi-target CNOTs. -/
  | lookupData
  /-- `_` (inner): shared empty access row between adjacent `L` rows. -/
  | innerAccess
  /-- `_` (outer): empty access row separating `R` and `L` rows. -/
  | outerAccess
  deriving DecidableEq

/-- One 7-row tile of the `R _ L _ L _ R` interleaving pattern (`main.tex:547`). -/
def lookupTile (i : Fin 7) : LookupRowKind :=
  match i.val with
  | 0 => .existingData
  | 1 => .outerAccess
  | 2 => .lookupData
  | 3 => .innerAccess
  | 4 => .lookupData
  | 5 => .outerAccess
  | _ => .existingData

/-- Periodic repetition of `N` copies of the `R _ L _ L _ R` tile across `7 * N` rows. -/
def tiledLookupRow (N : ℕ) (r : Fin (7 * N)) : LookupRowKind :=
  lookupTile ⟨r.val % 7, Nat.mod_lt _ (by decide)⟩

/-- Adjacency of two rows in a `7 * N`-row 2D floor plan. -/
def AdjacentRows {M : ℕ} (r s : Fin M) : Prop :=
  r.val + 1 = s.val ∨ s.val + 1 = r.val

/-- **Two-sided disjoint accessibility of the `R _ L _ L _ R` tiling (`fig:lookup-layout`,
`main.tex:547-550`)**: in an `N`-tile layout, every lookup output row `L` is adjacent to BOTH an
inner access row and an outer access row, and the inner and outer access row sets are strictly
disjoint (enabling alternating simultaneous multi-target CNOTs from both sides). -/
theorem tiledLookup_every_L_has_two_disjoint_access_sides (N : ℕ) :
    (∀ r : Fin (7 * N), tiledLookupRow N r = .lookupData →
      (∃ s : Fin (7 * N), AdjacentRows r s ∧ tiledLookupRow N s = .innerAccess) ∧
      (∃ s : Fin (7 * N), AdjacentRows r s ∧ tiledLookupRow N s = .outerAccess)) ∧
    (∀ s : Fin (7 * N), ¬ (tiledLookupRow N s = .innerAccess ∧
      tiledLookupRow N s = .outerAccess)) := by
  constructor
  · intro r hr
    have hmod : r.val % 7 = 2 ∨ r.val % 7 = 4 := by
      dsimp only [tiledLookupRow, lookupTile] at hr
      have hlt : r.val % 7 < 7 := Nat.mod_lt r.val (by decide)
      interval_cases hm : r.val % 7 <;> simp_all
    rcases hmod with h2 | h4
    · have hlt_next : r.val + 1 < 7 * N := by omega
      have hpos : 0 < r.val := by omega
      refine ⟨⟨⟨r.val + 1, hlt_next⟩, Or.inl rfl, ?_⟩,
              ⟨⟨r.val - 1, by omega⟩, Or.inr (by dsimp; omega), ?_⟩⟩
      · dsimp only [tiledLookupRow, lookupTile]
        have : (r.val + 1) % 7 = 3 := by omega
        simp [this]
      · dsimp only [tiledLookupRow, lookupTile]
        have : (r.val - 1) % 7 = 1 := by omega
        simp [this]
    · have hlt_next : r.val + 1 < 7 * N := by omega
      have hpos : 0 < r.val := by omega
      refine ⟨⟨⟨r.val - 1, by omega⟩, Or.inr (by dsimp; omega), ?_⟩,
              ⟨⟨r.val + 1, hlt_next⟩, Or.inl rfl, ?_⟩⟩
      · dsimp only [tiledLookupRow, lookupTile]
        have : (r.val - 1) % 7 = 3 := by omega
        simp [this]
      · dsimp only [tiledLookupRow, lookupTile]
        have : (r.val + 1) % 7 = 5 := by omega
        simp [this]
  · intro s ⟨h1, h2⟩
    rw [h1] at h2
    exact LookupRowKind.noConfusion h2

/-- Row counts in a single `R _ L _ L _ R` tile: `2` lookup rows (`L`), `2` existing rows (`R`),
`1` inner access row, and `2` outer access rows (`main.tex:547-548`). -/
theorem lookupTile_row_counts :
    (Finset.univ.filter fun i : Fin 7 ↦ lookupTile i = .lookupData).card = 2 ∧
    (Finset.univ.filter fun i : Fin 7 ↦ lookupTile i = .existingData).card = 2 ∧
    (Finset.univ.filter fun i : Fin 7 ↦ lookupTile i = .innerAccess).card = 1 ∧
    (Finset.univ.filter fun i : Fin 7 ↦ lookupTile i = .outerAccess).card = 2 := by
  decide

end Papers.arxiv_1905_08916

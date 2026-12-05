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

public import Papers.lipics_stacs_2019_20.TuringSimulationHalving
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proof of Theorem 2 and Corollary 12

Completes the unified 2-tag Turing machine simulator proof from `TuringSimulation.lean`:
* Halving, doubling, commit, and `SendA`/`SendB` state-transfer `DetPath`s
* Single TM step forward simulation and backward soundness (`tm_sim_iff_halts`)
* **Theorem 2** (`theorem2_deterministic_simulation`): deterministic 2-tag simulation of any
  `BinaryDTM` in `O((n + t)^2 log(n + t))` (and `O(t^2 log t)` for `t ≥ n`) steps
* **Corollary 12** (`corollary12_nondeterministic_longevity_guard`): combined decoder + simulator
  2-tag system (`combinedTagSystem M`) for any `BinaryNTM` with longevity guard `l`.
-/

public section

namespace Papers.lipics_stacs_2019_20

private theorem dispatch_detPath (M : BinaryNTM) (side : Bool) (qn : Fin M.numStates) (w : Bool)
    (R L : List Bool) (N : ℕ) :
    let postChoice :=
      R.map (fun b => some (.Cell b)) ++ [some .SepR] ++ List.replicate N (some .a) ++
      [some .SepL] ++ L.map (fun b => some (.Cell b)) ++
      [some (if side then .GoL1 qn else .GoR1 qn), some (.NewCell1 side w), none]
    let R' := if side then R else R ++ [false]
    let L' := if side then false :: L else L
    ∃ s ≤ 3 * (R.length + L.length + N + 6),
      DetPath (tmTagSystem M) s
        (encodeTokens postChoice)
        (tailIf side (encodeTokens (halveToks side qn w side
          (R'.map fun b => (true, b)) (L'.map fun b => (true, b)) (List.replicate N true)))) := by
  dsimp only
  let r0 := tmR0 M.hpos
  let r1 := tmR1 M.hpos
  -- First rotate the R, SepR, a^N, SepL, L idle tokens to the back (exact R.length+L.length+N+2
  -- steps)
  let body : List (PairedToken (TMSym M.numStates)) :=
    R.map (fun b => some (.Cell b)) ++ [some .SepR] ++ List.replicate N (some .a) ++
    [some .SepL] ++ L.map (fun b => some (.Cell b))
  let hdr : List (PairedToken (TMSym M.numStates)) :=
    [some (if side then .GoL1 qn else .GoR1 qn), some (.NewCell1 side w), none]
  have hrot := detPath_rotate_idle (T := tmTagSystem M) body hdr (by
    intro tok htok
    simp only [body, List.mem_append, List.mem_map, List.mem_singleton, List.mem_replicate] at htok
    rcases htok with ((((⟨b, _, rfl⟩ | rfl) | ⟨_, rfl⟩) | rfl) | ⟨b, _, rfl⟩)
    · exact ⟨.Cell b, rfl, rfl⟩
    · exact ⟨.SepR, rfl, rfl⟩
    · exact ⟨.a, rfl, rfl⟩
    · exact ⟨.SepL, rfl, rfl⟩
    · exact ⟨.Cell b, rfl, rfl⟩)
  -- Round 1: hdr ++ body (p = false) -> [Go2, (none if R), NewCell2] ++ bodyW (p = true)
  let tW : List (PairedToken (TMSym M.numStates)) :=
    (if side then [some (.GoL2 qn), some (.NewCell2 true w)]
     else [some (.GoR2 qn), none, some (.NewCell2 false w)]) ++
    R.map (fun b => some (.CellW b)) ++ [some .SepRW] ++ List.replicate N (some .aW) ++
    [some .SepLW] ++ L.map (fun b => some (.CellW b))
  have hrep_round : ∀ (p : Bool) (sym b : TMSym M.numStates) (k : ℕ),
      (if p then r1 sym else r0 sym) = [some b] →
      pairedRound r0 r1 p (List.replicate k (some sym)) = (List.replicate k (some b), p, k) := by
    intro p sym b k h; induction k with
    | zero => simp
    | succ k ih =>
      cases p with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; simp [List.replicate_succ, ih, h]
      | true => simp only [↓reduceIte] at h; simp [List.replicate_succ, ih, h]
  have hR1 : pairedRound r0 r1 false (hdr ++ body) = (tW, true, R.length + L.length + N + 5) := by
    have hR := pairedRound_cells_const (M := M) TMSym.Cell TMSym.CellW true R (fun _ _ => rfl)
    have hL := pairedRound_cells_const (M := M) TMSym.Cell TMSym.CellW true L (fun _ _ => rfl)
    have ha := hrep_round true .a .aW N rfl
    have hhdr : pairedRound r0 r1 false hdr =
        (if side then [some (.GoL2 qn), some (.NewCell2 true w)]
         else [some (.GoR2 qn), none, some (.NewCell2 false w)], true, 3) := by
      cases side <;> simp [hdr, r0]
    simp only [body, pairedRound_append, hhdr, pairedRound_cons_some_true,
      pairedRound_nil, r0, r1, hR, ha, hL, List.append_nil, Prod.mk.injEq, true_and]
    exact ⟨by simp [tW, List.append_assoc], by omega⟩
  -- Round 2: tW (p = true) -> halveToks (p = side)
  let R' := if side then R else R ++ [false]
  let L' := if side then false :: L else L
  have hR2 : pairedRound r0 r1 true tW =
      (halveToks side qn w side (R'.map fun b => (true, b)) (L'.map fun b => (true, b))
        (List.replicate N true), side, R.length + L.length + N + 4) := by
    cases side with
    | false =>
      have hR := pairedRound_cells_const (M := M) TMSym.CellW (TMSym.Act false) false R
        (fun _ _ => rfl)
      have hL := pairedRound_cells_const (M := M) TMSym.CellW (TMSym.Act false) false L
        (fun _ _ => rfl)
      have ha := hrep_round false .aW (.aAct false) N rfl
      simp only [tW, ↓reduceIte, Bool.false_eq_true, pairedRound_append, pairedRound_cons_some_true,
        pairedRound_cons_none_true, pairedRound_cons_some_false, pairedRound_nil, r0, r1,
        hR, ha, hL, List.append_nil, Prod.mk.injEq, true_and]
      exact ⟨by simp [halveToks_val, R', L', Function.comp_def, List.append_assoc], by omega⟩
    | true =>
      have hR := pairedRound_cells_const (M := M) TMSym.CellW (TMSym.Act true) true R
        (fun _ _ => rfl)
      have hL := pairedRound_cells_const (M := M) TMSym.CellW (TMSym.Act true) true L
        (fun _ _ => rfl)
      have ha := hrep_round true .aW (.aAct true) N rfl
      simp only [tW, ↓reduceIte, pairedRound_append, pairedRound_cons_some_true, pairedRound_nil,
        r0, r1, hR, ha, hL, List.append_nil, Prod.mk.injEq, true_and]
      exact ⟨by simp [halveToks_val, R', L', Function.comp_def, List.append_assoc], by omega⟩
  have hD1 := detPath_of_round (M := M) (hdr ++ body) tW false true _ hR1 (by
    intro s hs
    simp only [hdr, body, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_map, List.mem_replicate] at hs
    rcases hs with (h | h | h) | ((((⟨_, _, h⟩ | h) | ⟨_, h⟩) | h) | ⟨_, _, h⟩)
    · injection h with h; subst h; cases side <;> exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · simp at h
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩) (by
    simp only [hdr, List.cons_append]
    exact pairedSafe_head M.hpos false (if side then .GoL1 qn else .GoR1 qn) _ (by simp)
      (by cases side <;> simp))
  have hD2 := detPath_of_round (M := M) tW _ true side _ hR2 (by
    intro s hs
    simp only [tW, List.mem_append, List.mem_map, List.mem_singleton, List.mem_replicate] at hs
    rcases hs with (((((h | ⟨_, _, h⟩) | h) | ⟨_, h⟩) | h) | ⟨_, _, h⟩)
    · cases side with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
          Option.some.injEq, reduceCtorEq, false_or] at h
        rcases h with rfl | rfl <;> exact ⟨by simp, fun _ _ => by simp⟩
      | true =>
        simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
          Option.some.injEq] at h
        rcases h with rfl | rfl <;> exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩
    · injection h with h; subst h; exact ⟨by simp, fun _ _ => by simp⟩) (by
    cases side with
    | false =>
      simp only [tW, Bool.false_eq_true, ↓reduceIte, List.cons_append]
      exact pairedSafe_head M.hpos true (.GoR2 qn) _ (by simp) (by simp)
    | true =>
      simp only [tW, ↓reduceIte, List.cons_append]
      exact pairedSafe_head M.hpos true (.GoL2 qn) _ (by simp) (by simp))
  have hblen : body.length = R.length + L.length + N + 2 := by simp [body]; omega
  refine ⟨_, ?_, (hrot.trans (by simpa [List.append_assoc] using hD1)).trans hD2⟩
  omega

/-- Master single-step deterministic trace after the choice of action `act = (w, d, q')` on
`Head q c` from a valid `SimState`:
* if `q' = none`, deterministically reaches a halting `HaltHead` word;
* if `q' = some qn`, deterministically reaches the next `idleTokens` satisfying `SimState`
  for `cfg'`, with explicit `N'`, `R'.length + L'.length`, and step bound! -/
theorem postChoice_detPath (M : BinaryNTM) {cfg : TMCfg M.numStates} {q : Fin M.numStates}
    {R L : List Bool} {N k : ℕ}
    (_hq : cfg.state = some q) (hsim : SimState M.numStates cfg R L N)
    (hk1 : 1 ≤ k) (hNk : N = 2 ^ k)
    (w : Bool) (d : TMDir) (q' : Option (Fin M.numStates)) :
    let postWord :=
      encodeTokens (R.map (fun b => some (.Cell b)) ++ [some .SepR] ++
        List.replicate N (some .a) ++ [some .SepL] ++ L.map (fun b => some (.Cell b))) ++
      encodeTokens (headActionTokens (w, d, q'))
    match q' with
    | none =>
        ∃ s ≤ R.length + L.length + N + 2, ∃ w_halt,
          DetPath (tmTagSystem M) s postWord w_halt ∧ (tmTagSystem M).IsHalting w_halt
    | some qn =>
        ∃ (R' L' : List Bool) (N' k' : ℕ) (s : ℕ),
          let cfg' : TMCfg M.numStates :=
            ⟨some qn, Function.update cfg.tape cfg.pos w, cfg.pos + d.toInt⟩
          s ≤ (4 * M.numStates + 45) * (N + 4) * (k + 3) ∧
          SimState M.numStates cfg' R' L' N' ∧
          1 ≤ k' ∧ N' = 2 ^ k' ∧
          (R.length + L.length ≤ R'.length + L'.length ∧
            R'.length + L'.length ≤ R.length + L.length + 1) ∧
          N' ≤ max N (2 * (R'.length + L'.length)) ∧
          DetPath (tmTagSystem M) s postWord
            (encodeTokens (idleTokens qn (cfg'.tape cfg'.pos) R' L' N')) := by
  dsimp only
  let body : List (PairedToken (TMSym M.numStates)) :=
    R.map (fun b => some (.Cell b)) ++ [some .SepR] ++ List.replicate N (some .a) ++
    [some .SepL] ++ L.map (fun b => some (.Cell b))
  have hbody_idle : ∀ tok ∈ body,
      ∃ sym, tok = some sym ∧
        (tmTagSystem M).rules (some (sym, false)) = [encodeTokens [some sym]] := by
    intro tok htok
    simp only [body, List.mem_append, List.mem_map, List.mem_singleton, List.mem_replicate] at htok
    rcases htok with ((((⟨b, _, rfl⟩ | rfl) | ⟨_, rfl⟩) | rfl) | ⟨b, _, rfl⟩)
    · exact ⟨.Cell b, rfl, rfl⟩
    · exact ⟨.SepR, rfl, rfl⟩
    · exact ⟨.a, rfl, rfl⟩
    · exact ⟨.SepL, rfl, rfl⟩
    · exact ⟨.Cell b, rfl, rfl⟩
  have hblen : body.length = R.length + L.length + N + 2 := by simp [body]; omega
  cases q' with
  | none =>
    have hrot := detPath_rotate_idle (T := tmTagSystem M) body [some .HaltHead] hbody_idle
    refine ⟨body.length, by omega, encodeTokens ([some .HaltHead] ++ body),
      by simpa [body, encodeTokens_append] using hrot, ?_⟩
    rw [TagSystem2.isHalting_iff]
    simp [encodeTokens_cons_some, tmTagSystem_rules_halt]
  | some qn =>
    cases d with
    | stay =>
      have hrot := detPath_rotate_idle (T := tmTagSystem M) body [some (.Head qn w)] hbody_idle
      refine ⟨R, L, N, k, body.length, ?_, ?_, hk1, hNk, ⟨le_rfl, by omega⟩, le_max_left _ _, ?_⟩
      · have hle : R.length + L.length + N + 2 ≤ 2 * (N + 4) := by have := hsim.hbound; omega
        have h1 : 2 * (N + 4) ≤ (4 * M.numStates + 45) * (N + 4) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (4 * M.numStates + 45) * (N + 4) ≤
            (4 * M.numStates + 45) * (N + 4) * (k + 3) :=
          Nat.le_mul_of_pos_right _ (by omega)
        omega
      · constructor
        · intro i; simp only [TMDir.toInt_stay, add_zero]
          rw [Function.update_of_ne (by omega)]
          exact hsim.right_tape i
        · intro i; simp only [TMDir.toInt_stay, add_zero]
          rw [Function.update_of_ne (by omega)]
          exact hsim.left_tape i
        · exact hsim.hR
        · exact hsim.hL
        · exact hsim.hpow
        · exact hsim.hbound
      · simpa [encodeTokens_append, idleTokens_val, body,
          List.append_assoc] using hrot
    | right =>
      -- Dispatch (side = false), halve k cycles, double if |R|+|L| = N, commit!
      obtain ⟨sDisp, hsDisp, hDDisp⟩ := dispatch_detPath M false qn w R L N
      simp only [Bool.false_eq_true, ↓reduceIte] at hDDisp
      let csR0 := (R ++ [false]).map fun b => (true, b)
      let csL0 := L.map fun b => (true, b)
      let as0 := List.replicate N true
      have hcnt_as0 : countTrue as0 = 2 ^ k := by simp [as0, countTrue_val, hNk]
      have hhd_as0 : as0.headD false = true := by
        have hpos : 0 < N := by rw [hNk]; exact Nat.two_pow_pos k
        cases hN : N with | zero => omega | succ m => simp [as0, hN, List.replicate_succ]
      obtain ⟨p1, csR1, csL1, as1, sLoop1, hsLoop1, hlenR1, hlenL1, hlenA1,
        hsndR1, hsndL1, hcntA1, hhdA1, hcntC1, hhdR1, _, hDLoop1⟩ :=
        halving_loop_detPath M false qn w k false csR0 csL0 as0 hcnt_as0 hhd_as0
      have hA0_cnt : countActiveCells (csR0 ++ csL0) = R.length + L.length + 1 := by
        simp [csR0, csL0, countActiveCells_val, countTrue_val, List.map_append,
          List.map_map, Function.comp_def]
        omega
      have hhdR0 : csR0.headD (false, false) = (true, (csR0.headD (false, false)).2) := by
        cases R <;> simp [csR0]
      have hR_hd_eq : (csR0.headD (false, false)).2 = R.headD false := by
        cases R with
        | nil => have := hsim.hR; simp at this
        | cons r rs => rfl
      have hcsR1_hd : ∃ r1 restR, csR1 = (true, r1) :: restR := by
        have h1 := hhdR1 rfl hhdR0
        cases csR1 with
        | nil => simp [csR0] at hlenR1
        | cons c cs =>
          simp only [List.headD_cons] at h1
          exact ⟨(csR0.headD (false, false)).2, cs, by rw [h1]⟩
      have hcsR1_snd : csR1.map Prod.snd = R ++ [false] := by
        rw [hsndR1]; simp [csR0, List.map_map, Function.comp_def]
      have hcsL1_snd : csL1.map Prod.snd = L := by
        rw [hsndL1]; simp [csL0, List.map_map, Function.comp_def]
      -- Check SimState of the resulting Right-move tape!
      have hsim_R : ∀ (N' k' : ℕ), 1 ≤ k' → N' = 2 ^ k' → R.length + L.length + 1 ≤ N' →
          SimState M.numStates
            ⟨some qn, Function.update cfg.tape cfg.pos w, cfg.pos + TMDir.right.toInt⟩
            (csR1.tail.map Prod.snd) (L ++ [w]) N' := by
        intro N' k' hk' hN' hbd'
        have htail_eq : csR1.tail.map Prod.snd = R.tail ++ [false] := by
          rw [List.map_tail, hcsR1_snd]
          cases R with | nil => have := hsim.hR; simp at this | cons _ _ => rfl
        rw [htail_eq]
        constructor
        · intro i
          simp only [TMDir.toInt_right]
          rw [Function.update_of_ne (by omega)]
          have hidx : cfg.pos + 1 + ((i + 1 : ℕ) : ℤ) = cfg.pos + ((i + 1 + 1 : ℕ) : ℤ) := by omega
          rw [hidx, hsim.right_tape (i + 1), getD_append_false]
          cases R with | nil => have := hsim.hR; simp at this | cons _ _ => rfl
        · intro i
          simp only [TMDir.toInt_right]
          cases i with
          | zero => simp
          | succ i =>
            rw [Function.update_of_ne (by omega)]
            have hidx : cfg.pos + 1 - ((i + 1 + 1 : ℕ) : ℤ) = cfg.pos - ((i + 1 : ℕ) : ℤ) := by
              omega
            rw [hidx, hsim.left_tape i]
            simp [List.reverse_append]
        · simp
        · simp
        · exact ⟨k', hk', hN'⟩
        · have : R.tail.length = R.length - 1 := List.length_tail
          have := hsim.hR; simp only [List.length_append, List.length_singleton]; omega
      have hhead_R : Function.update cfg.tape cfg.pos w (cfg.pos + TMDir.right.toInt) =
          (csR1.headD (false, false)).2 := by
        rw [Function.update_of_ne (by simp [TMDir.toInt_right])]
        simp only [TMDir.toInt_right]
        have h0 := hsim.right_tape 0
        simp only [Nat.zero_add, Nat.cast_one] at h0
        rw [h0]
        have h1 := hhdR1 rfl hhdR0
        rw [h1, hR_hd_eq]
        cases R with | nil => have := hsim.hR; simp at this | cons _ _ => rfl
      have hlen_R' : (csR1.tail.map Prod.snd).length + (L ++ [w]).length =
          R.length + L.length + 1 := by
        have htail_eq : csR1.tail.map Prod.snd = R.tail ++ [false] := by
          rw [List.map_tail, hcsR1_snd]
          cases R with | nil => have := hsim.hR; simp at this | cons _ _ => rfl
        rw [htail_eq]; have := hsim.hR; simp; omega
      by_cases hlt : R.length + L.length < N
      · -- Case 1: |R| + |L| < N => countActiveCells = 1 => commit directly!
        have hC1_eq : countActiveCells (csR1 ++ csL1) = 1 := by
          rw [hcntC1, hA0_cnt, ← hNk]
          have hpos : 0 < N := by rw [hNk]; exact Nat.two_pow_pos k
          have hdiv : (R.length + L.length + 1 + N - 1) / N =
              ((R.length + L.length) + N * 1) / N := by congr 1; omega
          rw [hdiv, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt]
        obtain ⟨sCom, hsCom, hDCom⟩ := halving_test_commit M false qn w p1 csR1 csL1 as1
          hcntA1 hhdA1 hC1_eq ⟨fun _ => hcsR1_hd, fun h => by simp at h⟩
        rw [hcsL1_snd, hlenA1, show as0.length = N by simp [as0]] at hDCom
        refine ⟨csR1.tail.map Prod.snd, L ++ [w], N, k, sDisp + sLoop1 + sCom, ?_,
          hsim_R N k hk1 hNk (by omega), hk1, hNk, ⟨by omega, by omega⟩, le_max_left _ _, ?_⟩
        · have hbd := hsim.hbound
          have hlen_sum1 : csR0.length + csL0.length + as0.length + 5 ≤ 2 * (N + 4) := by
            simp [csR0, csL0, as0]; omega
          have hlen_sum2 : csR1.length + csL1.length + as1.length + 6 ≤ 2 * (N + 4) := by
            rw [hlenR1, hlenL1, hlenA1]; simp [csR0, csL0, as0]; omega
          have h1 : sDisp ≤ 6 * (N + 4) := by omega
          have h2 : sLoop1 ≤ 14 * (N + 4) * k := by
            have := Nat.mul_le_mul_left 7 hlen_sum1
            have := Nat.mul_le_mul_right k this
            linarith
          have h3 : sCom ≤ (4 * M.numStates + 16) * (N + 4) := by
            have := Nat.mul_le_mul_left (2 * M.numStates + 8) hlen_sum2
            linarith
          have hexp : (4 * M.numStates + 45) * (N + 4) * (k + 3) =
              (4 * M.numStates + 45) * (N + 4) * k + 3 * (4 * M.numStates + 45) * (N + 4) := by ring
          have hk_le : 14 * (N + 4) * k ≤ (4 * M.numStates + 45) * (N + 4) * k :=
            Nat.mul_le_mul_right k (Nat.mul_le_mul_right (N + 4) (by omega))
          have hc_le : 6 * (N + 4) + (4 * M.numStates + 16) * (N + 4) ≤
              3 * (4 * M.numStates + 45) * (N + 4) := by
            have : 6 + (4 * M.numStates + 16) ≤ 3 * (4 * M.numStates + 45) := by omega
            have := Nat.mul_le_mul_right (N + 4) this
            linarith
          omega
        · rw [hhead_R]
          have h0 := (hDDisp.trans hDLoop1).trans hDCom
          simpa [encodeTokens_append, List.append_assoc] using h0
      · -- Case 2: |R| + |L| = N => countActiveCells = 2 => double N -> 2N, re-halve k+1, commit!
        have heqN : R.length + L.length = N := by have := hsim.hbound; omega
        have hNpos : 0 < N := by rw [hNk]; exact Nat.two_pow_pos k
        have hC1_eq : countActiveCells (csR1 ++ csL1) = 2 := by
          rw [hcntC1, hA0_cnt, heqN, ← hNk]
          have hdiv : (N + 1 + N - 1) / N = (0 + N * 2) / N := by congr 1; omega
          rw [hdiv, Nat.add_mul_div_left _ _ hNpos, Nat.zero_div, Nat.zero_add]
        obtain ⟨sDbl, hsDbl, hDDbl⟩ := halving_test_double M false qn w p1 csR1 csL1 as1
          hcntA1 hhdA1 hC1_eq
        have hcsR1_map : (csR1.map fun c => (true, c.2)) = csR0 := by
          have : (csR1.map fun c => (true, c.2)) =
            (csR1.map Prod.snd).map (fun b => (true, b)) := by
            simp [List.map_map, Function.comp_def]
          rw [this, hcsR1_snd]
        have hcsL1_map : (csL1.map fun c => (true, c.2)) = csL0 := by
          have : (csL1.map fun c => (true, c.2)) =
            (csL1.map Prod.snd).map (fun b => (true, b)) := by
            simp [List.map_map, Function.comp_def]
          rw [this, hcsL1_snd]
        have has1_len : 2 * as1.length = 2 * N := by rw [hlenA1]; simp [as0]
        rw [hcsR1_map, hcsL1_map, has1_len] at hDDbl
        let as2 := List.replicate (2 * N) true
        have hcnt_as2 : countTrue as2 = 2 ^ (k + 1) := by
          simp [as2, countTrue_val, pow_succ, hNk]; omega
        have hhd_as2 : as2.headD false = true := by
          have hpos : 0 < 2 * N := by omega
          cases h2N : 2 * N with | zero => omega | succ m => simp [as2, h2N, List.replicate_succ]
        obtain ⟨p2, csR2, csL2, as2', sLoop2, hsLoop2, hlenR2, hlenL2, hlenA2,
          hsndR2, hsndL2, hcntA2, hhdA2, hcntC2, hhdR2, _, hDLoop2⟩ :=
          halving_loop_detPath M false qn w (k + 1) false csR0 csL0 as2 hcnt_as2 hhd_as2
        have hC2_eq : countActiveCells (csR2 ++ csL2) = 1 := by
          rw [hcntC2, hA0_cnt, heqN]
          have hpos := Nat.two_pow_pos (k + 1)
          have h2N : 2 ^ (k + 1) = 2 * N := by rw [pow_succ, hNk]; omega
          have hN2 : 2 ≤ N := by rw [hNk]; calc 2 = 2 ^ 1 := by simp
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk1
          rw [h2N]
          have hdiv : (N + 1 + 2 * N - 1) / (2 * N) = (N + (2 * N) * 1) / (2 * N) := by
            congr 1; omega
          rw [hdiv, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]
        have hcsR2_hd : ∃ r1 restR, csR2 = (true, r1) :: restR := by
          have h1 := hhdR2 rfl hhdR0
          cases csR2 with
          | nil => simp [csR0] at hlenR2
          | cons c cs =>
            simp only [List.headD_cons] at h1
            exact ⟨(csR0.headD (false, false)).2, cs, by rw [h1]⟩
        have hcsR2_snd : csR2.map Prod.snd = R ++ [false] := by
          rw [hsndR2]; simp [csR0, List.map_map, Function.comp_def]
        have hcsL2_snd : csL2.map Prod.snd = L := by
          rw [hsndL2]; simp [csL0, List.map_map, Function.comp_def]
        have htail_eq2 : csR2.tail.map Prod.snd = csR1.tail.map Prod.snd := by
          rw [List.map_tail, List.map_tail, hcsR2_snd, hcsR1_snd]
        have hhd_eq2 : (csR2.headD (false, false)).2 = (csR1.headD (false, false)).2 := by
          rw [hhdR2 rfl hhdR0, hhdR1 rfl hhdR0]
        obtain ⟨sCom, hsCom, hDCom⟩ := halving_test_commit M false qn w p2 csR2 csL2 as2'
          hcntA2 hhdA2 hC2_eq ⟨fun _ => hcsR2_hd, fun h => by simp at h⟩
        rw [hcsL2_snd, hlenA2, show as2.length = 2 * N by simp [as2], htail_eq2, hhd_eq2] at hDCom
        refine ⟨csR1.tail.map Prod.snd, L ++ [w], 2 * N, k + 1,
          sDisp + sLoop1 + sDbl + sLoop2 + sCom, ?_,
          hsim_R (2 * N) (k + 1) (by omega) (by rw [pow_succ, hNk]; omega) (by omega),
          by omega, by rw [pow_succ, hNk]; omega, ⟨by omega, by omega⟩,
          le_trans (by omega) (le_max_right _ _), ?_⟩
        · have hlen_sum1 : csR0.length + csL0.length + as0.length + 5 ≤ 2 * (N + 4) := by
            simp [csR0, csL0, as0]; omega
          have hlen_sum1b : csR1.length + csL1.length + as1.length + 5 ≤ 2 * (N + 4) := by
            rw [hlenR1, hlenL1, hlenA1]; simp [csR0, csL0, as0]; omega
          have hlen_sum2 : csR0.length + csL0.length + as2.length + 5 ≤ 3 * (N + 4) := by
            simp [csR0, csL0, as2]; omega
          have hlen_sum2b : csR2.length + csL2.length + as2'.length + 6 ≤ 3 * (N + 4) := by
            rw [hlenR2, hlenL2, hlenA2]; simp [csR0, csL0, as2]; omega
          have h1 : sDisp ≤ 6 * (N + 4) := by omega
          have h2 : sLoop1 ≤ 14 * (N + 4) * k := by
            have := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 7 hlen_sum1); linarith
          have h3 : sDbl ≤ 14 * (N + 4) := by
            have := Nat.mul_le_mul_left 7 hlen_sum1b; linarith
          have h4 : sLoop2 ≤ 21 * (N + 4) * (k + 1) := by
            have := Nat.mul_le_mul_right (k + 1) (Nat.mul_le_mul_left 7 hlen_sum2); linarith
          have h5 : sCom ≤ (6 * M.numStates + 24) * (N + 4) := by
            have := Nat.mul_le_mul_left (2 * M.numStates + 8) hlen_sum2b; linarith
          have h4' : 21 * (N + 4) * (k + 1) = 21 * (N + 4) * k + 21 * (N + 4) := by ring
          have hexp : (4 * M.numStates + 45) * (N + 4) * (k + 3) =
              (4 * M.numStates + 45) * (N + 4) * k + 3 * (4 * M.numStates + 45) * (N + 4) := by ring
          have hk_le : 35 * (N + 4) * k ≤ (4 * M.numStates + 45) * (N + 4) * k :=
            Nat.mul_le_mul_right k (Nat.mul_le_mul_right (N + 4) (by omega))
          have hc_le : (6 + 14 + 21 + (6 * M.numStates + 24)) * (N + 4) ≤
              3 * (4 * M.numStates + 45) * (N + 4) :=
            Nat.mul_le_mul_right (N + 4) (by omega)
          linarith
        · rw [hhead_R]
          have h0 := (((hDDisp.trans hDLoop1).trans hDDbl).trans
            (by simpa [tailIf_false] using hDLoop2)).trans hDCom
          simpa [encodeTokens_append, List.append_assoc] using h0
    | left =>
      -- Symmetric Left-move (`side = true`)!
      obtain ⟨sDisp, hsDisp, hDDisp⟩ := dispatch_detPath M true qn w R L N
      simp only [↓reduceIte] at hDDisp
      let csR0 := R.map fun b => (true, b)
      let csL0 := (false :: L).map fun b => (true, b)
      let as0 := List.replicate N true
      have hcnt_as0 : countTrue as0 = 2 ^ k := by simp [as0, countTrue_val, hNk]
      have hhd_as0 : as0.headD false = true := by
        have hpos : 0 < N := by rw [hNk]; exact Nat.two_pow_pos k
        cases hN : N with | zero => omega | succ m => simp [as0, hN, List.replicate_succ]
      obtain ⟨p1, csR1, csL1, as1, sLoop1, hsLoop1, hlenR1, hlenL1, hlenA1,
        hsndR1, hsndL1, hcntA1, hhdA1, hcntC1, _, hlastL1, hDLoop1⟩ :=
        halving_loop_detPath M true qn w k true csR0 csL0 as0 hcnt_as0 hhd_as0
      have hA0_cnt : countActiveCells (csR0 ++ csL0) = R.length + L.length + 1 := by
        simp [csR0, csL0, countActiveCells_val, countTrue_val, List.map_append,
          List.map_map, Function.comp_def]
        omega
      have hL_ne : L ≠ [] := by intro h; have := hsim.hL; simp [h] at this
      rcases List.eq_nil_or_concat L with rfl | ⟨Lpref, lLast, hL_split⟩
      · exact absurd rfl hL_ne
      rw [List.concat_eq_append] at hL_split
      have hcsL0_last : csL0 = ((false :: Lpref).map fun b => (true, b)) ++ [(true, lLast)] := by
        simp [csL0, hL_split]
      have hcsL1_last : ∃ prefL, csL1 = prefL ++ [(true, lLast)] :=
        hlastL1 rfl _ lLast hcsL0_last
      have hcsR1_snd : csR1.map Prod.snd = R := by
        rw [hsndR1]; simp [csR0, List.map_map, Function.comp_def]
      have hcsL1_snd : csL1.map Prod.snd = false :: L := by
        rw [hsndL1]; simp [csL0, List.map_map, Function.comp_def]
      have hdrop_eq : csL1.dropLast.map Prod.snd = false :: Lpref := by
        have h1 : (csL1.map Prod.snd).dropLast = csL1.dropLast.map Prod.snd := by
          obtain ⟨prefL, hprefL⟩ := hcsL1_last
          simp [hprefL]
        rw [← h1, hcsL1_snd, hL_split]
        change (false :: (Lpref ++ [lLast])).dropLast = false :: Lpref
        rw [← List.cons_append]
        exact List.dropLast_concat
      have hsim_L : ∀ (N' k' : ℕ), 1 ≤ k' → N' = 2 ^ k' → R.length + L.length + 1 ≤ N' →
          SimState M.numStates
            ⟨some qn, Function.update cfg.tape cfg.pos w, cfg.pos + TMDir.left.toInt⟩
            (w :: R) (csL1.dropLast.map Prod.snd) N' := by
        intro N' k' hk' hN' hbd'
        rw [hdrop_eq]
        constructor
        · intro i
          simp only [TMDir.toInt_left]
          cases i with
          | zero => simp
          | succ i =>
            rw [Function.update_of_ne (by omega)]
            have hidx : cfg.pos + -1 + ((i + 1 + 1 : ℕ) : ℤ) = cfg.pos + ((i + 1 : ℕ) : ℤ) := by
              omega
            rw [hidx, hsim.right_tape i]; rfl
        · intro i
          simp only [TMDir.toInt_left]
          rw [Function.update_of_ne (by omega)]
          have hidx : cfg.pos + -1 - ((i + 1 : ℕ) : ℤ) = cfg.pos - ((i + 1 + 1 : ℕ) : ℤ) := by omega
          rw [hidx, hsim.left_tape (i + 1), hL_split, List.reverse_append, List.reverse_singleton,
            List.singleton_append, List.reverse_cons, getD_append_false]
          rfl
        · simp
        · simp
        · exact ⟨k', hk', hN'⟩
        · have hlenL_eq : L.length = Lpref.length + 1 := by rw [hL_split]; simp
          simp only [List.length_cons]; omega
      have hhead_L : Function.update cfg.tape cfg.pos w (cfg.pos + TMDir.left.toInt) =
          (csL1.getLastD (false, false)).2 := by
        rw [Function.update_of_ne (by simp [TMDir.toInt_left])]
        simp only [TMDir.toInt_left]
        have h0 := hsim.left_tape 0
        simp only [Nat.zero_add, Nat.cast_one] at h0
        have hpos_eq : cfg.pos + -1 = cfg.pos - 1 := by omega
        rw [hpos_eq, h0, hL_split, List.reverse_append, List.reverse_singleton,
          List.singleton_append]
        obtain ⟨prefL, hprefL⟩ := hcsL1_last
        simp [hprefL, List.getLastD_eq_getLast?]
      have hlen_L' : (w :: R).length + (csL1.dropLast.map Prod.snd).length =
          R.length + L.length + 1 := by
        rw [hdrop_eq]; have : L.length = Lpref.length + 1 := by rw [hL_split]; simp
        simp; omega
      by_cases hlt : R.length + L.length < N
      · have hC1_eq : countActiveCells (csR1 ++ csL1) = 1 := by
          rw [hcntC1, hA0_cnt, ← hNk]
          have hpos : 0 < N := by rw [hNk]; exact Nat.two_pow_pos k
          have hdiv : (R.length + L.length + 1 + N - 1) / N =
              ((R.length + L.length) + N * 1) / N := by congr 1; omega
          rw [hdiv, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt]
        obtain ⟨sCom, hsCom, hDCom⟩ := halving_test_commit M true qn w p1 csR1 csL1 as1
          hcntA1 hhdA1 hC1_eq ⟨fun h => by simp at h, fun _ => ⟨_, lLast, hcsL1_last.choose_spec⟩⟩
        rw [hcsR1_snd, hlenA1, show as0.length = N by simp [as0]] at hDCom
        refine ⟨w :: R, csL1.dropLast.map Prod.snd, N, k, sDisp + sLoop1 + sCom, ?_,
          hsim_L N k hk1 hNk (by omega), hk1, hNk, ⟨by omega, by omega⟩, le_max_left _ _, ?_⟩
        · have hbd := hsim.hbound
          have hlen_sum1 : csR0.length + csL0.length + as0.length + 5 ≤ 2 * (N + 4) := by
            simp [csR0, csL0, as0]; omega
          have hlen_sum2 : csR1.length + csL1.length + as1.length + 6 ≤ 2 * (N + 4) := by
            rw [hlenR1, hlenL1, hlenA1]; simp [csR0, csL0, as0]; omega
          have h1 : sDisp ≤ 6 * (N + 4) := by omega
          have h2 : sLoop1 ≤ 14 * (N + 4) * k := by
            have := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 7 hlen_sum1); linarith
          have h3 : sCom ≤ (4 * M.numStates + 16) * (N + 4) := by
            have := Nat.mul_le_mul_left (2 * M.numStates + 8) hlen_sum2; linarith
          have hexp : (4 * M.numStates + 45) * (N + 4) * (k + 3) =
              (4 * M.numStates + 45) * (N + 4) * k + 3 * (4 * M.numStates + 45) * (N + 4) := by ring
          have hk_le : 14 * (N + 4) * k ≤ (4 * M.numStates + 45) * (N + 4) * k :=
            Nat.mul_le_mul_right k (Nat.mul_le_mul_right (N + 4) (by omega))
          have hc_le : 6 * (N + 4) + (4 * M.numStates + 16) * (N + 4) ≤
              3 * (4 * M.numStates + 45) * (N + 4) := by
            have := Nat.mul_le_mul_right (N + 4) (show 6 + (4 * M.numStates + 16) ≤
              3 * (4 * M.numStates + 45) by omega); linarith
          omega
        · rw [hhead_L]
          have h0 := (hDDisp.trans hDLoop1).trans hDCom
          simpa [encodeTokens_append, List.append_assoc] using h0
      · have heqN : R.length + L.length = N := by have := hsim.hbound; omega
        have hNpos : 0 < N := by rw [hNk]; exact Nat.two_pow_pos k
        have hC1_eq : countActiveCells (csR1 ++ csL1) = 2 := by
          rw [hcntC1, hA0_cnt, heqN, ← hNk]
          have hdiv : (N + 1 + N - 1) / N = (0 + N * 2) / N := by congr 1; omega
          rw [hdiv, Nat.add_mul_div_left _ _ hNpos, Nat.zero_div, Nat.zero_add]
        obtain ⟨sDbl, hsDbl, hDDbl⟩ := halving_test_double M true qn w p1 csR1 csL1 as1
          hcntA1 hhdA1 hC1_eq
        have hcsR1_map : (csR1.map fun c => (true, c.2)) = csR0 := by
          have : (csR1.map fun c => (true, c.2)) =
            (csR1.map Prod.snd).map (fun b => (true, b)) := by
            simp [List.map_map, Function.comp_def]
          rw [this, hcsR1_snd]
        have hcsL1_map : (csL1.map fun c => (true, c.2)) = csL0 := by
          have : (csL1.map fun c => (true, c.2)) =
            (csL1.map Prod.snd).map (fun b => (true, b)) := by
            simp [List.map_map, Function.comp_def]
          rw [this, hcsL1_snd]
        have has1_len : 2 * as1.length = 2 * N := by rw [hlenA1]; simp [as0]
        rw [hcsR1_map, hcsL1_map, has1_len] at hDDbl
        let as2 := List.replicate (2 * N) true
        have hcnt_as2 : countTrue as2 = 2 ^ (k + 1) := by
          simp [as2, countTrue_val, pow_succ, hNk]; omega
        have hhd_as2 : as2.headD false = true := by
          have hpos : 0 < 2 * N := by omega
          cases h2N : 2 * N with | zero => omega | succ m => simp [as2, h2N, List.replicate_succ]
        obtain ⟨p2, csR2, csL2, as2', sLoop2, hsLoop2, hlenR2, hlenL2, hlenA2,
          hsndR2, hsndL2, hcntA2, hhdA2, hcntC2, _, hlastL2, hDLoop2⟩ :=
          halving_loop_detPath M true qn w (k + 1) false csR0 csL0 as2 hcnt_as2 hhd_as2
        have hC2_eq : countActiveCells (csR2 ++ csL2) = 1 := by
          rw [hcntC2, hA0_cnt, heqN]
          have h2N : 2 ^ (k + 1) = 2 * N := by rw [pow_succ, hNk]; omega
          have hN2 : 2 ≤ N := by rw [hNk]; calc 2 = 2 ^ 1 := by simp
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk1
          rw [h2N]
          have hdiv : (N + 1 + 2 * N - 1) / (2 * N) = (N + (2 * N) * 1) / (2 * N) := by
            congr 1; omega
          rw [hdiv, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]
        have hcsL2_last : ∃ prefL, csL2 = prefL ++ [(true, lLast)] :=
          hlastL2 rfl _ lLast hcsL0_last
        have hcsR2_snd : csR2.map Prod.snd = R := by
          rw [hsndR2]; simp [csR0, List.map_map, Function.comp_def]
        have hcsL2_snd : csL2.map Prod.snd = false :: L := by
          rw [hsndL2]; simp [csL0, List.map_map, Function.comp_def]
        have hdrop_eq2 : csL2.dropLast.map Prod.snd = csL1.dropLast.map Prod.snd := by
          obtain ⟨p2L, hp2L⟩ := hcsL2_last
          have h1 : (csL2.map Prod.snd).dropLast = csL2.dropLast.map Prod.snd := by
            simp [hp2L]
          rw [← h1, hcsL2_snd, hdrop_eq, hL_split]
          change (false :: (Lpref ++ [lLast])).dropLast = false :: Lpref
          rw [← List.cons_append]
          exact List.dropLast_concat
        have hlast_eq2 : (csL2.getLastD (false, false)).2 = (csL1.getLastD (false, false)).2 := by
          obtain ⟨p1L, hp1L⟩ := hcsL1_last
          obtain ⟨p2L, hp2L⟩ := hcsL2_last
          simp [hp1L, hp2L, List.getLastD_eq_getLast?]
        obtain ⟨sCom, hsCom, hDCom⟩ := halving_test_commit M true qn w p2 csR2 csL2 as2'
          hcntA2 hhdA2 hC2_eq ⟨fun h => by simp at h, fun _ => ⟨_, lLast, hcsL2_last.choose_spec⟩⟩
        rw [hcsR2_snd, hlenA2, show as2.length = 2 * N by simp [as2], hdrop_eq2, hlast_eq2] at hDCom
        refine ⟨w :: R, csL1.dropLast.map Prod.snd, 2 * N, k + 1,
          sDisp + sLoop1 + sDbl + sLoop2 + sCom, ?_,
          hsim_L (2 * N) (k + 1) (by omega) (by rw [pow_succ, hNk]; omega) (by omega),
          by omega, by rw [pow_succ, hNk]; omega, ⟨by omega, by omega⟩,
          le_trans (by omega) (le_max_right _ _), ?_⟩
        · have hlen_sum1 : csR0.length + csL0.length + as0.length + 5 ≤ 2 * (N + 4) := by
            simp [csR0, csL0, as0]; omega
          have hlen_sum1b : csR1.length + csL1.length + as1.length + 5 ≤ 2 * (N + 4) := by
            rw [hlenR1, hlenL1, hlenA1]; simp [csR0, csL0, as0]; omega
          have hlen_sum2 : csR0.length + csL0.length + as2.length + 5 ≤ 3 * (N + 4) := by
            simp [csR0, csL0, as2]; omega
          have hlen_sum2b : csR2.length + csL2.length + as2'.length + 6 ≤ 3 * (N + 4) := by
            rw [hlenR2, hlenL2, hlenA2]; simp [csR0, csL0, as2]; omega
          have h1 : sDisp ≤ 6 * (N + 4) := by omega
          have h2 : sLoop1 ≤ 14 * (N + 4) * k := by
            have := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 7 hlen_sum1); linarith
          have h3 : sDbl ≤ 14 * (N + 4) := by
            have := Nat.mul_le_mul_left 7 hlen_sum1b; linarith
          have h4 : sLoop2 ≤ 21 * (N + 4) * (k + 1) := by
            have := Nat.mul_le_mul_right (k + 1) (Nat.mul_le_mul_left 7 hlen_sum2); linarith
          have h5 : sCom ≤ (6 * M.numStates + 24) * (N + 4) := by
            have := Nat.mul_le_mul_left (2 * M.numStates + 8) hlen_sum2b; linarith
          have h4' : 21 * (N + 4) * (k + 1) = 21 * (N + 4) * k + 21 * (N + 4) := by ring
          have hexp : (4 * M.numStates + 45) * (N + 4) * (k + 3) =
              (4 * M.numStates + 45) * (N + 4) * k + 3 * (4 * M.numStates + 45) * (N + 4) := by ring
          have hk_le : 35 * (N + 4) * k ≤ (4 * M.numStates + 45) * (N + 4) * k :=
            Nat.mul_le_mul_right k (Nat.mul_le_mul_right (N + 4) (by omega))
          have hc_le : (6 + 14 + 21 + (6 * M.numStates + 24)) * (N + 4) ≤
              3 * (4 * M.numStates + 45) * (N + 4) :=
            Nat.mul_le_mul_right (N + 4) (by omega)
          linarith
        · rw [hhead_L]
          have h0 := (((hDDisp.trans hDLoop1).trans hDDbl).trans
            (by simpa [tailIf_false] using hDLoop2)).trans hDCom
          simpa [encodeTokens_append, List.append_assoc] using h0

/-! ## 4. Full Simulation Equivalence, Theorem 2, and Corollary 12 -/

/-- Explicit polynomial-time 2-tag step bound for simulating `t` steps of a `Q`-state binary TM
from `tmInitWord Q w K` (`n = |w|`, `2^K` padding). -/
@[expose] def tmSimBound (Q n K t : ℕ) : ℕ :=
  10 * (n + 2 ^ K + 4) * (K + 2) +
  t * ((4 * Q + 45) * (2 ^ (K + 1) + 2 * (n + t + 1) + 4) *
    (Nat.clog 2 (2 ^ (K + 1) + 2 * (n + t + 1) + 1) + 4) + 1)

/-- `encodeTokens toks` where every token is in `{Loop, Cell, SepR, a, SepL}` (at least 1 token)
is closed under every single step of `tmTagSystem M` and never halts. -/
private theorem idle_loop_never_halts (M : BinaryNTM) :
    ∀ (s : ℕ) (toks : List (PairedToken (TMSym M.numStates)))
      (w_halt : List (PairedSym (TMSym M.numStates))),
      1 ≤ toks.length →
      (∀ tok ∈ toks, ∃ sym : TMSym M.numStates, tok = some sym ∧
        (tmTagSystem M).rules (some (sym, false)) = [encodeTokens [some sym]]) →
      (tmTagSystem M).ReachesIn s (encodeTokens toks) w_halt →
      ¬ (tmTagSystem M).IsHalting w_halt := by
  intro s
  induction s with
  | zero =>
    intro toks w_halt hlen htoks hr hh
    cases hr
    cases toks with
    | nil => simp at hlen
    | cons tok rest =>
      obtain ⟨sym, rfl, hrule⟩ := htoks tok (List.mem_cons_self ..)
      simp only [encodeTokens_cons_some] at hh
      exact (TagSystem2.isHalting_iff_no_step _ _).mp hh
        (encodeTokens rest ++ encodeTokens [some sym])
        (TagSystem2.Step.mk (by rw [hrule]; simp))
  | succ s ih =>
    intro toks w_halt hlen htoks hr hh
    cases toks with
    | nil => simp at hlen
    | cons tok rest =>
      obtain ⟨sym, rfl, hrule⟩ := htoks tok (List.mem_cons_self ..)
      cases hr with
      | succ hstep hrest =>
        simp only [encodeTokens_cons_some] at hstep
        cases hstep with
        | mk hmem =>
          rw [hrule, List.mem_singleton] at hmem
          subst hmem
          have htoks' : ∀ t ∈ rest ++ [some sym], ∃ a', t = some a' ∧
              (tmTagSystem M).rules (some (a', false)) = [encodeTokens [some a']] := by
            intro t ht; rw [List.mem_append, List.mem_singleton] at ht
            rcases ht with ht | rfl
            · exact htoks t (List.mem_cons_of_mem _ ht)
            · exact ⟨sym, rfl, hrule⟩
          have hlen' : 1 ≤ (rest ++ [some sym]).length := by simp
          rw [← encodeTokens_append] at hrest
          exact ih (rest ++ [some sym]) w_halt hlen' htoks' hrest hh

/-- **Forward simulation** of any `t`-step halting computation of `BinaryNTM M`
from a `SimState`. -/
private theorem forward_sim_from_idle (M : BinaryNTM) :
    ∀ (t : ℕ) {cfg : TMCfg M.numStates} {q : Fin M.numStates} {R L : List Bool} {N k : ℕ},
      cfg.state = some q → SimState M.numStates cfg R L N → 1 ≤ k → N = 2 ^ k →
      M.HaltsFromIn cfg t →
      ∀ (N₀ : ℕ), N ≤ max N₀ (2 * (R.length + L.length)) →
      ∃ s ≤ t * ((4 * M.numStates + 45) * (N₀ + 2 * (R.length + L.length + t) + 4) *
            (Nat.clog 2 (N₀ + 2 * (R.length + L.length + t) + 1) + 4) + 1),
        (tmTagSystem M).HaltsIn s (encodeTokens (idleTokens q (cfg.tape cfg.pos) R L N)) := by
  intro t
  induction t with
  | zero =>
    intro cfg q _ _ _ _ hq _ _ _ ⟨cfg', hr, hnone⟩
    cases hr; rw [hq] at hnone; simp at hnone
  | succ t ih =>
    intro cfg q R L N k hq hsim hk1 hNk ⟨cfg_end, hr, hnone⟩ N₀ hNle
    cases hr with
    | step hstep hrest =>
      cases hstep with
      | mk htr =>
        rename_i q0 tape0 pos0 w d q'
        have hq0 : q0 = q := Option.some.inj hq
        subst hq0
        have h1step : (tmTagSystem M).Step
            (encodeTokens (idleTokens q0 (tape0 pos0) R L N))
            (encodeTokens (R.map (fun b => some (.Cell b)) ++ [some .SepR] ++
              List.replicate N (some .a) ++ [some .SepL] ++ L.map (fun b => some (.Cell b))) ++
              encodeTokens (headActionTokens (w, d, q'))) := by
          have hne : M.tr q0 (tape0 pos0) ≠ [] := List.ne_nil_of_mem htr
          have hrule : encodeTokens (headActionTokens (w, d, q')) ∈
              (tmTagSystem M).rules (some (.Head q0 (tape0 pos0), false)) := by
            simp only [tmTagSystem_rules_head_false]
            cases htr_eq : M.tr q0 (tape0 pos0) with
            | nil => exact absurd htr_eq hne
            | cons x xs =>
              rw [htr_eq] at htr
              exact List.mem_map.mpr ⟨(w, d, q'), htr, rfl⟩
          have hstep := TagSystem2.Step.mk
            (b := some (.Head q0 (tape0 pos0), true))
            (rest := encodeTokens (R.map (fun b => some (.Cell b)) ++ [some .SepR] ++
              List.replicate N (some .a) ++ [some .SepL] ++ L.map (fun b => some (.Cell b))))
            hrule
          simpa only [idleTokens_val, List.singleton_append, List.cons_append, List.nil_append,
            encodeTokens_cons_some] using hstep
        have hpost := postChoice_detPath M hq hsim hk1 hNk w d q'
        cases q' with
        | none =>
          obtain ⟨s_det, hs_det, w_halt, hDet, hh⟩ := hpost
          refine ⟨1 + s_det, ?_, w_halt,
            (TagSystem2.ReachesIn.single h1step).trans hDet.toReachesIn, hh⟩
          have hNbound : N ≤ N₀ + 2 * (R.length + L.length + (t + 1)) := by omega
          have hbd := hsim.hbound
          have hs_le : 1 + s_det ≤ 2 * (N + 4) := by omega
          have h1 : 2 * (N + 4) ≤
            (4 * M.numStates + 45) * (N₀ + 2 * (R.length + L.length + (t + 1)) + 4) :=
            Nat.mul_le_mul (by omega) (by omega)
          have h2 : (4 * M.numStates + 45) * (N₀ + 2 * (R.length + L.length + (t + 1)) + 4) ≤
              ((4 * M.numStates + 45) * (N₀ + 2 * (R.length + L.length + (t + 1)) + 4) *
                (Nat.clog 2 (N₀ + 2 * (R.length + L.length + (t + 1)) + 1) + 4) + 1) := by
            have := Nat.le_mul_of_pos_right
              ((4 * M.numStates + 45) * (N₀ + 2 * (R.length + L.length + (t + 1)) + 4))
              (show 0 < Nat.clog 2 (N₀ + 2 * (R.length + L.length + (t + 1)) + 1) + 4 by omega)
            omega
          have h3 := Nat.le_mul_of_pos_left
            ((4 * M.numStates + 45) * (N₀ + 2 * (R.length + L.length + (t + 1)) + 4) *
              (Nat.clog 2 (N₀ + 2 * (R.length + L.length + (t + 1)) + 1) + 4) + 1)
            (show 0 < t + 1 by omega)
          omega
        | some qn =>
          obtain ⟨R', L', N', k', s_det, hs_det, hsim', hk1', hNk', ⟨hmono, hlen'⟩, hN'le, hDet⟩ :=
            hpost
          have hN'bound : N' ≤ max N₀ (2 * (R'.length + L'.length)) := by omega
          obtain ⟨s_rest, hs_rest, w_halt, hRest, hh⟩ :=
            ih rfl hsim' hk1' hNk' ⟨cfg_end, hrest, hnone⟩ N₀ hN'bound
          refine ⟨1 + s_det + s_rest, ?_, w_halt,
            ((TagSystem2.ReachesIn.single h1step).trans hDet.toReachesIn).trans hRest, hh⟩
          set B := N₀ + 2 * (R.length + L.length + (t + 1))
          have hNB : N ≤ B := by omega
          have hkB : k ≤ Nat.clog 2 (B + 1) + 1 := by
            by_contra hgt
            push Not at hgt
            have h1 : B + 1 ≤ 2 ^ Nat.clog 2 (B + 1) := Nat.le_pow_clog (by omega) (B + 1)
            have h2 : 2 ^ Nat.clog 2 (B + 1) < 2 ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
            omega
          have hstep_le : 1 + s_det ≤ (4 * M.numStates + 45) * (B + 4) *
              (Nat.clog 2 (B + 1) + 4) + 1 := by
            have h1 := Nat.mul_le_mul_left (4 * M.numStates + 45) (show N + 4 ≤ B + 4 by omega)
            have h2 := Nat.mul_le_mul h1 (show k + 3 ≤ Nat.clog 2 (B + 1) + 4 by omega)
            omega
          have hB'_le : N₀ + 2 * (R'.length + L'.length + t) ≤ B := by omega
          have hclog_mono : Nat.clog 2 (N₀ + 2 * (R'.length + L'.length + t) + 1) ≤
              Nat.clog 2 (B + 1) := Nat.clog_mono_right 2 (by omega)
          have hrest_le : s_rest ≤ t * ((4 * M.numStates + 45) * (B + 4) *
              (Nat.clog 2 (B + 1) + 4) + 1) := by
            have h1 := Nat.mul_le_mul_left (4 * M.numStates + 45) (by omega :
              N₀ + 2 * (R'.length + L'.length + t) + 4 ≤ B + 4)
            have h2 := Nat.mul_le_mul h1 (by omega :
              Nat.clog 2 (N₀ + 2 * (R'.length + L'.length + t) + 1) + 4 ≤ Nat.clog 2 (B + 1) + 4)
            have h3 := Nat.mul_le_mul_left t (by omega :
              (4 * M.numStates + 45) * (N₀ + 2 * (R'.length + L'.length + t) + 4) *
                (Nat.clog 2 (N₀ + 2 * (R'.length + L'.length + t) + 1) + 4) + 1 ≤
              (4 * M.numStates + 45) * (B + 4) * (Nat.clog 2 (B + 1) + 4) + 1)
            omega
          rw [Nat.succ_mul]
          omega

/-- **Backward soundness**: if `tmTagSystem M` halts in `s` steps from a valid `idleTokens`
configuration representing `cfg`, then `M` halts from `cfg`! -/
private theorem backward_sim_from_idle (M : BinaryNTM) :
    ∀ (s : ℕ) {cfg : TMCfg M.numStates} {q : Fin M.numStates} {R L : List Bool} {N k : ℕ}
      {w_halt : List (PairedSym (TMSym M.numStates))},
      cfg.state = some q → SimState M.numStates cfg R L N → 1 ≤ k → N = 2 ^ k →
      (tmTagSystem M).ReachesIn s (encodeTokens (idleTokens q (cfg.tape cfg.pos) R L N)) w_halt →
      (tmTagSystem M).IsHalting w_halt →
      ∃ t, M.HaltsFromIn cfg t := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro cfg q R L N k w_halt hq hsim hk1 hNk hr hh
    cases hr with
    | zero =>
      -- `idleTokens` starts with `Head q c`, which ALWAYS has a rule (either `M.tr q c` or `Loop`)!
      have hnot : ¬ (tmTagSystem M).IsHalting
          (encodeTokens (idleTokens q (cfg.tape cfg.pos) R L N)) := by
        intro hh0
        simp only [idleTokens_val, List.cons_append, encodeTokens_cons_some] at hh0
        rw [TagSystem2.isHalting_iff] at hh0
        cases htr : M.tr q (cfg.tape cfg.pos) <;> simp [tmTagSystem_rules_head_false, htr] at hh0
      exact absurd hh hnot
    | succ hstep hrest =>
      rename_i s' w_mid
      simp only [idleTokens_val, List.cons_append, encodeTokens_cons_some, List.nil_append] at hstep
      cases hstep with
      | mk hmem =>
        rename_i app
        simp only [tmTagSystem_rules_head_false] at hmem
        cases htr : M.tr q (cfg.tape cfg.pos) with
        | nil =>
          rw [htr, List.mem_singleton] at hmem
          subst hmem
          -- `w_mid` is pure idle + Loop tokens -> never halts!
          let toks : List (PairedToken (TMSym M.numStates)) :=
            R.map (fun b => some (.Cell b)) ++ [some .SepR] ++ List.replicate N (some .a) ++
            [some .SepL] ++ L.map (fun b => some (.Cell b)) ++ [some .Loop]
          have hmid_eq : encodeTokens (R.map (fun b => some (.Cell b)) ++ [some .SepR] ++
              List.replicate N (some .a) ++ [some .SepL] ++ L.map (fun b => some (.Cell b))) ++
              encodeTokens [some .Loop] = encodeTokens toks := by
            simp [toks, encodeTokens_append, List.append_assoc]
          rw [show (encodeTokens (R.map (fun b => some (TMSym.Cell b)) ++ [some .SepR] ++
              List.replicate N (some .a) ++ [some .SepL] ++ L.map (fun b => some (.Cell b))) ++
              encodeTokens [some .Loop]) = encodeTokens toks from hmid_eq] at hrest
          have hnever := idle_loop_never_halts M s' toks w_halt (by simp [toks]; omega) (by
            intro tok htok
            simp only [toks, List.mem_append, List.mem_map, List.mem_singleton,
              List.mem_replicate] at htok
            rcases htok with (((((⟨b, _, rfl⟩ | rfl) | ⟨_, rfl⟩) | rfl) | ⟨b, _, rfl⟩) | rfl)
            · exact ⟨.Cell b, rfl, rfl⟩
            · exact ⟨.SepR, rfl, rfl⟩
            · exact ⟨.a, rfl, rfl⟩
            · exact ⟨.SepL, rfl, rfl⟩
            · exact ⟨.Cell b, rfl, rfl⟩
            · exact ⟨.Loop, rfl, rfl⟩) hrest
          exact absurd hh hnever
        | cons act0 acts =>
          rw [htr, List.mem_map] at hmem
          obtain ⟨⟨w, d, q'⟩, hmem_act, rfl⟩ := hmem
          have htr_mem : (w, d, q') ∈ M.tr q (cfg.tape cfg.pos) := by rw [htr]; exact hmem_act
          have htm_step : M.Step cfg
              ⟨q', Function.update cfg.tape cfg.pos w, cfg.pos + d.toInt⟩ := by
            rcases cfg with ⟨st, tp, ps⟩; simp only at hq; subst hq
            exact BinaryNTM.Step.mk htr_mem
          cases q' with
          | none =>
            exact ⟨1, _, BinaryNTM.ReachesIn.step htm_step (.zero _), rfl⟩
          | some qn =>
            have hpost := postChoice_detPath M hq hsim hk1 hNk w d (some qn)
            obtain ⟨R', L', N', k', s_det, _, hsim', hk1', hNk', _, _, hDet⟩ := hpost
            have hsplit := hDet.split_halting hrest hh
            obtain ⟨t', cfg_end, hreach', hnone'⟩ :=
              ih (s' - s_det) (by omega) rfl hsim' hk1' hNk' hsplit.2 hh
            exact ⟨t' + 1, cfg_end, BinaryNTM.ReachesIn.step htm_step hreach', hnone'⟩

/-- Complete equivalence and polynomial step bound for `tmTagSystem M` on `tmInitWord`. -/
theorem tmTagSystem_sim_correct (M : BinaryNTM) {w : List Bool} {K : ℕ}
    (hn : 1 ≤ w.length) (hK : 1 ≤ K) (hKle : w.length ≤ 2 ^ K) :
    (∀ t, M.HaltsIn w t →
      (tmTagSystem M).HaltsWithin (tmSimBound M.numStates w.length K t)
        (tmInitWord M.numStates w K)) ∧
    ((tmTagSystem M).Halts (tmInitWord M.numStates w K) → M.Halts w) := by
  obtain ⟨s_start, hs_start, hD_start, hsim_init⟩ := startup_detPath M hn hK hKle
  have hhd_init : (M.initCfg w).tape (M.initCfg w).pos = w.headD false := by
    simp only [BinaryNTM.initCfg_val, le_refl, ↓reduceIte, Int.toNat_zero]
    cases w with | nil => simp at hn | cons _ _ => rfl
  constructor
  · intro t hM
    have hlen_init : (w.tail ++ [false]).length + [false].length = w.length + 1 := by
      simp [List.length_tail]; omega
    obtain ⟨s_sim, hs_sim, hHalt⟩ := forward_sim_from_idle M t rfl hsim_init (k := K + 1)
      (by omega) rfl hM (2 ^ (K + 1)) (le_max_left _ _)
    rw [hhd_init] at hHalt
    obtain ⟨w_halt, hR, hh⟩ := hHalt
    refine ⟨s_start + s_sim, ?_, w_halt, hD_start.toReachesIn.trans hR, hh⟩
    rw [hlen_init, show w.length + 1 + t = w.length + t + 1 by omega] at hs_sim
    unfold tmSimBound
    omega
  · rintro ⟨s_tot, w_halt, hR_tot, hh⟩
    obtain ⟨_, hR_after⟩ := hD_start.split_halting hR_tot hh
    rw [← hhd_init] at hR_after
    exact backward_sim_from_idle M (s_tot - s_start) rfl hsim_init (k := K + 1)
      (by omega) rfl hR_after hh

/-- **Theorem 2** (Cook–Neary 2019, based on Woods–Neary):
Every deterministic single-tape binary Turing machine `M` running in time `t` on a nonempty
input `w` (`n = |w| ≥ 1`, `K = max 1 (Nat.clog 2 n)`) is simulated by the deterministic 2-tag
system `tmTagSystem M.toNTM` from `tmInitWord M.numStates w K`, halting if and only if `M` halts,
and within `tmSimBound M.numStates n K t = O((n + t)^2 log(n + t))` (hence `O(t^2 log t)` when
`t ≥ n`) 2-tag steps. -/
theorem theorem2_deterministic_simulation (M : BinaryDTM) :
    (tmTagSystem M.toNTM).IsDeterministic ∧
    (∀ (w : List Bool), 1 ≤ w.length →
      let K := max 1 (Nat.clog 2 w.length)
      ((tmTagSystem M.toNTM).Halts (tmInitWord M.numStates w K) ↔ M.toNTM.Halts w) ∧
      (∀ t, M.toNTM.HaltsIn w t →
        (tmTagSystem M.toNTM).HaltsWithin (tmSimBound M.numStates w.length K t)
          (tmInitWord M.numStates w K))) := by
  refine ⟨tmTagSystem_isDeterministic_of_dtm M, ?_⟩
  intro w hn
  let K := max 1 (Nat.clog 2 w.length)
  have hK : 1 ≤ K := le_max_left _ _
  have hKle : w.length ≤ 2 ^ K := by
    calc w.length ≤ 2 ^ Nat.clog 2 w.length := Nat.le_pow_clog (by omega) w.length
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  obtain ⟨hfwd, hbwd⟩ := tmTagSystem_sim_correct M.toNTM hn hK hKle
  refine ⟨⟨hbwd, fun ⟨t, ht⟩ => ?_⟩, hfwd⟩
  obtain ⟨s, _, hH⟩ := hfwd t ht
  exact ⟨s, hH⟩

/-! ## 5. Combined Decoder + Simulator 2-Tag System (Corollary 12) -/

/-- Alphabet of the combined decoder + TM simulator 2-tag system for a `Q`-state `BinaryNTM`. -/
inductive CombSym (Q : ℕ) : Type
  | dec (s : DecSym)
  | tm (s : TMSym Q)
  deriving DecidableEq

/-- Embeds `DecSym` into `CombSym Q`, identifying the Lemma 11 output symbols `D b`, `d b`, `e`
directly with the TM simulator startup symbols `InitHead b`, `InitCell b`, `InitA`. -/
@[expose] def embedDecSym (Q : ℕ) : DecSym → CombSym Q
  | .D b => .tm (.InitHead b)
  | .d b => .tm (.InitCell b)
  | .e => .tm .InitA
  | s => .dec s

/-- Paired-symbol lifting of `embedDecSym`. -/
@[expose] def embedDecPSym (Q : ℕ) : PairedSym DecSym → PairedSym (CombSym Q)
  | none => none
  | some (s, p) => some (embedDecSym Q s, p)

/-- Paired-symbol lifting of `CombSym.tm`. -/
@[expose] def embedTMPSym (Q : ℕ) : PairedSym (TMSym Q) → PairedSym (CombSym Q)
  | none => none
  | some (s, p) => some (.tm s, p)

/-- The combined 2-tag system `combinedTagSystem M` for Corollary 12: executes `decoderTagSystem`
on concise inputs `combConciseInput M.numStates w s`, directly producing `tmInitWord`, and then
executes `tmTagSystem M`. -/
@[expose] def combinedTagSystem (M : BinaryNTM) : TagSystem2 (PairedSym (CombSym M.numStates)) where
  rules
    | none => [[]]
    | some (.dec s, false) =>
        (decoderTagSystem.rules (some (s, false))).map (List.map (embedDecPSym M.numStates))
    | some (.dec s, true) =>
        (decoderTagSystem.rules (some (s, true))).map (List.map (embedDecPSym M.numStates))
    | some (.tm s, p) =>
        ((tmTagSystem M).rules (some (s, p))).map (List.map (embedTMPSym M.numStates))

/-- Concise input word for `combinedTagSystem M` (length `2 * totalL |w|`). -/
@[expose] def combConciseInput (Q : ℕ) (w s : List Bool) : List (PairedSym (CombSym Q)) :=
  (encodeConciseInput w s).map (embedDecPSym Q)

/-- Explicit combined polynomial step bound for Corollary 12. -/
@[expose] def combBound (Q n t : ℕ) : ℕ :=
  30 * totalL n * (padK n + 1) + tmSimBound Q n (padK n) t

private theorem decoderTargetWord_maps_to_tmInit (Q : ℕ) {w : List Bool} (hn : 1 ≤ w.length) :
    (decoderTargetWord w).map (embedDecPSym Q) =
      (tmInitWord Q w (padK w.length)).map (embedTMPSym Q) := by
  have hmap_enc : ∀ {A B : Type} (f : A → B) (ts : List (PairedToken A)),
      (encodeTokens ts).map (fun x => x.map fun ap => (f ap.1, ap.2)) =
        encodeTokens (ts.map fun t => t.map f) := by
    intro A B f ts; induction ts with
    | nil => simp [encodeTokens_nil]
    | cons tok rest ih =>
      cases tok <;> simp [encodeTokens_cons_none, encodeTokens_cons_some, ih]
  have hf1 : embedDecPSym Q = fun x => x.map fun ap => (embedDecSym Q ap.1, ap.2) := by
    funext x; cases x <;> rfl
  have hf2 : embedTMPSym Q = fun x => x.map fun ap => (CombSym.tm ap.1, ap.2) := by
    funext x; cases x <;> rfl
  rw [decoderTargetWord_val, tmInitWord_val, hf1, hf2, hmap_enc, hmap_enc]
  congr 1
  cases w with
  | nil => simp at hn
  | cons b bs =>
    simp [decoderTargetTokens_cons, tmInitTokens_val, List.map_append, List.map_map,
      List.map_replicate, Function.comp_def, embedDecSym]

/-- **Corollary 12** (Cook–Neary 2019):
For every nondeterministic single-tape binary Turing machine `M` with a longevity guard `l`,
there is a 2-tag system `combinedTagSystem M` such that for every nonempty binary word `w`
(`n = |w| ≥ 1`) and every arbitrary bitstring `s` of length `totalL n = n + padK n`,
`combinedTagSystem M` halts on `combConciseInput M.numStates w s` within
`combBound M.numStates n (l w)` steps if and only if `M` halts on `w` within `l w` steps. -/
theorem corollary12_nondeterministic_longevity_guard (M : BinaryNTM)
    (l : List Bool → ℕ) (hl : M.HasLongevityGuard l)
    {w s : List Bool} (hn : 1 ≤ w.length) (hs : s.length = totalL w.length) :
    (combinedTagSystem M).HaltsWithin (combBound M.numStates w.length (l w))
      (combConciseInput M.numStates w s) ↔ M.HaltsWithin w (l w) := by
  obtain ⟨s_dec, hs_dec, hR_dec, _⟩ := lemma11_decoder_correct hn hs
  -- Lift Lemma 11's deterministic decoder trace to a `DetPath` in `combinedTagSystem M`
  have hDet_dec_sub : DetPath decoderTagSystem s_dec (encodeConciseInput w s) (decoderTargetWord w)
    :=
    detPath_of_sub_det decoderTagSystem_isDeterministic (fun _ _ => rfl) hR_dec
  have hDet_dec : DetPath (combinedTagSystem M) s_dec
      (combConciseInput M.numStates w s)
      ((tmInitWord M.numStates w (padK w.length)).map (embedTMPSym M.numStates)) := by
    rw [← decoderTargetWord_maps_to_tmInit M.numStates hn]
    exact hDet_dec_sub.map (embedDecPSym M.numStates) (by
      intro x hx
      cases x with
      | none => simp [combinedTagSystem, decoderTagSystem_rules_none, embedDecPSym]
      | some sp =>
        rcases sp with ⟨sym, p⟩
        cases sym with
        | D _ => cases p <;> simp [decoderTagSystem_rules_D] at hx
        | d _ => cases p <;> simp [decoderTagSystem_rules_d] at hx
        | e => cases p <;> simp [decoderTagSystem_rules_e] at hx
        | _ => cases p <;> rfl)
  -- Helper: embedTMPSym is a bijection between runs of `tmTagSystem M` and runs of
  -- `combinedTagSystem M` starting from `tm`-words!
  have hmap_tm_reaches : ∀ {k u v},
      (tmTagSystem M).ReachesIn k u v →
      (combinedTagSystem M).ReachesIn k (u.map (embedTMPSym M.numStates))
        (v.map (embedTMPSym M.numStates)) := by
    intro k u v hr
    induction hr with
    | zero u => exact .zero _
    | succ hstep _ ih =>
      cases hstep with
      | @mk x y rest app hmem =>
        have hmem' : app.map (embedTMPSym M.numStates) ∈
            (combinedTagSystem M).rules (embedTMPSym M.numStates x) := by
          cases x with
          | none =>
            simp only [tmTagSystem_rules_none, List.mem_singleton] at hmem; subst hmem
            simp [combinedTagSystem, embedTMPSym]
          | some sp =>
            rcases sp with ⟨sym, p⟩
            simp only [combinedTagSystem, embedTMPSym]
            exact List.mem_map.mpr ⟨app, hmem, rfl⟩
        exact .succ (by simpa [List.map_append] using TagSystem2.Step.mk hmem') ih
  have hmap_tm_halt : ∀ {v}, (tmTagSystem M).IsHalting v →
      (combinedTagSystem M).IsHalting (v.map (embedTMPSym M.numStates)) := by
    intro v hv
    rw [TagSystem2.isHalting_iff] at hv ⊢
    cases v with
    | nil => trivial
    | cons x xs =>
      cases xs with
      | nil => trivial
      | cons y ys =>
        cases x with
        | none => simp [tmTagSystem_rules_none] at hv
        | some sp =>
          rcases sp with ⟨sym, p⟩
          simp [combinedTagSystem, embedTMPSym, hv]
  have htm_unmap : ∀ (k : ℕ) (u : List (PairedSym (TMSym M.numStates)))
      (v : List (PairedSym (CombSym M.numStates))),
      (combinedTagSystem M).ReachesIn k (u.map (embedTMPSym M.numStates)) v →
      ∃ v', v = v'.map (embedTMPSym M.numStates) ∧ (tmTagSystem M).ReachesIn k u v' := by
    intro k
    induction k with
    | zero => intro u v hr; cases hr; exact ⟨u, rfl, .zero _⟩
    | succ k ih =>
      intro u v hr
      cases hr with
      | succ hstep hrest =>
        cases u with
        | nil => simp only [List.map_nil] at hstep; cases hstep
        | cons x xs =>
          cases xs with
          | nil => simp only [List.map_cons, List.map_nil] at hstep; cases hstep
          | cons y ys =>
            simp only [List.map_cons] at hstep
            cases hstep with
            | mk hmem =>
              rename_i app
              cases x with
              | none =>
                simp only [embedTMPSym, combinedTagSystem, List.mem_singleton] at hmem
                subst hmem
                have hstep1 : (tmTagSystem M).Step (none :: y :: ys) (ys ++ []) :=
                  TagSystem2.Step.mk (by simp [tmTagSystem_rules_none])
                obtain ⟨v', rfl, hr'⟩ := ih (ys ++ []) v (by simpa using hrest)
                exact ⟨v', rfl, .succ hstep1 hr'⟩
              | some sp =>
                rcases sp with ⟨sym, p⟩
                simp only [embedTMPSym, combinedTagSystem, List.mem_map] at hmem
                obtain ⟨app', happ', rfl⟩ := hmem
                have hstep1 : (tmTagSystem M).Step (some (sym, p) :: y :: ys) (ys ++ app') :=
                  TagSystem2.Step.mk happ'
                obtain ⟨v', rfl, hr'⟩ := ih (ys ++ app') v (by simpa [List.map_append] using hrest)
                exact ⟨v', rfl, .succ hstep1 hr'⟩
  have hKpos : 1 ≤ padK w.length := padK_pos w.length
  have hKle : w.length ≤ 2 ^ padK w.length := by
    have h1 := totalL_le_two_pow_padK hn; simp [totalL_val] at h1; omega
  obtain ⟨hfwd, hbwd⟩ := tmTagSystem_sim_correct M hn hKpos hKle
  constructor
  · rintro ⟨s_tot, _, w_halt, hR_tot, hh⟩
    obtain ⟨_, hR_after⟩ := hDet_dec.split_halting hR_tot hh
    obtain ⟨v', rfl, hR_tm⟩ := htm_unmap _ _ _ hR_after
    have hh_tm : (tmTagSystem M).IsHalting v' := by
      rw [TagSystem2.isHalting_iff] at hh ⊢
      cases v' with
      | nil => trivial
      | cons x xs =>
        cases xs with
        | nil => trivial
        | cons y ys =>
          cases x with
          | none => simp [embedTMPSym, combinedTagSystem] at hh
          | some sp =>
            rcases sp with ⟨sym, p⟩
            simp only [List.map_cons, embedTMPSym, combinedTagSystem,
              List.map_eq_nil_iff] at hh
            exact hh
    have hM_halts : M.Halts w := hbwd ⟨_, v', hR_tm, hh_tm⟩
    exact hl w hM_halts
  · rintro ⟨t, ht_le, hMt⟩
    obtain ⟨s_tm, hs_tm, w_halt, hR_tm, hh_tm⟩ := hfwd t hMt
    have hR_comb := hDet_dec.toReachesIn.trans (hmap_tm_reaches hR_tm)
    have hh_comb := hmap_tm_halt hh_tm
    refine ⟨s_dec + s_tm, ?_, _, hR_comb, hh_comb⟩
    have hmono : tmSimBound M.numStates w.length (padK w.length) t ≤
        tmSimBound M.numStates w.length (padK w.length) (l w) := by
      unfold tmSimBound
      have h1 := Nat.mul_le_mul_left (4 * M.numStates + 45) (by omega :
        2 ^ (padK w.length + 1) + 2 * (w.length + t + 1) + 4 ≤
        2 ^ (padK w.length + 1) + 2 * (w.length + l w + 1) + 4)
      have h2 := Nat.clog_mono_right 2 (by omega :
        2 ^ (padK w.length + 1) + 2 * (w.length + t + 1) + 1 ≤
        2 ^ (padK w.length + 1) + 2 * (w.length + l w + 1) + 1)
      have h3 := Nat.mul_le_mul h1 (by omega :
        Nat.clog 2 (2 ^ (padK w.length + 1) + 2 * (w.length + t + 1) + 1) + 4 ≤
        Nat.clog 2 (2 ^ (padK w.length + 1) + 2 * (w.length + l w + 1) + 1) + 4)
      have h4 := Nat.mul_le_mul ht_le (by omega :
        (4 * M.numStates + 45) * (2 ^ (padK w.length + 1) + 2 * (w.length + t + 1) + 4) *
          (Nat.clog 2 (2 ^ (padK w.length + 1) + 2 * (w.length + t + 1) + 1) + 4) + 1 ≤
        (4 * M.numStates + 45) * (2 ^ (padK w.length + 1) + 2 * (w.length + l w + 1) + 4) *
          (Nat.clog 2 (2 ^ (padK w.length + 1) + 2 * (w.length + l w + 1) + 1) + 4) + 1)
      omega
    unfold combBound
    omega


theorem tmSimBound_val (Q n K t : ℕ) :
    tmSimBound Q n K t = 10 * (n + 2 ^ K + 4) * (K + 2) +
      t * ((4 * Q + 45) * (2 ^ (K + 1) + 2 * (n + t + 1) + 4) *
        (Nat.clog 2 (2 ^ (K + 1) + 2 * (n + t + 1) + 1) + 4) + 1) := rfl

theorem combBound_val (Q n t : ℕ) :
    combBound Q n t = 30 * totalL n * (padK n + 1) + tmSimBound Q n (padK n) t := rfl

theorem combConciseInput_val (Q : ℕ) (w s : List Bool) :
    combConciseInput Q w s = (encodeConciseInput w s).map (embedDecPSym Q) := rfl

theorem embedDecPSym_some (Q : ℕ) (s : DecSym) (p : Bool) :
    embedDecPSym Q (some (s, p)) = some (embedDecSym Q s, p) := rfl

theorem embedDecSym_A (Q : ℕ) (b : Bool) :
    embedDecSym Q (.A b) = .dec (.A b) := rfl

end Papers.lipics_stacs_2019_20

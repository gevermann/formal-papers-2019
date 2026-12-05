module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bläsius, Philipp Fischbeck, Tobias
   Friedrich, Maximilian Katzmann, "Solving Vertex Cover in Polynomial Time on Hyperbolic Random
   Graphs", arXiv:1904.12503, https://arxiv.org/abs/1904.12503. Original paper copyright (c)
   2019 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.TreeDecomposition.IndependentSetFPT
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import Papers.arxiv_1904_12503.TreeDecompApprox

import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.IterateWhile
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.KernelFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith

/-!
# Multi-Tape Turing-Machine Treewidth Dynamic Program for Vertex Cover

This module connects our polynomial-time Robertson–Seymour tree-decomposition approximation
(`TreeDecompApprox`) directly to the verified dynamic program
`Cslib.Algorithms.Lean.TreeDecomposition.mwisFPT` from `CslibFrontier`:

1. `computableInTimeAndSpace_iterateOption` and `computableInTimeAndSpace_comp`: reusable
   single-machine loop and composition combinators built on `Turing.MultiTapeTM.iterateWhile`.
2. `exists_tm_approxTD`: a single deterministic multi-tape Turing machine computing a valid
   rooted tree decomposition of width `≤ 4 * tw + 4` in time `O(2 ^ (6 * tw) * poly(|G|))` and
   polynomial space.
3. `dpStep` and `exists_tm_indepNum_from_td`: mask-by-mask polynomial-time transition simulating
   `Cslib.Algorithms.Lean.TreeDecomposition.{childPass, parentPass, rootPass, tablesFPT, mwisFPT}`
   in time and space `O(2 ^ (C * w) * poly(|G|))`.
4. `exists_tm_vertexCoverNum_treewidth`: a single deterministic multi-tape Turing machine computing
   `Cslib.Complexity.Graph.vertexCoverNum` in time and space
   `≤ C₁ * 2 ^ (C₂ * G.induced.treewidth) * (|encGraph G| + 1) ^ C₃`.
-/

public section

namespace Papers.arxiv_1904_12503

open SimpleGraph Cslib.Complexity Cslib.Algorithms.Lean.TreeDecomposition
open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Part 1: Single-Machine Loop and Composition Combinators -/

/-- Compose two `ComputableInTimeAndSpace` computations into a single fixed multi-tape Turing
machine with explicit output-length control. -/
theorem computableInTimeAndSpace_comp {α β γ : Type*}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {f : α → β} {g : β → γ} {t₁ s₁ : α → ℕ} {t₂ s₂ : β → ℕ}
    (hf : ComputableInTimeAndSpace f encA encB t₁ s₁)
    (hg : ComputableInTimeAndSpace g encB encC t₂ s₂) :
    ∃ C : ℕ, 1 ≤ C ∧ ComputableInTimeAndSpace (fun a => g (f a)) encA encC
      (fun a => C * (t₁ a + t₂ (f a) + 1))
      (fun a => C * (t₁ a + s₁ a + s₂ (f a) + 1)) := by
  obtain ⟨C₁, _, k₁, S₁, _, tm₁, h₁⟩ := Internal.NormalForm.exactBounds hf
  obtain ⟨C₂, _, k₂, S₂, _, tm₂, h₂⟩ := Internal.NormalForm.exactBounds hg
  let K := 6 * C₁ + C₂ + 6 * max k₁ k₂ + 24
  refine ⟨K, by omega, _, _, inferInstance, tm₂.comp tm₁ true, fun a => ?_⟩
  obtain ⟨hc, ht, hs⟩ := ((h₁ a).comp (h₂ (f a)) true).computesInTimeAndSpace
  have hlen : (encB (f a)).length ≤ C₁ * (t₁ a + 1) := (h₁ a).length_output_le
  have hmk : ∀ u v : ℕ, u ≤ K → v ≤ t₁ a + t₂ (f a) + 1 → u * v ≤ K * (t₁ a + t₂ (f a) + 1) :=
    fun _ _ hu hv => Nat.mul_le_mul hu hv
  refine ⟨hc, ht.mono ?_, hs.mono ?_⟩
  · calc C₁ * (t₁ a + 1) + C₂ * (t₂ (f a) + 1) + 4 * (encB (f a)).length + 9
        ≤ 5 * (C₁ * (t₁ a + 1)) + C₂ * (t₂ (f a) + 1) + 9 * 1 := by omega
      _ ≤ 5 * (C₁ * (t₁ a + t₂ (f a) + 1)) + C₂ * (t₁ a + t₂ (f a) + 1) +
            (C₁ + 6 * max k₁ k₂ + 24) * (t₁ a + t₂ (f a) + 1) :=
          Nat.add_le_add (Nat.add_le_add
            (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))
            (Nat.mul_le_mul_left _ (by omega))) (Nat.mul_le_mul (by omega) (by omega))
      _ = K * (t₁ a + t₂ (f a) + 1) := by dsimp only [K]; ring
  · set S := t₁ a + s₁ a + s₂ (f a) + 1
    calc C₁ * (s₁ a + 1) + C₂ * (s₂ (f a) + 1) + 5 * (encB (f a)).length + (6 * max k₁ k₂ + 20)
        ≤ C₁ * (s₁ a + 1) + C₂ * (s₂ (f a) + 1) + 5 * (C₁ * (t₁ a + 1)) +
            (6 * max k₁ k₂ + 24) * 1 := by omega
      _ ≤ C₁ * S + C₂ * S + 5 * (C₁ * S) + (6 * max k₁ k₂ + 24) * S :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
            (Nat.mul_le_mul_left _ (by dsimp only [S]; omega))
            (Nat.mul_le_mul_left _ (by dsimp only [S]; omega)))
            (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by dsimp only [S]; omega))))
            (Nat.mul_le_mul_left _ (by dsimp only [S]; omega))
      _ = K * S := by dsimp only [K]; ring

/-- Iterate a polynomial-time step `step : σ → Option σ` from a polynomial-time initializer
`init : α → σ` until `none`, then apply a polynomial-time extractor `extract : σ → β`, all on
one fixed `Turing.MultiTapeTM` within time `C * (R a + 1) * (M a + |encA a| + 1) ^ D` and space
`C * (M a + |encA a| + 1) ^ D`. -/
theorem computableInTimeAndSpace_iterateOption {α σ β : Type} [Inhabited β]
    {encA : α ↪ List Bool} {encS : σ ↪ List Bool} {encB : β ↪ List Bool}
    {init : α → σ} {step : σ → Option σ} {extract : σ → β}
    {res : α → β} {R M : α → ℕ}
    (hinit : ComputableInPolyTime init encA encS)
    (hstep : ComputableInPolyTime step encS (encOption encS))
    (hext : ComputableInPolyTime extract encS encB)
    (hrun : ∀ a, ∃ (r : ℕ) (fin : σ),
      r ≤ R a ∧
      IsLeast {i : ℕ | encOption encS ((fun o => o.bind step)^[i + 1] (some (init a))) = []} r ∧
      (fun o => o.bind step)^[r] (some (init a)) = some fin ∧
      extract fin = res a ∧
      ∀ i ≤ r, (encOption encS ((fun o => o.bind step)^[i] (some (init a)))).length ≤ M a) :
    ∃ C D : ℕ, 1 ≤ C ∧ 1 ≤ D ∧ ComputableInTimeAndSpace res encA encB
      (fun a => C * (R a + 1) * (M a + (encA a).length + 1) ^ D)
      (fun a => C * (M a + (encA a).length + 1) ^ D) := by
  let stepO : Option σ → Option σ := fun o => o.bind step
  have hstepO : ComputableInPolyTime stepO (encOption encS) (encOption encS) := by
    have heq : stepO = fun o => o.elim none step := by funext o; cases o <;> rfl
    rw [heq]
    have hr := id' (encIn := encPair (encOption encS) encS)
    exact optionElimWithInput id' (const none) (hstep.comp hr.snd')
  let extO : Option σ → β := fun o => o.elim default extract
  have hextO : ComputableInPolyTime extO (encOption encS) encB := by
    have hr := id' (encIn := encPair (encOption encS) encS)
    exact optionElimWithInput id' (const default) (hext.comp hr.snd')
  obtain ⟨c₁, d₁, k₁, S₁, _, tm₁, h₁⟩ := Internal.NormalForm.polyTime ((optionSome _).comp hinit)
  obtain ⟨cs, ds, ks, Ss, _, tms, hs⟩ := Internal.NormalForm.polyTime hstepO
  obtain ⟨c₂, d₂, k₂, S₂, _, tm₂, h₂⟩ := Internal.NormalForm.polyTime hextO
  have hciw_ex : ∃ ciw : ℕ, 42 ≤ ciw ∧ 2 * (ks + 3) ≤ ciw ∧ 20 * (ks + 3) + 5 ≤ ciw ∧
      2 * (ks + 3) * (6 * ks + 44) + 4 * ks + 26 ≤ ciw := by
    refine ⟨20 * (ks + 3) * (6 * ks + 54) + 42, by omega, by nlinarith, by nlinarith, by nlinarith⟩
  obtain ⟨ciw, hciw_ge, hciw1, hciw2, hciw3⟩ := hciw_ex
  let tloop (a : α) : ℕ := (R a + 1) * (cs * (M a + 1) ^ ds + ciw * (M a + 1))
  let sloop (a : α) : ℕ := ciw * (cs * (M a + 1) ^ ds + M a + 1)
  have hmid : ∀ a, ∃ fin : σ, stepO^[Classical.choose (hrun a)] (some (init a)) = some fin ∧
      extract fin = res a ∧
      (tms.iterateWhile true).ComputesTidilyInTimeAndSpace
        (encOption encS (some (init a))) (encOption encS (some fin)) (tloop a) (sloop a) ∧
      (encOption encS (some fin)).length ≤ M a := by
    intro a
    set r := Classical.choose (hrun a)
    obtain ⟨fin, hrR, hleast, hfin, hext_eq, hM⟩ := Classical.choose_spec (hrun a)
    have hraw := computesTidily_iterateWhile
      (w := fun n => encOption encS (stepO^[n] (some (init a)))) (r := r)
      (fun n hn => by
        have hlen := hM n hn
        have hm : cs * ((encOption encS (stepO^[n] (some (init a)))).length + 1) ^ ds ≤
            cs * (M a + 1) ^ ds :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hlen) ds)
        simpa only [Function.iterate_succ_apply'] using
          TransformsTapes.mono (hs (stepO^[n] (some (init a)))) hm hm)
      (fun n hn => hM n hn)
      (fun n hn hnil => absurd (hleast.2 hnil) (by omega)) hleast.1 true
    have hfin_len : (encOption encS (some fin)).length ≤ M a := hfin ▸ hM r le_rfl
    refine ⟨fin, hfin, hext_eq, TransformsTapes.mono (hfin ▸ hraw) ?_ ?_, hfin_len⟩
    · calc (r + 1) * (cs * (M a + 1) ^ ds + 10 * M a + 24) + 8 * M a + 17
          ≤ (r + 1) * (cs * (M a + 1) ^ ds + 42 * (M a + 1)) := by nlinarith
        _ ≤ (r + 1) * (cs * (M a + 1) ^ ds + ciw * (M a + 1)) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hciw_ge) _)
        _ ≤ tloop a := Nat.mul_le_mul_right _ (Nat.succ_le_succ hrR)
    · set S0 := cs * (M a + 1) ^ ds
      calc 2 * (ks + 3) * (S0 + 10 * M a + 6 * ks + 44) + 5 * M a + 4 * ks + 26
          = 2 * (ks + 3) * S0 + (20 * (ks + 3) + 5) * M a +
              (2 * (ks + 3) * (6 * ks + 44) + 4 * ks + 26) * 1 := by ring
        _ ≤ ciw * S0 + ciw * M a + ciw * 1 :=
            Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hciw1)
              (Nat.mul_le_mul_right _ hciw2)) (Nat.mul_le_mul_right _ hciw3)
        _ = sloop a := by dsimp only [sloop, S0]; ring
  let D : ℕ := d₁ + ds + d₂ + 1
  let Kctrl : ℕ := 12 * (k₁ + ks + k₂ + 10) + 64
  let C : ℕ := 12 * c₁ + 12 * cs + 12 * ciw * (cs + 2) + 12 * c₂ + Kctrl + 1
  refine ⟨C, D, by dsimp [C]; omega, by dsimp [D]; omega,
    _, _, inferInstance, (tm₂.comp (tms.iterateWhile true) true).comp tm₁ true, fun a => ?_⟩
  obtain ⟨fin, _, hext_eq, hloop_a, hfin_len⟩ := hmid a
  have h12 := (hloop_a.comp (h₂ (some fin)) true)
  have h012 := (h₁ a).comp h12 true
  have hout_eq : encB (extO (some fin)) = encB (res a) := by simp [extO, hext_eq]
  rw [hout_eq] at h012
  set N := M a + (encA a).length + 1
  have hN1 : 1 ≤ N := by dsimp [N]; omega
  have hp1 : ((encA a).length + 1) ^ d₁ ≤ N ^ D :=
    (Nat.pow_le_pow_left (by dsimp [N]; omega) d₁).trans
      (Nat.pow_le_pow_right hN1 (by dsimp [D]; omega))
  have hps : (M a + 1) ^ ds ≤ N ^ D :=
    (Nat.pow_le_pow_left (by dsimp [N]; omega) ds).trans
      (Nat.pow_le_pow_right hN1 (by dsimp [D]; omega))
  have hp2 : ((encOption encS (some fin)).length + 1) ^ d₂ ≤ N ^ D :=
    (Nat.pow_le_pow_left (by have := hfin_len; dsimp only [N]; omega) d₂).trans
      (Nat.pow_le_pow_right hN1 (by dsimp [D]; omega))
  have hpM : M a + 1 ≤ N ^ D :=
    (show M a + 1 ≤ N ^ 1 by simp; dsimp [N]; omega).trans
      (Nat.pow_le_pow_right hN1 (by dsimp [D]; omega))
  have hp1' : 1 ≤ N ^ D := Nat.one_le_pow D N hN1
  have ht1_le : c₁ * ((encA a).length + 1) ^ d₁ ≤ c₁ * N ^ D := Nat.mul_le_mul_left _ hp1
  have ht2_le : c₂ * ((encOption encS (some fin)).length + 1) ^ d₂ ≤ c₂ * N ^ D :=
    Nat.mul_le_mul_left _ hp2
  have htl_le : tloop a ≤ (R a + 1) * ((cs + ciw) * N ^ D) := by
    have hsum : cs * (M a + 1) ^ ds + ciw * (M a + 1) ≤ (cs + ciw) * N ^ D := by
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left cs hps) (Nat.mul_le_mul_left ciw hpM)
    exact Nat.mul_le_mul_left (R a + 1) hsum
  have hsl_le : sloop a ≤ ciw * (cs + 1) * N ^ D := by
    dsimp only [sloop]
    calc ciw * (cs * (M a + 1) ^ ds + M a + 1)
        = ciw * (cs * (M a + 1) ^ ds + (M a + 1)) := by ring
      _ ≤ ciw * (cs * N ^ D + N ^ D) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ hps) hpM)
      _ = ciw * (cs + 1) * N ^ D := by ring
  have hinit_len : (encOption encS ((some ∘ init) a)).length ≤ M a := by
    obtain ⟨_, _, _, _, _, hM0⟩ := Classical.choose_spec (hrun a)
    exact hM0 0 (Nat.zero_le _)
  have hm_k1 : max (ks + 1 + 2) k₂ ≤ k₁ + ks + k₂ + 5 := by omega
  have hm_k2 : max k₁ (max (ks + 1 + 2) k₂ + 2) ≤ k₁ + ks + k₂ + 5 := by omega
  have hM_ND : M a ≤ N ^ D := (Nat.le_succ _).trans hpM
  obtain ⟨hc0, ht0, hs0⟩ := h012.computesInTimeAndSpace
  refine ⟨hc0, ht0.mono ?_, hs0.mono ?_⟩
  · have hR1 : 1 ≤ R a + 1 := Nat.succ_pos _
    have hmulR : ∀ x : ℕ, x * N ^ D ≤ x * ((R a + 1) * N ^ D) := fun x =>
      Nat.mul_le_mul_left x (Nat.le_mul_of_pos_left _ hR1)
    have hK := (Nat.le_mul_of_pos_right Kctrl hp1').trans (hmulR Kctrl)
    have hc1R := hmulR c₁
    have hc2R := hmulR c₂
    have hMR := hmulR 12
    have h1R := hmulR 1
    have htl' : tloop a ≤ (cs + ciw) * ((R a + 1) * N ^ D) := by
      calc tloop a ≤ (R a + 1) * ((cs + ciw) * N ^ D) := htl_le
        _ = (cs + ciw) * ((R a + 1) * N ^ D) := by ring
    calc c₁ * ((encA a).length + 1) ^ d₁ +
          (tloop a + c₂ * ((encOption encS (some fin)).length + 1) ^ d₂ +
            4 * (encOption encS (some fin)).length + 9) +
          4 * (encOption encS ((some ∘ init) a)).length + 9
        ≤ c₁ * N ^ D + ((cs + ciw) * ((R a + 1) * N ^ D) + c₂ * N ^ D + 8 * N ^ D + 18) := by
          omega
      _ ≤ C * (R a + 1) * N ^ D := by
          rw [show C * (R a + 1) * N ^ D = C * ((R a + 1) * N ^ D) by ring]
          calc c₁ * N ^ D + ((cs + ciw) * ((R a + 1) * N ^ D) + c₂ * N ^ D + 8 * N ^ D + 18)
              ≤ c₁ * ((R a + 1) * N ^ D) + (cs + ciw) * ((R a + 1) * N ^ D) +
                  c₂ * ((R a + 1) * N ^ D) + 8 * ((R a + 1) * N ^ D) +
                  Kctrl * ((R a + 1) * N ^ D) := by
                have h8 := hmulR 8
                have h18 : 18 ≤ Kctrl := by dsimp only [Kctrl]; omega
                omega
            _ = (c₁ + (cs + ciw) + c₂ + 8 + Kctrl) * ((R a + 1) * N ^ D) := by ring
            _ ≤ C * ((R a + 1) * N ^ D) :=
                Nat.mul_le_mul_right _ (by dsimp only [C]; nlinarith)
  · have hK : Kctrl ≤ Kctrl * N ^ D := Nat.le_mul_of_pos_right _ hp1'
    have hctrl : (6 * max (ks + 1 + 2) k₂ + 20) +
        (6 * max k₁ (max (ks + 1 + 2) k₂ + 2) + 20) ≤ Kctrl := by
      dsimp only [Kctrl]; omega
    calc c₁ * ((encA a).length + 1) ^ d₁ +
          (sloop a + c₂ * ((encOption encS (some fin)).length + 1) ^ d₂ +
            5 * (encOption encS (some fin)).length + (6 * max (ks + 1 + 2) k₂ + 20)) +
          5 * (encOption encS ((some ∘ init) a)).length +
          (6 * max k₁ (max (ks + 1 + 2) k₂ + 2) + 20)
        ≤ (c₁ + ciw * (cs + 1) + c₂ + 10 + Kctrl) * N ^ D := by
          simp only [Nat.add_mul]; omega
      _ ≤ C * N ^ D := Nat.mul_le_mul_right _ (by dsimp only [C]; nlinarith)

/-- **Phase 1 Turing Machine**: computes for every graph `G` a pair `(G, d)` where `d` is a valid
rooted tree decomposition of `G.induced` of width `≤ 4 * G.induced.treewidth + 4` and at most
`|V(G)| + 1` bags, in time `≤ C * 2 ^ (6 * tw) * (|encGraph G| + 1) ^ D` and polynomial space. -/
theorem exists_tm_approxTD :
    ∃ (f : Graph → Graph × RawRTD) (C D : ℕ), 1 ≤ C ∧ 1 ≤ D ∧
      (∀ G, (f G).1 = G ∧
        RawRTD.ValidFor G (4 * G.induced.treewidth + 4) (f G).2 ∧
        (f G).2.2.length ≤ G.distinctVertices.length + 1 ∧
        (encRawRTD (f G).2).length ≤ 128 * ((encGraph G).length + 1) ^ 3) ∧
      ComputableInTimeAndSpace f encGraph (encPair encGraph encRawRTD)
        (fun G => C * 2 ^ (6 * G.induced.treewidth) * ((encGraph G).length + 1) ^ D)
        (fun G => C * ((encGraph G).length + 1) ^ D) := by
  let f (G : Graph) : Graph × RawRTD :=
    let fin := Classical.choose (Classical.choose_spec (approxTD_terminates G))
    (fin.1.1.1.1, fin.1.1.2)
  have hext : ComputableInPolyTime (fun st : ApproxTDState => (st.1.1.1.1, st.1.1.2))
      encApproxTDState (encPair encGraph encRawRTD) := by
    have hs := id' (encIn := encApproxTDState)
    exact hs.fst'.fst'.fst'.fst'.prod hs.fst'.fst'.snd'
  let _ : Inhabited (Graph × RawRTD) := ⟨(⟨[], []⟩, ([], []))⟩
  obtain ⟨C₀, D₀, hC₀, hD₀, htm⟩ := computableInTimeAndSpace_iterateOption
    (init := initApproxTD) (step := approxTDStep)
    (extract := fun st => (st.1.1.1.1, st.1.1.2)) (res := f)
    (R := fun G => 128 * (G.distinctVertices.length + 1) * 2 ^ (6 * G.induced.treewidth))
    (M := fun G => 128 * ((encGraph G).length + 1) ^ 3)
    computableInPolyTime_initApproxTD computableInPolyTime_approxTDStep hext
    (fun G => by
      set r := Classical.choose (approxTD_terminates G)
      set fin := Classical.choose (Classical.choose_spec (approxTD_terminates G))
      obtain ⟨hleast, hfin, _, _, _, _, hr, hM⟩ :=
        Classical.choose_spec (Classical.choose_spec (approxTD_terminates G))
      exact ⟨r, fin, hr, hleast, hfin, rfl, hM⟩)
  have hCD_pos : 1 ≤ C₀ * 257 * 130 ^ D₀ :=
    Nat.mul_pos (Nat.mul_pos hC₀ (by decide)) (Nat.one_le_pow D₀ 130 (by decide))
  refine ⟨f, C₀ * 257 * 130 ^ D₀, 3 * D₀ + 1, hCD_pos, by omega, fun G => ?_, ?_⟩
  · set r := Classical.choose (approxTD_terminates G)
    set fin := Classical.choose (Classical.choose_spec (approxTD_terminates G))
    obtain ⟨_, hfin, hG, _, hlen, hval, _, hM⟩ :=
      Classical.choose_spec (Classical.choose_spec (approxTD_terminates G))
    refine ⟨hG, hval, hlen, ?_⟩
    have hfinM := hfin ▸ hM r le_rfl
    have hle : (encRawRTD fin.1.1.2).length ≤ (encOption encApproxTDState (some fin)).length := by
      simp only [encOption_some, List.length_cons, encApproxTDState_apply, length_encPair]; omega
    exact hle.trans hfinM
  · obtain ⟨k, S, hfinS, tm, htm'⟩ := htm
    refine ⟨k, S, hfinS, tm, fun G => ⟨(htm' G).1, (htm' G).2.1.mono ?_, (htm' G).2.2.mono ?_⟩⟩
    · set L := (encGraph G).length
      set P := 2 ^ (6 * G.induced.treewidth)
      have hP1 : 1 ≤ P := Nat.one_le_two_pow
      have hnL : G.distinctVertices.length ≤ L := by
        have h1 : G.distinctVertices.length ≤ G.vertices.length := by
          rw [Graph.length_distinctVertices]; exact List.toFinset_card_le _
        have h2 := encGraph_vertices_length_le G
        exact h1.trans ((length_le_length_encList encNat G.vertices).trans (by omega))
      have hR : 128 * (G.distinctVertices.length + 1) * P + 1 ≤ 257 * P * (L + 1) := by
        have hm : 128 * (G.distinctVertices.length + 1) * P ≤ 128 * (L + 1) * P :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
        have h1 : 1 ≤ P * (L + 1) := Nat.mul_pos hP1 (Nat.succ_pos L)
        nlinarith
      have hM : 128 * (L + 1) ^ 3 + L + 1 ≤ 130 * (L + 1) ^ 3 := by
        have : L + 1 ≤ (L + 1) ^ 3 := le_self_pow₀ (by omega) (by decide)
        omega
      calc C₀ * (128 * (G.distinctVertices.length + 1) * P + 1) *
            (128 * (L + 1) ^ 3 + L + 1) ^ D₀
          ≤ C₀ * (257 * P * (L + 1)) * (130 * (L + 1) ^ 3) ^ D₀ :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hR) (Nat.pow_le_pow_left hM D₀)
        _ = C₀ * 257 * 130 ^ D₀ * P * (L + 1) ^ (3 * D₀ + 1) := by
            rw [Nat.mul_pow, ← pow_mul, pow_succ]; ring
    · set L := (encGraph G).length
      have hM : 128 * (L + 1) ^ 3 + L + 1 ≤ 130 * (L + 1) ^ 3 := by
        have : L + 1 ≤ (L + 1) ^ 3 := le_self_pow₀ (by omega) (by decide)
        omega
      calc C₀ * (128 * (L + 1) ^ 3 + L + 1) ^ D₀
          ≤ C₀ * (130 * (L + 1) ^ 3) ^ D₀ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hM D₀)
        _ = C₀ * 130 ^ D₀ * (L + 1) ^ (3 * D₀) := by rw [Nat.mul_pow, ← pow_mul]; ring
        _ ≤ C₀ * 257 * 130 ^ D₀ * (L + 1) ^ (3 * D₀ + 1) :=
            Nat.mul_le_mul (by nlinarith)
              (Nat.pow_le_pow_right (Nat.succ_pos L) (Nat.le_succ _))

/-! ### Part 2: Polynomial-Time Bitmask Helpers Matching `BagMask` -/

/-- Elements of `L` selected by the little-endian binary digits of `m`. -/
@[expose] def selList (L : List ℕ) (m : ℕ) : List ℕ :=
  (L.zipIdx.filter fun p => (encNat m).getD p.2 false).map Prod.fst

private lemma getD_encNat_eq_testBit (m i : ℕ) : (encNat m).getD i false = m.testBit i := by
  change m.bits.getD i false = m.testBit i
  induction m using Nat.binaryRec generalizing i with
  | zero => simp
  | bit b n ih =>
    rcases eq_or_ne (Nat.bit b n) 0 with h0 | hne
    · rw [h0]; simp
    · have hbits : (Nat.bit b n).bits = b :: n.bits :=
        Nat.bits_append_bit n b fun hn => by subst hn; cases b <;> [exact absurd rfl hne; rfl]
      rw [hbits]
      rcases i with _ | j
      · simp
      · rw [List.getD_cons_succ, ih j, Nat.testBit_bit_succ]

lemma mem_selList_iff_mem_ofMask (L : List ℕ) (m x : ℕ) :
    x ∈ selList L m ↔ x ∈ ofMask L m := by
  have haux : ∀ (xs : List ℕ) (k : ℕ),
      x ∈ ((xs.zipIdx.filter fun p => k.testBit p.2).map Prod.fst) ↔ x ∈ ofMask xs k := by
    intro xs; induction xs with
    | nil => intro k; simp [Finset.subset_empty.mp (ofMask_subset [] k)]
    | cons u xs ih =>
      intro k
      have hzeq : xs.zipIdx 1 = xs.zipIdx.map (fun p => (p.1, p.2 + 1)) := by
        rw [List.zipIdx_eq_map_add]
        congr 1; funext ⟨a, j⟩; simp [Nat.add_comm]
      rw [List.zipIdx_cons, hzeq]
      have h0 : k.testBit 0 = decide (k % 2 = 1) := Nat.testBit_zero k
      have hstep : ∀ j, k.testBit (j + 1) = (k / 2).testBit j := fun j => by
        rw [Nat.testBit_add_one]
      have hflt : ((xs.zipIdx.map fun p => (p.1, p.2 + 1)).filter fun p => k.testBit p.2).map
          Prod.fst = (xs.zipIdx.filter fun p => (k / 2).testBit p.2).map Prod.fst := by
        rw [List.filter_map]; simp [Function.comp_def, hstep]
      simp only [List.filter_cons, h0, mem_ofMask_cons]
      by_cases hk : k % 2 = 1 <;> simp [hk, hflt, ih (k / 2)]
  simpa only [selList, getD_encNat_eq_testBit] using haux L m

lemma mem_ofMask_liftVertList {G : Graph} {L : List ℕ} (h : ∀ v ∈ L, v ∈ G.vertices)
    (m : ℕ) (u : {v // v ∈ G.vertices}) :
    u ∈ ofMask (liftVertList G L h) m ↔ u.1 ∈ ofMask L m := by
  have hmap : ∀ (A : List {v // v ∈ G.vertices}) (k : ℕ),
      u ∈ ofMask A k ↔ u.1 ∈ ofMask (A.map Subtype.val) k := by
    intro A; induction A with
    | nil =>
      intro k
      have h1 : ofMask ([] : List {v // v ∈ G.vertices}) k = ∅ :=
        Finset.subset_empty.mp (ofMask_subset [] k)
      have h2 : ofMask ([] : List ℕ) k = ∅ := Finset.subset_empty.mp (ofMask_subset [] k)
      simp [h1, h2]
    | cons a as ih => intro k; simp only [List.map_cons, mem_ofMask_cons, Subtype.ext_iff, ih]
  rw [hmap, map_val_liftVertList]

@[fun_prop]
lemma computableInPolyTime_selList :
    ComputableInPolyTime (fun p : List ℕ × ℕ => selList p.1 p.2)
      (encPair (encList encNat) encNat) (encList encNat) := by
  unfold selList
  let encIn := encPair (encList encNat) encNat
  have hp := id' (encIn := encIn)
  have hz : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.zipIdx)
      encIn (encList (encPair encNat encUnary)) := by fun_prop
  have hf : ComputableInPolyTime
      (fun p : List ℕ × ℕ => p.1.zipIdx.filter fun q => (encNat p.2).getD q.2 false)
      encIn (encList (encPair encNat encUnary)) := by
    apply filterWithInput hz
    have hr := id' (encIn := encPair encIn (encPair encNat encUnary))
    exact bitsGetDWithInput (natBits.comp hr.fst'.snd') hr.snd'.snd' false
  apply mapWithInput hf
  have hr := id' (encIn := encPair encIn (encPair encNat encUnary))
  exact hr.snd'.fst'

/-- Executable independence test on `G` and bag `L` at mask `m`, matching `BagMask.indepMask`. -/
@[expose] def indepMaskNat (G : Graph) (L : List ℕ) (m : ℕ) : Bool :=
  let S := selList L m
  S.all fun u => S.all fun v => !G.adjBool u v

lemma indepMaskNat_eq {G : Graph} {L : List ℕ} (h : ∀ v ∈ L, v ∈ G.vertices) (m : ℕ) :
    indepMaskNat G L m = indepMask G.induced (liftVertList G L h) m := by
  apply Bool.eq_iff_iff.mpr
  rw [indepMask_eq_true_iff]
  simp only [indepMaskNat, List.all_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    Graph.adjBool_eq_true_iff, mem_selList_iff_mem_ofMask]
  constructor
  · intro hall u hu v hv _ hadj
    exact hall u.1 ((mem_ofMask_liftVertList h m u).mp hu)
      v.1 ((mem_ofMask_liftVertList h m v).mp hv) hadj
  · intro hind u hu v hv hadj
    have huV : u ∈ G.vertices := h u (List.mem_toFinset.mp (ofMask_subset L m hu))
    have hvV : v ∈ G.vertices := h v (List.mem_toFinset.mp (ofMask_subset L m hv))
    exact hind ((mem_ofMask_liftVertList h m ⟨u, huV⟩).mpr hu)
      ((mem_ofMask_liftVertList h m ⟨v, hvV⟩).mpr hv) (fun he => hadj.ne (congrArg Subtype.val he))
      hadj

@[fun_prop]
lemma computableInPolyTime_indepMaskNat :
    ComputableInPolyTime (fun x : (Graph × List ℕ) × ℕ => indepMaskNat x.1.1 x.1.2 x.2)
      (encPair (encPair encGraph (encList encNat)) encNat) encBool := by
  unfold indepMaskNat
  let encIn := encPair (encPair encGraph (encList encNat)) encNat
  have hx := id' (encIn := encIn)
  have hS := computableInPolyTime_selList.comp (hx.fst'.snd'.prod hx.snd')
  apply allWithInput hS
  have hr := id' (encIn := encPair encIn encNat)
  apply allWithInput (hS.comp hr.fst')
  fun_prop

/-- Build the mask of `{u ∈ LP | pred u}` in binary. -/
@[expose] def maskOfPred (LP : List ℕ) (pred : ℕ → Bool) : ℕ :=
  LP.reverse.foldl (fun acc u => (if pred u then 1 else 0) + 2 * acc) 0

lemma maskOfPred_eq_toMask (LP : List ℕ) (pred : ℕ → Bool) (S : Finset ℕ)
    (hpred : ∀ u ∈ LP, pred u = decide (u ∈ S)) :
    maskOfPred LP pred = toMask LP S := by
  unfold maskOfPred
  induction LP with
  | nil => exact (Nat.lt_one_iff.mp (toMask_lt [] S)).symm
  | cons u LP ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      toMask_cons, ih fun x hx => hpred x (List.mem_cons_of_mem _ hx),
      hpred u List.mem_cons_self, decide_eq_true_eq]

lemma toMask_liftVertList {G : Graph} {LP : List ℕ} (hP : ∀ v ∈ LP, v ∈ G.vertices)
    (S : Finset {v // v ∈ G.vertices}) :
    toMask (liftVertList G LP hP) S =
      toMask LP (S.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  have hmap : ∀ A : List {v // v ∈ G.vertices},
      toMask A S = toMask (A.map Subtype.val) (S.map ⟨Subtype.val, Subtype.val_injective⟩) := by
    intro A; induction A with
    | nil =>
      rw [List.map_nil, Nat.lt_one_iff.mp (toMask_lt [] S),
        Nat.lt_one_iff.mp (toMask_lt [] _)]
    | cons a as ih =>
      have hmem : a.1 ∈ S.map ⟨Subtype.val, Subtype.val_injective⟩ ↔ a ∈ S :=
        ⟨fun h => by obtain ⟨w, hw, he⟩ := Finset.mem_map.mp h; cases Subtype.ext he; exact hw,
          fun h => Finset.mem_map.mpr ⟨a, h, rfl⟩⟩
      simp only [List.map_cons, toMask_cons, hmem, ih]
  rw [hmap, map_val_liftVertList]

/-- Executable `keyMask` on `List ℕ`. -/
@[expose] def keyMaskNat (LB LP : List ℕ) (t : ℕ) : ℕ :=
  let S := selList LB t
  maskOfPred LP fun u => memListBool S u

lemma keyMaskNat_eq {G : Graph} {LB LP : List ℕ}
    (hB : ∀ v ∈ LB, v ∈ G.vertices) (hP : ∀ v ∈ LP, v ∈ G.vertices) (t : ℕ) :
    keyMaskNat LB LP t = keyMask (liftVertList G LB hB) (liftVertList G LP hP) t := by
  rw [keyMask_eq_toMask, toMask_liftVertList]
  refine maskOfPred_eq_toMask LP _ _ fun u _ => Bool.eq_iff_iff.mpr ?_
  simp only [memListBool_eq_true_iff, mem_selList_iff_mem_ofMask, decide_eq_true_eq,
    Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · intro hu
    have huV : u ∈ G.vertices := hB u (List.mem_toFinset.mp (ofMask_subset LB t hu))
    exact ⟨⟨u, huV⟩, (mem_ofMask_liftVertList hB t ⟨u, huV⟩).mpr hu, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact (mem_ofMask_liftVertList hB t w).mp hw

/-- Executable `restrictMask` on `List ℕ`. -/
@[expose] def restrictMaskNat (LB LP : List ℕ) (s : ℕ) : ℕ :=
  let S := selList LP s
  maskOfPred LP fun u => memListBool S u && memListBool LB u

lemma restrictMaskNat_eq {G : Graph} {LB LP : List ℕ}
    (hB : ∀ v ∈ LB, v ∈ G.vertices) (hP : ∀ v ∈ LP, v ∈ G.vertices)
    (hP_nd : LP.Nodup) (s : ℕ) :
    restrictMaskNat LB LP s = restrictMask (liftVertList G LB hB) (liftVertList G LP hP) s := by
  rw [restrictMask_eq_toMask _ (nodup_liftVertList hP_nd hP), toMask_liftVertList]
  refine maskOfPred_eq_toMask LP _ _ fun u huP => Bool.eq_iff_iff.mpr ?_
  simp only [Bool.and_eq_true, memListBool_eq_true_iff, mem_selList_iff_mem_ofMask,
    decide_eq_true_eq, Finset.mem_map, Finset.mem_inter, List.mem_toFinset, mem_liftVertList,
    Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨h1, h2⟩ => ⟨⟨u, hP u huP⟩, ⟨(mem_ofMask_liftVertList hP s _).mpr h1, h2⟩, rfl⟩,
    fun ⟨w, ⟨h1, h2⟩, hw⟩ => hw ▸ ⟨(mem_ofMask_liftVertList hP s w).mp h1, h2⟩⟩

/-- Executable unit-weight `forgetWeight` on `List ℕ`. -/
@[expose] def forgetWeightNat (LP LB : List ℕ) (t : ℕ) : ℕ :=
  ((selList LB t).filter fun u => !memListBool LP u).length

lemma forgetWeightNat_le_length (LP LB : List ℕ) (t : ℕ) :
    forgetWeightNat LP LB t ≤ LB.length := by
  refine (List.length_filter_le _ _).trans ?_
  rw [selList, List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

lemma selList_nodup {L : List ℕ} (hL : L.Nodup) (m : ℕ) : (selList L m).Nodup := by
  have h1 : (L.zipIdx.map Prod.fst).Nodup := by simpa using hL
  exact (List.filter_sublist.map Prod.fst).nodup h1

lemma forgetWeightNat_eq {G : Graph} {LP LB : List ℕ}
    (hP : ∀ v ∈ LP, v ∈ G.vertices) (hB : ∀ v ∈ LB, v ∈ G.vertices)
    (hB_nd : LB.Nodup) (t : ℕ) :
    forgetWeightNat LP LB t =
      forgetWeight (fun _ => 1) (liftVertList G LP hP) (liftVertList G LB hB) t := by
  classical
  rw [forgetWeight_eq_sum _ _ (nodup_liftVertList hB_nd hB), Finset.sum_const, smul_eq_mul,
    mul_one]
  unfold forgetWeightNat
  have hnd : ((selList LB t).filter fun u => !memListBool LP u).Nodup :=
    (selList_nodup hB_nd t).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  let f : {v // v ∈ G.vertices} ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  rw [← Finset.card_map f]
  congr 1; ext x
  simp only [List.mem_toFinset, List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true,
    memListBool_eq_true_iff, mem_selList_iff_mem_ofMask, Finset.mem_map, Finset.mem_sdiff,
    mem_ofMask_liftVertList, mem_liftVertList, f, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨h1, h2⟩ =>
      ⟨⟨x, hB x (List.mem_toFinset.mp (ofMask_subset LB t h1))⟩, ⟨h1, h2⟩, rfl⟩,
    fun ⟨w, hw, he⟩ => he ▸ hw⟩

private lemma length_encNat_bit_add (b acc : ℕ) (hb : b ≤ 1) :
    (encNat (b + (acc + acc))).length ≤ (encNat acc).length + 1 := by
  rw [encNat_apply, encNat_apply, Nat.size_eq_bits_len, Nat.size_eq_bits_len, ← two_mul]
  rcases Nat.eq_zero_or_pos acc with rfl | hpos
  · have : b = 0 ∨ b = 1 := by omega
    rcases this with rfl | rfl <;> simp
  · refine Nat.size_le.mpr ?_
    have := Nat.lt_size_self acc
    rw [pow_succ]; omega

private def encMaskIn : (List ℕ × List ℕ) × ℕ ↪ List Bool :=
  encPair (encPair (encList encNat) (encList encNat)) encNat

private def encKeyQ : (List ℕ × ℕ) × ℕ ↪ List Bool :=
  encPair (encPair (encList encNat) encNat) encNat

private def encResQ : ((List ℕ × List ℕ) × ℕ) × ℕ ↪ List Bool :=
  encPair (encPair (encPair (encList encNat) (encList encNat)) encNat) encNat

@[fun_prop]
lemma computableInPolyTime_keyMaskNat :
    ComputableInPolyTime (fun x : (List ℕ × List ℕ) × ℕ => keyMaskNat x.1.1 x.1.2 x.2)
      (encPair (encPair (encList encNat) (encList encNat)) encNat) encNat := by
  change ComputableInPolyTime _ encMaskIn encNat
  unfold keyMaskNat maskOfPred
  simp only [two_mul]
  have hx := id' (encIn := encMaskIn)
  have h1 : ComputableInPolyTime Prod.fst encMaskIn (encPair (encList encNat) (encList encNat)) :=
    hx.fst'
  have hS := computableInPolyTime_selList.comp (h1.fst'.prod hx.snd')
  have hrev := (listReverse encNat).comp h1.snd'
  have hm := computableInPolyTime_memListBool encNat (by fun_prop)
  refine foldlWith_of_bounded_growth
    (encIn := encMaskIn) (encP := encList encNat) (encA := encNat) (encB := encNat)
    (par := fun x => selList x.1.1 x.2) (list := fun x => x.1.2.reverse) (init := fun _ => 0)
    (step := fun S acc u => (if memListBool S u then 1 else 0) + (acc + acc))
    hS hrev (const (encOut := encNat) 0)
    (by
      have hq := id' (encIn := encKeyQ)
      have hb := (hm.comp (hq.fst'.fst'.prod hq.snd')).ite
        (const (encOut := encNat) 1) (const (encOut := encNat) 0)
      exact binary_add' hb (binary_add' hq.fst'.snd' hq.fst'.snd'))
    (growth := fun _ => 1) (PolyBounded.const 1)
    (fun x acc u _ => by
      cases memListBool (selList x.1.1 x.2) u
      · exact length_encNat_bit_add 0 acc (by decide)
      · exact length_encNat_bit_add 1 acc le_rfl)

@[fun_prop]
lemma computableInPolyTime_restrictMaskNat :
    ComputableInPolyTime (fun x : (List ℕ × List ℕ) × ℕ => restrictMaskNat x.1.1 x.1.2 x.2)
      (encPair (encPair (encList encNat) (encList encNat)) encNat) encNat := by
  change ComputableInPolyTime _ encMaskIn encNat
  unfold restrictMaskNat maskOfPred
  simp only [two_mul]
  have hx := id' (encIn := encMaskIn)
  have h1 : ComputableInPolyTime Prod.fst encMaskIn (encPair (encList encNat) (encList encNat)) :=
    hx.fst'
  have hS := computableInPolyTime_selList.comp (h1.snd'.prod hx.snd')
  have hrev := (listReverse encNat).comp h1.snd'
  have hm := computableInPolyTime_memListBool encNat (by fun_prop)
  refine foldlWith_of_bounded_growth
    (encIn := encMaskIn) (encP := encPair (encList encNat) (encList encNat))
    (encA := encNat) (encB := encNat)
    (par := fun x => (selList x.1.2 x.2, x.1.1)) (list := fun x => x.1.2.reverse)
    (init := fun _ => 0)
    (step := fun par acc u => (if memListBool par.1 u && memListBool par.2 u then 1 else 0) +
      (acc + acc))
    (hS.prod h1.fst') hrev (const (encOut := encNat) 0)
    (by
      have hq := id' (encIn := encResQ)
      have hp : ComputableInPolyTime (fun q => q.1.1) encResQ
          (encPair (encList encNat) (encList encNat)) := hq.fst'.fst'
      have hc := bool_and' (hm.comp (hp.fst'.prod hq.snd')) (hm.comp (hp.snd'.prod hq.snd'))
      exact binary_add' (hc.ite (const (encOut := encNat) 1) (const (encOut := encNat) 0))
        (binary_add' hq.fst'.snd' hq.fst'.snd'))
    (growth := fun _ => 1) (PolyBounded.const 1)
    (fun x acc u _ => by
      cases (memListBool (selList x.1.2 x.2) u && memListBool x.1.1 u)
      · exact length_encNat_bit_add 0 acc (by decide)
      · exact length_encNat_bit_add 1 acc le_rfl)

@[fun_prop]
lemma computableInPolyTime_forgetWeightNat :
    ComputableInPolyTime (fun x : (List ℕ × List ℕ) × ℕ => forgetWeightNat x.1.1 x.1.2 x.2)
      (encPair (encPair (encList encNat) (encList encNat)) encNat) encNat := by
  unfold forgetWeightNat
  let encIn := encPair (encPair (encList encNat) (encList encNat)) encNat
  have hx := id' (encIn := encIn)
  have hS := computableInPolyTime_selList.comp (hx.fst'.snd'.prod hx.snd')
  have hm := computableInPolyTime_memListBool encNat (by fun_prop)
  have hflt : ComputableInPolyTime
      (fun x : (List ℕ × List ℕ) × ℕ => (selList x.1.2 x.2).filter fun u => !memListBool x.1.1 u)
      encIn (encList encNat) := by
    apply filterWithInput hS
    have hr := id' (encIn := encPair encIn encNat)
    exact bool_not.comp (hm.comp (hr.fst'.fst'.fst'.prod hr.snd'))
  exact unary_to_binary.comp ((length_list encNat).comp hflt)

/-- Functional list update via `zipIdx`, matching `List.set`. -/
@[expose] def listUpdate {α : Type} (l : List α) (idx : ℕ) (val : α) : List α :=
  l.zipIdx.map fun p => if decide (p.2 = idx) then val else p.1

lemma listUpdate_eq_set {α : Type} (l : List α) (idx : ℕ) (val : α) :
    listUpdate l idx val = l.set idx val := by
  refine List.ext_getElem (by simp [listUpdate]) fun i hi1 hi2 => ?_
  simp only [listUpdate, List.getElem_map, List.getElem_zipIdx, zero_add, List.getElem_set]
  by_cases h : i = idx
  · subst h; simp
  · have h' : idx ≠ i := Ne.symm h; simp [h, h']

lemma computableInPolyTime_listUpdate_binary :
    ComputableInPolyTime (fun x : (List ℕ × ℕ) × ℕ => listUpdate x.1.1 x.1.2 x.2)
      (encPair (encPair (encList encNat) encNat) encNat) (encList encNat) := by
  unfold listUpdate
  let encIn := encPair (encPair (encList encNat) encNat) encNat
  have hx := id' (encIn := encIn)
  have hz : ComputableInPolyTime (fun x : (List ℕ × ℕ) × ℕ => x.1.1.zipIdx)
      encIn (encList (encPair encNat encUnary)) := by fun_prop
  apply mapWithInput hz
  have hr := id' (encIn := encPair encIn (encPair encNat encUnary))
  have hcond := (unary_to_binary.comp hr.snd'.snd').decide_eq' hr.fst'.fst'.snd'
  exact hcond.ite hr.fst'.snd' hr.snd'.fst'

lemma computableInPolyTime_listUpdate_unary {α : Type} (encA : α ↪ List Bool) :
    ComputableInPolyTime (fun x : (List α × ℕ) × α => listUpdate x.1.1 x.1.2 x.2)
      (encPair (encPair (encList encA) encUnary) encA) (encList encA) := by
  unfold listUpdate
  let encIn := encPair (encPair (encList encA) encUnary) encA
  have hz : ComputableInPolyTime (fun x : (List α × ℕ) × α => x.1.1.zipIdx)
      encIn (encList (encPair encA encUnary)) := by fun_prop
  apply mapWithInput hz
  have hr := id' (encIn := encPair encIn (encPair encA encUnary))
  exact (hr.snd'.snd'.decide_eq' hr.fst'.fst'.snd').ite hr.fst'.snd' hr.snd'.fst'


end Papers.arxiv_1904_12503

end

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

public import Papers.arxiv_1908_06504.HardnessRigidity

/-!
# Reverse Direction of Theorem 2 (`thm:hard`)

Establishes rigidity of the variable and connector gadgets (`var_gadget_coords`) and completes the
reverse direction of the NP-hardness reduction (`tarGraphCore_sound`): if
`tarGraphCore φ ∈ HasTARGeSixty` for a valid nonempty `EUThreeSAT` formula `φ`, then `φ` is
satisfiable.

## Main results

- `tarGraphCore_sound`: reverse direction (`tarGraphCore φ ∈ HasTARGeSixty → φ.Satisfiable`).
-/

public section

namespace Papers.arxiv_1908_06504

open Complex Function Set
open Cslib.Complexity Cslib.Logic.PL
open scoped Real

section ReverseReduction

/-- Rigidity of the `i`-th variable gadget and its connector gadget: extracts a truth value
`val : Bool` and scale `s > 0` with `(m + 3) * s < m` such that whenever `pol ≠ val`, the literal
vertex `litVert i j pol` (`j < m`) is left-facing with coordinates
`((i + 1) + 1/2 - s) + ((1/2 + (j + 2) * s) * √3) * I` and three neighbors at offsets
`+s`, `+s * omega6`, `+s * conj(omega6)`. -/
private theorem var_gadget_coords {φ : CNF ℕ} (hne : φ ≠ [])
    {ν : {v // v ∈ (tarGraphCore φ).vertices} → ℂ}
    (hD : IsStraightLineDrawing (tarGraphCore φ).induced ν)
    (ht : Real.pi / 3 ≤ totalAngularResolution (tarGraphCore φ).induced ν)
    (hbot : ∀ r (hr : r ≤ frameSpan φ.vars.length φ.length),
      ν ⟨botLo r, mem_botLo hr⟩ = (r : ℂ) ∧
      ν ⟨botHi r, mem_botHi hr⟩ = (r : ℂ) + omega6)
    (htop : ∀ r (hr : r ≤ frameSpan φ.vars.length φ.length),
      ν ⟨topLo r, mem_topLo hr⟩ =
        (r : ℂ) + omega6 + (φ.length : ℂ) * (2 * omega6 - 1) ∧
      ν ⟨topHi r, mem_topHi hr⟩ =
        ((r : ℂ) - 1) + 2 * omega6 + (φ.length : ℂ) * (2 * omega6 - 1))
    {i : ℕ} (hi : i < φ.vars.length) :
    ∃ (val : Bool) (s : ℝ), 0 < s ∧ ((φ.length + 3 : ℕ) : ℝ) * s < (φ.length : ℝ) ∧
      ∀ (j : ℕ) (_hj : j < φ.length) (pol : Bool), pol ≠ val →
        ∃ (hlit : litVert i j pol ∈ (tarGraphCore φ).vertices)
          (u₁ u₂ u₃ : {v // v ∈ (tarGraphCore φ).vertices}),
          (∀ j' k', u₁.1 ≠ pathM2 j' k' ∧ u₂.1 ≠ pathM2 j' k' ∧ u₃.1 ≠ pathM2 j' k') ∧
          (tarGraphCore φ).induced.Adj ⟨litVert i j pol, hlit⟩ u₁ ∧
          (tarGraphCore φ).induced.Adj ⟨litVert i j pol, hlit⟩ u₂ ∧
          (tarGraphCore φ).induced.Adj ⟨litVert i j pol, hlit⟩ u₃ ∧
          ν ⟨litVert i j pol, hlit⟩ =
            ((i + 1 : ℕ) : ℂ) + omega6 + ((j + 2 : ℕ) : ℂ) * (s : ℂ) * (2 * omega6 - 1) -
              (s : ℂ) ∧
          ν u₁ - ν ⟨litVert i j pol, hlit⟩ = (s : ℂ) ∧
          ν u₂ - ν ⟨litVert i j pol, hlit⟩ = (s : ℂ) * omega6 ∧
          ν u₃ - ν ⟨litVert i j pol, hlit⟩ = (s : ℂ) * starRingEnd ℂ omega6 := by
  let n := φ.vars.length; let m := φ.length; let K := frameSpan n m; let H := m + 2
  have hm_pos : 0 < m := List.length_pos_of_ne_nil hne
  have hi2_le : i + 2 ≤ frameSpan φ.vars.length φ.length := by rw [frameSpan_eq_add]; omega
  have hi1_lt : i + 1 < frameSpan φ.vars.length φ.length := by omega
  have hi1_le : i + 1 ≤ frameSpan φ.vars.length φ.length := by omega
  have hi_lt : i < frameSpan φ.vars.length φ.length := by omega
  have hi_le : i ≤ frameSpan φ.vars.length φ.length := by omega
  -- Step 1: Degree-6 spacing at `botHi (i + 1)` forces `{varL i 0, varR i 0}` onto `{ω, ω - 1}`.
  let cBot : {v // v ∈ (tarGraphCore φ).vertices} := ⟨botHi (i + 1), mem_botHi hi1_le⟩
  let uBot : Fin 6 → {v // v ∈ (tarGraphCore φ).vertices} :=
    ![⟨botHi (i + 2), mem_botHi hi2_le⟩,
      ⟨varL i 0, mem_varL hi (Nat.zero_le _)⟩,
      ⟨varR i 0, mem_varR hi (Nat.zero_le _)⟩,
      ⟨botHi i, mem_botHi hi_le⟩,
      ⟨botLo (i + 1), mem_botLo hi1_le⟩,
      ⟨botLo (i + 2), mem_botLo hi2_le⟩]
  have huBot_adj : ∀ k : Fin 6, (tarGraphCore φ).induced.Adj cBot (uBot k) := fun k ↦ by
    fin_cases k
    · exact adj_of_frame_mem (ne_of_unpair_ne (by simp [cBot, uBot]))
        (frame_strip_edge hi1_lt (by dsimp only [cBot, uBot]; simp))
    · exact adj_of_var_mem (ne_of_unpair_ne (by simp [cBot, uBot]))
        (var_outer_edge hi (by dsimp only [cBot, uBot]; simp))
    · exact adj_of_var_mem (ne_of_unpair_ne (by simp [cBot, uBot]))
        (var_outer_edge hi (by dsimp only [cBot, uBot]; simp))
    · exact (adj_of_frame_mem (ne_of_unpair_ne (by simp [cBot, uBot]))
        (frame_strip_edge hi_lt (by dsimp only [cBot, uBot]; simp))).symm
    · exact (adj_of_frame_mem (ne_of_unpair_ne (by simp [cBot, uBot]))
        (frame_strip_edge hi1_lt (by dsimp only [cBot, uBot]; simp))).symm
    · exact adj_of_frame_mem (ne_of_unpair_ne (by simp [cBot, uBot]))
        (frame_strip_edge hi1_lt (by dsimp only [cBot, uBot]; simp))
  have huBot_inj : Injective uBot := fun a b hab ↦ by
    have hval := congrArg (fun x : {v // v ∈ (tarGraphCore φ).vertices} ↦ x.1.unpair) hab
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals exfalso; simp only [uBot, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      unpair_botHi, unpair_botLo, unpair_varL, unpair_varR, Prod.mk.injEq,
      Nat.pair_eq_pair] at hval; omega
  have hcoverBot := degree_six_neighbors_cover hD ht huBot_adj huBot_inj
  have hdir_bot0 : (ν (uBot 0) - ν cBot) / (‖ν (uBot 0) - ν cBot‖ : ℂ) = 1 := by
    have hsub : ν (uBot 0) - ν cBot = 1 := by
      simp only [uBot, cBot, Fin.isValue, Matrix.cons_val_zero]
      rw [(hbot (i + 2) hi2_le).2, (hbot (i + 1) hi1_le).2]
      push_cast; ring
    rw [hsub]; simp
  have hdir_bot3 : (ν (uBot 3) - ν cBot) / (‖ν (uBot 3) - ν cBot‖ : ℂ) = -1 := by
    have hsub : ν (uBot 3) - ν cBot = -1 := by
      simp only [uBot, cBot, Fin.isValue, Matrix.cons_val]
      rw [(hbot i hi_le).2, (hbot (i + 1) hi1_le).2]
      push_cast; ring
    rw [hsub]; simp
  have hdir_bot4 : (ν (uBot 4) - ν cBot) / (‖ν (uBot 4) - ν cBot‖ : ℂ) = -omega6 := by
    have hsub : ν (uBot 4) - ν cBot = -omega6 := by
      simp only [uBot, cBot, Fin.isValue, Matrix.cons_val]
      rw [(hbot (i + 1) hi1_le).1, (hbot (i + 1) hi1_le).2]; ring
    rw [hsub, norm_neg, omega6_norm]; simp
  have hdir_bot5 : (ν (uBot 5) - ν cBot) / (‖ν (uBot 5) - ν cBot‖ : ℂ) = 1 - omega6 := by
    have hsub : ν (uBot 5) - ν cBot = 1 - omega6 := by
      simp only [uBot, cBot, Fin.isValue, Matrix.cons_val]
      rw [(hbot (i + 2) hi2_le).1, (hbot (i + 1) hi1_le).2]
      push_cast; ring
    have hn : ‖(1 : ℂ) - omega6‖ = 1 := by
      rw [← omega6_conj, Complex.norm_conj, omega6_norm]
    rw [hsub, hn]; simp
  -- `r = 1` gives direction `omega6`, which must be attained by `k ∈ {1, 2}`.
  obtain ⟨k₁, hk₁⟩ := hcoverBot 1
  rw [hdir_bot0, one_mul, Fin.val_one, pow_one] at hk₁
  have hk₁_12 : k₁ = 1 ∨ k₁ = 2 := by
    fin_cases k₁
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hk₁
    · exfalso; rw [hdir_bot0] at hk₁
      have := congrArg Complex.re hk₁; simp at this
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso; rw [hdir_bot3] at hk₁
      have := congrArg Complex.re hk₁; simp at this; norm_num at this
    · exfalso; rw [hdir_bot4] at hk₁
      have := congrArg Complex.re hk₁; simp at this; norm_num at this
    · exfalso; rw [hdir_bot5] at hk₁; have := congrArg Complex.im hk₁; simp at this
      have := Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num); linarith
  have he_L0R0 : (tarGraphCore φ).induced.Adj
      ⟨varL i 0, mem_varL hi (Nat.zero_le _)⟩ ⟨varR i 0, mem_varR hi (Nat.zero_le _)⟩ :=
    adj_of_var_mem (ne_of_unpair_ne (by simp)) (var_outer_edge hi (by simp))
  have heq_bot := equilateral_of_pi_div_three_le_tar hD ht (huBot_adj 1) (huBot_adj 2) he_L0R0
  set s : ℝ := ‖ν ⟨varL i 0, mem_varL hi (Nat.zero_le _)⟩ - ν cBot‖
  have hs_pos : 0 < s := norm_pos_iff.mpr (sub_ne_zero.mpr (hD.1.ne (huBot_adj 1).ne.symm))
  have hs_eq : ‖ν ⟨varR i 0, mem_varR hi (Nat.zero_le _)⟩ - ν cBot‖ = s := heq_bot.2.1.symm
  -- Also `r = 2` gives direction `omega6 ^ 2 = omega6 - 1`, attained by the other of `{1, 2}`!
  obtain ⟨k₂, hk₂⟩ := hcoverBot 2
  rw [hdir_bot0, one_mul, show ((2 : Fin 6) : ℕ) = 2 by rfl, omega6_sq] at hk₂
  have hk₂_12 : k₂ = 1 ∨ k₂ = 2 := by
    fin_cases k₂
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hk₂
    · exfalso; rw [hdir_bot0] at hk₂
      have := congrArg Complex.re hk₂; simp at this; norm_num at this
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso; rw [hdir_bot3] at hk₂
      have := congrArg Complex.re hk₂; simp at this; norm_num at this
    · exfalso; rw [hdir_bot4] at hk₂; have := congrArg Complex.im hk₂; simp at this
      have := Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num); linarith
    · exfalso; rw [hdir_bot5] at hk₂; have := congrArg Complex.im hk₂; simp at this
      have := Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num); linarith
  have hk_ne : k₁ ≠ k₂ := fun h ↦ by
    rw [h, hk₂] at hk₁; have := congrArg Complex.re hk₁; simp at this
  have hvec_of_dir : ∀ (k : Fin 6) (d : ℂ),
      (ν (uBot k) - ν cBot) / (‖ν (uBot k) - ν cBot‖ : ℂ) = d →
      ‖ν (uBot k) - ν cBot‖ = s → ν (uBot k) = ν cBot + (s : ℂ) * d := fun k d hd hns ↦ by
    have hns0 : (‖ν (uBot k) - ν cBot‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hns ▸ hs_pos.ne')
    have h1 := (div_eq_iff hns0).mp hd
    rw [hns] at h1; linear_combination h1
  -- Step 2: Connector at `topLo (i + 1)` forces `ν (varApex i) = topLo (i + 1) - c*(2ω - 1)`.
  have hApex_top : ∃ c : ℝ, 0 < c ∧
      ν ⟨varApex i, mem_varApex hi⟩ =
        ((i + 1 : ℕ) : ℂ) + omega6 + ((m : ℂ) - (c : ℂ)) * (2 * omega6 - 1) := by
    let cTop : {v // v ∈ (tarGraphCore φ).vertices} := ⟨topLo (i + 1), mem_topLo hi1_le⟩
    let uTop : Fin 6 → {v // v ∈ (tarGraphCore φ).vertices} :=
      ![⟨topLo (i + 2), mem_topLo hi2_le⟩,
        ⟨topHi (i + 2), mem_topHi hi2_le⟩,
        ⟨topHi (i + 1), mem_topHi hi1_le⟩,
        ⟨topLo i, mem_topLo hi_le⟩,
        ⟨connL i, mem_connL hi⟩,
        ⟨connR i, mem_connR hi⟩]
    have huTop_adj : ∀ k : Fin 6, (tarGraphCore φ).induced.Adj cTop (uTop k) := fun k ↦ by
      fin_cases k
      · exact adj_of_frame_mem (ne_of_unpair_ne (by simp [cTop, uTop]))
          (frame_strip_edge hi1_lt (by dsimp only [cTop, uTop]; simp))
      · exact adj_of_frame_mem (ne_of_unpair_ne (by simp [cTop, uTop]))
          (frame_strip_edge hi1_lt (by dsimp only [cTop, uTop]; simp))
      · exact (adj_of_frame_mem (ne_of_unpair_ne (by simp [cTop, uTop]))
          (frame_strip_edge hi1_lt (by dsimp only [cTop, uTop]; simp))).symm
      · exact (adj_of_frame_mem (ne_of_unpair_ne (by simp [cTop, uTop]))
          (frame_strip_edge hi_lt (by dsimp only [cTop, uTop]; simp))).symm
      · exact adj_of_var_mem (ne_of_unpair_ne (by simp [cTop, uTop]))
          (var_outer_edge hi (by dsimp only [cTop, uTop]; simp))
      · exact adj_of_var_mem (ne_of_unpair_ne (by simp [cTop, uTop]))
          (var_outer_edge hi (by dsimp only [cTop, uTop]; simp))
    have huTop_inj : Injective uTop := fun a b hab ↦ by
      have hval := congrArg (fun x : {v // v ∈ (tarGraphCore φ).vertices} ↦ x.1.unpair) hab
      fin_cases a <;> fin_cases b <;> try rfl
      all_goals exfalso; simp only [uTop, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        unpair_topLo, unpair_topHi, unpair_connL, unpair_connR, Prod.mk.injEq,
        Nat.pair_eq_pair] at hval; omega
    have hcoverTop := degree_six_neighbors_cover hD ht huTop_adj huTop_inj
    have hdt0 : (ν (uTop 0) - ν cTop) / (‖ν (uTop 0) - ν cTop‖ : ℂ) = 1 := by
      have hsub : ν (uTop 0) - ν cTop = 1 := by
        simp only [uTop, cTop, Fin.isValue, Matrix.cons_val_zero]
        rw [(htop (i + 2) hi2_le).1, (htop (i + 1) hi1_le).1]
        push_cast; ring
      rw [hsub]; simp
    have hdt1 : (ν (uTop 1) - ν cTop) / (‖ν (uTop 1) - ν cTop‖ : ℂ) = omega6 := by
      have hsub : ν (uTop 1) - ν cTop = omega6 := by
        simp only [uTop, cTop, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [(htop (i + 2) hi2_le).2, (htop (i + 1) hi1_le).1]
        push_cast; ring
      rw [hsub, omega6_norm]; simp
    have hdt2 : (ν (uTop 2) - ν cTop) / (‖ν (uTop 2) - ν cTop‖ : ℂ) = omega6 - 1 := by
      have hsub : ν (uTop 2) - ν cTop = omega6 - 1 := by
        simp only [uTop, cTop, Fin.isValue, Matrix.cons_val]
        rw [(htop (i + 1) hi1_le).2, (htop (i + 1) hi1_le).1]; ring
      have hn : ‖omega6 - 1‖ = 1 := by
        rw [show omega6 - 1 = -(1 - omega6) by ring, norm_neg, ← omega6_conj,
          Complex.norm_conj, omega6_norm]
      rw [hsub, hn]; simp
    have hdt3 : (ν (uTop 3) - ν cTop) / (‖ν (uTop 3) - ν cTop‖ : ℂ) = -1 := by
      have hsub : ν (uTop 3) - ν cTop = -1 := by
        simp only [uTop, cTop, Fin.isValue, Matrix.cons_val]
        rw [(htop i hi_le).1, (htop (i + 1) hi1_le).1]
        push_cast; ring
      rw [hsub]; simp
    obtain ⟨t₁, ht₁⟩ := hcoverTop 4
    have hpow4 : omega6 ^ 4 = -omega6 := by
      calc omega6 ^ 4 = omega6 ^ 3 * omega6 := by ring
        _ = -omega6 := by rw [omega6_pow_three]; ring
    rw [hdt0, one_mul, show ((4 : Fin 6) : ℕ) = 4 by rfl, hpow4] at ht₁
    have ht₁_45 : t₁ = 4 ∨ t₁ = 5 := by
      fin_cases t₁
      all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at ht₁
      · exfalso; rw [hdt0] at ht₁
        have := congrArg Complex.re ht₁; simp at this; norm_num at this
      · exfalso; rw [hdt1] at ht₁
        have := congrArg Complex.re ht₁; simp at this; norm_num at this
      · exfalso; rw [hdt2] at ht₁; have := congrArg Complex.im ht₁; simp at this
        have := Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num); linarith
      · exfalso; rw [hdt3] at ht₁
        have := congrArg Complex.re ht₁; simp at this
      · exact Or.inl rfl
      · exact Or.inr rfl
    obtain ⟨t₂, ht₂⟩ := hcoverTop 5
    have hpow5 : omega6 ^ 5 = 1 - omega6 := by
      calc omega6 ^ 5 = omega6 ^ 3 * omega6 ^ 2 := by ring
        _ = 1 - omega6 := by rw [omega6_pow_three, omega6_sq]; ring
    rw [hdt0, one_mul, show ((5 : Fin 6) : ℕ) = 5 by rfl, hpow5] at ht₂
    have ht₂_45 : t₂ = 4 ∨ t₂ = 5 := by
      fin_cases t₂
      all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at ht₂
      · exfalso; rw [hdt0] at ht₂
        have := congrArg Complex.re ht₂; simp at this; norm_num at this
      · exfalso; rw [hdt1] at ht₂; have := congrArg Complex.im ht₂; simp at this
        have := Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num); linarith
      · exfalso; rw [hdt2] at ht₂; have := congrArg Complex.im ht₂; simp at this
        have := Real.sqrt_pos.mpr (show (0 : ℝ) < 3 by norm_num); linarith
      · exfalso; rw [hdt3] at ht₂
        have := congrArg Complex.re ht₂; simp at this; norm_num at this
      · exact Or.inl rfl
      · exact Or.inr rfl
    have ht_ne : t₁ ≠ t₂ := fun h ↦ by
      rw [h, ht₂] at ht₁; have := congrArg Complex.re ht₁; simp at this
    have he_cLcR : (tarGraphCore φ).induced.Adj
        ⟨connL i, mem_connL hi⟩ ⟨connR i, mem_connR hi⟩ :=
      adj_of_var_mem (ne_of_unpair_ne (by simp)) (var_outer_edge hi (by simp))
    have heq_top := equilateral_of_pi_div_three_le_tar hD ht (huTop_adj 4) (huTop_adj 5) he_cLcR
    set c : ℝ := ‖ν ⟨connL i, mem_connL hi⟩ - ν cTop‖
    have hc_pos : 0 < c := norm_pos_iff.mpr (sub_ne_zero.mpr (hD.1.ne (huTop_adj 4).ne.symm))
    have hc_eq : ‖ν ⟨connR i, mem_connR hi⟩ - ν cTop‖ = c := heq_top.2.1.symm
    have hvecTop : ∀ (k : Fin 6) (d : ℂ),
        (ν (uTop k) - ν cTop) / (‖ν (uTop k) - ν cTop‖ : ℂ) = d →
        ‖ν (uTop k) - ν cTop‖ = c → ν (uTop k) = ν cTop + (c : ℂ) * d := fun k d hd hnc ↦ by
      have hnc0 : (‖ν (uTop k) - ν cTop‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (hnc ▸ hc_pos.ne')
      have h1 := (div_eq_iff hnc0).mp hd
      rw [hnc] at h1; linear_combination h1
    have he_AcL : (tarGraphCore φ).induced.Adj
        ⟨connL i, mem_connL hi⟩ ⟨varApex i, mem_varApex hi⟩ :=
      (adj_of_var_mem (ne_of_unpair_ne (by simp))
        (var_outer_edge hi (by simp))).symm
    have he_AcR : (tarGraphCore φ).induced.Adj
        ⟨connR i, mem_connR hi⟩ ⟨varApex i, mem_varApex hi⟩ :=
      (adj_of_var_mem (ne_of_unpair_ne (by simp))
        (var_outer_edge hi (by simp))).symm
    have hne_cTop_A : cTop ≠ ⟨varApex i, mem_varApex hi⟩ :=
      fun h ↦ ne_of_unpair_ne (by simp [cTop]) (congrArg Subtype.val h)
    refine ⟨c, hc_pos, ?_⟩
    rcases ht₁_45 with rfl | rfl
    · have ht₂5 : t₂ = 5 := by
        rcases ht₂_45 with h | h
        · exact (ht_ne h.symm).elim
        · exact h
      subst ht₂5
      have hcL := hvecTop 4 (-omega6) ht₁ rfl
      have hcR := hvecTop 5 (1 - omega6) ht₂ hc_eq
      simp only [uTop, Fin.isValue, Matrix.cons_val] at hcL hcR
      have hstep := eq_third_one_sub_omega hD ht cTop he_cLcR he_AcR he_AcL hne_cTop_A
        (by rw [hcL, hcR]; ring)
      rw [hstep, hcL, hcR, (htop (i + 1) hi1_le).1]; ring
    · have ht₂4 : t₂ = 4 := by
        rcases ht₂_45 with h | h
        · exact h
        · exact (ht_ne h.symm).elim
      subst ht₂4
      have hcR := hvecTop 5 (-omega6) ht₁ hc_eq
      have hcL := hvecTop 4 (1 - omega6) ht₂ rfl
      simp only [uTop, Fin.isValue, Matrix.cons_val] at hcL hcR
      have hstep := eq_third_omega hD ht cTop he_cLcR he_AcR he_AcL hne_cTop_A
        (by rw [hcL, hcR]; ring)
      rw [hstep, hcL, hcR, (htop (i + 1) hi1_le).1]; ring
  -- Step 3: Propagate the `H = m + 2` hexagons of variable `i` upwards in both orientations!
  -- Define a unified orientation helper for `flip ∈ {false, true}` (`val = !flip`).
  have hhex_prop : ∀ (val : Bool),
      (ν ⟨varL i 0, mem_varL hi (Nat.zero_le _)⟩ =
          ν cBot + (s : ℂ) * (if val then omega6 - 1 else omega6)) →
      (ν ⟨varR i 0, mem_varR hi (Nat.zero_le _)⟩ =
          ν cBot + (s : ℂ) * (if val then omega6 else omega6 - 1)) →
      (∀ h (hh : h ≤ H),
        ν ⟨varL i h, mem_varL hi hh⟩ =
          ν cBot + (s : ℂ) * (if val then omega6 - 1 else omega6) +
            (h : ℂ) * (s : ℂ) * (2 * omega6 - 1) ∧
        ν ⟨varR i h, mem_varR hi hh⟩ =
          ν cBot + (s : ℂ) * (if val then omega6 else omega6 - 1) +
            (h : ℂ) * (s : ℂ) * (2 * omega6 - 1) ∧
        (∀ hh' : h < H,
          ν ⟨varMid i h, mem_varMid hi hh'⟩ =
            ν cBot + ((h + 1 : ℕ) : ℂ) * (s : ℂ) * (2 * omega6 - 1) ∧
          ν ⟨varPos i h, mem_varPos hi hh'⟩ =
            ν cBot + ((h + 1 : ℕ) : ℂ) * (s : ℂ) * (2 * omega6 - 1) +
              (if val then (s : ℂ) else -(s : ℂ)) ∧
          ν ⟨varNeg i h, mem_varNeg hi hh'⟩ =
            ν cBot + ((h + 1 : ℕ) : ℂ) * (s : ℂ) * (2 * omega6 - 1) +
              (if val then -(s : ℂ) else (s : ℂ)))) ∧
      ν ⟨varApex i, mem_varApex hi⟩ =
        ν cBot + ((H + 1 : ℕ) : ℂ) * (s : ℂ) * (2 * omega6 - 1) := by
    intro val hL0 hR0
    have hbase : ∀ h (hh : h ≤ H),
        ν ⟨varL i h, mem_varL hi hh⟩ =
          ν cBot + (s : ℂ) * (if val then omega6 - 1 else omega6) +
            (h : ℂ) * (s : ℂ) * (2 * omega6 - 1) ∧
        ν ⟨varR i h, mem_varR hi hh⟩ =
          ν cBot + (s : ℂ) * (if val then omega6 else omega6 - 1) +
            (h : ℂ) * (s : ℂ) * (2 * omega6 - 1) ∧
        (∃ b : {v // v ∈ (tarGraphCore φ).vertices},
          (∀ hh' : h < H, b.1 ≠ varMid i h) ∧ b.1 ≠ varApex i ∧
          ν b = ν cBot + (h : ℂ) * (s : ℂ) * (2 * omega6 - 1)) := by
      intro h
      induction h with
      | zero =>
        intro _
        refine ⟨by simpa using hL0, by simpa using hR0,
          ⟨cBot, fun _ ↦ ne_of_unpair_ne (by simp [cBot]),
            ne_of_unpair_ne (by simp [cBot]), by simp⟩⟩
      | succ h ih =>
        intro hh1
        have hh : h < H := by omega
        obtain ⟨hLh, hRh, b, hb_ne_mid, _, hb_val⟩ := ih hh.le
        have he_LR : (tarGraphCore φ).induced.Adj
            ⟨varL i h, mem_varL hi hh.le⟩ ⟨varR i h, mem_varR hi hh.le⟩ :=
          adj_of_var_mem (ne_of_unpair_ne (by simp)) (var_hex_edge hi hh (by simp))
        have he_RM : (tarGraphCore φ).induced.Adj
            ⟨varR i h, mem_varR hi hh.le⟩ ⟨varMid i h, mem_varMid hi hh⟩ :=
          (adj_of_var_mem (ne_of_unpair_ne (by simp))
            (var_hex_edge hi hh (by simp))).symm
        have he_LM : (tarGraphCore φ).induced.Adj
            ⟨varL i h, mem_varL hi hh.le⟩ ⟨varMid i h, mem_varMid hi hh⟩ :=
          (adj_of_var_mem (ne_of_unpair_ne (by simp))
            (var_hex_edge hi hh (by simp))).symm
        have he_MP : (tarGraphCore φ).induced.Adj
            ⟨varMid i h, mem_varMid hi hh⟩ ⟨varPos i h, mem_varPos hi hh⟩ :=
          adj_of_var_mem (ne_of_unpair_ne (by simp)) (var_hex_edge hi hh (by simp))
        have he_RP : (tarGraphCore φ).induced.Adj
            ⟨varR i h, mem_varR hi hh.le⟩ ⟨varPos i h, mem_varPos hi hh⟩ :=
          adj_of_var_mem (ne_of_unpair_ne (by simp)) (var_hex_edge hi hh (by simp))
        have he_PR1 : (tarGraphCore φ).induced.Adj
            ⟨varPos i h, mem_varPos hi hh⟩ ⟨varR i (h + 1), mem_varR hi hh1⟩ :=
          adj_of_var_mem (ne_of_unpair_ne (by simp)) (var_hex_edge hi hh (by simp))
        have he_MR1 : (tarGraphCore φ).induced.Adj
            ⟨varMid i h, mem_varMid hi hh⟩ ⟨varR i (h + 1), mem_varR hi hh1⟩ :=
          adj_of_var_mem (ne_of_unpair_ne (by simp)) (var_hex_edge hi hh (by simp))
        have he_R1L1 : (tarGraphCore φ).induced.Adj
            ⟨varR i (h + 1), mem_varR hi hh1⟩ ⟨varL i (h + 1), mem_varL hi hh1⟩ :=
          adj_of_var_mem (ne_of_unpair_ne (by simp)) (var_hex_edge hi hh (by simp))
        have he_ML1 : (tarGraphCore φ).induced.Adj
            ⟨varMid i h, mem_varMid hi hh⟩ ⟨varL i (h + 1), mem_varL hi hh1⟩ :=
          adj_of_var_mem (ne_of_unpair_ne (by simp)) (var_hex_edge hi hh (by simp))
        cases val
        · -- `val = false` (flipped)
          simp only [Bool.false_eq_true, ↓reduceIte] at hLh hRh ⊢
          have hMid : ν ⟨varMid i h, mem_varMid hi hh⟩ =
              ν cBot + ((h + 1 : ℕ) : ℂ) * (s : ℂ) * (2 * omega6 - 1) := by
            have hstep := eq_third_one_sub_omega hD ht b he_LR he_RM he_LM
              (fun h' ↦ hb_ne_mid hh (congrArg Subtype.val h'))
              (by rw [hb_val, hLh, hRh]; ring)
            rw [hstep, hLh, hRh]; push_cast; ring
          have hPos : ν ⟨varPos i h, mem_varPos hi hh⟩ =
              ν cBot + ((h + 1 : ℕ) : ℂ) * (s : ℂ) * (2 * omega6 - 1) - (s : ℂ) := by
            have hstep := eq_third_one_sub_omega hD ht ⟨varL i h, mem_varL hi hh.le⟩
              he_RM.symm he_RP he_MP
              (fun h' ↦ ne_of_unpair_ne (by simp) (congrArg Subtype.val h'))
              (by rw [hLh, hMid, hRh]; push_cast; linear_combination (s : ℂ) * omega6_sq)
            rw [hstep, hMid, hRh]; push_cast; linear_combination (s : ℂ) * omega6_sq
          have hR1 : ν ⟨varR i (h + 1), mem_varR hi hh1⟩ =
              ν cBot + (s : ℂ) * (omega6 - 1) + ((h + 1 : ℕ) : ℂ) * (s : ℂ) * (2 * omega6 - 1) := by
            have hstep := eq_third_one_sub_omega hD ht ⟨varR i h, mem_varR hi hh.le⟩
              he_MP he_PR1 he_MR1
              (fun h' ↦ ne_of_unpair_ne (by simp) (congrArg Subtype.val h'))
              (by rw [hRh, hMid, hPos]; push_cast; ring)
            rw [hstep, hMid, hPos]; push_cast; ring
          have hL1 : ν ⟨varL i (h + 1), mem_varL hi hh1⟩ =
              ν cBot + (s : ℂ) * omega6 + ((h + 1 : ℕ) : ℂ) * (s : ℂ) * (2 * omega6 - 1) := by
            have hstep := eq_third_one_sub_omega hD ht ⟨varPos i h, mem_varPos hi hh⟩
              he_MR1 he_R1L1 he_ML1
              (fun h' ↦ ne_of_unpair_ne (by simp) (congrArg Subtype.val h'))
              (by rw [hPos, hMid, hR1]; push_cast; linear_combination -(s : ℂ) * omega6_sq)
            rw [hstep, hMid, hR1]; push_cast; linear_combination -(s : ℂ) * omega6_sq
          exact ⟨hL1, hR1, ⟨⟨varMid i h, mem_varMid hi hh⟩,
            fun _ ↦ ne_of_unpair_ne (by simp),
            ne_of_unpair_ne (by simp), hMid⟩⟩
        · -- `val = true` (unflipped)
          simp only [↓reduceIte] at hLh hRh ⊢
          have hMid : ν ⟨varMid i h, mem_varMid hi hh⟩ =
              ν cBot + ((h + 1 : ℕ) : ℂ) * (s : ℂ) * (2 * omega6 - 1) := by
            have hstep := eq_third_omega hD ht b he_LR he_RM he_LM
              (fun h' ↦ hb_ne_mid hh (congrArg Subtype.val h'))
              (by rw [hb_val, hLh, hRh]; ring)
            rw [hstep, hLh, hRh]; push_cast; ring
          have hPos : ν ⟨varPos i h, mem_varPos hi hh⟩ =
              ν cBot + ((h + 1 : ℕ) : ℂ) * (s : ℂ) * (2 * omega6 - 1) + (s : ℂ) := by
            have hstep := eq_third_omega hD ht ⟨varL i h, mem_varL hi hh.le⟩
              he_RM.symm he_RP he_MP
              (fun h' ↦ ne_of_unpair_ne (by simp) (congrArg Subtype.val h'))
              (by rw [hLh, hMid, hRh]; push_cast; linear_combination -(s : ℂ) * omega6_sq)
            rw [hstep, hMid, hRh]; push_cast; linear_combination -(s : ℂ) * omega6_sq
          have hR1 : ν ⟨varR i (h + 1), mem_varR hi hh1⟩ =
              ν cBot + (s : ℂ) * omega6 + ((h + 1 : ℕ) : ℂ) * (s : ℂ) * (2 * omega6 - 1) := by
            have hstep := eq_third_omega hD ht ⟨varR i h, mem_varR hi hh.le⟩
              he_MP he_PR1 he_MR1
              (fun h' ↦ ne_of_unpair_ne (by simp) (congrArg Subtype.val h'))
              (by rw [hRh, hMid, hPos]; push_cast; ring)
            rw [hstep, hMid, hPos]; push_cast; ring
          have hL1 : ν ⟨varL i (h + 1), mem_varL hi hh1⟩ =
              ν cBot + (s : ℂ) * (omega6 - 1) + ((h + 1 : ℕ) : ℂ) * (s : ℂ) * (2 * omega6 - 1) := by
            have hstep := eq_third_omega hD ht ⟨varPos i h, mem_varPos hi hh⟩
              he_MR1 he_R1L1 he_ML1
              (fun h' ↦ ne_of_unpair_ne (by simp) (congrArg Subtype.val h'))
              (by rw [hPos, hMid, hR1]; push_cast; linear_combination (s : ℂ) * omega6_sq)
            rw [hstep, hMid, hR1]; push_cast; linear_combination (s : ℂ) * omega6_sq
          exact ⟨hL1, hR1, ⟨⟨varMid i h, mem_varMid hi hh⟩,
            fun _ ↦ ne_of_unpair_ne (by simp),
            ne_of_unpair_ne (by simp), hMid⟩⟩
    -- Extract `varMid`, `varPos`, `varNeg` for each `h < H`, and `varApex` at `h = H`.
    have hmid_pos_neg : ∀ h (hh : h < H),
        ν ⟨varMid i h, mem_varMid hi hh⟩ =
          ν cBot + ((h + 1 : ℕ) : ℂ) * (s : ℂ) * (2 * omega6 - 1) ∧
        ν ⟨varPos i h, mem_varPos hi hh⟩ =
          ν cBot + ((h + 1 : ℕ) : ℂ) * (s : ℂ) * (2 * omega6 - 1) +
            (if val then (s : ℂ) else -(s : ℂ)) ∧
        ν ⟨varNeg i h, mem_varNeg hi hh⟩ =
          ν cBot + ((h + 1 : ℕ) : ℂ) * (s : ℂ) * (2 * omega6 - 1) +
            (if val then -(s : ℂ) else (s : ℂ)) := by
      intro h hh
      obtain ⟨hLh, hRh, b, hb_ne_mid, _, hb_val⟩ := hbase h hh.le
      obtain ⟨hL1, _, _⟩ := hbase (h + 1) hh
      have he_LR : (tarGraphCore φ).induced.Adj
          ⟨varL i h, mem_varL hi hh.le⟩ ⟨varR i h, mem_varR hi hh.le⟩ :=
        adj_of_var_mem (ne_of_unpair_ne (by simp)) (var_hex_edge hi hh (by simp))
      have he_RM : (tarGraphCore φ).induced.Adj
          ⟨varR i h, mem_varR hi hh.le⟩ ⟨varMid i h, mem_varMid hi hh⟩ :=
        (adj_of_var_mem (ne_of_unpair_ne (by simp))
          (var_hex_edge hi hh (by simp))).symm
      have he_LM : (tarGraphCore φ).induced.Adj
          ⟨varL i h, mem_varL hi hh.le⟩ ⟨varMid i h, mem_varMid hi hh⟩ :=
        (adj_of_var_mem (ne_of_unpair_ne (by simp))
          (var_hex_edge hi hh (by simp))).symm
      have he_MP : (tarGraphCore φ).induced.Adj
          ⟨varMid i h, mem_varMid hi hh⟩ ⟨varPos i h, mem_varPos hi hh⟩ :=
        adj_of_var_mem (ne_of_unpair_ne (by simp)) (var_hex_edge hi hh (by simp))
      have he_RP : (tarGraphCore φ).induced.Adj
          ⟨varR i h, mem_varR hi hh.le⟩ ⟨varPos i h, mem_varPos hi hh⟩ :=
        adj_of_var_mem (ne_of_unpair_ne (by simp)) (var_hex_edge hi hh (by simp))
      have he_MN : (tarGraphCore φ).induced.Adj
          ⟨varMid i h, mem_varMid hi hh⟩ ⟨varNeg i h, mem_varNeg hi hh⟩ :=
        adj_of_var_mem (ne_of_unpair_ne (by simp)) (var_hex_edge hi hh (by simp))
      have he_LN : (tarGraphCore φ).induced.Adj
          ⟨varL i h, mem_varL hi hh.le⟩ ⟨varNeg i h, mem_varNeg hi hh⟩ :=
        (adj_of_var_mem (ne_of_unpair_ne (by simp))
          (var_hex_edge hi hh (by simp))).symm
      cases val
      · simp only [Bool.false_eq_true, ↓reduceIte] at hLh hRh hL1 ⊢
        have hMid : ν ⟨varMid i h, mem_varMid hi hh⟩ =
            ν cBot + ((h + 1 : ℕ) : ℂ) * (s : ℂ) * (2 * omega6 - 1) := by
          have hstep := eq_third_one_sub_omega hD ht b he_LR he_RM he_LM
            (fun h' ↦ hb_ne_mid hh (congrArg Subtype.val h'))
            (by rw [hb_val, hLh, hRh]; ring)
          rw [hstep, hLh, hRh]; push_cast; ring
        have hPos : ν ⟨varPos i h, mem_varPos hi hh⟩ =
            ν cBot + ((h + 1 : ℕ) : ℂ) * (s : ℂ) * (2 * omega6 - 1) + -(s : ℂ) := by
          have hstep := eq_third_one_sub_omega hD ht ⟨varL i h, mem_varL hi hh.le⟩
            he_RM.symm he_RP he_MP
            (fun h' ↦ ne_of_unpair_ne (by simp) (congrArg Subtype.val h'))
            (by rw [hLh, hMid, hRh]; push_cast; linear_combination (s : ℂ) * omega6_sq)
          rw [hstep, hMid, hRh]; push_cast; linear_combination (s : ℂ) * omega6_sq
        have hNeg : ν ⟨varNeg i h, mem_varNeg hi hh⟩ =
            ν cBot + ((h + 1 : ℕ) : ℂ) * (s : ℂ) * (2 * omega6 - 1) + (s : ℂ) := by
          have hstep := eq_third_omega hD ht ⟨varR i h, mem_varR hi hh.le⟩
            he_LM.symm he_LN he_MN
            (fun h' ↦ ne_of_unpair_ne (by simp) (congrArg Subtype.val h'))
            (by rw [hRh, hMid, hLh]; push_cast; linear_combination -(s : ℂ) * omega6_sq)
          rw [hstep, hMid, hLh]; push_cast; linear_combination -(s : ℂ) * omega6_sq
        exact ⟨hMid, hPos, hNeg⟩
      · simp only [↓reduceIte] at hLh hRh hL1 ⊢
        have hMid : ν ⟨varMid i h, mem_varMid hi hh⟩ =
            ν cBot + ((h + 1 : ℕ) : ℂ) * (s : ℂ) * (2 * omega6 - 1) := by
          have hstep := eq_third_omega hD ht b he_LR he_RM he_LM
            (fun h' ↦ hb_ne_mid hh (congrArg Subtype.val h'))
            (by rw [hb_val, hLh, hRh]; ring)
          rw [hstep, hLh, hRh]; push_cast; ring
        have hPos : ν ⟨varPos i h, mem_varPos hi hh⟩ =
            ν cBot + ((h + 1 : ℕ) : ℂ) * (s : ℂ) * (2 * omega6 - 1) + (s : ℂ) := by
          have hstep := eq_third_omega hD ht ⟨varL i h, mem_varL hi hh.le⟩
            he_RM.symm he_RP he_MP
            (fun h' ↦ ne_of_unpair_ne (by simp) (congrArg Subtype.val h'))
            (by rw [hLh, hMid, hRh]; push_cast; linear_combination -(s : ℂ) * omega6_sq)
          rw [hstep, hMid, hRh]; push_cast; linear_combination -(s : ℂ) * omega6_sq
        have hNeg : ν ⟨varNeg i h, mem_varNeg hi hh⟩ =
            ν cBot + ((h + 1 : ℕ) : ℂ) * (s : ℂ) * (2 * omega6 - 1) + -(s : ℂ) := by
          have hstep := eq_third_one_sub_omega hD ht ⟨varR i h, mem_varR hi hh.le⟩
            he_LM.symm he_LN he_MN
            (fun h' ↦ ne_of_unpair_ne (by simp) (congrArg Subtype.val h'))
            (by rw [hRh, hMid, hLh]; push_cast; linear_combination (s : ℂ) * omega6_sq)
          rw [hstep, hMid, hLh]; push_cast; linear_combination (s : ℂ) * omega6_sq
        exact ⟨hMid, hPos, hNeg⟩
    have hApex_bot : ν ⟨varApex i, mem_varApex hi⟩ =
        ν cBot + ((H + 1 : ℕ) : ℂ) * (s : ℂ) * (2 * omega6 - 1) := by
      obtain ⟨hLH, hRH, b, _, hb_ne_apex, hb_val⟩ := hbase H le_rfl
      have hHm1 : H - 1 < H := by omega
      have hHm1_s : H - 1 + 1 = H := by omega
      have he_LH_RH : (tarGraphCore φ).induced.Adj
          ⟨varL i H, mem_varL hi le_rfl⟩ ⟨varR i H, mem_varR hi le_rfl⟩ := by
        refine (adj_of_var_mem (ne_of_unpair_ne (by simp)) ?_).symm
        have h := var_hex_edge (n := n) (m := m) (i := i) (h := H - 1) hi hHm1
          (e := (varR i (H - 1 + 1), varL i (H - 1 + 1))) (by simp)
        rwa [hHm1_s] at h
      have he_RH_A : (tarGraphCore φ).induced.Adj
          ⟨varR i H, mem_varR hi le_rfl⟩ ⟨varApex i, mem_varApex hi⟩ :=
        (adj_of_var_mem (ne_of_unpair_ne (by simp))
          (var_outer_edge hi (by simp [H, m]))).symm
      have he_LH_A : (tarGraphCore φ).induced.Adj
          ⟨varL i H, mem_varL hi le_rfl⟩ ⟨varApex i, mem_varApex hi⟩ :=
        (adj_of_var_mem (ne_of_unpair_ne (by simp))
          (var_outer_edge hi (by simp [H, m]))).symm
      cases val
      · simp only [Bool.false_eq_true, ↓reduceIte] at hLH hRH
        have hstep := eq_third_one_sub_omega hD ht b he_LH_RH he_RH_A he_LH_A
          (fun h' ↦ hb_ne_apex (congrArg Subtype.val h'))
          (by rw [hb_val, hLH, hRH]; ring)
        rw [hstep, hLH, hRH]; push_cast; ring
      · simp only [↓reduceIte] at hLH hRH
        have hstep := eq_third_omega hD ht b he_LH_RH he_RH_A he_LH_A
          (fun h' ↦ hb_ne_apex (congrArg Subtype.val h'))
          (by rw [hb_val, hLH, hRH]; ring)
        rw [hstep, hLH, hRH]; push_cast; ring
    exact ⟨fun h hh ↦ ⟨(hbase h hh).1, (hbase h hh).2.1, fun hh' ↦ hmid_pos_neg h hh'⟩, hApex_bot⟩
  -- Assemble the orientation `val` from `k₁ ∈ {1, 2}` and deduce `(m + 3) * s < m`.
  have finish : ∀ (val : Bool),
      (ν ⟨varL i 0, mem_varL hi (Nat.zero_le _)⟩ =
          ν cBot + (s : ℂ) * (if val then omega6 - 1 else omega6)) →
      (ν ⟨varR i 0, mem_varR hi (Nat.zero_le _)⟩ =
          ν cBot + (s : ℂ) * (if val then omega6 else omega6 - 1)) →
      ∃ (val' : Bool) (s' : ℝ), 0 < s' ∧ ((m + 3 : ℕ) : ℝ) * s' < (m : ℝ) ∧
        ∀ (j : ℕ) (hj : j < m) (pol : Bool), pol ≠ val' →
          ∃ (hlit : litVert i j pol ∈ (tarGraphCore φ).vertices)
            (u₁ u₂ u₃ : {v // v ∈ (tarGraphCore φ).vertices}),
            (∀ j' k', u₁.1 ≠ pathM2 j' k' ∧ u₂.1 ≠ pathM2 j' k' ∧ u₃.1 ≠ pathM2 j' k') ∧
            (tarGraphCore φ).induced.Adj ⟨litVert i j pol, hlit⟩ u₁ ∧
            (tarGraphCore φ).induced.Adj ⟨litVert i j pol, hlit⟩ u₂ ∧
            (tarGraphCore φ).induced.Adj ⟨litVert i j pol, hlit⟩ u₃ ∧
            ν ⟨litVert i j pol, hlit⟩ =
              ((i + 1 : ℕ) : ℂ) + omega6 + ((j + 2 : ℕ) : ℂ) * (s' : ℂ) * (2 * omega6 - 1) -
                (s' : ℂ) ∧
            ν u₁ - ν ⟨litVert i j pol, hlit⟩ = (s' : ℂ) ∧
            ν u₂ - ν ⟨litVert i j pol, hlit⟩ = (s' : ℂ) * omega6 ∧
            ν u₃ - ν ⟨litVert i j pol, hlit⟩ = (s' : ℂ) * starRingEnd ℂ omega6 := by
    intro val hL0 hR0
    obtain ⟨hhex, hApex_bot⟩ := hhex_prop val hL0 hR0
    obtain ⟨c, hc_pos, hApex_top_eq⟩ := hApex_top
    have hcBot_val : ν cBot = ((i + 1 : ℕ) : ℂ) + omega6 := (hbot (i + 1) hi1_le).2
    have hApex_eq : ((H + 1 : ℕ) : ℂ) * (s : ℂ) * (2 * omega6 - 1) =
        ((m : ℂ) - (c : ℂ)) * (2 * omega6 - 1) := by
      have h1 := hApex_bot.symm.trans hApex_top_eq
      rw [hcBot_val] at h1; linear_combination h1
    have hms_lt : ((m + 3 : ℕ) : ℝ) * s < (m : ℝ) := by
      have h2 : (((H + 1 : ℕ) : ℝ) * s) * Real.sqrt 3 = (m - c) * Real.sqrt 3 := by
        have him := congrArg Complex.im hApex_eq
        rw [two_mul_omega6_sub_one] at him
        simpa [Complex.mul_im] using him
      have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have h3 : ((H + 1 : ℕ) : ℝ) * s = (m : ℝ) - c := mul_right_cancel₀ hs3.ne' h2
      have hH3 : H + 1 = m + 3 := rfl
      rw [hH3] at h3; linarith
    refine ⟨val, s, hs_pos, hms_lt, fun j hj pol hpol ↦ ?_⟩
    have hj1 : j + 1 < H := by dsimp only [H]; omega
    have hj2 : j + 2 ≤ H := by dsimp only [H]; omega
    obtain ⟨hLh, hRh, hMPN⟩ := hhex (j + 1) hj1.le
    obtain ⟨hMid, hPos, hNeg⟩ := hMPN hj1
    obtain ⟨hL2, hR2, _⟩ := hhex (j + 2) hj2
    cases val
    · -- `val = false`, so `pol = true` (`litVert = varPos i (j + 1)`).
      have hpol_t : pol = true := by
        cases pol
        · exact (hpol rfl).elim
        · rfl
      subst hpol_t
      have hlit_mem : litVert i j true ∈ (tarGraphCore φ).vertices := mem_varPos hi hj1
      refine ⟨hlit_mem, ⟨varMid i (j + 1), mem_varMid hi hj1⟩,
        ⟨varR i (j + 2), mem_varR hi hj2⟩, ⟨varR i (j + 1), mem_varR hi hj1.le⟩,
        fun _ _ ↦ ⟨ne_of_unpair_ne (by simp), ne_of_unpair_ne (by simp),
          ne_of_unpair_ne (by simp)⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (adj_of_var_mem (ne_of_unpair_ne (by simp))
          (var_hex_edge hi hj1 (by simp))).symm
      · exact adj_of_var_mem (ne_of_unpair_ne (by simp))
          (var_hex_edge hi hj1 (by simp))
      · exact (adj_of_var_mem (ne_of_unpair_ne (by simp))
          (var_hex_edge hi hj1 (by simp))).symm
      · simp only [litVert_true, ↓reduceIte, Bool.false_eq_true] at hPos ⊢
        rw [hPos, hcBot_val]; ring
      · simp only [litVert_true, ↓reduceIte, Bool.false_eq_true] at hPos hMid ⊢
        rw [hPos, hMid]; ring
      · simp only [litVert_true, ↓reduceIte, Bool.false_eq_true] at hPos hR2 ⊢
        rw [hPos, hR2]; ring
      · simp only [litVert_true, ↓reduceIte, Bool.false_eq_true] at hPos hRh ⊢
        rw [hPos, hRh, omega6_conj]; push_cast; ring
    · -- `val = true`, so `pol = false` (`litVert = varNeg i (j + 1)`).
      have hpol_f : pol = false := by
        cases pol
        · rfl
        · exact (hpol rfl).elim
      subst hpol_f
      have hlit_mem : litVert i j false ∈ (tarGraphCore φ).vertices := mem_varNeg hi hj1
      refine ⟨hlit_mem, ⟨varMid i (j + 1), mem_varMid hi hj1⟩,
        ⟨varL i (j + 2), mem_varL hi hj2⟩, ⟨varL i (j + 1), mem_varL hi hj1.le⟩,
        fun _ _ ↦ ⟨ne_of_unpair_ne (by simp), ne_of_unpair_ne (by simp),
          ne_of_unpair_ne (by simp)⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (adj_of_var_mem (ne_of_unpair_ne (by simp))
          (var_hex_edge hi hj1 (by simp))).symm
      · exact (adj_of_var_mem (ne_of_unpair_ne (by simp))
          (var_hex_edge hi hj1 (by simp))).symm
      · exact adj_of_var_mem (ne_of_unpair_ne (by simp))
          (var_hex_edge hi hj1 (by simp))
      · simp only [litVert_false, ↓reduceIte] at hNeg ⊢
        rw [hNeg, hcBot_val]; ring
      · simp only [litVert_false, ↓reduceIte] at hNeg hMid ⊢
        rw [hNeg, hMid]; ring
      · simp only [litVert_false, ↓reduceIte] at hNeg hL2 ⊢
        rw [hNeg, hL2]; ring
      · simp only [litVert_false, ↓reduceIte] at hNeg hLh ⊢
        rw [hNeg, hLh, omega6_conj]; push_cast; ring
  rcases hk₁_12 with rfl | rfl
  · have hk₂2 : k₂ = 2 := by
      rcases hk₂_12 with h | h
      · exact (hk_ne h.symm).elim
      · exact h
    subst hk₂2
    exact finish false (by simpa [uBot] using hvec_of_dir 1 omega6 hk₁ rfl)
      (by simpa [uBot] using hvec_of_dir 2 (omega6 - 1) hk₂ hs_eq)
  · have hk₂1 : k₂ = 1 := by
      rcases hk₂_12 with h | h
      · exact h
      · exact (hk_ne h.symm).elim
    subst hk₂1
    exact finish true (by simpa [uBot] using hvec_of_dir 1 (omega6 - 1) hk₂ rfl)
      (by simpa [uBot] using hvec_of_dir 2 omega6 hk₁ hs_eq)

/-- **Reverse direction of Theorem 2 (`thm:hard`)**: if `tarGraphCore φ ∈ HasTARGeSixty` for a
valid nonempty `EUThreeSAT` formula `φ`, then `φ` is satisfiable. -/
theorem tarGraphCore_sound {φ : CNF ℕ} (hvalid : φ.IsExactThreeDistinct) (hne : φ ≠ [])
    (hmem : tarGraphCore φ ∈ HasTARGeSixty) : φ.Satisfiable := by
  classical
  obtain ⟨ν, hD, ht, h0, h1, hh0⟩ := exists_normalized_tarGraphCore_drawing hmem
  have hbot := bot_strip_coords hD ht h0 h1 hh0
  have hclause := clause_stack_coords hD ht hbot
  have htop := top_strip_coords hne hD ht hclause
  let n := φ.vars.length; let m := φ.length; let K := frameSpan n m
  -- Extract `(val i, s i)` for every `i < n` via `Classical.choose`.
  have hvar : ∀ i (hi : i < n), ∃ (val : Bool) (s : ℝ),
      0 < s ∧ ((m + 3 : ℕ) : ℝ) * s < (m : ℝ) ∧
      ∀ (j : ℕ) (hj : j < m) (pol : Bool), pol ≠ val →
        ∃ (hlit : litVert i j pol ∈ (tarGraphCore φ).vertices)
          (u₁ u₂ u₃ : {v // v ∈ (tarGraphCore φ).vertices}),
          (∀ j' k', u₁.1 ≠ pathM2 j' k' ∧ u₂.1 ≠ pathM2 j' k' ∧ u₃.1 ≠ pathM2 j' k') ∧
          (tarGraphCore φ).induced.Adj ⟨litVert i j pol, hlit⟩ u₁ ∧
          (tarGraphCore φ).induced.Adj ⟨litVert i j pol, hlit⟩ u₂ ∧
          (tarGraphCore φ).induced.Adj ⟨litVert i j pol, hlit⟩ u₃ ∧
          ν ⟨litVert i j pol, hlit⟩ =
            ((i + 1 : ℕ) : ℂ) + omega6 + ((j + 2 : ℕ) : ℂ) * (s : ℂ) * (2 * omega6 - 1) -
              (s : ℂ) ∧
          ν u₁ - ν ⟨litVert i j pol, hlit⟩ = (s : ℂ) ∧
          ν u₂ - ν ⟨litVert i j pol, hlit⟩ = (s : ℂ) * omega6 ∧
          ν u₃ - ν ⟨litVert i j pol, hlit⟩ = (s : ℂ) * starRingEnd ℂ omega6 :=
    fun i hi ↦ var_gadget_coords hne hD ht hbot htop hi
  let σ : ℕ → Bool := fun x ↦
    if hx : x ∈ φ.vars then
      (hvar (φ.vars.idxOf x) (List.idxOf_lt_length_iff.mpr hx)).choose
    else false
  refine ⟨σ, ?_⟩
  rw [CNF.eval_eq_true_iff]
  intro c hc
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
  have hlen3 : φ[j].length = 3 := (hvalid _ (List.getElem_mem hj)).1
  -- Step A: `clVert j` has degree 6, so one of `pathM1 j 0, pathM1 j 1, pathM1 j 2` lies strictly
  -- EAST of `clVert j`!
  let cCl : {v // v ∈ (tarGraphCore φ).vertices} := ⟨clVert j, mem_clVert hj⟩
  let uCl : Fin 6 → {v // v ∈ (tarGraphCore φ).vertices} :=
    ![⟨clCenter j, mem_clCenter hj⟩,
      ⟨clRungR K m j, mem_clRungR hj.le⟩,
      ⟨clRungR K m (j + 1), mem_clRungR hj⟩,
      ⟨pathM1 j 0, mem_pathM1 hj (by omega)⟩,
      ⟨pathM1 j 1, mem_pathM1 hj (by omega)⟩,
      ⟨pathM1 j 2, mem_pathM1 hj (by omega)⟩]
  have hmem_link : ∀ (k : ℕ) (hk : k < 3),
      ((j, k), (φ.vars.idxOf φ[j][k].1, φ[j][k].2)) ∈ clauseLitLinks φ := fun k hk ↦
    mem_clauseLitLinks.mpr ⟨hj, by omega, rfl, rfl⟩
  have huCl_adj : ∀ r : Fin 6, (tarGraphCore φ).induced.Adj cCl (uCl r) := fun r ↦ by
    fin_cases r
    · exact (adj_of_frame_mem (ne_of_unpair_ne (by simp [cCl, uCl]))
        (frame_clause_edge hj (by dsimp only [cCl, uCl]; simp))).symm
    · exact (adj_of_frame_mem (by
        change clRungR K m j ≠ clVert j
        rw [clRungR_eq_ite]; split_ifs <;> exact ne_of_unpair_ne (by simp))
        (frame_clause_edge hj (by dsimp only [cCl, uCl, K, n, m]; simp))).symm
    · exact adj_of_frame_mem (by
        change clVert j ≠ clRungR K m (j + 1)
        rw [clRungR_eq_ite]; split_ifs <;> exact ne_of_unpair_ne (by simp))
        (frame_clause_edge hj (by dsimp only [cCl, uCl, K, n, m]; simp))
    · exact adj_of_path_mem (ne_of_unpair_ne (by simp [cCl, uCl]))
        (mem_tarPathEdges_iff.mpr ⟨_, hmem_link 0 (by omega), Or.inl rfl⟩)
    · exact adj_of_path_mem (ne_of_unpair_ne (by simp [cCl, uCl]))
        (mem_tarPathEdges_iff.mpr ⟨_, hmem_link 1 (by omega), Or.inl rfl⟩)
    · exact adj_of_path_mem (ne_of_unpair_ne (by simp [cCl, uCl]))
        (mem_tarPathEdges_iff.mpr ⟨_, hmem_link 2 (by omega), Or.inl rfl⟩)
  have hne_rung : clRungR K m j ≠ clRungR K m (j + 1) := by
    have hjm : j ≠ m := hj.ne
    rw [clRungR_eq_ite, clRungR_eq_ite]
    simp only [Nat.succ_ne_zero, hjm, ↓reduceIte]
    split_ifs <;> exact ne_of_unpair_ne (by simp)
  have huCl_inj : Injective uCl := fun a b hab ↦ by
    have hval := congrArg Subtype.val hab
    fin_cases a <;> fin_cases b <;> try rfl
    all_goals
      exfalso
      simp only [uCl, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hval
      first
      | exact hne_rung hval
      | exact hne_rung hval.symm
      | (try rw [clRungR_eq_ite] at hval
         try split_ifs at hval
         all_goals exact ne_of_unpair_ne (by simp) hval)
  have hcoverCl := degree_six_neighbors_cover hD ht huCl_adj huCl_inj
  have hKcast : ((K - 1 : ℕ) : ℂ) + 1 = (K : ℂ) := by
    exact_mod_cast (show K - 1 + 1 = K by dsimp only [K]; rw [frameSpan_eq_add]; omega)
  have hdCl0 : (ν (uCl 0) - ν cCl) / (‖ν (uCl 0) - ν cCl‖ : ℂ) = -1 := by
    have hsub : ν (uCl 0) - ν cCl = -1 := by
      simp only [uCl, cCl, Fin.isValue, Matrix.cons_val_zero]
      rw [(hclause.2 j hj).1, (hclause.2 j hj).2, ← hKcast]; ring
    rw [hsub]; simp
  have hdCl1 : (ν (uCl 1) - ν cCl) / (‖ν (uCl 1) - ν cCl‖ : ℂ) = -omega6 := by
    have hsub : ν (uCl 1) - ν cCl = -omega6 := by
      simp only [uCl, cCl, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [(hclause.1 j hj.le).2, (hclause.2 j hj).2]; ring
    rw [hsub, norm_neg, omega6_norm]; simp
  have hdCl2 : (ν (uCl 2) - ν cCl) / (‖ν (uCl 2) - ν cCl‖ : ℂ) = omega6 - 1 := by
    have hsub : ν (uCl 2) - ν cCl = omega6 - 1 := by
      simp only [uCl, cCl, Fin.isValue, Matrix.cons_val]
      rw [(hclause.1 (j + 1) hj).2, (hclause.2 j hj).2]; push_cast; ring
    have hn : ‖omega6 - 1‖ = 1 := by
      rw [show omega6 - 1 = -(1 - omega6) by ring, norm_neg, ← omega6_conj,
        Complex.norm_conj, omega6_norm]
    rw [hsub, hn]; simp
  obtain ⟨rEast, hrEast⟩ := hcoverCl 3
  rw [hdCl0, show ((3 : Fin 6) : ℕ) = 3 by rfl, omega6_pow_three, neg_one_mul, neg_neg] at hrEast
  have hex_k : ∃ (k : ℕ) (hk : k < 3),
      ∃ t : ℝ, 0 < t ∧ ν ⟨pathM1 j k, mem_pathM1 hj (by omega)⟩ = ν cCl + (t : ℂ) := by
    have hmk : ∀ (r : Fin 6) (k : ℕ) (hk : k < 3),
        uCl r = ⟨pathM1 j k, mem_pathM1 hj (by omega)⟩ →
        (ν (uCl r) - ν cCl) / (‖ν (uCl r) - ν cCl‖ : ℂ) = 1 →
        ∃ t : ℝ, 0 < t ∧ ν ⟨pathM1 j k, mem_pathM1 hj (by omega)⟩ = ν cCl + (t : ℂ) := by
      intro r k hk hu hdir
      set t := ‖ν (uCl r) - ν cCl‖
      have ht_pos : 0 < t := norm_pos_iff.mpr (sub_ne_zero.mpr (hD.1.ne (huCl_adj r).ne.symm))
      have h1 := (div_eq_iff (Complex.ofReal_ne_zero.mpr ht_pos.ne')).mp hdir
      rw [one_mul, hu] at h1
      exact ⟨t, ht_pos, by linear_combination h1⟩
    fin_cases rEast
    all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] at hrEast
    · exfalso; rw [hdCl0] at hrEast; have := congrArg Complex.re hrEast; norm_num at this
    · exfalso; rw [hdCl1] at hrEast
      have := congrArg Complex.re hrEast; simp at this; norm_num at this
    · exfalso; rw [hdCl2] at hrEast
      have := congrArg Complex.re hrEast; simp at this; norm_num at this
    · exact ⟨0, by omega, hmk 3 0 (by omega) rfl hrEast⟩
    · exact ⟨1, by omega, hmk 4 1 (by omega) rfl hrEast⟩
    · exact ⟨2, by omega, hmk 5 2 (by omega) rfl hrEast⟩
  obtain ⟨k, hk, t, ht_pos, hM1_eq⟩ := hex_k
  -- Show literal `φ[j][k]` MUST evaluate to `true` under `σ`!
  rw [Clause.eval_eq_true_iff]
  refine ⟨φ[j][k], List.getElem_mem (by omega), ?_⟩
  set x := φ[j][k].1
  set pol := φ[j][k].2
  have hx_mem : x ∈ φ.vars := by
    rw [CNF.mem_vars]
    exact ⟨φ[j], List.getElem_mem hj, pol, List.getElem_mem (by omega)⟩
  set i := φ.vars.idxOf x
  have hi : i < n := List.idxOf_lt_length_iff.mpr hx_mem
  have hσx : σ x = (hvar i hi).choose := by
    simp only [σ, i, hx_mem, ↓reduceDIte]
  rw [show σ φ[j][k].1 = (hvar i hi).choose from hσx]
  by_contra hpol_ne
  have hpol_ne' : pol ≠ (hvar i hi).choose := fun h ↦ hpol_ne h.symm
  -- Contradiction via `L₁` and `L₂` on the 3-edge path `clVert j — M₁ — M₂ — litVert i j pol`!
  obtain ⟨s, hs_pos, hms_lt, hleft⟩ := (hvar i hi).choose_spec
  obtain ⟨hlit, u₁, u₂, u₃, hne_m2, hadj1, hadj2, hadj3, hlit_pos, hu1, hu2, hu3⟩ :=
    hleft j hj pol hpol_ne'
  let vM1 : {v // v ∈ (tarGraphCore φ).vertices} := ⟨pathM1 j k, mem_pathM1 hj (by omega)⟩
  let vM2 : {v // v ∈ (tarGraphCore φ).vertices} := ⟨pathM2 j k, mem_pathM2 hj (by omega)⟩
  let vLit : {v // v ∈ (tarGraphCore φ).vertices} := ⟨litVert i j pol, hlit⟩
  have hCl_M1 : (tarGraphCore φ).induced.Adj cCl vM1 :=
    adj_of_path_mem (ne_of_unpair_ne (by simp [cCl, vM1]))
      (mem_tarPathEdges_iff.mpr ⟨_, hmem_link k hk, Or.inl rfl⟩)
  have hM1_M2 : (tarGraphCore φ).induced.Adj vM1 vM2 :=
    adj_of_path_mem (ne_of_unpair_ne (by simp [vM1, vM2]))
      (mem_tarPathEdges_iff.mpr ⟨_, hmem_link k hk, Or.inr (Or.inl rfl)⟩)
  have hM2_Lit : (tarGraphCore φ).induced.Adj vM2 vLit :=
    adj_of_path_mem (by
      change pathM2 j k ≠ litVert i j pol
      cases pol <;> exact ne_of_unpair_ne (by simp))
      (mem_tarPathEdges_iff.mpr ⟨_, hmem_link k hk, Or.inr (Or.inr rfl)⟩)
  -- At `M₁`: ray to `clVert j` is `-t` (`-1` direction), so `L₁(M₂ - M₁) ≥ 0 ∨ L₂(M₂ - M₁) ≥ 0`.
  have hM1_ge : 0 ≤ lineCoord1 (ν vM2 - ν vM1) ∨ 0 ≤ lineCoord2 (ν vM2 - ν vM1) := by
    have hang_raw := ht.trans (totalAngularResolution_le_incidentAngle hCl_M1.symm hM1_M2
      (fun h ↦ ne_of_unpair_ne (by simp [cCl, vM2]) (congrArg Subtype.val h)))
    have hvec1 : ν cCl - ν vM1 = t • (-1 : ℂ) := by
      rw [hM1_eq, Complex.real_smul]; ring
    rw [incidentAngle_eq_angle, hvec1,
      InnerProductGeometry.angle_smul_left_of_pos _ _ ht_pos] at hang_raw
    exact zero_le_lineCoord_of_angle_neg_one (sub_ne_zero.mpr (hD.1.ne hM1_M2.ne.symm)) hang_raw
  -- At `vLit`: gadget neighbors at `+s, +s*ω, +s*ω̄`, so `L₁(M₂ - vLit) ≤ 0 ∧ L₂(M₂ - vLit) ≤ 0`.
  have hLit_le : lineCoord1 (ν vM2 - ν vLit) ≤ 0 ∧ lineCoord2 (ν vM2 - ν vLit) ≤ 0 := by
    have hang_of : ∀ {w : {v // v ∈ (tarGraphCore φ).vertices}} {d : ℂ},
        (tarGraphCore φ).induced.Adj vLit w → ν w - ν vLit = (s : ℂ) * d → w ≠ vM2 →
        Real.pi / 3 ≤ InnerProductGeometry.angle d (ν vM2 - ν vLit) := by
      intro w d hadj hd hne'
      have h := ht.trans (totalAngularResolution_le_incidentAngle hadj hM2_Lit.symm hne')
      rw [incidentAngle_eq_angle, hd, ← Complex.real_smul,
        InnerProductGeometry.angle_smul_left_of_pos _ _ hs_pos] at h
      exact h
    exact lineCoords_le_zero_of_left_literal (sub_ne_zero.mpr (hD.1.ne hM2_Lit.ne))
      (hang_of hadj1 (by simpa using hu1) (fun h ↦ (hne_m2 j k).1 (congrArg Subtype.val h)))
      (hang_of hadj2 hu2 (fun h ↦ (hne_m2 j k).2.1 (congrArg Subtype.val h)))
      (hang_of hadj3 hu3 (fun h ↦ (hne_m2 j k).2.2 (congrArg Subtype.val h)))
  -- Compute exact `L₁` and `L₂` of `clVert j` and `vLit`!
  have hL1_nat : ∀ a : ℕ, lineCoord1 (a : ℂ) = (a : ℝ) := fun a ↦ by
    rw [← Complex.ofReal_natCast, lineCoord1_ofReal]
  have hL2_nat : ∀ a : ℕ, lineCoord2 (a : ℂ) = (a : ℝ) := fun a ↦ by
    rw [← Complex.ofReal_natCast, lineCoord2_ofReal]
  have hL1_cl : lineCoord1 (ν cCl) = (K : ℝ) - (j : ℝ) := by
    rw [(hclause.2 j hj).2, lineCoord1_add, lineCoord1_add, hL1_nat,
      show (j : ℂ) * (2 * omega6 - 1) =
        ((j : ℂ) * omega6 + (j : ℂ) * omega6) - (j : ℂ) by ring,
      show (2 : ℂ) * omega6 = omega6 + omega6 by ring, lineCoord1_add, lineCoord1_omega6]
    have hjm : lineCoord1 ((j : ℂ) * omega6) = 0 := by
      simp only [lineCoord1_eq_re_im, Complex.mul_re, Complex.mul_im, Complex.natCast_re,
        Complex.natCast_im, zero_mul, sub_zero, add_zero]
      have h0 := lineCoord1_omega6; rw [lineCoord1_eq_re_im] at h0
      have : (j : ℝ) * omega6.re - (j : ℝ) * omega6.im / Real.sqrt 3 =
          (j : ℝ) * (omega6.re - omega6.im / Real.sqrt 3) := by ring
      rw [this, h0, mul_zero]
    rw [lineCoord1_sub, lineCoord1_add, hjm, hL1_nat]; ring
  have hL2_cl : lineCoord2 (ν cCl) = (K : ℝ) + (j : ℝ) + 2 := by
    rw [(hclause.2 j hj).2, lineCoord2_add, lineCoord2_add, hL2_nat,
      show (j : ℂ) * (2 * omega6 - 1) =
        ((j : ℂ) * omega6 + (j : ℂ) * omega6) - (j : ℂ) by ring,
      show (2 : ℂ) * omega6 = omega6 + omega6 by ring, lineCoord2_add, lineCoord2_omega6]
    have hjm : lineCoord2 ((j : ℂ) * omega6) = (j : ℝ) := by
      simp only [lineCoord2_eq_re_im, Complex.mul_re, Complex.mul_im, Complex.natCast_re,
        Complex.natCast_im, zero_mul, sub_zero, add_zero]
      have h0 := lineCoord2_omega6; rw [lineCoord2_eq_re_im] at h0
      have : (j : ℝ) * omega6.re + (j : ℝ) * omega6.im / Real.sqrt 3 =
          (j : ℝ) * (omega6.re + omega6.im / Real.sqrt 3) := by ring
      rw [this, h0, mul_one]
    rw [lineCoord2_sub, lineCoord2_add, hjm, hL2_nat]; ring
  have hL1_lit : lineCoord1 (ν vLit) = (i + 1 : ℝ) - ((j + 3 : ℕ) : ℝ) * s := by
    rw [hlit_pos, lineCoord1_sub, lineCoord1_add, lineCoord1_add, hL1_nat,
      lineCoord1_omega6, lineCoord1_ofReal]
    have hterm : lineCoord1 (((j + 2 : ℕ) : ℂ) * (s : ℂ) * (2 * omega6 - 1)) =
        -(((j + 2 : ℕ) : ℝ) * s) := by
      rw [two_mul_omega6_sub_one]
      have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      simp only [lineCoord1_eq_re_im, Complex.mul_re, Complex.mul_im, Complex.natCast_re,
        Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, sub_zero, add_zero, mul_one]
      field_simp [hs3]; ring
    rw [hterm]; push_cast; ring
  have hL2_lit : lineCoord2 (ν vLit) = (i + 2 : ℝ) + ((j + 1 : ℕ) : ℝ) * s := by
    rw [hlit_pos, lineCoord2_sub, lineCoord2_add, lineCoord2_add, hL2_nat,
      lineCoord2_omega6, lineCoord2_ofReal]
    have hterm : lineCoord2 (((j + 2 : ℕ) : ℂ) * (s : ℂ) * (2 * omega6 - 1)) =
        (((j + 2 : ℕ) : ℝ) * s) := by
      rw [two_mul_omega6_sub_one]
      have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      simp only [lineCoord2_eq_re_im, Complex.mul_re, Complex.mul_im, Complex.natCast_re,
        Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_zero, zero_mul, sub_zero, add_zero, mul_one]
      field_simp [hs3]; ring
    rw [hterm]; push_cast; ring
  have hL1_M1 : lineCoord1 (ν vM1) = lineCoord1 (ν cCl) + t := by
    rw [hM1_eq, lineCoord1_add, lineCoord1_ofReal]
  have hL2_M1 : lineCoord2 (ν vM1) = lineCoord2 (ν cCl) + t := by
    rw [hM1_eq, lineCoord2_add, lineCoord2_ofReal]
  have hK_eq : (K : ℝ) = (n : ℝ) + (m : ℝ) + 2 := by
    dsimp only [K]; rw [frameSpan_eq_add]; push_cast; ring
  have hi_le : (i : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hi
  have hj_le : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hj
  have hjs_lt : ((j + 1 : ℕ) : ℝ) * s < (m : ℝ) := by
    have h1 : ((j + 1 : ℕ) : ℝ) ≤ ((m + 3 : ℕ) : ℝ) := by
      exact_mod_cast (show j + 1 ≤ m + 3 by omega)
    nlinarith
  rcases hM1_ge with h1 | h2
  · rw [lineCoord1_sub] at h1
    have h1' := hLit_le.1; rw [lineCoord1_sub] at h1'
    have hpos3 : 0 < ((j + 3 : ℕ) : ℝ) * s := by positivity
    linarith
  · rw [lineCoord2_sub] at h2
    have h2' := hLit_le.2; rw [lineCoord2_sub] at h2'
    linarith

end ReverseReduction

end Papers.arxiv_1908_06504

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Craig Gidney, "Approximate encoded
   permutations and piecewise quantum adders", arXiv:1905.08488,
   https://arxiv.org/abs/1905.08488. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1905_08488.CosetRepresentation
import Papers.arxiv_1905_08488.Subadditivity
import Mathlib.Data.Int.ModEq
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oblivious Carry Runways and Nested Runway Deviation

This module formalizes Section 4 of Craig Gidney,
*Approximate encoded permutations and piecewise quantum adders* (`arXiv:1905.08488`):

* `Papers.arxiv_1905_08488.runwayEncoder`: the reversible oblivious carry runway encoder
  `f(g, c) = ((g mod 2^p) + 2^p c, (⌊g / 2^p⌋ - c) mod 2^{n - p})` and its inverse
  `f⁻¹(e₀, e₁) = ((e₀ + 2^p e₁) mod 2^n, ⌊e₀ / 2^p⌋)`.
* `Papers.arxiv_1905_08488.runway`: the oblivious carry runway approximate encoded addition
  family `RUN_{k, p, m, n}` (Section 4, Definition 4.1).
* `Papers.arxiv_1905_08488.oblivious_runway_deviation`: Theorem 4.2
  (`theorem:oblivious-runway-deviation`), `Dev(RUN_{k, p, m, n}) ≤ 2^{-m}`.
* `Papers.arxiv_1905_08488.addRunways` and `Papers.arxiv_1905_08488.nestedRunwayCoset`:
  iterated concatenation `RUN_{k₀,p₀,m,n₀} *' ... *' RUN_{k_{r-1},p_{r-1},m,n_{r-1}} * COM_{k,N,m}`
  with compatible first-piece offsets `k_j = k mod 2^{p_{j+1}}`.
* `Papers.arxiv_1905_08488.nested_runway_deviation`: Theorem 4.3
  (`theorem:nested-runway-deviation`), deviation at most `(r + 1) / 2^m`.
* `Papers.arxiv_1905_08488.nested_runway_same_offset_incompatible`: concrete witness
  documenting why outer runways in `theorem:nested-runway-deviation` require the reduced
  first-piece offset `k mod 2^{p_{j+1}}` rather than the raw offset `k`
  (see `README.md`, Formalization Notes).
-/

public section

namespace Papers.arxiv_1905_08488

section SingleRunway

/-- Congruence lifting from `ZMod (2^(n - p))` to `ZMod (2^n)` after multiplying by `2^p`. -/
private theorem pow_mul_zmod_val_intCast {p n : ℕ} (hp : p ≤ n)
    (z : ZMod (2 ^ (n - p))) (y : ℤ) (h : (y : ZMod (2 ^ (n - p))) = z) :
    ((2 ^ p : ℤ) * (z.val : ℤ) : ZMod (2 ^ n)) = ((2 ^ p : ℤ) * y : ZMod (2 ^ n)) := by
  have hcast : ((z.val : ℤ) : ZMod (2 ^ (n - p))) = (y : ZMod (2 ^ (n - p))) := by
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using h.symm
  have hdvd : (2 ^ (n - p) : ℤ) ∣ y - (z.val : ℤ) := by
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub (z.val : ℤ) y (2 ^ (n - p))).mp hcast
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hd
  have hmul : (2 ^ n : ℤ) ∣ (2 ^ p : ℤ) * y - (2 ^ p : ℤ) * (z.val : ℤ) := by
    have hpow : (2 ^ n : ℤ) = (2 ^ p : ℤ) * (2 ^ (n - p) : ℤ) := by
      rw [← pow_add, Nat.add_sub_of_le hp]
    rw [hpow, ← mul_sub]
    exact mul_dvd_mul_left (2 ^ p : ℤ) hdvd
  have hres := (ZMod.intCast_eq_intCast_iff_dvd_sub ((2 ^ p : ℤ) * (z.val : ℤ))
    ((2 ^ p : ℤ) * y) (2 ^ n)).mpr (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hmul)
  simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hres

/-- Reversible encoder `f : (ZMod (2^n) × ZMod (2^m)) ⊕ Empty ≃ ZMod (2^(p+m)) × ZMod (2^(n-p))`
of an oblivious carry runway of length `m` at bit position `p ≤ n` (Section 4, Definition 4.1). -/
def runwayEncoder (p m n : ℕ) (hp : p ≤ n) :
    (ZMod (2 ^ n) × ZMod (2 ^ m)) ⊕ Empty ≃ ZMod (2 ^ (p + m)) × ZMod (2 ^ (n - p)) where
  toFun
    | .inl (g, c) =>
        (((g.val % 2 ^ p + 2 ^ p * c.val : ℕ) : ZMod (2 ^ (p + m))),
         ((g.val / 2 ^ p : ℕ) : ZMod (2 ^ (n - p))) - ((c.val : ℕ) : ZMod (2 ^ (n - p))))
    | .inr l => l.elim
  invFun e :=
    .inl
      (((e.1.val + 2 ^ p * e.2.val : ℕ) : ZMod (2 ^ n)),
       ((e.1.val / 2 ^ p : ℕ) : ZMod (2 ^ m)))
  left_inv x := by
    cases x with
    | inr l => exact l.elim
    | inl pair =>
        rcases pair with ⟨g, c⟩
        have h2p_pos : 0 < 2 ^ p := pow_pos (by norm_num) p
        have hlt_e0 : g.val % 2 ^ p + 2 ^ p * c.val < 2 ^ (p + m) := by
          have hmod : g.val % 2 ^ p < 2 ^ p := Nat.mod_lt _ h2p_pos
          have hc : c.val < 2 ^ m := c.val_lt
          have hmul : 2 ^ p * (c.val + 1) ≤ 2 ^ p * 2 ^ m := Nat.mul_le_mul_left _ hc
          rw [pow_add]
          nlinarith
        have he0_val : (((g.val % 2 ^ p + 2 ^ p * c.val : ℕ) : ZMod (2 ^ (p + m)))).val =
            g.val % 2 ^ p + 2 ^ p * c.val := ZMod.val_natCast_of_lt hlt_e0
        dsimp only
        congr 1
        refine Prod.ext ?_ ?_
        · let q : ℕ := g.val / 2 ^ p
          let r : ℕ := g.val % 2 ^ p
          let e₁ : ZMod (2 ^ (n - p)) := (q : ZMod (2 ^ (n - p))) - (c.val : ZMod (2 ^ (n - p)))
          have he₁_eq : (((q : ℤ) - (c.val : ℤ) : ℤ) : ZMod (2 ^ (n - p))) = e₁ := by
            simp only [e₁, Int.cast_sub, Int.cast_natCast]
          have hlift := pow_mul_zmod_val_intCast hp e₁ ((q : ℤ) - (c.val : ℤ)) he₁_eq
          change (((((r + 2 ^ p * c.val : ℕ) : ZMod (2 ^ (p + m)))).val +
              2 ^ p * e₁.val : ℕ) : ZMod (2 ^ n)) = g
          rw [he0_val]
          have hcast_eq :
              (((r + 2 ^ p * c.val + 2 ^ p * e₁.val : ℕ) : ZMod (2 ^ n))) =
              (((r : ℤ) : ZMod (2 ^ n)) + ((2 ^ p : ℤ) * (c.val : ℤ) : ZMod (2 ^ n)) +
                ((2 ^ p : ℤ) * (e₁.val : ℤ) : ZMod (2 ^ n))) := by
            push_cast
            rfl
          rw [hcast_eq, hlift]
          have hdiv : ((r : ℤ) + (2 ^ p : ℤ) * (c.val : ℤ) +
              (2 ^ p : ℤ) * ((q : ℤ) - (c.val : ℤ))) = (g.val : ℤ) := by
            have hnat : r + 2 ^ p * q = g.val := Nat.mod_add_div g.val (2 ^ p)
            have hint : (r : ℤ) + (2 ^ p : ℤ) * (q : ℤ) = (g.val : ℤ) := by
              exact_mod_cast hnat
            linarith
          have hsum : (((r : ℤ) + (2 ^ p : ℤ) * (c.val : ℤ) +
              (2 ^ p : ℤ) * ((q : ℤ) - (c.val : ℤ)) : ℤ) : ZMod (2 ^ n)) =
              ((g.val : ℤ) : ZMod (2 ^ n)) := congrArg Int.cast hdiv
          push_cast at hsum ⊢
          simpa only [ZMod.natCast_zmod_val] using hsum
        · change (((((g.val % 2 ^ p + 2 ^ p * c.val : ℕ) : ZMod (2 ^ (p + m)))).val / 2 ^ p : ℕ) :
              ZMod (2 ^ m)) = c
          rw [he0_val, mul_comm (2 ^ p) c.val, Nat.add_mul_div_right _ _ h2p_pos,
            Nat.div_eq_of_lt (Nat.mod_lt _ h2p_pos), zero_add, ZMod.natCast_zmod_val]
  right_inv e := by
    rcases e with ⟨e₀, e₁⟩
    have h2p_pos : 0 < 2 ^ p := pow_pos (by norm_num) p
    have hdiv_lt : e₀.val / 2 ^ p < 2 ^ m := by
      have he₀_lt : e₀.val < 2 ^ p * 2 ^ m := by
        simpa only [pow_add] using e₀.val_lt
      exact (Nat.div_lt_iff_lt_mul h2p_pos).mpr (by linarith)
    have hc_val : (((e₀.val / 2 ^ p : ℕ) : ZMod (2 ^ m))).val = e₀.val / 2 ^ p :=
      ZMod.val_natCast_of_lt hdiv_lt
    have hg_val : (((e₀.val + 2 ^ p * e₁.val : ℕ) : ZMod (2 ^ n))).val =
        (e₀.val + 2 ^ p * e₁.val) % 2 ^ n := ZMod.val_natCast (2 ^ n) _
    have hpow_n : 2 ^ n = 2 ^ p * 2 ^ (n - p) := by
      rw [← pow_add, Nat.add_sub_of_le hp]
    refine Prod.ext ?_ ?_
    · change ((((e₀.val + 2 ^ p * e₁.val : ℕ) : ZMod (2 ^ n)).val % 2 ^ p +
          2 ^ p * (((e₀.val / 2 ^ p : ℕ) : ZMod (2 ^ m))).val : ℕ) : ZMod (2 ^ (p + m))) = e₀
      rw [hg_val, hc_val]
      have hmod : (e₀.val + 2 ^ p * e₁.val) % 2 ^ n % 2 ^ p = e₀.val % 2 ^ p := by
        rw [hpow_n, Nat.mod_mul_right_mod, mul_comm (2 ^ p) e₁.val, Nat.add_mul_mod_self_right]
      rw [hmod, Nat.mod_add_div, ZMod.natCast_zmod_val]
    · change (((((e₀.val + 2 ^ p * e₁.val : ℕ) : ZMod (2 ^ n))).val / 2 ^ p : ℕ) :
          ZMod (2 ^ (n - p))) -
        (((((e₀.val / 2 ^ p : ℕ) : ZMod (2 ^ m))).val : ℕ) : ZMod (2 ^ (n - p))) = e₁
      rw [hg_val, hc_val]
      have hdiv : (e₀.val + 2 ^ p * e₁.val) % 2 ^ n / 2 ^ p =
          (e₀.val / 2 ^ p + e₁.val) % 2 ^ (n - p) := by
        rw [hpow_n, Nat.mod_mul_right_div_self, mul_comm (2 ^ p) e₁.val,
          Nat.add_mul_div_right _ _ h2p_pos]
      rw [hdiv, ZMod.natCast_mod, Nat.cast_add, add_sub_cancel_left, ZMod.natCast_zmod_val]

@[simp]
theorem runwayEncoder_inl (p m n : ℕ) (hp : p ≤ n) (g : ZMod (2 ^ n)) (c : ZMod (2 ^ m)) :
    runwayEncoder p m n hp (.inl (g, c)) =
      (((g.val % 2 ^ p + 2 ^ p * c.val : ℕ) : ZMod (2 ^ (p + m))),
       ((g.val / 2 ^ p : ℕ) : ZMod (2 ^ (n - p))) - ((c.val : ℕ) : ZMod (2 ^ (n - p)))) := by rfl

@[simp]
theorem runwayEncoder_symm (p m n : ℕ) (hp : p ≤ n)
    (e : ZMod (2 ^ (p + m)) × ZMod (2 ^ (n - p))) :
    (runwayEncoder p m n hp).symm e =
      .inl (((e.1.val + 2 ^ p * e.2.val : ℕ) : ZMod (2 ^ n)),
        ((e.1.val / 2 ^ p : ℕ) : ZMod (2 ^ m))) := by rfl

/-- **Definition 4.1**: The *oblivious carry runway* approximate encoded addition
`RUN_{k, p, m, n}` with offset `k ∈ ℤ`, runway position `p ≤ n` (generalizing `p ≤ n - m`),
runway length `m`, and register length `n` (`main.tex:643-656`). -/
def runway (k : ℤ) (p m n : ℕ) (hp : p ≤ n) :
    ApproxEncodedPerm (ZMod (2 ^ n)) (ZMod (2 ^ (p + m)) × ZMod (2 ^ (n - p)))
      (ZMod (2 ^ m)) Empty where
  unencodedPerm := Equiv.addRight (k : ZMod (2 ^ n))
  encodedPerm :=
    (Equiv.addRight ((k % (2 ^ p : ℤ) : ℤ) : ZMod (2 ^ (p + m)))).prodCongr
      (Equiv.addRight ((k / (2 ^ p : ℤ) : ℤ) : ZMod (2 ^ (n - p))))
  encoder := runwayEncoder p m n hp

@[simp]
theorem runway_unencodedPerm (k : ℤ) (p m n : ℕ) (hp : p ≤ n) :
    (runway k p m n hp).unencodedPerm = Equiv.addRight (k : ZMod (2 ^ n)) := by rfl

@[simp]
theorem runway_encodedPerm (k : ℤ) (p m n : ℕ) (hp : p ≤ n) :
    (runway k p m n hp).encodedPerm =
      (Equiv.addRight ((k % (2 ^ p : ℤ) : ℤ) : ZMod (2 ^ (p + m)))).prodCongr
        (Equiv.addRight ((k / (2 ^ p : ℤ) : ℤ) : ZMod (2 ^ (n - p)))) := by rfl

@[simp]
theorem runway_encoder (k : ℤ) (p m n : ℕ) (hp : p ≤ n) :
    (runway k p m n hp).encoder = runwayEncoder p m n hp := by rfl

/-- Every non-maximal runway coset value `c ≠ 2^m - 1` avoids overflow and therefore does not
deviate under `RUN_{k, p, m, n}` (`main.tex:680-736`). -/
theorem deviated_runway_subset (k : ℤ) (p m n : ℕ) (hp : p ≤ n) (g : ZMod (2 ^ n)) :
    (runway k p m n hp).deviated g ⊆ {((2 ^ m - 1 : ℕ) : ZMod (2 ^ m))} := by
  intro c hc
  rw [Set.mem_singleton_iff]
  by_contra hne
  have h2p_pos : 0 < 2 ^ p := pow_pos (by norm_num) p
  have h2p_int_pos : (0 : ℤ) < (2 ^ p : ℤ) := by positivity
  have h2m_pos : 0 < 2 ^ m := pow_pos (by norm_num) m
  have hc_lt : c.val < 2 ^ m := c.val_lt
  have hc_val_ne : c.val ≠ 2 ^ m - 1 := by
    intro hval
    apply hne
    rw [← ZMod.natCast_zmod_val c, hval]
  have hc_le : c.val + 2 ≤ 2 ^ m := by omega
  have hk0_nonneg : 0 ≤ k % (2 ^ p : ℤ) := Int.emod_nonneg k h2p_int_pos.ne'
  have hk0_lt_int : k % (2 ^ p : ℤ) < (2 ^ p : ℤ) := Int.emod_lt_of_pos k h2p_int_pos
  let k₀ : ℕ := (k % (2 ^ p : ℤ)).toNat
  have hk0_cast : (k₀ : ℤ) = k % (2 ^ p : ℤ) := Int.toNat_of_nonneg hk0_nonneg
  have hk0_lt : k₀ < 2 ^ p := by
    have hlt : (k₀ : ℤ) < ((2 ^ p : ℕ) : ℤ) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using hk0_cast.symm ▸ hk0_lt_int
    exact_mod_cast hlt
  let r : ℕ := g.val % 2 ^ p
  let q : ℕ := g.val / 2 ^ p
  let e0'_nat : ℕ := r + 2 ^ p * c.val + k₀
  have he0'_lt : e0'_nat < 2 ^ (p + m) := by
    have hg1_lt : r < 2 ^ p := Nat.mod_lt _ h2p_pos
    have hmul : 2 ^ p * (c.val + 2) ≤ 2 ^ p * 2 ^ m := Nat.mul_le_mul_left _ hc_le
    rw [pow_add]
    dsimp only [e0'_nat]
    nlinarith
  let e₀' : ZMod (2 ^ (p + m)) :=
    ((r + 2 ^ p * c.val : ℕ) : ZMod (2 ^ (p + m))) +
      ((k % (2 ^ p : ℤ) : ℤ) : ZMod (2 ^ (p + m)))
  have he0'_eq : e₀' = (e0'_nat : ZMod (2 ^ (p + m))) := by
    dsimp only [e₀', e0'_nat]
    rw [← hk0_cast, Int.cast_natCast, ← Nat.cast_add]
  have he0'_val : e₀'.val = e0'_nat := by
    rw [he0'_eq, ZMod.val_natCast_of_lt he0'_lt]
  let e₁' : ZMod (2 ^ (n - p)) :=
    ((q : ZMod (2 ^ (n - p))) - (c.val : ZMod (2 ^ (n - p)))) +
      ((k / (2 ^ p : ℤ) : ℤ) : ZMod (2 ^ (n - p)))
  have he1'_int :
      ((((q : ℤ) - (c.val : ℤ) + k / (2 ^ p : ℤ) : ℤ)) : ZMod (2 ^ (n - p))) = e₁' := by
    simp only [e₁', Int.cast_add, Int.cast_sub, Int.cast_natCast]
  have hlift := pow_mul_zmod_val_intCast hp e₁'
    ((q : ℤ) - (c.val : ℤ) + k / (2 ^ p : ℤ)) he1'_int
  have hx_eq : ((e₀'.val + 2 ^ p * e₁'.val : ℕ) : ZMod (2 ^ n)) = g + (k : ZMod (2 ^ n)) := by
    rw [he0'_val]
    have hcast_eq : ((e0'_nat + 2 ^ p * e₁'.val : ℕ) : ZMod (2 ^ n)) =
        (((e0'_nat : ℤ) : ZMod (2 ^ n)) + ((2 ^ p : ℤ) * (e₁'.val : ℤ) : ZMod (2 ^ n))) := by
      push_cast
      rfl
    rw [hcast_eq, hlift]
    have hdiv_g : (r : ℤ) + (2 ^ p : ℤ) * (q : ℤ) = (g.val : ℤ) := by
      exact_mod_cast Nat.mod_add_div g.val (2 ^ p)
    have hdiv_k : (k₀ : ℤ) + (2 ^ p : ℤ) * (k / (2 ^ p : ℤ)) = k := by
      rw [hk0_cast]
      exact Int.emod_add_mul_ediv k (2 ^ p : ℤ)
    have hsum_int : (e0'_nat : ℤ) + (2 ^ p : ℤ) *
        ((q : ℤ) - (c.val : ℤ) + k / (2 ^ p : ℤ)) = (g.val : ℤ) + k := by
      have he0_int : (e0'_nat : ℤ) = (r : ℤ) + (2 ^ p : ℤ) * (c.val : ℤ) + (k₀ : ℤ) := by
        dsimp only [e0'_nat]
        push_cast
        rfl
      linarith
    have hcast := congrArg (Int.cast : ℤ → ZMod (2 ^ n)) hsum_int
    push_cast at hcast ⊢
    simpa only [ZMod.natCast_zmod_val] using hcast
  have hnot : c ∉ (runway k p m n hp).deviated g := by
    rw [ApproxEncodedPerm.not_mem_deviated_iff_symm]
    refine ⟨((e₀'.val / 2 ^ p : ℕ) : ZMod (2 ^ m)), ?_⟩
    simp only [runway_unencodedPerm, runway_encodedPerm, runway_encoder, Equiv.coe_addRight,
      runwayEncoder_inl, Equiv.prodCongr_apply, Prod.map_apply, runwayEncoder_symm]
    exact congrArg Sum.inl (Prod.ext hx_eq rfl)
  exact hnot hc

/-- **Theorem 4.2** (`theorem:oblivious-runway-deviation`):
every approximate encoded addition `RUN_{k, p, m, n}` defined by an oblivious carry runway
has deviation at most `2^{-m}`. -/
theorem oblivious_runway_deviation (k : ℤ) (p m n : ℕ) (hp : p ≤ n) :
    (runway k p m n hp).dev ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
  have hcard : ∀ g : ZMod (2 ^ n), ((runway k p m n hp).deviated g).ncard ≤ 1 := fun g ↦ by
    calc ((runway k p m n hp).deviated g).ncard
        ≤ ({((2 ^ m - 1 : ℕ) : ZMod (2 ^ m))} : Set (ZMod (2 ^ m))).ncard :=
          Set.ncard_le_ncard (deviated_runway_subset k p m n hp g) (Set.finite_singleton _)
      _ = 1 := Set.ncard_singleton _
  have hdev := (runway k p m n hp).dev_le_of_ncard_le hcard
  rw [ZMod.card, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, one_div] at hdev
  simpa only [zpow_neg, zpow_natCast] using hdev

end SingleRunway

section NestedRunways

/-- Validity predicate for a list of runway positions `ps = [p₀, p₁, ..., p_{r-1}]` on a top-level
register of bit-width `n_top` with common runway length `m`:
positions are nondecreasing (`p₀ ≤ p₁ ≤ ... ≤ p_{r-1}`) and the largest position satisfies
`p_{r-1} + m ≤ n_top` (equivalently `p_j ≤ n_j - m` at every nested level). -/
abbrev ValidRunwayPositions (m n_top : ℕ) : List ℕ → Prop
  | [] => True
  | [p] => p + m ≤ n_top
  | p :: p' :: rest => p ≤ p' ∧ ValidRunwayPositions m n_top (p' :: rest)

/-- Trailing product carrier `ZMod (2^(n₀ - p₀)) × ... × ZMod (2^(n_{r-1} - p_{r-1}))`
to the right of the active first piece `ZMod (2^(p₀ + m))` after nesting runways `p :: rest`. -/
abbrev NestedRestType (m n_top : ℕ) : ℕ → List ℕ → Type
  | p, [] => ZMod (2 ^ (n_top - p))
  | p, p' :: rest => ZMod (2 ^ (p' + m - p)) × NestedRestType m n_top p' rest

instance instFintypeNestedRestType (m n_top : ℕ) :
    ∀ (p : ℕ) (rest : List ℕ), Fintype (NestedRestType m n_top p rest)
  | p, [] => inferInstanceAs (Fintype (ZMod (2 ^ (n_top - p))))
  | p, p' :: rest =>
      have := instFintypeNestedRestType m n_top p' rest
      inferInstanceAs (Fintype (ZMod (2 ^ (p' + m - p)) × NestedRestType m n_top p' rest))

instance instDecidableEqNestedRestType (m n_top : ℕ) :
    ∀ (p : ℕ) (rest : List ℕ), DecidableEq (NestedRestType m n_top p rest)
  | p, [] => inferInstanceAs (DecidableEq (ZMod (2 ^ (n_top - p))))
  | p, p' :: rest =>
      have := instDecidableEqNestedRestType m n_top p' rest
      inferInstanceAs (DecidableEq (ZMod (2 ^ (p' + m - p)) × NestedRestType m n_top p' rest))

/-- Full encoded carrier after wrapping a `ZMod (2^n_top)` register with runways at `ps`. -/
abbrev NestedEncodedType (m n_top : ℕ) : List ℕ → Type
  | [] => ZMod (2 ^ n_top)
  | p :: rest => ZMod (2 ^ (p + m)) × NestedRestType m n_top p rest

/-- Product coset carrier `ZMod (2^m) × ... × ZMod (2^m) × C_base` after adding `ps.length`
runways of length `m` around a base coset carrier `C_base`. -/
abbrev NestedCosetType (m : ℕ) (C_base : Type*) : List ℕ → Type _
  | [] => C_base
  | _ :: rest => ZMod (2 ^ m) × NestedCosetType m C_base rest

instance instFintypeNestedCosetType (m : ℕ) (C_base : Type*) [Fintype C_base] :
    ∀ ps : List ℕ, Fintype (NestedCosetType m C_base ps)
  | [] => ‹Fintype C_base›
  | _ :: rest =>
      have := instFintypeNestedCosetType m C_base rest
      inferInstanceAs (Fintype (ZMod (2 ^ m) × NestedCosetType m C_base rest))

instance instNonemptyNestedCosetType (m : ℕ) (C_base : Type*) [Nonempty C_base] :
    ∀ ps : List ℕ, Nonempty (NestedCosetType m C_base ps)
  | [] => ‹Nonempty C_base›
  | _ :: rest =>
      have := instNonemptyNestedCosetType m C_base rest
      inferInstanceAs (Nonempty (ZMod (2 ^ m) × NestedCosetType m C_base rest))

instance instDecidableEqNestedCosetType (m : ℕ) (C_base : Type*) [DecidableEq C_base] :
    ∀ ps : List ℕ, DecidableEq (NestedCosetType m C_base ps)
  | [] => ‹DecidableEq C_base›
  | _ :: rest =>
      have := instDecidableEqNestedCosetType m C_base rest
      inferInstanceAs (DecidableEq (ZMod (2 ^ m) × NestedCosetType m C_base rest))

/-- Leakage carrier produced by nesting runways `ps` around a base leakage type `L_base`. -/
abbrev NestedLeakageType (m n_top : ℕ) (L_base : Type*) : List ℕ → Type _
  | [] => L_base
  | [_] => (L_base × ZMod (2 ^ m)) ⊕ Empty
  | _ :: p' :: rest =>
      (NestedLeakageType m n_top L_base (p' :: rest) × ZMod (2 ^ m)) ⊕
        (Empty × NestedRestType m n_top p' rest)

instance instFintypeNestedLeakageType (m n_top : ℕ) (L_base : Type*) [Fintype L_base] :
    ∀ ps : List ℕ, Fintype (NestedLeakageType m n_top L_base ps)
  | [] => ‹Fintype L_base›
  | [_] => inferInstanceAs (Fintype ((L_base × ZMod (2 ^ m)) ⊕ Empty))
  | _ :: p' :: rest =>
      have := instFintypeNestedLeakageType m n_top L_base (p' :: rest)
      inferInstanceAs (Fintype ((NestedLeakageType m n_top L_base (p' :: rest) × ZMod (2 ^ m)) ⊕
        (Empty × NestedRestType m n_top p' rest)))

instance instDecidableEqNestedLeakageType (m n_top : ℕ) (L_base : Type*) [DecidableEq L_base] :
    ∀ ps : List ℕ, DecidableEq (NestedLeakageType m n_top L_base ps)
  | [] => ‹DecidableEq L_base›
  | [_] => inferInstanceAs (DecidableEq ((L_base × ZMod (2 ^ m)) ⊕ Empty))
  | _ :: p' :: rest =>
      have := instDecidableEqNestedLeakageType m n_top L_base (p' :: rest)
      inferInstanceAs (DecidableEq ((NestedLeakageType m n_top L_base (p' :: rest) × ZMod (2 ^ m)) ⊕
        (Empty × NestedRestType m n_top p' rest)))

instance instIsEmptyNestedLeakageType (m n_top : ℕ) (L_base : Type*) [IsEmpty L_base] :
    ∀ ps : List ℕ, IsEmpty (NestedLeakageType m n_top L_base ps)
  | [] => ‹IsEmpty L_base›
  | [_] => inferInstanceAs (IsEmpty ((L_base × ZMod (2 ^ m)) ⊕ Empty))
  | _ :: p' :: rest =>
      have := instIsEmptyNestedLeakageType m n_top L_base (p' :: rest)
      inferInstanceAs (IsEmpty ((NestedLeakageType m n_top L_base (p' :: rest) × ZMod (2 ^ m)) ⊕
        (Empty × NestedRestType m n_top p' rest)))

/-- Permutation on the trailing pieces `NestedRestType m n_top p rest` induced by adding `k`. -/
def nestedRestPerm (m n_top : ℕ) (k : ℤ) :
    (p : ℕ) → (rest : List ℕ) → Equiv.Perm (NestedRestType m n_top p rest)
  | p, [] =>
      (Equiv.addRight ((k / (2 ^ p : ℤ) : ℤ) : ZMod (2 ^ (n_top - p))) :
        Equiv.Perm (ZMod (2 ^ (n_top - p))))
  | p, p' :: rest =>
      ((Equiv.addRight (((k % (2 ^ p' : ℤ)) / (2 ^ p : ℤ) : ℤ) : ZMod (2 ^ (p' + m - p))) :
          Equiv.Perm (ZMod (2 ^ (p' + m - p)))).prodCongr
        (nestedRestPerm m n_top k p' rest) :
        Equiv.Perm (ZMod (2 ^ (p' + m - p)) × NestedRestType m n_top p' rest))

/-- Full encoded permutation on `NestedEncodedType m n_top ps` induced by adding `k`. -/
def nestedEncodedPerm (m n_top : ℕ) (k : ℤ) :
    (ps : List ℕ) → Equiv.Perm (NestedEncodedType m n_top ps)
  | [] => (Equiv.addRight (k : ZMod (2 ^ n_top)) : Equiv.Perm (ZMod (2 ^ n_top)))
  | p :: rest =>
      ((Equiv.addRight ((k % (2 ^ p : ℤ) : ℤ) : ZMod (2 ^ (p + m))) :
          Equiv.Perm (ZMod (2 ^ (p + m)))).prodCongr
        (nestedRestPerm m n_top k p rest) :
        Equiv.Perm (ZMod (2 ^ (p + m)) × NestedRestType m n_top p rest))

/-- Modular reduction identity `(k % 2^{p'}) % 2^p = k % 2^p` when `p ≤ p'`. -/
private theorem int_emod_pow_emod_pow {p p' : ℕ} (h : p ≤ p') (k : ℤ) :
    (k % (2 ^ p' : ℤ)) % (2 ^ p : ℤ) = k % (2 ^ p : ℤ) := by
  have hdvd : (2 ^ p : ℤ) ∣ (2 ^ p' : ℤ) := by
    exact_mod_cast Nat.pow_dvd_pow 2 h
  exact Int.emod_emod_of_dvd k hdvd

/-- Core recursive construction wrapping any base approximate encoded permutation
`P_base` (whose encoded permutation is `+ k` on `ZMod (2^n_top)`) by `ps.length` nested
oblivious carry runways via `*` (for the innermost runway) and `*'` (for each outer runway),
coupled with its exact encoded-permutation invariant. -/
private def addRunwaysAux {G C_base L_base : Type*} (m n_top : ℕ) (k : ℤ)
    (P_base : ApproxEncodedPerm G (ZMod (2 ^ n_top)) C_base L_base)
    (hbase : P_base.encodedPerm = Equiv.addRight (k : ZMod (2 ^ n_top))) :
    (ps : List ℕ) → ValidRunwayPositions m n_top ps →
      { P : ApproxEncodedPerm G (NestedEncodedType m n_top ps)
              (NestedCosetType m C_base ps) (NestedLeakageType m n_top L_base ps) //
        P.encodedPerm = nestedEncodedPerm m n_top k ps ∧
        P.unencodedPerm = P_base.unencodedPerm }
  | [], _ => ⟨P_base, hbase, rfl⟩
  | [p], hp =>
      have hp_le : p ≤ n_top := by
        dsimp only [ValidRunwayPositions] at hp
        omega
      let R := runway k p m n_top hp_le
      ⟨R.concat P_base (by simp [R, hbase]), by simp [R, nestedEncodedPerm, nestedRestPerm],
        by simp⟩
  | p :: p' :: rest, hvalid =>
      have hpp' : p ≤ p' := hvalid.1
      have hrest : ValidRunwayPositions m n_top (p' :: rest) := hvalid.2
      let inner := addRunwaysAux m n_top k P_base hbase (p' :: rest) hrest
      have hp_le : p ≤ p' + m := by omega
      let R := runway (k % (2 ^ p' : ℤ)) p m (p' + m) hp_le
      let i_rest := nestedRestPerm m n_top k p' rest
      have hcompat : inner.1.encodedPerm = R.unencodedPerm.prodCongr i_rest := by
        simpa [R, i_rest, nestedEncodedPerm] using inner.2.1
      let P_raw := R.firstPieceConcat inner.1 i_rest hcompat
      let e_assoc :
          (ZMod (2 ^ (p + m)) × ZMod (2 ^ (p' + m - p))) × NestedRestType m n_top p' rest ≃
            ZMod (2 ^ (p + m)) × (ZMod (2 ^ (p' + m - p)) × NestedRestType m n_top p' rest) :=
        Equiv.prodAssoc _ _ _
      let P_out := P_raw.mapEncoded e_assoc
      ⟨P_out, by
        ext ⟨e₀, e₁, e_rest⟩
        · simp only [P_out, P_raw, e_assoc, R, i_rest, ApproxEncodedPerm.mapEncoded_encodedPerm,
            ApproxEncodedPerm.firstPieceConcat_encodedPerm, runway_encodedPerm, nestedEncodedPerm,
            nestedRestPerm, Equiv.trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply,
            Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_addRight]
          rw [int_emod_pow_emod_pow hpp' k]
        · simp only [P_out, P_raw, e_assoc, R, i_rest, ApproxEncodedPerm.mapEncoded_encodedPerm,
            ApproxEncodedPerm.firstPieceConcat_encodedPerm, runway_encodedPerm, nestedEncodedPerm,
            nestedRestPerm, Equiv.trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply,
            Equiv.prodCongr_apply, Prod.map_apply, Equiv.coe_addRight]
        · simp only [P_out, P_raw, e_assoc, R, i_rest, ApproxEncodedPerm.mapEncoded_encodedPerm,
            ApproxEncodedPerm.firstPieceConcat_encodedPerm, runway_encodedPerm, nestedEncodedPerm,
            nestedRestPerm, Equiv.trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodAssoc_apply,
            Equiv.prodCongr_apply, Prod.map_apply],
       by
        simpa only [P_out, P_raw, ApproxEncodedPerm.mapEncoded_unencodedPerm,
          ApproxEncodedPerm.firstPieceConcat_unencodedPerm] using inner.2.2⟩

/-- Wrapping a base approximate encoded permutation `P_base` (with encoded permutation `+ k` on
`ZMod (2^n_top)`) by `ps.length` nested oblivious carry runways of length `m` via `*` and `*'`. -/
def addRunways {G C_base L_base : Type*} (m n_top : ℕ) (k : ℤ)
    (P_base : ApproxEncodedPerm G (ZMod (2 ^ n_top)) C_base L_base)
    (hbase : P_base.encodedPerm = Equiv.addRight (k : ZMod (2 ^ n_top)))
    (ps : List ℕ) (hvalid : ValidRunwayPositions m n_top ps) :
    ApproxEncodedPerm G (NestedEncodedType m n_top ps)
      (NestedCosetType m C_base ps) (NestedLeakageType m n_top L_base ps) :=
  (addRunwaysAux m n_top k P_base hbase ps hvalid).1

@[simp]
theorem addRunways_unencodedPerm {G C_base L_base : Type*} (m n_top : ℕ) (k : ℤ)
    (P_base : ApproxEncodedPerm G (ZMod (2 ^ n_top)) C_base L_base)
    (hbase : P_base.encodedPerm = Equiv.addRight (k : ZMod (2 ^ n_top)))
    (ps : List ℕ) (hvalid : ValidRunwayPositions m n_top ps) :
    (addRunways m n_top k P_base hbase ps hvalid).unencodedPerm = P_base.unencodedPerm :=
  (addRunwaysAux m n_top k P_base hbase ps hvalid).2.2

@[simp]
theorem addRunways_encodedPerm {G C_base L_base : Type*} (m n_top : ℕ) (k : ℤ)
    (P_base : ApproxEncodedPerm G (ZMod (2 ^ n_top)) C_base L_base)
    (hbase : P_base.encodedPerm = Equiv.addRight (k : ZMod (2 ^ n_top)))
    (ps : List ℕ) (hvalid : ValidRunwayPositions m n_top ps) :
    (addRunways m n_top k P_base hbase ps hvalid).encodedPerm =
      nestedEncodedPerm m n_top k ps :=
  (addRunwaysAux m n_top k P_base hbase ps hvalid).2.1

private theorem addRunways_nil {G C_base L_base : Type*} (m n_top : ℕ) (k : ℤ)
    (P_base : ApproxEncodedPerm G (ZMod (2 ^ n_top)) C_base L_base)
    (hbase : P_base.encodedPerm = Equiv.addRight (k : ZMod (2 ^ n_top)))
    (hvalid : ValidRunwayPositions m n_top []) :
    addRunways m n_top k P_base hbase [] hvalid = P_base := by rfl

private theorem addRunways_singleton {G C_base L_base : Type*} (m n_top : ℕ) (k : ℤ)
    (P_base : ApproxEncodedPerm G (ZMod (2 ^ n_top)) C_base L_base)
    (hbase : P_base.encodedPerm = Equiv.addRight (k : ZMod (2 ^ n_top)))
    (p : ℕ) (hvalid : ValidRunwayPositions m n_top [p]) (hp_le : p ≤ n_top) :
    addRunways m n_top k P_base hbase [p] hvalid =
      (runway k p m n_top hp_le).concat P_base (by simp [hbase]) := by rfl

private theorem addRunways_cons_cons {G C_base L_base : Type*} (m n_top : ℕ) (k : ℤ)
    (P_base : ApproxEncodedPerm G (ZMod (2 ^ n_top)) C_base L_base)
    (hbase : P_base.encodedPerm = Equiv.addRight (k : ZMod (2 ^ n_top)))
    (p p' : ℕ) (tail : List ℕ) (hvalid : ValidRunwayPositions m n_top (p :: p' :: tail))
    (hp_le : p ≤ p' + m) (hrest : ValidRunwayPositions m n_top (p' :: tail)) :
    addRunways m n_top k P_base hbase (p :: p' :: tail) hvalid =
      ((runway (k % (2 ^ p' : ℤ)) p m (p' + m) hp_le).firstPieceConcat
        (addRunways m n_top k P_base hbase (p' :: tail) hrest)
        (nestedRestPerm m n_top k p' tail)
        (by simp [nestedEncodedPerm])).mapEncoded (Equiv.prodAssoc _ _ _) := by rfl

/-- The combined encoder of `addRunways` depends only on `P_base.encoder`, not on the offset `k`
or the permutations of `P_base`. This enables composing sequences of additions with different
offsets on the same encoded register (Section 5). -/
theorem addRunways_encoder_eq {G C_base L_base : Type*} (m n_top : ℕ)
    (k₁ k₂ : ℤ)
    (P₁ P₂ : ApproxEncodedPerm G (ZMod (2 ^ n_top)) C_base L_base)
    (h₁ : P₁.encodedPerm = Equiv.addRight (k₁ : ZMod (2 ^ n_top)))
    (h₂ : P₂.encodedPerm = Equiv.addRight (k₂ : ZMod (2 ^ n_top)))
    (henc : P₁.encoder = P₂.encoder)
    (ps : List ℕ) (hvalid : ValidRunwayPositions m n_top ps) :
    (addRunways m n_top k₁ P₁ h₁ ps hvalid).encoder =
      (addRunways m n_top k₂ P₂ h₂ ps hvalid).encoder := by
  induction ps with
  | nil =>
      rw [addRunways_nil, addRunways_nil]
      exact henc
  | cons p rest ih =>
      cases rest with
      | nil =>
          have hp_le : p ≤ n_top := by
            dsimp only [ValidRunwayPositions] at hvalid
            omega
          rw [addRunways_singleton m n_top k₁ P₁ h₁ p hvalid hp_le,
            addRunways_singleton m n_top k₂ P₂ h₂ p hvalid hp_le]
          exact ApproxEncodedPerm.concat_encoder_congr (by rw [runway_encoder, runway_encoder]) henc
      | cons p' tail =>
          have hpp' : p ≤ p' := hvalid.1
          have hrest : ValidRunwayPositions m n_top (p' :: tail) := hvalid.2
          have hp_le : p ≤ p' + m := by omega
          rw [addRunways_cons_cons m n_top k₁ P₁ h₁ p p' tail hvalid hp_le hrest,
            addRunways_cons_cons m n_top k₂ P₂ h₂ p p' tail hvalid hp_le hrest]
          simp only [ApproxEncodedPerm.mapEncoded_encoder]
          congr 1
          exact ApproxEncodedPerm.firstPieceConcat_encoder_congr
            (by rw [runway_encoder, runway_encoder]) (ih hrest)

/-- General deviation bound for adding `ps.length` nested oblivious carry runways of length `m`
around any base approximate encoded permutation `P_base`:
`Dev(addRunways m n_top k P_base ... ps) ≤ ps.length / 2^m + Dev(P_base)`. -/
theorem dev_addRunways_le {G C_base L_base : Type*} [Fintype G] [Fintype C_base] [Nonempty C_base]
    (m n_top : ℕ) (k : ℤ)
    (P_base : ApproxEncodedPerm G (ZMod (2 ^ n_top)) C_base L_base)
    (hbase : P_base.encodedPerm = Equiv.addRight (k : ZMod (2 ^ n_top)))
    (ps : List ℕ) (hvalid : ValidRunwayPositions m n_top ps) :
    (addRunways m n_top k P_base hbase ps hvalid).dev ≤
      (ps.length : ℝ) / (2 : ℝ) ^ m + P_base.dev := by
  induction ps with
  | nil =>
      rw [addRunways_nil]
      simp only [List.length_nil, Nat.cast_zero, zero_div, zero_add]
      exact le_rfl
  | cons p rest ih =>
      cases rest with
      | nil =>
          have hp_le : p ≤ n_top := by
            dsimp only [ValidRunwayPositions] at hvalid
            omega
          rw [addRunways_singleton m n_top k P_base hbase p hvalid hp_le]
          have hcat := ApproxEncodedPerm.dev_concat_le (runway k p m n_top hp_le) P_base
            (by simp [hbase])
          have hrun := oblivious_runway_deviation k p m n_top hp_le
          rw [zpow_neg, zpow_natCast, ← one_div] at hrun
          simp only [List.length_singleton, Nat.cast_one]
          linarith
      | cons p' tail =>
          have hpp' : p ≤ p' := hvalid.1
          have hrest : ValidRunwayPositions m n_top (p' :: tail) := hvalid.2
          have hp_le : p ≤ p' + m := by omega
          have hrest_le := ih hrest
          rw [addRunways_cons_cons m n_top k P_base hbase p p' tail hvalid hp_le hrest,
            ApproxEncodedPerm.dev_mapEncoded]
          have hfp := ApproxEncodedPerm.dev_firstPieceConcat_le
            (runway (k % (2 ^ p' : ℤ)) p m (p' + m) hp_le)
            (addRunways m n_top k P_base hbase (p' :: tail) hrest)
            (nestedRestPerm m n_top k p' tail)
            (by simp [nestedEncodedPerm])
          have hrun := oblivious_runway_deviation (k % (2 ^ p' : ℤ)) p m (p' + m) hp_le
          rw [zpow_neg, zpow_natCast, ← one_div] at hrun
          have hlen : ((p :: p' :: tail).length : ℝ) / (2 : ℝ) ^ m =
              1 / (2 : ℝ) ^ m + ((p' :: tail).length : ℝ) / (2 : ℝ) ^ m := by
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
            ring
          linarith

/-- Nested oblivious carry runways concatenated around the coset representation of modular
integers: `RUN_{k₀,p₀,m,n₀} *' ... *' RUN_{k_{r-1},p_{r-1},m,n_{r-1}} * COM_{k,N,m}`
(Theorem 4.3, `theorem:nested-runway-deviation`). -/
def nestedRunwayCoset (N m : ℕ) [NeZero N] (k : ZMod N) (ps : List ℕ)
    (hvalid : ValidRunwayPositions m (cosetBitWidth N m) ps) :
    ApproxEncodedPerm (ZMod N) (NestedEncodedType m (cosetBitWidth N m) ps)
      (NestedCosetType m (ZMod (2 ^ m)) ps)
      (NestedLeakageType m (cosetBitWidth N m) (CosetLeakage N m) ps) :=
  addRunways m (cosetBitWidth N m) (k.val : ℤ) (cosetMod N m k)
    (by simp) ps hvalid

@[simp]
theorem nestedRunwayCoset_unencodedPerm (N m : ℕ) [NeZero N] (k : ZMod N) (ps : List ℕ)
    (hvalid : ValidRunwayPositions m (cosetBitWidth N m) ps) :
    (nestedRunwayCoset N m k ps hvalid).unencodedPerm = Equiv.addRight k := by
  unfold nestedRunwayCoset
  rw [addRunways_unencodedPerm, cosetMod_unencodedPerm]

/-- All modular offsets `k₁, k₂ ∈ ZMod N` share the exact same encoder in `nestedRunwayCoset`. -/
theorem nestedRunwayCoset_encoder_eq (N m : ℕ) [NeZero N] (k₁ k₂ : ZMod N) (ps : List ℕ)
    (hvalid : ValidRunwayPositions m (cosetBitWidth N m) ps) :
    (nestedRunwayCoset N m k₁ ps hvalid).encoder =
      (nestedRunwayCoset N m k₂ ps hvalid).encoder := by
  unfold nestedRunwayCoset
  exact addRunways_encoder_eq m (cosetBitWidth N m) (k₁.val : ℤ) (k₂.val : ℤ)
    (cosetMod N m k₁) (cosetMod N m k₂) (by simp) (by simp)
    (by simp only [cosetMod_encoder]) ps hvalid

/-- **Theorem 4.3** (`theorem:nested-runway-deviation`):
performing a modular addition on an integer in the coset representation of modular integers
with `r = ps.length` nested oblivious carry runways of common length `m` has deviation at most
`(r + 1) / 2^m`. -/
theorem nested_runway_deviation (N m : ℕ) [NeZero N] (k : ZMod N) (ps : List ℕ)
    (hvalid : ValidRunwayPositions m (cosetBitWidth N m) ps) :
    (nestedRunwayCoset N m k ps hvalid).dev ≤ ((ps.length : ℝ) + 1) / (2 : ℝ) ^ m := by
  unfold nestedRunwayCoset
  have h1 := dev_addRunways_le m (cosetBitWidth N m) (k.val : ℤ) (cosetMod N m k)
    (by simp) ps hvalid
  have h2 := modular_coset_deviation N m k
  rw [zpow_neg, zpow_natCast, ← one_div] at h2
  have hadd : (ps.length : ℝ) / (2 : ℝ) ^ m + 1 / (2 : ℝ) ^ m =
      ((ps.length : ℝ) + 1) / (2 : ℝ) ^ m := by
    rw [add_div]
  linarith

/-- Formalization-note witness for `theorem:nested-runway-deviation` (`main.tex:749`):
for `N = 100`, `k = 50`, `m = 2`, `n₁ = 9`, `p₁ = 4`, `n₀ = 6`, `p₀ = 2`, the inner runway
`RUN_{50, 4, 2, 9}` acts on its first piece `ZMod (2^6)` by adding `50 mod 16 = 2`, whereas
the literal same-offset outer runway `RUN_{50, 2, 2, 6}` has unencoded permutation adding `50`
modulo `64`. Since `(2 : ZMod 64) ≠ (50 : ZMod 64)`, the outer runway must use the reduced
offset `k mod 2^{p₁} = 2` to match the first-piece permutation. -/
theorem nested_runway_same_offset_incompatible :
    (∀ i_rest : Equiv.Perm (ZMod (2 ^ (9 - 4))),
      (runway (50 : ℤ) 4 2 9 (by norm_num)).encodedPerm ≠
        (runway (50 : ℤ) 2 2 6 (by norm_num)).unencodedPerm.prodCongr i_rest) ∧
    (∃ i_rest : Equiv.Perm (ZMod (2 ^ (9 - 4))),
      (runway (50 : ℤ) 4 2 9 (by norm_num)).encodedPerm =
        (runway ((50 : ℤ) % (2 ^ 4 : ℤ)) 2 2 6 (by norm_num)).unencodedPerm.prodCongr i_rest) := by
  constructor
  · intro i_rest heq
    have h0 := congrArg (fun f : Equiv.Perm (ZMod (2 ^ 6) × ZMod (2 ^ 5)) ↦ (f (0, 0)).1) heq
    simp only [runway_encodedPerm, runway_unencodedPerm, Equiv.prodCongr_apply, Prod.map_apply,
      Equiv.coe_addRight, zero_add] at h0
    revert h0
    decide
  · refine ⟨Equiv.addRight (((50 : ℤ) / (2 ^ 4 : ℤ) : ℤ) : ZMod (2 ^ (9 - 4))), ?_⟩
    simp only [runway_encodedPerm, runway_unencodedPerm]

end NestedRunways

end Papers.arxiv_1905_08488

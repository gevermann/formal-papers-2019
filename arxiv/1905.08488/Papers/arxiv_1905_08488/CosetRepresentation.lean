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

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_1905_08488.QuantumDeviation
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Coset Representation of Modular Integers

This module formalizes Section 3 of Craig Gidney,
*Approximate encoded permutations and piecewise quantum adders* (`arXiv:1905.08488`),
based on Zalka's coset representation of modular integers:

* `Papers.arxiv_1905_08488.CosetLeakage`: the leakage set
  `L = { f⁻¹(ℓ) | 2^m N ≤ ℓ < 2^{m + ⌈lg N⌉} }`.
* `Papers.arxiv_1905_08488.cosetEncoder`: the reversible encoder
  `f(g, c) = g + c N` and inverse `f⁻¹(e) = (e mod N, ⌊e / N⌋)`.
* `Papers.arxiv_1905_08488.cosetMod`: the approximate encoded modular addition family
  `COM_{k, N, m}` (Section 3, Definition 3.1).
* `Papers.arxiv_1905_08488.cosetState`: the coset superposition `|Coset_m(r)⟩`
  (Section 3, Equation (1)).
* `Papers.arxiv_1905_08488.modular_coset_deviation`: Theorem 3.2
  (`theorem:modular-coset-deviation`), `Dev(COM_{k, N, m}) ≤ 2^{-m}`.
-/

public section

namespace Papers.arxiv_1905_08488

open Cslib.Quantum

/-- Bit-width `m + ⌈lg N⌉` of the encoded register in `COM_{k, N, m}`. -/
def cosetBitWidth (N m : ℕ) : ℕ :=
  m + Nat.clog 2 N

@[simp]
theorem cosetBitWidth_eq (N m : ℕ) : cosetBitWidth N m = m + Nat.clog 2 N := by rfl

/-- Fundamental width inequality `2^m * N ≤ 2^(m + ⌈lg N⌉)` ensuring all valid coset
encodings `g + c N` fit without wraparound. -/
theorem pow_mul_le_pow_cosetBitWidth (N m : ℕ) :
    2 ^ m * N ≤ 2 ^ cosetBitWidth N m := by
  rw [cosetBitWidth_eq, pow_add]
  exact Nat.mul_le_mul_left (2 ^ m) (Nat.le_pow_clog (by norm_num : 1 < 2) N)

/-- Unencoded leakage element `f⁻¹(ℓ) = (ℓ mod N, ⌊ℓ / N⌋)` for
`2^m N ≤ ℓ < 2^{m + ⌈lg N⌉}` in the coset representation `COM_{k, N, m}`
(Section 3, Definition 3.1). -/
@[ext]
structure CosetLeakage (N m : ℕ) where
  /-- Remainder `ℓ mod N`. -/
  rem : ℕ
  /-- Quotient `⌊ℓ / N⌋`. -/
  quot : ℕ
  /-- The remainder lies in `[0, N)`. -/
  rem_lt : rem < N
  /-- The combined integer `ℓ = rem + quot * N` is at least `2^m * N`. -/
  ge_mul : 2 ^ m * N ≤ rem + quot * N
  /-- The combined integer `ℓ = rem + quot * N` is strictly less than `2^{m + ⌈lg N⌉}`. -/
  lt_pow : rem + quot * N < 2 ^ cosetBitWidth N m
  deriving DecidableEq

/-- Equivalence between `CosetLeakage N m` and integers `ℓ ∈ [2^m N, 2^{m + ⌈lg N⌉})`. -/
def cosetLeakageEquiv (N m : ℕ) [NeZero N] :
    CosetLeakage N m ≃ { l : Fin (2 ^ cosetBitWidth N m) // 2 ^ m * N ≤ l.val } where
  toFun x := ⟨⟨x.rem + x.quot * N, x.lt_pow⟩, x.ge_mul⟩
  invFun l :=
    { rem := l.1.val % N
      quot := l.1.val / N
      rem_lt := Nat.mod_lt _ (NeZero.pos N)
      ge_mul := by
        rw [Nat.mod_add_div']
        exact l.2
      lt_pow := by
        rw [Nat.mod_add_div']
        exact l.1.isLt }
  left_inv x := by
    ext
    · change (x.rem + x.quot * N) % N = x.rem
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.rem_lt]
    · change (x.rem + x.quot * N) / N = x.quot
      rw [Nat.add_mul_div_right _ _ (NeZero.pos N), Nat.div_eq_of_lt x.rem_lt, zero_add]
  right_inv l := by
    apply Subtype.ext
    apply Fin.ext
    change l.1.val % N + l.1.val / N * N = l.1.val
    exact Nat.mod_add_div' l.1.val N

instance instFintypeCosetLeakage (N m : ℕ) [NeZero N] : Fintype (CosetLeakage N m) :=
  Fintype.ofEquiv _ (cosetLeakageEquiv N m).symm

/-- Reversible encoder `f : (ZMod N × ZMod (2^m)) ⊕ CosetLeakage N m ≃ ZMod (2^{m + ⌈lg N⌉})`
defined by `f(g, c) = g + c N` and `f⁻¹(e) = (e mod N, ⌊e / N⌋)` (Section 3, Definition 3.1). -/
def cosetEncoder (N m : ℕ) [NeZero N] :
    (ZMod N × ZMod (2 ^ m)) ⊕ CosetLeakage N m ≃ ZMod (2 ^ cosetBitWidth N m) where
  toFun
    | .inl (g, c) => ((g.val + c.val * N : ℕ) : ZMod (2 ^ cosetBitWidth N m))
    | .inr l => ((l.rem + l.quot * N : ℕ) : ZMod (2 ^ cosetBitWidth N m))
  invFun e :=
    if h : e.val < 2 ^ m * N then
      .inl (((e.val % N : ℕ) : ZMod N), ((e.val / N : ℕ) : ZMod (2 ^ m)))
    else
      .inr
        { rem := e.val % N
          quot := e.val / N
          rem_lt := Nat.mod_lt _ (NeZero.pos N)
          ge_mul := by
            rw [Nat.mod_add_div']
            exact le_of_not_gt h
          lt_pow := by
            rw [Nat.mod_add_div']
            exact e.val_lt }
  left_inv x := by
    cases x with
    | inl p =>
        rcases p with ⟨g, c⟩
        have hg : g.val < N := g.val_lt
        have hc : c.val < 2 ^ m := c.val_lt
        have hlt_mul : g.val + c.val * N < 2 ^ m * N := by
          have h1 : (c.val + 1) * N ≤ 2 ^ m * N := Nat.mul_le_mul_right N hc
          nlinarith
        have hlt_pow : g.val + c.val * N < 2 ^ cosetBitWidth N m :=
          lt_of_lt_of_le hlt_mul (pow_mul_le_pow_cosetBitWidth N m)
        have hval : (((g.val + c.val * N : ℕ) : ZMod (2 ^ cosetBitWidth N m))).val =
            g.val + c.val * N := ZMod.val_natCast_of_lt hlt_pow
        simp only [hval, hlt_mul, ↓reduceDIte]
        congr 1
        refine Prod.ext ?_ ?_
        · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hg, ZMod.natCast_zmod_val]
        · rw [Nat.add_mul_div_right _ _ (NeZero.pos N), Nat.div_eq_of_lt hg, zero_add,
            ZMod.natCast_zmod_val]
    | inr l =>
        have hval : (((l.rem + l.quot * N : ℕ) : ZMod (2 ^ cosetBitWidth N m))).val =
            l.rem + l.quot * N := ZMod.val_natCast_of_lt l.lt_pow
        have hnot : ¬(l.rem + l.quot * N < 2 ^ m * N) := not_lt.mpr l.ge_mul
        simp only [hval, hnot, ↓reduceDIte]
        congr 1
        ext
        · change (l.rem + l.quot * N) % N = l.rem
          exact (Nat.add_mul_mod_self_right _ _ _).trans (Nat.mod_eq_of_lt l.rem_lt)
        · change (l.rem + l.quot * N) / N = l.quot
          rw [Nat.add_mul_div_right _ _ (NeZero.pos N), Nat.div_eq_of_lt l.rem_lt, zero_add]
  right_inv e := by
    by_cases h : e.val < 2 ^ m * N
    · simp only [h, ↓reduceDIte]
      have hdiv_lt : e.val / N < 2 ^ m :=
        (Nat.div_lt_iff_lt_mul (NeZero.pos N)).mpr (by linarith)
      rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos N)),
        ZMod.val_natCast_of_lt hdiv_lt, Nat.mod_add_div', ZMod.natCast_zmod_val]
    · simp only [h, ↓reduceDIte]
      rw [Nat.mod_add_div', ZMod.natCast_zmod_val]

@[simp]
theorem cosetEncoder_inl (N m : ℕ) [NeZero N] (g : ZMod N) (c : ZMod (2 ^ m)) :
    cosetEncoder N m (.inl (g, c)) =
      ((g.val + c.val * N : ℕ) : ZMod (2 ^ cosetBitWidth N m)) := by rfl

/-- **Definition 3.1**: The *coset representation of modular integers* `COM_{k, N, m}`
defining an approximate encoded modular addition of offset `k ∈ ZMod N` modulo `N ≥ 1`
with `m` padding bits (`main.tex:520-533`). -/
def cosetMod (N m : ℕ) [NeZero N] (k : ZMod N) :
    ApproxEncodedPerm (ZMod N) (ZMod (2 ^ cosetBitWidth N m))
      (ZMod (2 ^ m)) (CosetLeakage N m) where
  unencodedPerm := Equiv.addRight k
  encodedPerm := Equiv.addRight ((k.val : ℕ) : ZMod (2 ^ cosetBitWidth N m))
  encoder := cosetEncoder N m

@[simp]
theorem cosetMod_unencodedPerm (N m : ℕ) [NeZero N] (k : ZMod N) :
    (cosetMod N m k).unencodedPerm = Equiv.addRight k := by rfl

@[simp]
theorem cosetMod_encodedPerm (N m : ℕ) [NeZero N] (k : ZMod N) :
    (cosetMod N m k).encodedPerm =
      Equiv.addRight ((k.val : ℕ) : ZMod (2 ^ cosetBitWidth N m)) := by rfl

@[simp]
theorem cosetMod_encoder (N m : ℕ) [NeZero N] (k : ZMod N) :
    (cosetMod N m k).encoder = cosetEncoder N m := by rfl

/-- The coset superposition state `|Coset_m(r)⟩ = 2^{-m/2} ∑_{j=0}^{2^m - 1} |r + j N⟩`
(Section 3, Equation (1), `main.tex:486`). -/
noncomputable def cosetState (N m : ℕ) [NeZero N] (r : ZMod N) :
    EuclideanSpace ℂ (ZMod (2 ^ cosetBitWidth N m)) :=
  (((Real.sqrt ((2 : ℝ) ^ m))⁻¹ : ℝ) : ℂ) •
    ∑ j : ZMod (2 ^ m), ket (cosetEncoder N m (.inl (r, j)))

/-- The coset superposition `|Coset_m(r)⟩` is a unit vector for all `N ≥ 1`, `m`, and `r`. -/
theorem norm_cosetState (N m : ℕ) [NeZero N] (r : ZMod N) :
    ‖cosetState N m r‖ = 1 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hsum_sq : ‖∑ j : ZMod (2 ^ m), ket (cosetEncoder N m (.inl (r, j)))‖ ^ 2 =
      (2 : ℝ) ^ m := by
    have hinner_sum :
        inner ℂ (∑ j : ZMod (2 ^ m), ket (cosetEncoder N m (.inl (r, j))))
          (∑ j : ZMod (2 ^ m), ket (cosetEncoder N m (.inl (r, j)))) =
        (((2 : ℝ) ^ m : ℝ) : ℂ) := by
      rw [sum_inner]
      have hterm : ∀ i : ZMod (2 ^ m),
          inner ℂ (ket (cosetEncoder N m (.inl (r, i))))
            (∑ j : ZMod (2 ^ m), ket (cosetEncoder N m (.inl (r, j)))) = 1 := by
        intro i
        rw [inner_sum, Finset.sum_eq_single i]
        · rw [inner_self_eq_norm_sq_to_K, norm_ket]
          simp
        · intro j _ hji
          have hne : cosetEncoder N m (.inl (r, i)) ≠ cosetEncoder N m (.inl (r, j)) := fun h ↦
            hji (Prod.mk.inj (Sum.inl.inj ((cosetEncoder N m).injective h))).2.symm
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          refine Finset.sum_eq_zero fun e _ ↦ ?_
          by_cases h1 : e = cosetEncoder N m (.inl (r, i))
          · subst h1
            simp only [Pi.star_apply, ket_apply, hne, ↓reduceIte, zero_mul]
          · simp only [Pi.star_apply, ket_apply, h1, ↓reduceIte, star_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_univ i) h
      simp only [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one]
      push_cast
      rfl
    have hre := congrArg (RCLike.re (K := ℂ)) hinner_sum
    simpa only [← norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, Complex.ofReal_re] using hre
  have hsq : ‖cosetState N m r‖ ^ 2 = 1 := by
    unfold cosetState
    rw [norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt hpos.le, hsum_sq, inv_mul_cancel₀ hpos.ne']
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (cosetState N m r)])

/-- Every non-maximal coset value `c ≠ 2^m - 1` avoids both value error and leakage error in
`COM_{k, N, m}` (`main.tex:570-573`). -/
theorem deviated_cosetMod_subset (N m : ℕ) [NeZero N] (k g : ZMod N) :
    (cosetMod N m k).deviated g ⊆ {((2 ^ m - 1 : ℕ) : ZMod (2 ^ m))} := by
  intro c hc
  rw [Set.mem_singleton_iff]
  by_contra hne
  have hc_lt : c.val < 2 ^ m := c.val_lt
  have h2m_pos : 0 < 2 ^ m := pow_pos (by norm_num) m
  have hc_val_ne : c.val ≠ 2 ^ m - 1 := by
    intro hval
    apply hne
    rw [← ZMod.natCast_zmod_val c, hval]
  have hc_le : c.val + 2 ≤ 2 ^ m := by omega
  have hg_lt : g.val < N := g.val_lt
  have hk_lt : k.val < N := k.val_lt
  let e₂ : ℕ := g.val + c.val * N + k.val
  have he₂_lt_mul : e₂ < 2 ^ m * N := by
    have hmul : (c.val + 2) * N ≤ 2 ^ m * N := Nat.mul_le_mul_right N hc_le
    dsimp only [e₂]
    nlinarith
  have he₂_div_lt : e₂ / N < 2 ^ m :=
    (Nat.div_lt_iff_lt_mul (NeZero.pos N)).mpr (by linarith)
  let c' : ZMod (2 ^ m) := ((e₂ / N : ℕ) : ZMod (2 ^ m))
  have hc'_val : c'.val = e₂ / N := ZMod.val_natCast_of_lt he₂_div_lt
  have hgk_val : (g + k).val = e₂ % N := by
    rw [ZMod.val_add]
    dsimp only [e₂]
    have hcomm : g.val + c.val * N + k.val = (g.val + k.val) + c.val * N := by ring
    rw [hcomm, Nat.add_mul_mod_self_right]
  have hrecon : (g + k).val + c'.val * N = e₂ := by
    rw [hgk_val, hc'_val]
    exact Nat.mod_add_div' e₂ N
  rw [ApproxEncodedPerm.mem_deviated_iff] at hc
  apply hc
  rw [ApproxEncodedPerm.mem_encodings_iff]
  refine ⟨c', ?_⟩
  simp only [cosetMod_unencodedPerm, cosetMod_encodedPerm, cosetMod_encoder, Equiv.coe_addRight,
    cosetEncoder_inl]
  rw [hrecon]
  dsimp only [e₂]
  push_cast
  ring

/-- **Theorem 3.2** (`theorem:modular-coset-deviation`):
every approximate encoded modular addition `COM_{k, N, m}` defined by the coset representation
has deviation at most `2^{-m}`. -/
theorem modular_coset_deviation (N m : ℕ) [NeZero N] (k : ZMod N) :
    (cosetMod N m k).dev ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
  have hcard : ∀ g : ZMod N, ((cosetMod N m k).deviated g).ncard ≤ 1 := fun g ↦ by
    calc ((cosetMod N m k).deviated g).ncard
        ≤ ({((2 ^ m - 1 : ℕ) : ZMod (2 ^ m))} : Set (ZMod (2 ^ m))).ncard :=
          Set.ncard_le_ncard (deviated_cosetMod_subset N m k g) (Set.finite_singleton _)
      _ = 1 := Set.ncard_singleton _
  have hdev := (cosetMod N m k).dev_le_of_ncard_le hcard
  rw [ZMod.card, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, one_div] at hdev
  simpa only [zpow_neg, zpow_natCast] using hdev

end Papers.arxiv_1905_08488

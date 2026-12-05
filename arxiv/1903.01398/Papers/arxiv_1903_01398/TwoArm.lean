module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darren Glass, Joshua Wagner, "Arithmetical
   Structures on Paths With a Doubled Edge", arXiv:1903.01398 (v1),
   https://arxiv.org/abs/1903.01398.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.BallotExt
public import Papers.arxiv_1903_01398.OneArm
public import Papers.arxiv_1903_01398.SmoothParam

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Enumerative.Catalan

/-!
# Arithmetical Structures on $\mathcal{P}_{2,n}$

Formalization of Section 4 ($\mathcal{P}_{2,n}$) of Darren Glass and Joshua Wagner, "Arithmetical
Structures on Paths With a Doubled Edge" (`wagner-glass-2-20-19.tex`,
`arXiv:1903.01398v1`, lines 404–532), together with Theorem 1.5 (part 2).

## Main declarations

- **Parameterization and residue-class counts**: `pos_quad_sub_one_iff` (via Lemma 4.1),
  `p2SmoothParamSet`, `p2AKSet`, `p2SmoothParamSet_equiv_p2AKSet`, `p2ResSet`,
  `p2AKSet_bounds`, `finite_p2AKSet`, `finite_p2SmoothParamSet`, `ncard_p2ResSet_one`,
  `ncard_p2ResSet_two`, `ncard_p2ResSet_three_two`, `ncard_p2ResSet_three_three`,
  `ncard_p2ResSet_three_ge_four`, `ncard_p2ResSet_zero`.
- **Theorem 4.2**: `smoothArithCount_two_one`, `smoothArithCount_two_two`,
  `smoothArithCount_two_three`, `smoothArithCount_two_ge_four`.
- **Extremal $\overline{\mathbf{r}}$-values & fiber multiplicities (`line 468`)**:
  `rbar_two_a1_le`, `rbar_two_max_a1`, `rbar_two_b_le`, `rbar_two_max_b1_even`, `rbar_two_b_le_odd`,
  `rbar_two_max_b1_odd`, `sArithCP_two_a1_le`, `sArithCP_two_max_a1`, `sArithCP_two_b1_le`,
  `sArithCP_two_b1_le_odd`, `ncard_p2AKSet_fiber`, `ncard_p2SmoothParamSet_fiber_a1`.
- **Theorem 4.3, limits, and Table 1**: `arithCount_two_one`, `arithCount_two_eq`,
  `arithCount_two_add`, `tendsto_arithCount_two_div_catalan_succ` ($76523/14400$),
  `tendsto_arithCount_two_div_catalan` ($76523/3600$), and `table_P2n_values` ($1 \le n \le 15$).

## Source correspondence

- Section 4 (`wagner-glass-2-20-19.tex`, `lines 404–532`):
  - $\overline{\mathbf{r}}$-parameterization (`line 406`), four `k mod 4` cases (`lines 427–461`),
    and Lemma 4.1 (`lines 432–438`).
  - Theorem 4.2 (`lines 464–466`) and extremal remarks (`line 468`).
  - Theorem 4.3 (`lines 472–503`), Theorem 1.5 part 2 (`line 198`), and
    Table 1 (`lines 506–531`).

## Formalization notes

- **Section 4, $k \equiv 3 \pmod 4$ at $n = 2$ (`line 444`)**: prose claims "no structures when
  $n = 2$", whereas $(a, b) = (3, 8)$ ($k = 3$, corresponding to `(3, 1), (4, 2)`) gives $1$
  structure (`ncard_p2ResSet_three_two`), which Theorem 4.2's total `8` implicitly includes.
- **Section 4, $k \equiv 0 \pmod 4$ (`line 460`)**: prints "negative" where "positive" ($b > 0$)
  is intended.
- **Section 4, extremal remarks (`line 468`)**: prose prints `[2, ⌊(n-3)/4⌋]` instead of
  `[2, ⌊(n+1)/4⌋]` for multiplicity $4$; moreover, $b_1 = 4n^2 + 4n$ (at $a_1 = 4n + 2$) occurs
  only for even $n \ge 2$, whereas for odd $n \ge 3$ one has $b_1 \le 4n^2 + 4n - 4$ (attained at
  $a = 2n - 1$).
- **Theorem 4.3 proof & Theorem 1.5 part 2 (`lines 198, 491–493, 500`)**: `line 492` inserts a
  misprinted factor $2$ (which `line 493` drops, using coefficient $1$), and `lines 198, 500` state
  `76523/57600` instead of `76523/3600` for $\lim |\mathrm{Arith}(\mathcal{P}_{2,n})| / C_n$
  (dividing `76523/14400` by $4$ instead of multiplying by $4$).
- **Table 1 prose (`line 504`)**: writes $1 \le n \le 10$ while Table 1 lists $1 \le n \le 15$.
-/

public section

namespace Papers.arxiv_1903_01398

/-! ### Counting helpers and Lemma 4.1 (`quadSign_neg_iff`) adapter -/

private lemma ncard_split_pred {α : Type*} {S : Set α} (hS : S.Finite) (P : α → Prop) :
    S.ncard = {x ∈ S | P x}.ncard + {x ∈ S | ¬ P x}.ncard := by
  have hunion : S = {x ∈ S | P x} ∪ {x ∈ S | ¬ P x} := by
    ext x; simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto
  have hdisj : Disjoint {x ∈ S | P x} {x ∈ S | ¬ P x} := by
    rw [Set.disjoint_left]; rintro x ⟨_, hx⟩ ⟨_, hnx⟩; exact hnx hx
  conv_lhs => rw [hunion]
  exact Set.ncard_union_eq hdisj (hS.subset fun _ h ↦ h.1) (hS.subset fun _ h ↦ h.1)

private lemma ncard_split_mod_four {α : Type*} {S : Set α} (hS : S.Finite) (f : α → ℕ)
    (hf : ∀ x ∈ S, f x % 4 < 4) :
    S.ncard = {x ∈ S | f x % 4 = 1}.ncard + {x ∈ S | f x % 4 = 2}.ncard +
      {x ∈ S | f x % 4 = 3}.ncard + {x ∈ S | f x % 4 = 0}.ncard := by
  have h1 := ncard_split_pred hS (fun x ↦ f x % 4 = 1)
  have hS1 : {x ∈ S | ¬ f x % 4 = 1}.Finite := hS.subset fun _ h ↦ h.1
  have h2 := ncard_split_pred hS1 (fun x ↦ f x % 4 = 2)
  have hS2 : {x ∈ {x ∈ S | ¬ f x % 4 = 1} | ¬ f x % 4 = 2}.Finite := hS1.subset fun _ h ↦ h.1
  have h3 := ncard_split_pred hS2 (fun x ↦ f x % 4 = 3)
  have e2 : {x ∈ {x ∈ S | ¬ f x % 4 = 1} | f x % 4 = 2} = {x ∈ S | f x % 4 = 2} := by
    ext x; simp only [Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, by omega⟩, h.2⟩⟩
  have e3 : {x ∈ {x ∈ {x ∈ S | ¬ f x % 4 = 1} | ¬ f x % 4 = 2} | f x % 4 = 3} =
      {x ∈ S | f x % 4 = 3} := by
    ext x; simp only [Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨h.1.1.1, h.2⟩, fun h ↦ ⟨⟨⟨h.1, by omega⟩, by omega⟩, h.2⟩⟩
  have e0 : {x ∈ {x ∈ {x ∈ S | ¬ f x % 4 = 1} | ¬ f x % 4 = 2} | ¬ f x % 4 = 3} =
      {x ∈ S | f x % 4 = 0} := by
    ext x; simp only [Set.mem_ofPred_eq]; constructor
    · rintro ⟨⟨⟨hx, _⟩, _⟩, _⟩; have := hf x hx; exact ⟨hx, by omega⟩
    · rintro ⟨hx, _⟩; exact ⟨⟨⟨hx, by omega⟩, by omega⟩, by omega⟩
  rw [e2] at h2; rw [e3, e0] at h3; omega

private lemma ncard_eq_of_bij_range {α : Type*} {S : Set α} {m : ℕ} (f : ℕ → α)
    (hinj : ∀ j₁ j₂, j₁ < m → j₂ < m → f j₁ = f j₂ → j₁ = j₂)
    (hmem : ∀ p, p ∈ S ↔ ∃ j < m, f j = p) : S.ncard = m := by
  have himg : S = f '' (Finset.range m : Set ℕ) := by
    ext p; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_range]; exact hmem p
  have hinjOn : Set.InjOn f (Finset.range m : Set ℕ) := fun j₁ hj₁ j₂ hj₂ h ↦
    hinj j₁ j₂ (Finset.mem_range.mp hj₁) (Finset.mem_range.mp hj₂) h
  rw [himg, hinjOn.ncard_image, Set.ncard_coe_finset, Finset.card_range]

/-- Reduction of `0 < (γ - x) * x - 1` for `2 ≤ x` to `x ≤ γ - 1`, proved via Lemma 4.1
(`quadSign_neg_iff`). -/
theorem pos_quad_sub_one_iff {γ x : ℤ} (hx : 2 ≤ x) :
    0 < (γ - x) * x - 1 ↔ x ≤ γ - 1 := by
  have hiff : 0 < (γ - x) * x - 1 ↔ x ^ 2 - γ * x + 1 < 0 := by constructor <;> intro h <;> linarith
  rw [hiff]
  rcases lt_or_ge 2 γ with hγ | hγ
  · rw [quadSign_neg_iff hγ]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩
  · constructor
    · intro hneg
      have hsq : 0 ≤ (x - 1) ^ 2 := sq_nonneg (x - 1)
      have hmul : 0 ≤ (2 - γ) * x := mul_nonneg (by omega) (by omega)
      linarith
    · intro hle; omega

private lemma ncard_quad_mod4_slice {S : Set (ℕ × ℕ)} {a₀ : ℕ} {c : ℤ} {m : ℕ}
    (ha₀ : 2 ≤ a₀ ∧ a₀ ≤ 6)
    (hm : (m = 0 ∧ c - 1 < a₀) ∨ (1 ≤ m ∧ (a₀ : ℤ) + 4 * m - 4 ≤ c - 1 ∧ c - 1 < a₀ + 4 * m))
    (hS : ∀ a k, (a, k) ∈ S ↔
      a₀ ≤ a ∧ a % 4 = a₀ % 4 ∧ (k : ℤ) = c - a ∧ 0 < (c - a) * a - 1) :
    S.ncard = m := by
  refine ncard_eq_of_bij_range (fun j ↦ (4 * j + a₀, (c - (4 * j + a₀)).toNat))
    (fun _ _ _ _ h ↦ by simp only [Prod.mk.injEq] at h; omega) (fun ⟨a, k⟩ ↦ ?_)
  rw [hS]; constructor
  · rintro ⟨ha, ha4, hkz, hpos⟩
    have hle := (pos_quad_sub_one_iff (by omega : (2 : ℤ) ≤ a)).mp hpos
    refine ⟨(a - a₀) / 4, ?_, Prod.ext (by omega) ?_⟩
    · rcases hm with ⟨rfl, _⟩ | ⟨_, _, _⟩ <;> omega
    · omega
  · rintro ⟨j, hj, hmk⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmk
    rcases hm with ⟨rfl, _⟩ | ⟨_, _, _⟩
    · omega
    · have hc2 : (4 * j + a₀ : ℤ) ≤ c - 1 := by omega
      have hpos := (pos_quad_sub_one_iff (by omega : (2 : ℤ) ≤ (4 * j + a₀ : ℕ))).mpr hc2
      exact ⟨by omega, by omega, by omega, hpos⟩

/-! ### Section 4A: $\mathcal{P}_{2,n}$ parameter sets and the four `k mod 4` slices -/

/-- $\overline{\mathbf{r}}$-parameter set for smooth arithmetical structures on $\mathcal{P}_{2,n}$:
pairs `(a, b)` with `2 ≤ a`, `0 < b`, `2 * a ∣ 2 * b + 2`, and `mcfLen (4 * a) b = n + 1`. -/
def p2SmoothParamSet (n : ℕ) : Set (ℕ × ℕ) :=
  {p | 2 ≤ p.1 ∧ 0 < p.2 ∧ 2 * p.1 ∣ 2 * p.2 + 2 ∧ mcfLen (4 * p.1) p.2 = n + 1}

theorem p2SmoothParamSet_def (n : ℕ) :
    p2SmoothParamSet n =
      {p | 2 ≤ p.1 ∧ 0 < p.2 ∧ 2 * p.1 ∣ 2 * p.2 + 2 ∧ mcfLen (4 * p.1) p.2 = n + 1} := by rfl

@[simp, grind =]
theorem mem_p2SmoothParamSet {n : ℕ} {p : ℕ × ℕ} :
    p ∈ p2SmoothParamSet n ↔
      2 ≤ p.1 ∧ 0 < p.2 ∧ 2 * p.1 ∣ 2 * p.2 + 2 ∧ mcfLen (4 * p.1) p.2 = n + 1 := by rfl

/-- Reparameterized `(a, k)` set for $\mathcal{P}_{2,n}$ where `b = k * a - 1`: pairs `(a, k)` with
`2 ≤ a`, `1 ≤ k`, and `mcfLen (4 * a) (k * a - 1) = n + 1`. -/
def p2AKSet (n : ℕ) : Set (ℕ × ℕ) :=
  {q | 2 ≤ q.1 ∧ 1 ≤ q.2 ∧ mcfLen (4 * q.1) (q.2 * q.1 - 1) = n + 1}

theorem p2AKSet_def (n : ℕ) :
    p2AKSet n = {q | 2 ≤ q.1 ∧ 1 ≤ q.2 ∧ mcfLen (4 * q.1) (q.2 * q.1 - 1) = n + 1} := by rfl

@[simp, grind =]
theorem mem_p2AKSet {n : ℕ} {q : ℕ × ℕ} :
    q ∈ p2AKSet n ↔ 2 ≤ q.1 ∧ 1 ≤ q.2 ∧ mcfLen (4 * q.1) (q.2 * q.1 - 1) = n + 1 := by rfl

/-- Bijection between `p2SmoothParamSet n` and `p2AKSet n` via `b = k * a - 1`. -/
def p2SmoothParamSet_equiv_p2AKSet (n : ℕ) : p2SmoothParamSet n ≃ p2AKSet n where
  toFun p := ⟨(p.1.1, (p.1.2 + 1) / p.1.1), by
    rcases p with ⟨⟨a, b⟩, ha, hb, hdvd, hlen⟩
    dsimp only at ha hb hdvd hlen ⊢
    have hd : a ∣ b + 1 := (two_mul_dvd_two_mul_add_two_iff a b).mp hdvd
    have hmul : (b + 1) / a * a = b + 1 := Nat.div_mul_cancel hd
    have hk : 1 ≤ (b + 1) / a := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hmul; omega
    refine ⟨ha, hk, ?_⟩; rwa [hmul, Nat.add_sub_cancel]⟩
  invFun q := ⟨(q.1.1, q.1.2 * q.1.1 - 1), by
    rcases q with ⟨⟨a, k⟩, ha, hk, hlen⟩
    dsimp only at ha hk hlen ⊢
    have hka : 2 ≤ k * a := by nlinarith
    have hd : a ∣ k * a - 1 + 1 := ⟨k, by rw [Nat.sub_add_cancel (by omega), mul_comm]⟩
    exact ⟨ha, by omega, (two_mul_dvd_two_mul_add_two_iff a (k * a - 1)).mpr hd, hlen⟩⟩
  left_inv p := by
    rcases p with ⟨⟨a, b⟩, ha, hb, hdvd, _⟩
    dsimp only at ha hb hdvd
    have hd : a ∣ b + 1 := (two_mul_dvd_two_mul_add_two_iff a b).mp hdvd
    apply Subtype.ext; refine Prod.ext rfl ?_
    dsimp only; rw [Nat.div_mul_cancel hd, Nat.add_sub_cancel]
  right_inv q := by
    rcases q with ⟨⟨a, k⟩, ha, hk, _⟩
    dsimp only at ha hk
    have hka : 2 ≤ k * a := by nlinarith
    apply Subtype.ext; refine Prod.ext rfl ?_
    dsimp only; rw [Nat.sub_add_cancel (by omega), Nat.mul_div_left k (by omega)]

/-- Residue-class slice `{q ∈ p2AKSet n | q.2 % 4 = r}` of `p2AKSet n` by `k % 4 = r`. -/
def p2ResSet (n r : ℕ) : Set (ℕ × ℕ) := {q ∈ p2AKSet n | q.2 % 4 = r}

theorem p2ResSet_def (n r : ℕ) : p2ResSet n r = {q ∈ p2AKSet n | q.2 % 4 = r} := by rfl

@[simp, grind =]
theorem mem_p2ResSet {n r : ℕ} {q : ℕ × ℕ} :
    q ∈ p2ResSet n r ↔ q ∈ p2AKSet n ∧ q.2 % 4 = r := by rfl

private lemma mcfLen_p2_mod1 (y : ℕ) {a : ℕ} (ha : 2 ≤ a) :
    mcfLen (4 * a) ((4 * y + 1) * a - 1) = y + mcfLen 4 (a - 1) := by
  have h1 : (4 * y + 1) * a - 1 = y * (4 * a) + (a - 1) := by
    zify [show 1 ≤ a by omega, show 1 ≤ (4 * y + 1) * a by nlinarith]; ring
  rw [h1, mcfLen_add_mul_right (by omega : 0 < 4 * a),
    show 4 * a = 4 + 4 * (a - 1) by omega, mcfLen_add_mul_left]

private lemma mcfLen_p2_mod2 (y : ℕ) {a : ℕ} (ha : 2 ≤ a) :
    mcfLen (4 * a) ((4 * y + 2) * a - 1) = y + a + 1 := by
  have h1 : (4 * y + 2) * a - 1 = y * (4 * a) + (2 * a - 1) := by
    zify [show 1 ≤ 2 * a by omega, show 1 ≤ (4 * y + 2) * a by nlinarith]; ring
  rw [h1, mcfLen_add_mul_right (by omega : 0 < 4 * a),
    show 4 * a = 2 + 2 * (2 * a - 1) by omega, mcfLen_add_mul_left, mcfLen_two]
  omega

private lemma mcfLen_p2_mod3_two (y : ℕ) :
    mcfLen (4 * 2) ((4 * y + 3) * 2 - 1) = y + 4 := by
  rw [show (4 * y + 3) * 2 - 1 = y * (4 * 2) + 5 by omega,
    mcfLen_add_mul_right (by decide : 0 < 4 * 2), show (4 * 2 : ℕ) = 8 by ring, mcfLen_eight_five]

private lemma mcfLen_p2_mod3_ge3 (y : ℕ) {a : ℕ} (ha : 3 ≤ a) :
    mcfLen (4 * a) ((4 * y + 3) * a - 1) = y + 2 + mcfLen 4 (a - 3) := by
  have h1 : (4 * y + 3) * a - 1 = y * (4 * a) + (3 * a - 1) := by
    zify [show 1 ≤ 3 * a by omega, show 1 ≤ (4 * y + 3) * a by nlinarith]; ring
  have hm1 : negMod (4 * a) (3 * a - 1) = 2 * a - 2 :=
    (eq_negMod_of_lt_of_dvd_add (by omega) ⟨2, by omega⟩).symm
  have hm2 : negMod (3 * a - 1) (2 * a - 2) = a - 3 :=
    (eq_negMod_of_lt_of_dvd_add (by omega) ⟨2, by omega⟩).symm
  rw [h1, mcfLen_add_mul_right (by omega : 0 < 4 * a), mcfLen_pos_right (by omega), hm1,
    mcfLen_pos_right (by omega), hm2, show 2 * a - 2 = 4 + 2 * (a - 3) by omega,
    mcfLen_add_mul_left]
  omega

private lemma mcfLen_p2_mod0 (y : ℕ) {a : ℕ} (ha : 2 ≤ a) :
    mcfLen (4 * a) ((4 * y + 4) * a - 1) = y + 4 * a := by
  have h1 : (4 * y + 4) * a - 1 = y * (4 * a) + (4 * a - 1) := by
    zify [show 1 ≤ 4 * a by omega, show 1 ≤ (4 * y + 4) * a by nlinarith]; ring
  rw [h1, mcfLen_add_mul_right (by omega : 0 < 4 * a), mcfLen_pred (by omega : 1 ≤ 4 * a)]

/-- Coordinate bounds on `p2AKSet n` (`q.1 ≤ 4 * n + 1` and `q.2 ≤ 4 * n + 2`). -/
theorem p2AKSet_bounds {n : ℕ} {q : ℕ × ℕ} (hq : q ∈ p2AKSet n) :
    q.1 ≤ 4 * n + 1 ∧ q.2 ≤ 4 * n + 2 := by
  rcases q with ⟨a, k⟩; rw [mem_p2AKSet] at hq; rcases hq with ⟨ha, hk, hlen⟩
  dsimp only at ha hk hlen
  have hm : k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 ∨ k % 4 = 0 := by omega
  rcases hm with h | h | h | h
  · rw [show k = 4 * (k / 4) + 1 by omega, mcfLen_p2_mod1 _ ha] at hlen
    have h4 := four_mul_mcfLen_four (a - 1)
    rw [mcfEpsFour_eq_ite] at h4; split_ifs at h4 <;> omega
  · rw [show k = 4 * (k / 4) + 2 by omega, mcfLen_p2_mod2 _ ha] at hlen; omega
  · rw [show k = 4 * (k / 4) + 3 by omega] at hlen
    rcases (by omega : a = 2 ∨ 3 ≤ a) with rfl | ha3
    · rw [mcfLen_p2_mod3_two] at hlen; omega
    · rw [mcfLen_p2_mod3_ge3 _ ha3] at hlen
      have h4 := four_mul_mcfLen_four (a - 3)
      have he : 4 ≤ mcfEpsFour (a - 3) := by rw [mcfEpsFour_eq_ite]; split_ifs <;> omega
      omega
  · rw [show k = 4 * (k / 4 - 1) + 4 by omega, mcfLen_p2_mod0 _ ha] at hlen; omega

theorem finite_p2AKSet (n : ℕ) : (p2AKSet n).Finite := by
  let B := Finset.range (4 * n + 3)
  refine ((B ×ˢ B).finite_toSet).subset fun q hq ↦ ?_
  have hb := p2AKSet_bounds hq
  simp only [B, Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]; omega

theorem finite_p2SmoothParamSet (n : ℕ) : (p2SmoothParamSet n).Finite := by
  have _ : Finite (p2AKSet n) := (finite_p2AKSet n).to_subtype
  have _ : Finite (p2SmoothParamSet n) := Finite.of_equiv _ (p2SmoothParamSet_equiv_p2AKSet n).symm
  exact Set.toFinite _

private lemma mem_p2ResSet_one_iff {n a k : ℕ} :
    (a, k) ∈ p2ResSet n 1 ↔
      2 ≤ a ∧ k % 4 = 1 ∧ (k : ℤ) = 4 * n + 6 - a - mcfEpsFour (a - 1) ∧
        0 < (4 * (n : ℤ) + 6 - mcfEpsFour (a - 1) - a) * a - 1 := by
  constructor
  · rintro ⟨⟨ha, hk, hlen⟩, hk4⟩
    dsimp only at ha hk hlen hk4
    rw [show k = 4 * (k / 4) + 1 by omega, mcfLen_p2_mod1 _ ha] at hlen
    have h4 := four_mul_mcfLen_four (a - 1)
    have hkz : (k : ℤ) = 4 * n + 6 - a - mcfEpsFour (a - 1) := by omega
    refine ⟨ha, hk4, hkz, ?_⟩
    have hka : (1 : ℤ) ≤ k := by omega
    have haz : (2 : ℤ) ≤ a := by omega
    nlinarith
  · rintro ⟨ha, hk4, hkz, hpos⟩
    have hk1 : 1 ≤ k := by omega
    refine ⟨⟨ha, hk1, ?_⟩, hk4⟩
    rw [show k = 4 * (k / 4) + 1 by omega, mcfLen_p2_mod1 _ ha]
    have h4 := four_mul_mcfLen_four (a - 1); omega

private lemma ncard_p2Res_one_sub {n a₀ eps m : ℕ} {c : ℤ}
    (ha₀ : 2 ≤ a₀ ∧ a₀ ≤ 5) (heps : ∀ a, a₀ ≤ a → a % 4 = a₀ % 4 → mcfEpsFour (a - 1) = eps)
    (hc : c = 4 * (n : ℤ) + 6 - eps) (hc4 : (c - a₀) % 4 = 1)
    (hm : (m = 0 ∧ c - 1 < a₀) ∨ (1 ≤ m ∧ (a₀ : ℤ) + 4 * m - 4 ≤ c - 1 ∧ c - 1 < a₀ + 4 * m)) :
    {q ∈ p2ResSet n 1 | q.1 % 4 = a₀ % 4}.ncard = m := by
  refine ncard_quad_mod4_slice (by omega) hm (fun a k ↦ ?_)
  simp only [Set.mem_ofPred_eq, mem_p2ResSet_one_iff]; constructor
  · rintro ⟨⟨ha, hk4, hkz, hpos⟩, ha4⟩
    have ha' : a₀ ≤ a := by omega
    have he := heps a ha' ha4
    rw [he] at hkz hpos
    have hkz' : (k : ℤ) = c - a := by omega
    rw [← hc] at hpos
    exact ⟨ha', ha4, hkz', hpos⟩
  · rintro ⟨ha, ha4, hkz, hpos⟩
    have he := heps a ha ha4
    have hk4 : k % 4 = 1 := by omega
    refine ⟨⟨by omega, hk4, by rw [he]; omega, ?_⟩, ha4⟩
    rw [he, ← hc]; exact hpos

/-- For `2 ≤ n`, the `k ≡ 1 (mod 4)` smooth structures on $\mathcal{P}_{2,n}$ number `4n - 2`
(summing `(n - 2) + n + n + n` over `a % 4 ∈ {0, 1, 2, 3}`). -/
theorem ncard_p2ResSet_one {n : ℕ} (hn : 2 ≤ n) : (p2ResSet n 1).ncard = 4 * n - 2 := by
  have hfin : (p2ResSet n 1).Finite := (finite_p2AKSet n).subset fun _ h ↦ h.1
  rw [ncard_split_mod_four hfin (fun q ↦ q.1) (fun _ _ ↦ Nat.mod_lt _ (by decide))]
  have h0 : {q ∈ p2ResSet n 1 | q.1 % 4 = 0}.ncard = n - 2 :=
    ncard_p2Res_one_sub (a₀ := 4) (eps := 13) (m := n - 2) (c := 4 * n - 7) (by omega)
      (fun a _ h ↦ mcfEpsFour_of_mod_eq_three (by omega)) (by push_cast; ring) (by omega)
      (by rcases eq_or_lt_of_le hn with rfl | hn3 <;> [left; right] <;> omega)
  have h1 : {q ∈ p2ResSet n 1 | q.1 % 4 = 1}.ncard = n :=
    ncard_p2Res_one_sub (a₀ := 5) (eps := 4) (m := n) (c := 4 * n + 2) (by omega)
      (fun a _ h ↦ mcfEpsFour_of_mod_eq_zero (by omega)) (by push_cast; ring) (by omega)
      (by right; omega)
  have h2 : {q ∈ p2ResSet n 1 | q.1 % 4 = 2}.ncard = n :=
    ncard_p2Res_one_sub (a₀ := 2) (eps := 7) (m := n) (c := 4 * n - 1) (by omega)
      (fun a _ h ↦ mcfEpsFour_of_mod_eq_one (by omega)) (by push_cast; ring) (by omega)
      (by right; omega)
  have h3 : {q ∈ p2ResSet n 1 | q.1 % 4 = 3}.ncard = n :=
    ncard_p2Res_one_sub (a₀ := 3) (eps := 6) (m := n) (c := 4 * n) (by omega)
      (fun a _ h ↦ mcfEpsFour_of_mod_eq_two (by omega)) (by push_cast; ring) (by omega)
      (by right; omega)
  rw [h1, h2, h3, h0]; omega

/-- For `2 ≤ n`, the `k ≡ 2 (mod 4)` smooth structures on $\mathcal{P}_{2,n}$ number `n - 1`
(corresponding to `2 ≤ a ≤ n`). -/
theorem ncard_p2ResSet_two {n : ℕ} (hn : 2 ≤ n) : (p2ResSet n 2).ncard = n - 1 := by
  refine ncard_eq_of_bij_range (fun j ↦ (j + 2, 4 * n - 4 * (j + 2) + 2))
    (fun _ _ _ _ h ↦ by simp only [Prod.mk.injEq] at h; omega) (fun ⟨a, k⟩ ↦ ?_)
  rw [mem_p2ResSet, mem_p2AKSet]; constructor
  · rintro ⟨⟨ha, hk, hlen⟩, hk4⟩
    dsimp only at ha hk hlen hk4
    rw [show k = 4 * (k / 4) + 2 by omega, mcfLen_p2_mod2 _ ha] at hlen
    exact ⟨a - 2, by omega, Prod.ext (by omega) (by omega)⟩
  · rintro ⟨j, hj, hmk⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmk
    have h4 : (4 * n - 4 * (j + 2) + 2) = 4 * (n - (j + 2)) + 2 := by omega
    refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
    rw [h4, mcfLen_p2_mod2 _ (by omega)]; omega

private lemma mem_p2ResSet_three_ge3_iff {n a k : ℕ} :
    (a, k) ∈ p2ResSet n 3 ∧ 3 ≤ a ↔
      3 ≤ a ∧ k % 4 = 3 ∧ (k : ℤ) = 4 * n + 2 - a - mcfEpsFour (a - 3) ∧
        0 < (4 * (n : ℤ) + 2 - mcfEpsFour (a - 3) - a) * a - 1 := by
  constructor
  · rintro ⟨⟨⟨ha, hk, hlen⟩, hk4⟩, ha3⟩
    dsimp only at ha hk hlen hk4
    rw [show k = 4 * (k / 4) + 3 by omega, mcfLen_p2_mod3_ge3 _ ha3] at hlen
    have h4 := four_mul_mcfLen_four (a - 3)
    have hkz : (k : ℤ) = 4 * n + 2 - a - mcfEpsFour (a - 3) := by omega
    refine ⟨ha3, hk4, hkz, ?_⟩
    have hka : (1 : ℤ) ≤ k := by omega
    have haz : (3 : ℤ) ≤ a := by omega
    nlinarith
  · rintro ⟨ha3, hk4, hkz, hpos⟩
    have hk1 : 1 ≤ k := by omega
    refine ⟨⟨⟨by omega, hk1, ?_⟩, hk4⟩, ha3⟩
    rw [show k = 4 * (k / 4) + 3 by omega, mcfLen_p2_mod3_ge3 _ ha3]
    have h4 := four_mul_mcfLen_four (a - 3); omega

private lemma ncard_p2Res_three_sub {n a₀ eps m : ℕ} {c : ℤ}
    (ha₀ : 3 ≤ a₀ ∧ a₀ ≤ 6) (heps : ∀ a, a₀ ≤ a → a % 4 = a₀ % 4 → mcfEpsFour (a - 3) = eps)
    (hc : c = 4 * (n : ℤ) + 2 - eps) (hc4 : (c - a₀) % 4 = 3)
    (hm : (m = 0 ∧ c - 1 < a₀) ∨ (1 ≤ m ∧ (a₀ : ℤ) + 4 * m - 4 ≤ c - 1 ∧ c - 1 < a₀ + 4 * m)) :
    {q ∈ {q ∈ p2ResSet n 3 | 3 ≤ q.1} | q.1 % 4 = a₀ % 4}.ncard = m := by
  refine ncard_quad_mod4_slice (by omega) hm (fun a k ↦ ?_)
  simp only [Set.mem_ofPred_eq]; rw [mem_p2ResSet_three_ge3_iff]; constructor
  · rintro ⟨⟨ha3, hk4, hkz, hpos⟩, ha4⟩
    have ha' : a₀ ≤ a := by omega
    have he := heps a ha' ha4
    rw [he] at hkz hpos
    have hkz' : (k : ℤ) = c - a := by omega
    rw [← hc] at hpos
    exact ⟨ha', ha4, hkz', hpos⟩
  · rintro ⟨ha, ha4, hkz, hpos⟩
    have he := heps a ha ha4
    have hk4 : k % 4 = 3 := by omega
    refine ⟨⟨by omega, hk4, by rw [he]; omega, ?_⟩, ha4⟩
    rw [he, ← hc]; exact hpos

private lemma ncard_p2ResSet_three_split {n : ℕ} (hn : 2 ≤ n) :
    (p2ResSet n 3).ncard =
      (if 3 ≤ n then 1 else 0) + (n - 1) + (n - 2) + (n - 2) + (n - 4) := by
  have hfin : (p2ResSet n 3).Finite := (finite_p2AKSet n).subset fun _ h ↦ h.1
  rw [ncard_split_pred hfin (fun q ↦ q.1 = 2)]
  have ha2 : {q ∈ p2ResSet n 3 | q.1 = 2}.ncard = if 3 ≤ n then 1 else 0 := by
    refine ncard_eq_of_bij_range (fun _ ↦ (2, 4 * (n - 3) + 3))
      (fun _ _ h1 h2 _ ↦ by split_ifs at h1 h2 <;> omega) (fun ⟨a, k⟩ ↦ ?_)
    simp only [Set.mem_ofPred_eq, mem_p2ResSet, mem_p2AKSet]; constructor
    · rintro ⟨⟨⟨ha, hk, hlen⟩, hk4⟩, ha2⟩; subst ha2
      rw [show k = 4 * (k / 4) + 3 by omega, mcfLen_p2_mod3_two] at hlen
      exact ⟨0, by split_ifs <;> omega, Prod.ext rfl (by omega)⟩
    · rintro ⟨j, hj, hmk⟩
      have hn3 : 3 ≤ n := by split_ifs at hj <;> omega
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmk
      refine ⟨⟨⟨le_rfl, by omega, ?_⟩, by omega⟩, rfl⟩
      rw [mcfLen_p2_mod3_two]; omega
  have hge3 : {q ∈ p2ResSet n 3 | ¬ q.1 = 2} = {q ∈ p2ResSet n 3 | 3 ≤ q.1} := by
    ext ⟨a, k⟩; simp only [Set.mem_ofPred_eq, mem_p2ResSet, mem_p2AKSet]; constructor
    · rintro ⟨h, hne⟩; exact ⟨h, by omega⟩
    · rintro ⟨h, h3⟩; exact ⟨h, by omega⟩
  rw [ha2, hge3]
  have hfin3 : {q ∈ p2ResSet n 3 | 3 ≤ q.1}.Finite := hfin.subset fun _ h ↦ h.1
  rw [ncard_split_mod_four hfin3 (fun q ↦ q.1) (fun _ _ ↦ Nat.mod_lt _ (by decide))]
  have hs0 := ncard_p2Res_three_sub (n := n) (a₀ := 4) (eps := 7) (m := n - 2) (c := 4 * n - 5)
    (by omega) (fun a _ h ↦ mcfEpsFour_of_mod_eq_one (by omega)) (by push_cast; ring)
    (by omega) (by rcases eq_or_lt_of_le hn with rfl | hn3 <;> [left; right] <;> omega)
  have hs1 := ncard_p2Res_three_sub (n := n) (a₀ := 5) (eps := 6) (m := n - 2) (c := 4 * n - 4)
    (by omega) (fun a _ h ↦ mcfEpsFour_of_mod_eq_two (by omega)) (by push_cast; ring)
    (by omega) (by rcases eq_or_lt_of_le hn with rfl | hn3 <;> [left; right] <;> omega)
  have hs2 := ncard_p2Res_three_sub (n := n) (a₀ := 6) (eps := 13) (m := n - 4) (c := 4 * n - 11)
    (by omega) (fun a _ h ↦ mcfEpsFour_of_mod_eq_three (by omega)) (by push_cast; ring)
    (by omega) (by rcases (by omega : n ≤ 4 ∨ 5 ≤ n) with hn4 | hn5 <;> [left; right] <;> omega)
  have hs3 := ncard_p2Res_three_sub (n := n) (a₀ := 3) (eps := 4) (m := n - 1) (c := 4 * n - 2)
    (by omega) (fun a _ h ↦ mcfEpsFour_of_mod_eq_zero (by omega)) (by push_cast; ring)
    (by omega) (by right; omega)
  simp only [Nat.reduceMod] at hs0 hs1 hs2 hs3
  rw [hs1, hs2, hs3, hs0]; omega

/-- At `n = 2`, the `k ≡ 3 (mod 4)` slice has `1` element `(a, k) = (3, 3)` (`b = 8`), correcting
the `arXiv:1903.01398v1` line 444 prose claim of `0`. -/
theorem ncard_p2ResSet_three_two : (p2ResSet 2 3).ncard = 1 := by
  simpa using ncard_p2ResSet_three_split le_rfl

/-- At `n = 3`, the `k ≡ 3 (mod 4)` slice has `5` smooth structures. -/
theorem ncard_p2ResSet_three_three : (p2ResSet 3 3).ncard = 5 := by
  simpa using ncard_p2ResSet_three_split (by decide : 2 ≤ 3)

/-- For `4 ≤ n`, the `k ≡ 3 (mod 4)` slice has `4n - 8` smooth structures. -/
theorem ncard_p2ResSet_three_ge_four {n : ℕ} (hn : 4 ≤ n) : (p2ResSet n 3).ncard = 4 * n - 8 := by
  rw [ncard_p2ResSet_three_split (by omega), ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]
  omega

/-- For `2 ≤ n`, the `k ≡ 0 (mod 4)` slice has `(n - 3) / 4` smooth structures (`2 ≤ a` with
`4 * a < n + 2`). -/
theorem ncard_p2ResSet_zero {n : ℕ} (hn : 2 ≤ n) : (p2ResSet n 0).ncard = (n - 3) / 4 := by
  have hdiv := Nat.div_add_mod (n - 3) 4
  have hrem := Nat.mod_lt (n - 3) (by decide : 0 < 4)
  refine ncard_eq_of_bij_range (fun j ↦ (j + 2, 4 * (n + 1 - 4 * (j + 2)) + 4))
    (fun _ _ _ _ h ↦ by simp only [Prod.mk.injEq] at h; omega) (fun ⟨a, k⟩ ↦ ?_)
  rw [mem_p2ResSet, mem_p2AKSet]; constructor
  · rintro ⟨⟨ha, hk, hlen⟩, hk4⟩
    dsimp only at ha hk hlen hk4
    rw [show k = 4 * (k / 4 - 1) + 4 by omega, mcfLen_p2_mod0 _ ha] at hlen
    have hk4' : 1 ≤ k / 4 := by omega
    exact ⟨a - 2, by omega, Prod.ext (by omega) (by omega)⟩
  · rintro ⟨j, hj, hmk⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hmk
    have h4a : 4 * (j + 2) ≤ n + 1 := by omega
    refine ⟨⟨by omega, by omega, ?_⟩, by omega⟩
    rw [mcfLen_p2_mod0 _ (by omega)]; omega

/-! ### Section 4B: Theorem 4.2, extremal bounds, Theorem 4.3, asymptotics, and Table 1 -/

private lemma smoothArithCount_two_eq_sum (n : ℕ) :
    smoothArithCount 2 n = (p2ResSet n 1).ncard + (p2ResSet n 2).ncard +
      (p2ResSet n 3).ncard + (p2ResSet n 0).ncard := by
  rw [smoothArithCount_def, Nat.card_congr (sArithCP_equiv_rbar_two n)]
  change Nat.card (p2SmoothParamSet n) = _
  rw [Nat.card_congr (p2SmoothParamSet_equiv_p2AKSet n)]
  rw [Nat.card_coe_set_eq]
  exact ncard_split_mod_four (finite_p2AKSet n) (fun q ↦ q.2) (fun _ _ ↦ Nat.mod_lt _ (by decide))

/-- Base count `smoothArithCount 2 1 = 3` (by arm-swap symmetry with $\mathcal{P}_{1,2}$). -/
theorem smoothArithCount_two_one : smoothArithCount 2 1 = 3 := by
  rw [smoothArithCount_symm, smoothArithCount_one_two]

/-- **Theorem 4.2 (base case $n = 2$)**: `smoothArithCount 2 2 = 8`. -/
theorem smoothArithCount_two_two : smoothArithCount 2 2 = 8 := by
  rw [smoothArithCount_two_eq_sum _, ncard_p2ResSet_one le_rfl,
    ncard_p2ResSet_two le_rfl, ncard_p2ResSet_three_two, ncard_p2ResSet_zero le_rfl]

/-- **Theorem 4.2 (base case $n = 3$)**: `smoothArithCount 2 3 = 17`. -/
theorem smoothArithCount_two_three : smoothArithCount 2 3 = 17 := by
  rw [smoothArithCount_two_eq_sum _, ncard_p2ResSet_one (by decide),
    ncard_p2ResSet_two (by decide), ncard_p2ResSet_three_three, ncard_p2ResSet_zero (by decide)]

/-- **Theorem 4.2**: For `4 ≤ n`,
`smoothArithCount 2 n = 9 * n - 11 + (n - 3) / 4`. -/
theorem smoothArithCount_two_ge_four {n : ℕ} (hn : 4 ≤ n) :
    smoothArithCount 2 n = 9 * n - 11 + (n - 3) / 4 := by
  rw [smoothArithCount_two_eq_sum _, ncard_p2ResSet_one (by omega),
    ncard_p2ResSet_two (by omega), ncard_p2ResSet_three_ge_four hn,
    ncard_p2ResSet_zero (by omega)]
  omega

/-- Upper bound `a₁ = 2 * a ≤ 8 * n + 2` for every $\overline{\mathbf{r}}$-parameter pair
`p ∈ p2SmoothParamSet n`. -/
theorem rbar_two_a1_le {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ p2SmoothParamSet n) :
    2 * p.1 ≤ 8 * n + 2 := by
  have hq := (p2SmoothParamSet_equiv_p2AKSet n ⟨p, hp⟩).2
  have ha : p.1 ≤ 4 * n + 1 := (p2AKSet_bounds hq).1
  omega

/-- Extremal `a₁` remark (`line 468`): for `2 ≤ n`, the maximum `a₁ = 2 * a` over
`p2SmoothParamSet n` is `8 * n + 2`, attained at `(4 * n + 1, 4 * n)`. -/
theorem rbar_two_max_a1 {n : ℕ} (hn : 2 ≤ n) :
    (∀ p ∈ p2SmoothParamSet n, 2 * p.1 ≤ 8 * n + 2) ∧
      (4 * n + 1, 4 * n) ∈ p2SmoothParamSet n ∧ 2 * (4 * n + 1) = 8 * n + 2 := by
  refine ⟨fun _ hp ↦ rbar_two_a1_le hp, ?_, by ring⟩
  rw [mem_p2SmoothParamSet]
  refine ⟨by omega, by omega, ⟨1, by ring⟩, ?_⟩
  dsimp only
  rw [show 4 * (4 * n + 1) = 4 + 4 * (4 * n) by ring, mcfLen_add_mul_left, mcfLen_four,
    mcfEpsFour_of_mod_eq_zero (by omega)]
  omega

private lemma b_le_of_p2AKSet {n a k : ℕ} (hn : 2 ≤ n) (hq : (a, k) ∈ p2AKSet n) :
    (k : ℤ) * a - 1 ≤ 4 * n ^ 2 + 4 * n ∧
      (Odd n → (k : ℤ) * a - 1 ≤ 4 * n ^ 2 + 4 * n - 4) := by
  rw [mem_p2AKSet] at hq; rcases hq with ⟨ha, hk, hlen⟩
  dsimp only at ha hk hlen
  have haz : (2 : ℤ) ≤ a := by omega
  have hkz0 : (1 : ℤ) ≤ k := by omega
  have hn2 : (2 : ℤ) ≤ n := by omega
  have hm : k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 ∨ k % 4 = 0 := by omega
  rcases hm with h | h | h | h
  · rw [show k = 4 * (k / 4) + 1 by omega, mcfLen_p2_mod1 _ ha] at hlen
    have h4 := four_mul_mcfLen_four (a - 1)
    have hkz : (k : ℤ) = 4 * n + 6 - a - mcfEpsFour (a - 1) := by omega
    rw [mcfEpsFour_eq_ite] at hkz
    split_ifs at hkz with h0 h1 h2
    · have hid : (k : ℤ) * a - 1 = 4 * n ^ 2 + 4 * n - ((a : ℤ) - (2 * n + 1)) ^ 2 := by
        rw [hkz]; ring
      have hsq : 0 ≤ ((a : ℤ) - (2 * n + 1)) ^ 2 := sq_nonneg _
      refine ⟨by linarith, fun hodd ↦ ?_⟩
      obtain ⟨m, hm⟩ := hodd
      have hne : (a : ℤ) - (2 * n + 1) ≤ -2 ∨ 2 ≤ (a : ℤ) - (2 * n + 1) := by omega
      have h4sq : (4 : ℤ) ≤ ((a : ℤ) - (2 * n + 1)) ^ 2 := by
        rw [sq]; rcases hne with hd | hd <;> nlinarith
      linarith
    · have hid : (k : ℤ) * a - 1 =
          4 * n ^ 2 + 4 * n - 4 - (((a : ℤ) - 2 * n) ^ 2 + a + 4 * n - 3) := by rw [hkz]; ring
      have hsq : 0 ≤ ((a : ℤ) - 2 * n) ^ 2 := sq_nonneg _
      exact ⟨by linarith, fun _ ↦ by linarith⟩
    · have hid : (k : ℤ) * a - 1 =
          4 * n ^ 2 + 4 * n - 4 - (((a : ℤ) - 2 * n) ^ 2 + 4 * n - 3) := by rw [hkz]; ring
      have hsq : 0 ≤ ((a : ℤ) - 2 * n) ^ 2 := sq_nonneg _
      exact ⟨by linarith, fun _ ↦ by linarith⟩
    · have hid : (k : ℤ) * a - 1 =
          4 * n ^ 2 + 4 * n - 4 - (((a : ℤ) - 2 * n) ^ 2 + 7 * a + 4 * n - 3) := by
        rw [hkz]; ring
      have hsq : 0 ≤ ((a : ℤ) - 2 * n) ^ 2 := sq_nonneg _
      exact ⟨by linarith, fun _ ↦ by linarith⟩
  · rw [show k = 4 * (k / 4) + 2 by omega, mcfLen_p2_mod2 _ ha] at hlen
    have hka : (k : ℤ) * a ≤ (4 * n) * n :=
      mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have hnsq : (4 : ℤ) * n * n = 4 * n ^ 2 := by ring
    exact ⟨by linarith, fun _ ↦ by linarith⟩
  · rw [show k = 4 * (k / 4) + 3 by omega] at hlen
    rcases (by omega : a = 2 ∨ 3 ≤ a) with rfl | ha3
    · rw [mcfLen_p2_mod3_two] at hlen
      have hk2 : (k : ℤ) * ((2 : ℕ) : ℤ) ≤ 8 * n := by push_cast; omega
      have hnsq : (2 : ℤ) * n ≤ n ^ 2 := by rw [sq]; nlinarith
      exact ⟨by linarith, fun _ ↦ by linarith⟩
    · rw [mcfLen_p2_mod3_ge3 _ ha3] at hlen
      have h4 := four_mul_mcfLen_four (a - 3)
      have he : 4 ≤ mcfEpsFour (a - 3) := by rw [mcfEpsFour_eq_ite]; split_ifs <;> omega
      have hka : (k : ℤ) * a ≤ (4 * (n : ℤ) - a) * a :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      have hid : (4 * (n : ℤ) - a) * a = 4 * n ^ 2 - ((a : ℤ) - 2 * n) ^ 2 := by ring
      have hsq : 0 ≤ ((a : ℤ) - 2 * n) ^ 2 := sq_nonneg _
      exact ⟨by linarith, fun _ ↦ by linarith⟩
  · rw [show k = 4 * (k / 4 - 1) + 4 by omega, mcfLen_p2_mod0 _ ha] at hlen
    have hka : (k : ℤ) * a ≤ (4 * n) * n :=
      mul_le_mul (by omega) (by omega) (by omega) (by omega)
    have hnsq : (4 : ℤ) * n * n = 4 * n ^ 2 := by ring
    exact ⟨by linarith, fun _ ↦ by linarith⟩

/-- Universal upper bound `b₁ ≤ 4 * n ^ 2 + 4 * n` over `p2SmoothParamSet n` (`2 ≤ n`). -/
theorem rbar_two_b_le {n : ℕ} (hn : 2 ≤ n) {p : ℕ × ℕ} (hp : p ∈ p2SmoothParamSet n) :
    p.2 ≤ 4 * n ^ 2 + 4 * n := by
  have hq := (p2SmoothParamSet_equiv_p2AKSet n ⟨p, hp⟩).2
  have hb := (b_le_of_p2AKSet hn hq).1
  have hd : p.1 ∣ p.2 + 1 := (two_mul_dvd_two_mul_add_two_iff p.1 p.2).mp hp.2.2.1
  have hmul : ((p.2 + 1) / p.1 : ℤ) * p.1 = p.2 + 1 := by exact_mod_cast Nat.div_mul_cancel hd
  have hb' : ((p.2 + 1) / p.1 : ℤ) * p.1 - 1 ≤ 4 * n ^ 2 + 4 * n := hb
  rw [hmul] at hb'
  zify; omega

/-- For even `n ≥ 2`, `b₁ = 4 * n ^ 2 + 4 * n` is attained at `(2 * n + 1, 4 * n ^ 2 + 4 * n)`
(with `a₁ = 4 * n + 2`, matching `line 468`). -/
theorem rbar_two_max_b1_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (2 * n + 1, 4 * n ^ 2 + 4 * n) ∈ p2SmoothParamSet n ∧ 2 * (2 * n + 1) = 4 * n + 2 := by
  refine ⟨?_, by ring⟩
  obtain ⟨m, rfl⟩ := heven
  have hq : (2 * (m + m) + 1, 2 * (m + m) + 1) ∈ p2AKSet (m + m) := by
    rw [mem_p2AKSet]; refine ⟨by omega, by omega, ?_⟩
    rw [show 2 * (m + m) + 1 = 4 * m + 1 by ring, mcfLen_p2_mod1 m (by omega),
      show 4 * m + 1 - 1 = 4 * m by omega, mcfLen_four, mcfEpsFour_of_mod_eq_zero (by omega)]
    omega
  have hp := ((p2SmoothParamSet_equiv_p2AKSet (m + m)).symm ⟨_, hq⟩).2
  have heq : ((p2SmoothParamSet_equiv_p2AKSet (m + m)).symm ⟨_, hq⟩).1 =
      (2 * (m + m) + 1, 4 * (m + m) ^ 2 + 4 * (m + m)) := by
    change (2 * (m + m) + 1, (2 * (m + m) + 1) * (2 * (m + m) + 1) - 1) = _
    refine Prod.ext rfl ?_
    have h1 : 1 ≤ (2 * (m + m) + 1) * (2 * (m + m) + 1) := by nlinarith
    zify [h1]; ring
  exact heq ▸ hp

/-- For odd `n ≥ 2`, `b₁ ≤ 4 * n ^ 2 + 4 * n - 4`, correcting the odd-`n` case of `line 468`. -/
theorem rbar_two_b_le_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) {p : ℕ × ℕ}
    (hp : p ∈ p2SmoothParamSet n) : p.2 ≤ 4 * n ^ 2 + 4 * n - 4 := by
  have hq := (p2SmoothParamSet_equiv_p2AKSet n ⟨p, hp⟩).2
  have hb := (b_le_of_p2AKSet hn hq).2 hodd
  have hd : p.1 ∣ p.2 + 1 := (two_mul_dvd_two_mul_add_two_iff p.1 p.2).mp hp.2.2.1
  dsimp only [p2SmoothParamSet_equiv_p2AKSet] at hb
  have hmul : ((p.2 + 1) / p.1 : ℤ) * p.1 = p.2 + 1 := by exact_mod_cast Nat.div_mul_cancel hd
  have h4 : 4 ≤ 4 * n ^ 2 + 4 * n := by nlinarith
  push_cast at hb; zify [h4]; omega

/-- For odd `n ≥ 3`, the sharp maximum `b₁ = 4 * n ^ 2 + 4 * n - 4` is attained at
`(2 * n - 1, 4 * n ^ 2 + 4 * n - 4)`. -/
theorem rbar_two_max_b1_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (2 * n - 1, 4 * n ^ 2 + 4 * n - 4) ∈ p2SmoothParamSet n := by
  obtain ⟨m, rfl⟩ := hodd
  have hq : (4 * m + 1, 4 * (m + 1) + 1) ∈ p2AKSet (2 * m + 1) := by
    rw [mem_p2AKSet]; refine ⟨by omega, by omega, ?_⟩
    rw [mcfLen_p2_mod1 (m + 1) (by omega), show 4 * m + 1 - 1 = 4 * m by omega, mcfLen_four,
      mcfEpsFour_of_mod_eq_zero (by omega)]
    omega
  have hp := ((p2SmoothParamSet_equiv_p2AKSet (2 * m + 1)).symm ⟨_, hq⟩).2
  have heq : ((p2SmoothParamSet_equiv_p2AKSet (2 * m + 1)).symm ⟨_, hq⟩).1 =
      (2 * (2 * m + 1) - 1, 4 * (2 * m + 1) ^ 2 + 4 * (2 * m + 1) - 4) := by
    change (4 * m + 1, (4 * (m + 1) + 1) * (4 * m + 1) - 1) = _
    have h4 : 4 ≤ 4 * (2 * m + 1) ^ 2 + 4 * (2 * m + 1) := by nlinarith
    have h1 : 1 ≤ (4 * (m + 1) + 1) * (4 * m + 1) := by nlinarith
    refine Prod.ext (by omega) ?_
    zify [h4, h1]; ring
  exact heq ▸ hp

private lemma exists_rbar_two_of_sArithCP {n : ℕ} (q : SArithCP 2 n) :
    let hm : 1 ≤ 2 := by decide
    let hn : 1 ≤ n := ((isArithCP_def _ _ _ _).mp q.1.2).2.1
    ∃ p ∈ p2SmoothParamSet n,
      (q.1.1.1 ⟨0, hm⟩ = 2 * p.1 ∧ q.1.1.2 ⟨0, hn⟩ = p.2) ∨
        (q.1.1.1 ⟨0, hm⟩ = p.1 ∧ 2 * q.1.1.2 ⟨0, hn⟩ = p.2) := by
  intro hm hn
  obtain ⟨_, _, ha, hb, _, _, _⟩ := (isArithCP_def _ _ _ _).mp q.1.2
  set a₁ := q.1.1.1 ⟨0, hm⟩
  set b₁ := q.1.1.2 ⟨0, hn⟩
  have ha₁ : 0 < a₁ := ha ⟨0, hm⟩
  have hb₁ : 0 < b₁ := hb ⟨0, hn⟩
  have hlenA : mcfLen (2 * b₁) a₁ = 3 := sArithCP_mcfLen_left hm hn q
  have hlenB : mcfLen (2 * a₁) b₁ = n + 1 := sArithCP_mcfLen_right hm hn q
  have happ : q.1.1.1 ⟨1, by decide⟩ = negMod (2 * b₁) a₁ := by
    rw [sArithCP_apply_left hm hn q ⟨1, by decide⟩,
      show (1 + 1 : ℕ) = 0 + 2 by rfl, mcfSeq_add_two, mcfSeq_zero, mcfSeq_one]
  have hend := arithCP_endpoint_mem_one_two hm q.1
  have hnm : negMod (2 * b₁) a₁ = 1 ∨ negMod (2 * b₁) a₁ = 2 := by
    rw [← happ]; exact hend
  rcases hnm with hnm1 | hnm2
  · refine ⟨(a₁, 2 * b₁), ?_, Or.inr ⟨rfl, rfl⟩⟩
    rw [mem_p2SmoothParamSet]
    have hlt : 1 < a₁ := hnm1 ▸ negMod_lt (a := 2 * b₁) ha₁
    have hdvd1 : a₁ ∣ 2 * b₁ + 1 := by
      have h := dvd_add_negMod (a := 2 * b₁) ha₁; rwa [hnm1] at h
    have hdvd2 : 2 * a₁ ∣ 2 * (2 * b₁) + 2 := by
      rw [show 2 * (2 * b₁) + 2 = 2 * (2 * b₁ + 1) by ring]
      exact mul_dvd_mul_left 2 hdvd1
    have hlen : mcfLen (4 * a₁) (2 * b₁) = n + 1 := by
      rw [show 4 * a₁ = 2 * (2 * a₁) by ring, mcfLen_mul (by decide : 0 < 2), hlenB]
    exact ⟨by omega, by omega, hdvd2, hlen⟩
  · have hlen2 : mcfLen a₁ 2 = 2 := by
      have hpos := mcfLen_pos_right (x₁ := 2 * b₁) ha₁
      rw [hlenA, hnm2] at hpos; omega
    have h2A : 2 ∣ a₁ := ((mcfLen_eq_two_iff ha₁).mp hlen2).2
    have hlt : 2 < a₁ := hnm2 ▸ negMod_lt (a := 2 * b₁) ha₁
    refine ⟨(a₁ / 2, b₁), ?_, Or.inl ⟨(Nat.mul_div_cancel' h2A).symm, rfl⟩⟩
    rw [mem_p2SmoothParamSet]
    have hdvd1 : a₁ ∣ 2 * b₁ + 2 := by
      have h := dvd_add_negMod (a := 2 * b₁) ha₁; rwa [hnm2] at h
    have hdvd2 : 2 * (a₁ / 2) ∣ 2 * b₁ + 2 := by rwa [Nat.mul_div_cancel' h2A]
    have hlen : mcfLen (4 * (a₁ / 2)) b₁ = n + 1 := by
      rw [show 4 * (a₁ / 2) = 2 * a₁ by omega, hlenB]
    exact ⟨by omega, hb₁, hdvd2, hlen⟩

/-- Upper bound `a₁ ≤ 8 * n + 2` on the `a`-arm root label of any smooth arithmetical structure
on $\mathcal{P}_{2,n}$. -/
theorem sArithCP_two_a1_le {n : ℕ} (q : SArithCP 2 n) : q.1.1.1 ⟨0, by decide⟩ ≤ 8 * n + 2 := by
  obtain ⟨p, hp, ⟨ha, _⟩ | ⟨ha, _⟩⟩ := exists_rbar_two_of_sArithCP q
  · have hp1 := rbar_two_a1_le hp; omega
  · have hp1 := rbar_two_a1_le hp; omega

/-- Sharp maximum `a₁ = 8 * n - 4` on the `a`-arm root label of smooth arithmetical structures on
$\mathcal{P}_{2,n}$ (`2 ≤ n`), attained at `(a₁, b₁) = (8 * n - 4, 4 * n - 3)` (whereas the
$\overline{\mathbf{r}}$-vector maximum `(4 * n + 1, 4 * n)` has `gcd (8 * n + 2) (4 * n) = 2`
and normalizes to `a₁ = 4 * n + 1`). -/
theorem sArithCP_two_max_a1 {n : ℕ} (hn : 2 ≤ n) :
    (∀ q : SArithCP 2 n, q.1.1.1 ⟨0, by decide⟩ ≤ 8 * n - 4) ∧
      ∃ q : SArithCP 2 n, q.1.1.1 ⟨0, by decide⟩ = 8 * n - 4 := by
  refine ⟨fun q ↦ ?_, ?_⟩
  · obtain ⟨p, hp, ⟨ha, hb⟩ | ⟨ha, _⟩⟩ := exists_rbar_two_of_sArithCP q
    · have hm : 1 ≤ 2 := by decide
      have hn1 : 1 ≤ n := ((isArithCP_def _ _ _ _).mp q.1.2).2.1
      have hcop := arithCP_coprime_roots hm hn1 q.1
      rw [ha, hb] at hcop
      have hnot2 : ¬ 2 ∣ p.2 := by
        rintro ⟨t, ht⟩
        have hd : 2 ∣ Nat.gcd (2 * p.1) p.2 := Nat.dvd_gcd ⟨p.1, rfl⟩ ⟨t, ht⟩
        rw [hcop.gcd_eq_one] at hd; omega
      have hp1 : p.1 ≤ 4 * n + 1 := by have := rbar_two_a1_le hp; omega
      have hp1' : p.1 ≤ 4 * n - 2 := by
        by_contra hlt
        have hcases : p.1 = 4 * n - 1 ∨ p.1 = 4 * n ∨ p.1 = 4 * n + 1 := by omega
        have hqk : (p.1, (p.2 + 1) / p.1) ∈ p2AKSet n :=
          (p2SmoothParamSet_equiv_p2AKSet n ⟨p, hp⟩).2
        have hp2_eq : p.2 = ((p.2 + 1) / p.1) * p.1 - 1 := by
          have hinv := (p2SmoothParamSet_equiv_p2AKSet n).left_inv ⟨p, hp⟩
          exact (congrArg (fun x ↦ x.1.2) hinv).symm
        set k := (p.2 + 1) / p.1
        rw [mem_p2AKSet] at hqk; rcases hqk with ⟨ha_ge, hk_ge, hlen⟩
        dsimp only at ha_ge hk_ge hlen
        have hmod : k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 ∨ k % 4 = 0 := by omega
        rcases hmod with hk4 | hk4 | hk4 | hk4
        · rw [show k = 4 * (k / 4) + 1 by omega, mcfLen_p2_mod1 _ ha_ge] at hlen
          have h4 := four_mul_mcfLen_four (p.1 - 1)
          rcases hcases with hp1e | hp1e | hp1e
          · rw [hp1e, show 4 * n - 1 - 1 = 4 * n - 2 by omega] at hlen
            rw [hp1e, show 4 * n - 1 - 1 = 4 * n - 2 by omega,
              mcfEpsFour_of_mod_eq_two (by omega)] at h4
            have hk1 : k = 1 := by omega
            rw [hk1, one_mul, hp1e] at hp2_eq
            apply hnot2; refine ⟨2 * n - 1, ?_⟩; omega
          · rw [hp1e] at hlen
            rw [hp1e, mcfEpsFour_of_mod_eq_three (by omega)] at h4; omega
          · rw [hp1e, show 4 * n + 1 - 1 = 4 * n by omega] at hlen
            rw [hp1e, show 4 * n + 1 - 1 = 4 * n by omega,
              mcfEpsFour_of_mod_eq_zero (by omega)] at h4
            have hk1 : k = 1 := by omega
            rw [hk1, one_mul, hp1e] at hp2_eq
            apply hnot2; refine ⟨2 * n, ?_⟩; omega
        · rw [show k = 4 * (k / 4) + 2 by omega, mcfLen_p2_mod2 _ ha_ge] at hlen; omega
        · rw [show k = 4 * (k / 4) + 3 by omega, mcfLen_p2_mod3_ge3 _ (by omega)] at hlen
          have h4 := four_mul_mcfLen_four (p.1 - 3)
          have he : 4 ≤ mcfEpsFour (p.1 - 3) := by rw [mcfEpsFour_eq_ite]; split_ifs <;> omega
          omega
        · rw [show k = 4 * (k / 4 - 1) + 4 by omega, mcfLen_p2_mod0 _ ha_ge] at hlen; omega
      omega
    · have hp1 := rbar_two_a1_le hp; omega
  · let a : Fin 2 → ℕ := ![8 * n - 4, 2]
    let b : Fin n → ℕ := fun j ↦ 4 * (n - j.1) - 3
    have hm : 1 ≤ 2 := by decide
    have hn1 : 1 ≤ n := by omega
    have ha0 : a ⟨0, hm⟩ = 8 * n - 4 := rfl
    have ha1 : a ⟨1, by decide⟩ = 2 := rfl
    have hb0 : b ⟨0, hn1⟩ = 4 * n - 3 := by simp [b]
    have ha_pos : ∀ i : Fin 2, 0 < a i := by
      rintro ⟨_ | _ | _, hi⟩
      · simp [a]; omega
      · simp [a]
      · omega
    have hb_pos : ∀ j : Fin n, 0 < b j := fun j ↦ by simp [b]; omega
    have hgcd : Nat.gcd (Finset.univ.gcd a) (Finset.univ.gcd b) = 1 := by
      set d := Nat.gcd (Finset.univ.gcd a) (Finset.univ.gcd b)
      have hd2 : d ∣ 2 := by
        rw [← ha1]
        exact (Nat.gcd_dvd_left _ _).trans (Finset.gcd_dvd (Finset.mem_univ (⟨1,
          by decide⟩ : Fin 2)))
      have hd4 : d ∣ 4 * n - 3 := by
        rw [← hb0]
        exact (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd (Finset.mem_univ (⟨0, hn1⟩ : Fin n)))
      have hle2 := Nat.le_of_dvd (by decide) hd2
      rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with hd0 | hd1 | hd2'
      · rw [hd0] at hd2; exact absurd (Nat.eq_zero_of_zero_dvd hd2) (by decide)
      · exact hd1
      · rw [hd2'] at hd4; omega
    have hdvdA : ∀ i : Fin 2, a i ∣ armNeighborSum (2 * b ⟨0, hn1⟩) a i := by
      rintro ⟨_ | _ | _, hi⟩
      · rw [armNeighborSum_zero_of_one_lt _ (by decide : 1 < 2), ha0, ha1, hb0]
        exact ⟨1, by omega⟩
      · rw [armNeighborSum_leaf _ (by decide : 2 ≤ 2) a rfl]
        change a ⟨1, by decide⟩ ∣ a ⟨0, hm⟩
        rw [ha0, ha1]
        exact ⟨4 * n - 2, by omega⟩
      · omega
    have hdvdB : ∀ j : Fin n, b j ∣ armNeighborSum (2 * a ⟨0, hm⟩) b j := by
      intro j
      rcases (by omega : j.1 = 0 ∨ (0 < j.1 ∧ j.1 + 1 < n) ∨ j.1 = n - 1) with
        hj0 | ⟨hjpos, hjlt⟩ | hjleaf
      · have hj_eq : j = ⟨0, hn1⟩ := Fin.ext hj0
        rw [hj_eq, armNeighborSum_zero_of_one_lt _ (by omega : 1 < n), ha0, hb0]
        simp only [b]; exact ⟨5, by omega⟩
      · rw [armNeighborSum_interior _ b hjpos hjlt]
        simp only [b]; exact ⟨2, by omega⟩
      · rw [armNeighborSum_leaf _ hn b hjleaf]
        simp only [b]; exact ⟨5, by omega⟩
    have hsmA : StrictAnti a := by
      rintro ⟨_ | _ | _, hi⟩ ⟨_ | _ | _, hj⟩ hij <;> simp [Fin.lt_def] at hij <;> simp [a] <;> omega
    have hsmB : StrictAnti b := fun j₁ j₂ hij ↦ by
      have hlt : j₁.1 < j₂.1 := Fin.lt_def.mp hij
      simp only [b]; omega
    exact ⟨⟨⟨(a, b), (isArithCP_iff hm hn1 a b).mpr ⟨ha_pos, hb_pos, hgcd, hdvdA, hdvdB⟩⟩,
      (isSmoothCP_iff _).mpr ⟨hsmA, hsmB⟩⟩, ha0⟩

/-- Upper bound `b₁ ≤ 4 * n ^ 2 + 4 * n` on the `b`-arm root label of any smooth arithmetical
structure on $\mathcal{P}_{2,n}$ (`2 ≤ n`). -/
theorem sArithCP_two_b1_le {n : ℕ} (hn : 2 ≤ n) (q : SArithCP 2 n) :
    q.1.1.2 ⟨0, by omega⟩ ≤ 4 * n ^ 2 + 4 * n := by
  obtain ⟨p, hp, ⟨_, hb⟩ | ⟨_, hb⟩⟩ := exists_rbar_two_of_sArithCP q
  · have hp2 := rbar_two_b_le hn hp; omega
  · have hp2 := rbar_two_b_le hn hp; omega

/-- Odd-`n` upper bound `b₁ ≤ 4 * n ^ 2 + 4 * n - 4` on the `b`-arm root label of any smooth
arithmetical structure on $\mathcal{P}_{2,n}$ (`2 ≤ n`, `Odd n`). -/
theorem sArithCP_two_b1_le_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) (q : SArithCP 2 n) :
    q.1.1.2 ⟨0, by omega⟩ ≤ 4 * n ^ 2 + 4 * n - 4 := by
  obtain ⟨p, hp, ⟨_, hb⟩ | ⟨_, hb⟩⟩ := exists_rbar_two_of_sArithCP q
  · have hp2 := rbar_two_b_le_odd hn hodd hp; omega
  · have hp2 := rbar_two_b_le_odd hn hodd hp; omega

private lemma ncard_sep_eq_ite {S : Set ℕ} {P : ℕ → Prop} {Q : Prop} [Decidable Q] (k₀ : ℕ)
    (h : ∀ k, (k ∈ S ∧ P k) ↔ (Q ∧ k = k₀)) :
    {k ∈ S | P k}.ncard = if Q then 1 else 0 := by
  split_ifs with hQ
  · have hset : {k ∈ S | P k} = {k₀} := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, h k, hQ, true_and]
    rw [hset, Set.ncard_singleton]
  · have hset : {k ∈ S | P k} = ∅ := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, h k, hQ, false_and]
    rw [hset, Set.ncard_empty]

private lemma ncard_p2AKSet_fiber_mod1 {n a : ℕ} (hn : 4 ≤ n) (ha : 2 ≤ a) :
    {k ∈ {k : ℕ | (a, k) ∈ p2AKSet n} | k % 4 = 1}.ncard =
      if a ≤ 4 * n - 5 ∨ a = 4 * n - 3 ∨ a = 4 * n - 2 ∨ a = 4 * n - 1 ∨
          a = 4 * n + 1 then 1 else 0 := by
  refine ncard_sep_eq_ite (4 * n + 6 - a - mcfEpsFour (a - 1)) fun k ↦ ?_
  have h1 : (k ∈ {k : ℕ | (a, k) ∈ p2AKSet n} ∧ k % 4 = 1) ↔ (a, k) ∈ p2ResSet n 1 := Iff.rfl
  rw [h1, mem_p2ResSet_one_iff, pos_quad_sub_one_iff (by omega : (2 : ℤ) ≤ a)]
  rcases (by omega : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3) with ha4 | ha4 | ha4 | ha4
  · rw [mcfEpsFour_of_mod_eq_three (by omega)]; omega
  · rw [mcfEpsFour_of_mod_eq_zero (by omega)]; omega
  · rw [mcfEpsFour_of_mod_eq_one (by omega)]; omega
  · rw [mcfEpsFour_of_mod_eq_two (by omega)]; omega

private lemma ncard_p2AKSet_fiber_mod2 {n a : ℕ} (ha : 2 ≤ a) :
    {k ∈ {k : ℕ | (a, k) ∈ p2AKSet n} | k % 4 = 2}.ncard = if a ≤ n then 1 else 0 := by
  refine ncard_sep_eq_ite (4 * (n - a) + 2) fun k ↦ ?_
  rw [Set.mem_ofPred_eq, mem_p2AKSet]; dsimp only; constructor
  · rintro ⟨⟨_, _, hlen⟩, hk4⟩
    rw [show k = 4 * (k / 4) + 2 by omega, mcfLen_p2_mod2 _ ha] at hlen
    exact ⟨by omega, by omega⟩
  · rintro ⟨han, rfl⟩
    refine ⟨⟨ha, by omega, ?_⟩, by omega⟩
    rw [mcfLen_p2_mod2 _ ha]; omega

private lemma ncard_p2AKSet_fiber_mod3 {n a : ℕ} (hn : 4 ≤ n) (ha : 2 ≤ a) :
    {k ∈ {k : ℕ | (a, k) ∈ p2AKSet n} | k % 4 = 3}.ncard =
      if a ≤ 4 * n - 11 ∨ a = 4 * n - 9 ∨ a = 4 * n - 8 ∨ a = 4 * n - 7 ∨
          a = 4 * n - 5 then 1 else 0 := by
  refine ncard_sep_eq_ite
      (if a = 2 then 4 * (n - 3) + 3 else 4 * n + 2 - a - mcfEpsFour (a - 3)) fun k ↦ ?_
  rcases (by omega : a = 2 ∨ 3 ≤ a) with rfl | ha3
  · simp only [↓reduceIte, Set.mem_ofPred_eq, mem_p2AKSet]; constructor
    · rintro ⟨⟨_, _, hlen⟩, hk4⟩
      rw [show k = 4 * (k / 4) + 3 by omega, mcfLen_p2_mod3_two] at hlen
      exact ⟨by omega, by omega⟩
    · rintro ⟨_, rfl⟩
      refine ⟨⟨ha, by omega, ?_⟩, by omega⟩
      rw [mcfLen_p2_mod3_two]; omega
  · have hne2 : a ≠ 2 := by omega
    simp only [hne2, ↓reduceIte]
    have h1 : (k ∈ {k : ℕ | (a, k) ∈ p2AKSet n} ∧ k % 4 = 3) ↔
        ((a, k) ∈ p2ResSet n 3 ∧ 3 ≤ a) := by
      rw [mem_p2ResSet]; exact ⟨fun h ↦ ⟨h, ha3⟩, fun h ↦ h.1⟩
    rw [h1, mem_p2ResSet_three_ge3_iff, pos_quad_sub_one_iff (by omega : (2 : ℤ) ≤ a)]
    rcases (by omega : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3) with ha4 | ha4 | ha4 | ha4
    · rw [mcfEpsFour_of_mod_eq_one (by omega)]; omega
    · rw [mcfEpsFour_of_mod_eq_two (by omega)]; omega
    · rw [mcfEpsFour_of_mod_eq_three (by omega)]; omega
    · rw [mcfEpsFour_of_mod_eq_zero (by omega)]; omega

private lemma ncard_p2AKSet_fiber_mod0 {n a : ℕ} (ha : 2 ≤ a) :
    {k ∈ {k : ℕ | (a, k) ∈ p2AKSet n} | k % 4 = 0}.ncard =
      if a ≤ (n + 1) / 4 then 1 else 0 := by
  refine ncard_sep_eq_ite (4 * (n + 1 - 4 * a) + 4) fun k ↦ ?_
  rw [Set.mem_ofPred_eq, mem_p2AKSet]; dsimp only; constructor
  · rintro ⟨⟨_, hk, hlen⟩, hk4⟩
    rw [show k = 4 * (k / 4 - 1) + 4 by omega, mcfLen_p2_mod0 _ ha] at hlen
    exact ⟨by omega, by omega⟩
  · rintro ⟨han, rfl⟩
    refine ⟨⟨ha, by omega, ?_⟩, by omega⟩
    rw [mcfLen_p2_mod0 _ ha]; omega

/-- Exact fiber multiplicity of `a ≥ 2` in `p2AKSet n` for `4 ≤ n` (`wagner-glass-2-20-19.tex`,
line 468): multiplicity `4` on `[2, (n + 1) / 4]`, `3` on `[(n + 1) / 4 + 1, n]`, `2` on
`[n + 1, 4n - 11] ∪ {4n - 9, 4n - 8, 4n - 7, 4n - 5}` (fixing the printed `[n + 1, 4n - 9] ∪
[4n - 11, 4n - 7]` range that erroneously included `4n - 10`), `1` on
`{4n - 10, 4n - 6, 4n - 3, 4n - 2, 4n - 1, 4n + 1}`, and `0` otherwise. -/
theorem ncard_p2AKSet_fiber {n a : ℕ} (hn : 4 ≤ n) (ha : 2 ≤ a) :
    {k : ℕ | (a, k) ∈ p2AKSet n}.ncard =
      if a ≤ (n + 1) / 4 then 4
      else if a ≤ n then 3
      else if a ≤ 4 * n - 11 ∨ a = 4 * n - 9 ∨ a = 4 * n - 8 ∨ a = 4 * n - 7 ∨
          a = 4 * n - 5 then 2
      else if a = 4 * n - 10 ∨ a = 4 * n - 6 ∨ a = 4 * n - 3 ∨ a = 4 * n - 2 ∨
          a = 4 * n - 1 ∨ a = 4 * n + 1 then 1
      else 0 := by
  let F : Set ℕ := {k : ℕ | (a, k) ∈ p2AKSet n}
  have hF : F.Finite := by
    let B := Finset.range (4 * n + 3)
    refine B.finite_toSet.subset fun k hk ↦ ?_
    simp only [B, Finset.mem_coe, Finset.mem_range]
    exact Nat.lt_succ_of_le (p2AKSet_bounds hk).2
  change F.ncard = _
  rw [ncard_split_mod_four hF (fun k ↦ k) (fun _ _ ↦ Nat.mod_lt _ (by decide)),
    ncard_p2AKSet_fiber_mod1 hn ha, ncard_p2AKSet_fiber_mod2 ha,
    ncard_p2AKSet_fiber_mod3 hn ha, ncard_p2AKSet_fiber_mod0 ha]
  have hdiv : (n + 1) / 4 ≤ n := by omega
  split_ifs <;> omega

/-- Exact fiber multiplicity of `a₁ = 2 * a` (`2 ≤ a`) in `p2SmoothParamSet n` for `4 ≤ n`:
identical to `ncard_p2AKSet_fiber` via `p2SmoothParamSet_equiv_p2AKSet`. -/
theorem ncard_p2SmoothParamSet_fiber_a1 {n a : ℕ} (hn : 4 ≤ n) (ha : 2 ≤ a) :
    {b : ℕ | (a, b) ∈ p2SmoothParamSet n}.ncard =
      if a ≤ (n + 1) / 4 then 4
      else if a ≤ n then 3
      else if a ≤ 4 * n - 11 ∨ a = 4 * n - 9 ∨ a = 4 * n - 8 ∨ a = 4 * n - 7 ∨
          a = 4 * n - 5 then 2
      else if a = 4 * n - 10 ∨ a = 4 * n - 6 ∨ a = 4 * n - 3 ∨ a = 4 * n - 2 ∨
          a = 4 * n - 1 ∨ a = 4 * n + 1 then 1
      else 0 := by
  let e : {b : ℕ // (a, b) ∈ p2SmoothParamSet n} ≃ {k : ℕ // (a, k) ∈ p2AKSet n} :=
    { toFun := fun b ↦ ⟨(p2SmoothParamSet_equiv_p2AKSet n ⟨(a, b.1), b.2⟩).1.2,
        (p2SmoothParamSet_equiv_p2AKSet n ⟨(a, b.1), b.2⟩).2⟩
      invFun := fun k ↦ ⟨((p2SmoothParamSet_equiv_p2AKSet n).symm ⟨(a, k.1), k.2⟩).1.2,
        ((p2SmoothParamSet_equiv_p2AKSet n).symm ⟨(a, k.1), k.2⟩).2⟩
      left_inv := fun b ↦ by
        have h := (p2SmoothParamSet_equiv_p2AKSet n).left_inv ⟨(a, b.1), b.2⟩
        exact Subtype.ext (congrArg (fun x ↦ x.1.2) h)
      right_inv := fun k ↦ by
        have h := (p2SmoothParamSet_equiv_p2AKSet n).right_inv ⟨(a, k.1), k.2⟩
        exact Subtype.ext (congrArg (fun x ↦ x.1.2) h) }
  have hcard : {b : ℕ | (a, b) ∈ p2SmoothParamSet n}.ncard =
      {k : ℕ | (a, k) ∈ p2AKSet n}.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact Nat.card_congr e
  rw [hcard, ncard_p2AKSet_fiber hn ha]

/-- Base value `arithCount 2 1 = 6` (by symmetry with $\mathcal{P}_{1,2}$). -/
theorem arithCount_two_one : arithCount 2 1 = 6 := by
  rw [arithCount_symm, arithCount_one le_rfl, catalan_two, catalan_one]

private lemma sum_Icc_div_four_mul_ballotTriangle (n : ℕ) :
    ∑ k ∈ Finset.Icc 7 n, ((k - 3) / 4) * Nat.ballotTriangle n k =
      ∑ j ∈ Finset.Icc 2 ((n + 1) / 4), Nat.ballotTriangle (n + 1) (4 * j) := by
  have hinner : ∀ k ∈ Finset.Icc 7 n,
      ((k - 3) / 4) * Nat.ballotTriangle n k =
        ∑ j ∈ Finset.Icc 2 ((n + 1) / 4),
          if 4 * j - 1 ≤ k then Nat.ballotTriangle n k else 0 := by
    intro k hk; rw [Finset.mem_Icc] at hk
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; congr 1
    have hfilt : (Finset.Icc 2 ((n + 1) / 4)).filter (fun j ↦ 4 * j - 1 ≤ k) =
        Finset.Icc 2 ((k + 1) / 4) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt, Nat.card_Icc]; omega
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  have hfilt : (Finset.Icc 7 n).filter (fun k ↦ 4 * j - 1 ≤ k) = Finset.Icc (4 * j - 1) n := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [← Finset.sum_filter, hfilt, Nat.sum_Icc_ballotTriangle (by omega : 1 ≤ 4 * j - 1),
    show 4 * j - 1 + 1 = 4 * j by omega]

private lemma smoothOne_add_smoothTwo_cast {k : ℕ} (hk : 1 ≤ k) :
    (smoothArithCount 1 k : ℤ) + (smoothArithCount 2 k : ℤ) =
      (9 * (k : ℤ) - 7) + (if k = 1 then 4 else 0) + (if k = 3 then 1 else 0) +
        (if 7 ≤ k then (((k - 3) / 4 : ℕ) : ℤ) else 0) := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ (4 ≤ k ∧ k ≤ 6) ∨ 7 ≤ k) with
    rfl | rfl | rfl | ⟨hk4, hk6⟩ | hk7
  · simp [smoothArithCount_one_one, smoothArithCount_two_one]
  · simp [smoothArithCount_one_two, smoothArithCount_two_two]
  · simp [smoothArithCount_one_ge_three le_rfl, smoothArithCount_two_three]
  · rw [smoothArithCount_one_ge_three (by omega), smoothArithCount_two_ge_four hk4]
    have hdiv : (k - 3) / 4 = 0 := Nat.div_eq_of_lt (by omega)
    have hle : 11 ≤ 9 * k := by omega
    simp only [hdiv, show k ≠ 1 by omega, show k ≠ 3 by omega, show ¬ 7 ≤ k by omega, ↓reduceIte]
    zify [hle]; omega
  · rw [smoothArithCount_one_ge_three (by omega), smoothArithCount_two_ge_four (by omega)]
    have hle : 11 ≤ 9 * k := by omega
    simp only [show k ≠ 1 by omega, show k ≠ 3 by omega, hk7, ↓reduceIte]
    zify [hle]; omega

/-- **Theorem 4.3 (integer form)** for `2 ≤ n`:
`(arithCount 2 n : ℤ) = 9 * C_{n+1} - 16 * C_n + 5 * C_{n-1} - C_{n-2} +
∑_{j=2}^{⌊(n+1)/4⌋} C(n+1, 4j)`. -/
theorem arithCount_two_eq {n : ℕ} (hn : 2 ≤ n) :
    (arithCount 2 n : ℤ) =
      9 * (catalan (n + 1) : ℤ) - 16 * (catalan n : ℤ) + 5 * (catalan (n - 1) : ℤ) -
        (catalan (n - 2) : ℤ) +
        ∑ j ∈ Finset.Icc 2 ((n + 1) / 4), (Nat.ballotTriangle (n + 1) (4 * j) : ℤ) := by
  have hsum : (arithCount 2 n : ℤ) = ∑ k ∈ Finset.Icc 1 n,
      (Nat.ballotTriangle n k : ℤ) * ((smoothArithCount 1 k : ℤ) + (smoothArithCount 2 k : ℤ)) := by
    have hnat := arithCount_eq_sum_smoothArithCount (m := 2) (n := n)
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide)] at hnat
    have hc21 : Nat.ballotTriangle 2 1 = 1 := by rw [Nat.ballotTriangle_one (by decide)]; simp
    have hc22 : Nat.ballotTriangle 2 2 = 1 := Nat.ballotTriangle_self (by decide)
    simp only [hc21, hc22, one_mul] at hnat
    rw [← Finset.sum_add_distrib] at hnat
    have hz : ((arithCount 2 n : ℕ) : ℤ) = _ := congrArg Nat.cast hnat
    push_cast at hz; refine hz.trans (Finset.sum_congr rfl fun k _ ↦ ?_); ring
  rw [hsum]
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      (Nat.ballotTriangle n k : ℤ) * ((smoothArithCount 1 k : ℤ) + (smoothArithCount 2 k : ℤ)) =
        (9 * (k : ℤ) * (Nat.ballotTriangle n k : ℤ) - 7 * (Nat.ballotTriangle n k : ℤ)) +
          (if k = 1 then 4 * (Nat.ballotTriangle n k : ℤ) else 0) +
          (if k = 3 then (Nat.ballotTriangle n k : ℤ) else 0) +
          (if 7 ≤ k then (((k - 3) / 4 : ℕ) : ℤ) * (Nat.ballotTriangle n k : ℤ) else 0) := by
    intro k hk; rw [smoothOne_add_smoothTwo_cast (Finset.mem_Icc.mp hk).1]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hf1 : ∑ k ∈ Finset.Icc 1 n, (if k = 1 then 4 * (Nat.ballotTriangle n k : ℤ) else 0) =
      4 * (Nat.ballotTriangle n 1 : ℤ) := by
    rw [Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) h]
  have hf3 : ∑ k ∈ Finset.Icc 1 n, (if k = 3 then (Nat.ballotTriangle n k : ℤ) else 0) =
      (Nat.ballotTriangle n 3 : ℤ) := by
    rw [Finset.sum_ite_eq']
    split_ifs with h3
    · rfl
    · rw [Finset.mem_Icc] at h3; rw [Nat.ballotTriangle_of_lt (by omega), Nat.cast_zero]
  have htail : ∑ k ∈ Finset.Icc 1 n,
        (if 7 ≤ k then (((k - 3) / 4 : ℕ) : ℤ) * (Nat.ballotTriangle n k : ℤ) else 0) =
      ∑ j ∈ Finset.Icc 2 ((n + 1) / 4), (Nat.ballotTriangle (n + 1) (4 * j) : ℤ) := by
    rw [← Finset.sum_filter, show (Finset.Icc 1 n).filter (fun k ↦ 7 ≤ k) = Finset.Icc 7 n by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega]
    exact_mod_cast sum_Icc_div_four_mul_ballotTriangle n
  have hmul : ∑ k ∈ Finset.Icc 1 n, (k : ℤ) * (Nat.ballotTriangle n k : ℤ) =
      (catalan (n + 1) : ℤ) - (catalan n : ℤ) := by
    simpa [mul_assoc] using Nat.cast_sum_Icc_mul_ballotTriangle (R := ℤ) n
  have hfull : ∑ k ∈ Finset.Icc 1 n, (Nat.ballotTriangle n k : ℤ) = (catalan n : ℤ) := by
    exact_mod_cast Nat.sum_Icc_one_ballotTriangle (by omega)
  have hc1 : (Nat.ballotTriangle n 1 : ℤ) = (catalan (n - 1) : ℤ) := by
    exact_mod_cast Nat.ballotTriangle_one (by omega)
  have hc3 : (Nat.ballotTriangle n 3 : ℤ) = (catalan (n - 1) : ℤ) - (catalan (n - 2) : ℤ) :=
    Nat.cast_ballotTriangle_three hn
  have h9 : ∑ k ∈ Finset.Icc 1 n, 9 * (k : ℤ) * (Nat.ballotTriangle n k : ℤ) =
      9 * ∑ k ∈ Finset.Icc 1 n, (k : ℤ) * (Nat.ballotTriangle n k : ℤ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hf1, hf3, htail, h9, hmul, hfull, hc1, hc3]; ring

/-- Addition-form `ℕ` version of Theorem 4.3 for `2 ≤ n`. -/
theorem arithCount_two_add {n : ℕ} (hn : 2 ≤ n) :
    arithCount 2 n + 16 * catalan n + catalan (n - 2) =
      9 * catalan (n + 1) + 5 * catalan (n - 1) +
        ∑ j ∈ Finset.Icc 2 ((n + 1) / 4), Nat.ballotTriangle (n + 1) (4 * j) := by
  have hz := arithCount_two_eq hn; zify; linarith

private lemma catalan_pos (n : ℕ) : 0 < catalan n := by
  have h := Nat.ballotTriangle_pos (n := n + 1) (k := 1) le_rfl (by omega)
  rwa [Nat.ballotTriangle_one (by omega), Nat.add_sub_cancel] at h

/-- **Theorem 4.3 (asymptotic ratio to `C_{n+1}`)**:
`arithCount 2 n / catalan (n + 1) → 76523 / 14400` as `n → ∞`. -/
theorem tendsto_arithCount_two_div_catalan_succ :
    Filter.Tendsto (fun n ↦ (arithCount 2 n : ℝ) / (catalan (n + 1) : ℝ))
      Filter.atTop (nhds (76523 / 14400)) := by
  have h1 : Filter.Tendsto (fun n ↦ (catalan n : ℝ) / (catalan (n + 1) : ℝ))
      Filter.atTop (nhds (1 / 4)) := Nat.tendsto_catalan_div_catalan_succ
  have h2 : Filter.Tendsto (fun n ↦ (catalan (n - 1) : ℝ) / (catalan n : ℝ))
      Filter.atTop (nhds (1 / 4)) := Nat.tendsto_catalan_sub_one_div_catalan
  have h3 : Filter.Tendsto (fun n ↦ (catalan (n - 2) : ℝ) / (catalan (n - 1) : ℝ))
      Filter.atTop (nhds (1 / 4)) := h2.comp (Filter.tendsto_sub_atTop_nat 1)
  have htail := Nat.tendsto_sum_four_mul_ballotTriangle_div_catalan_succ
  have hcomb := ((((tendsto_const_nhds (x := (9 : ℝ))).sub (h1.const_mul 16)).add
    ((h2.mul h1).const_mul 5)).sub ((h3.mul h2).mul h1)).add htail
  have hval : (9 : ℝ) - 16 * (1 / 4) + 5 * (1 / 4 * (1 / 4)) - 1 / 4 * (1 / 4) * (1 / 4) +
      31 / 1800 = 76523 / 14400 := by norm_num
  rw [hval] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have h0 : (catalan (n - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (catalan_pos _).ne'
  have h00 : (catalan n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (catalan_pos _).ne'
  have h01 : (catalan (n + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (catalan_pos _).ne'
  have hadd : (arithCount 2 n : ℝ) =
      9 * (catalan (n + 1) : ℝ) - 16 * (catalan n : ℝ) + 5 * (catalan (n - 1) : ℝ) -
        (catalan (n - 2) : ℝ) +
        ∑ j ∈ Finset.Icc 2 ((n + 1) / 4), (Nat.ballotTriangle (n + 1) (4 * j) : ℝ) := by
    have hz : ((arithCount 2 n : ℤ) : ℝ) = _ := congrArg Int.cast (arithCount_two_eq hn)
    push_cast at hz; exact hz
  rw [hadd]
  field_simp [h0, h00, h01]

/-- **Theorem 1.5 (part 2, repaired)**: `arithCount 2 n / catalan n → 76523 / 3600` as
`n → ∞` (the paper prints `76523 / 57600`). -/
theorem tendsto_arithCount_two_div_catalan :
    Filter.Tendsto (fun n ↦ (arithCount 2 n : ℝ) / (catalan n : ℝ))
      Filter.atTop (nhds (76523 / 3600)) := by
  have hprod := tendsto_arithCount_two_div_catalan_succ.mul Nat.tendsto_catalan_succ_div_catalan
  rw [show (76523 : ℝ) / 14400 * 4 = 76523 / 3600 by norm_num] at hprod
  refine hprod.congr fun n ↦ ?_
  have h01 : (catalan (n + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (catalan_pos _).ne'
  exact div_mul_div_cancel₀ h01

private lemma catalan_eval {n prev val : ℕ} (hprev : catalan n = prev)
    (h : (n + 2) * val = 2 * (2 * n + 1) * prev) : catalan (n + 1) = val := by
  have hrec := Nat.add_two_mul_catalan_succ n
  rw [hprev, ← h] at hrec
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (n + 1)) hrec

private lemma ballotTriangle_eval {m k val : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    (h : (m - k).factorial * (m * val) = k * (2 * m - k - 1).descFactorial (m - k)) :
    Nat.ballotTriangle m k = val := by
  have hm : 0 < m := Nat.lt_of_lt_of_le hk hkm
  have hf : 0 < (m - k).factorial := Nat.factorial_pos (m - k)
  have hchoose : (m - k).factorial * (2 * m - k - 1).choose (m - 1) =
      (2 * m - k - 1).descFactorial (m - k) := by
    rw [← Nat.choose_symm (by omega : m - 1 ≤ 2 * m - k - 1),
      show 2 * m - k - 1 - (m - 1) = m - k by omega]
    exact (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
  have hmul : (m - k).factorial * (m * Nat.ballotTriangle m k) = (m - k).factorial * (m * val) := by
    rw [Nat.mul_ballotTriangle_eq hk hkm, mul_left_comm, hchoose, h]
  exact Nat.eq_of_mul_eq_mul_left hm (Nat.eq_of_mul_eq_mul_left hf hmul)

private lemma smooth_two_eval {n val : ℕ} (hn : 4 ≤ n)
    (h : 9 * n - 11 + (n - 3) / 4 = val) : smoothArithCount 2 n = val := by
  rw [smoothArithCount_two_ge_four hn, h]

private lemma sum_tail_empty {n : ℕ} (hn : n ≤ 6) :
    ∑ j ∈ Finset.Icc 2 ((n + 1) / 4), Nat.ballotTriangle (n + 1) (4 * j) = 0 := by
  rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]

private lemma sum_tail_one {n val : ℕ} (hn1 : 7 ≤ n) (hn2 : n ≤ 10)
    (hb : Nat.ballotTriangle (n + 1) 8 = val) :
    ∑ j ∈ Finset.Icc 2 ((n + 1) / 4), Nat.ballotTriangle (n + 1) (4 * j) = val := by
  rw [show (n + 1) / 4 = 2 by omega, Finset.Icc_self, Finset.sum_singleton, hb]

private lemma sum_tail_two {n v1 v2 : ℕ} (hn1 : 11 ≤ n) (hn2 : n ≤ 14)
    (hb1 : Nat.ballotTriangle (n + 1) 8 = v1) (hb2 : Nat.ballotTriangle (n + 1) 12 = v2) :
    ∑ j ∈ Finset.Icc 2 ((n + 1) / 4), Nat.ballotTriangle (n + 1) (4 * j) = v1 + v2 := by
  rw [show (n + 1) / 4 = 3 by omega, show Finset.Icc 2 3 = {2, 3} by decide,
    Finset.sum_pair (by decide), hb1, hb2]

private lemma arithCount_two_eval {n cn cm1 cm2 cp1 tail val : ℕ} (hn : 2 ≤ n)
    (h0 : catalan n = cn) (hm1 : catalan (n - 1) = cm1) (hm2 : catalan (n - 2) = cm2)
    (hp1 : catalan (n + 1) = cp1)
    (ht : ∑ j ∈ Finset.Icc 2 ((n + 1) / 4), Nat.ballotTriangle (n + 1) (4 * j) = tail)
    (heq : val + 16 * cn + cm2 = 9 * cp1 + 5 * cm1 + tail) :
    arithCount 2 n = val := by
  have h := arithCount_two_add hn
  rw [h0, hm1, hm2, hp1, ht] at h
  omega

/-- Verification of all 15 rows (`1 ≤ n ≤ 15`) of Table 1: exact values of
`(smoothArithCount 2 n, arithCount 2 n)`. -/
theorem table_P2n_values :
    (smoothArithCount 2 1 = 3 ∧ arithCount 2 1 = 6) ∧
    (smoothArithCount 2 2 = 8 ∧ arithCount 2 2 = 17) ∧
    (smoothArithCount 2 3 = 17 ∧ arithCount 2 3 = 55) ∧
    (smoothArithCount 2 4 = 25 ∧ arithCount 2 4 = 177) ∧
    (smoothArithCount 2 5 = 34 ∧ arithCount 2 5 = 581) ∧
    (smoothArithCount 2 6 = 43 ∧ arithCount 2 6 = 1945) ∧
    (smoothArithCount 2 7 = 53 ∧ arithCount 2 7 = 6625) ∧
    (smoothArithCount 2 8 = 62 ∧ arithCount 2 8 = 22899) ∧
    (smoothArithCount 2 9 = 71 ∧ arithCount 2 9 = 80137) ∧
    (smoothArithCount 2 10 = 80 ∧ arithCount 2 10 = 283426) ∧
    (smoothArithCount 2 11 = 90 ∧ arithCount 2 11 = 1011561) ∧
    (smoothArithCount 2 12 = 99 ∧ arithCount 2 12 = 3638862) ∧
    (smoothArithCount 2 13 = 108 ∧ arithCount 2 13 = 13180428) ∧
    (smoothArithCount 2 14 = 117 ∧ arithCount 2 14 = 48031613) ∧
    (smoothArithCount 2 15 = 127 ∧ arithCount 2 15 = 175978875) := by
  have hc0 : catalan 0 = 1 := catalan_zero
  have hc1 : catalan 1 = 1 := catalan_one
  have hc2 : catalan 2 = 2 := catalan_two
  have hc3 : catalan 3 = 5 := catalan_three
  have hc4 : catalan 4 = 14 := catalan_eval hc3 (by decide)
  have hc5 : catalan 5 = 42 := catalan_eval hc4 (by decide)
  have hc6 : catalan 6 = 132 := catalan_eval hc5 (by decide)
  have hc7 : catalan 7 = 429 := catalan_eval hc6 (by decide)
  have hc8 : catalan 8 = 1430 := catalan_eval hc7 (by decide)
  have hc9 : catalan 9 = 4862 := catalan_eval hc8 (by decide)
  have hc10 : catalan 10 = 16796 := catalan_eval hc9 (by decide)
  have hc11 : catalan 11 = 58786 := catalan_eval hc10 (by decide)
  have hc12 : catalan 12 = 208012 := catalan_eval hc11 (by decide)
  have hc13 : catalan 13 = 742900 := catalan_eval hc12 (by decide)
  have hc14 : catalan 14 = 2674440 := catalan_eval hc13 (by decide)
  have hc15 : catalan 15 = 9694845 := catalan_eval hc14 (by decide)
  have hc16 : catalan 16 = 35357670 := catalan_eval hc15 (by decide)
  have hb8_8 : Nat.ballotTriangle 8 8 = 1 := Nat.ballotTriangle_self (by decide)
  have hb9_8 : Nat.ballotTriangle 9 8 = 8 := Nat.ballotTriangle_succ_self 8
  have hb10_8 : Nat.ballotTriangle 10 8 = 44 :=
    ballotTriangle_eval (by decide) (by decide) (by decide)
  have hb11_8 : Nat.ballotTriangle 11 8 = 208 :=
    ballotTriangle_eval (by decide) (by decide) (by decide)
  have hb12_8 : Nat.ballotTriangle 12 8 = 910 :=
    ballotTriangle_eval (by decide) (by decide) (by decide)
  have hb13_8 : Nat.ballotTriangle 13 8 = 3808 :=
    ballotTriangle_eval (by decide) (by decide) (by decide)
  have hb14_8 : Nat.ballotTriangle 14 8 = 15504 :=
    ballotTriangle_eval (by decide) (by decide) (by decide)
  have hb15_8 : Nat.ballotTriangle 15 8 = 62016 :=
    ballotTriangle_eval (by decide) (by decide) (by decide)
  have hb16_8 : Nat.ballotTriangle 16 8 = 245157 :=
    ballotTriangle_eval (by decide) (by decide) (by decide)
  have hb12_12 : Nat.ballotTriangle 12 12 = 1 := Nat.ballotTriangle_self (by decide)
  have hb13_12 : Nat.ballotTriangle 13 12 = 12 := Nat.ballotTriangle_succ_self 12
  have hb14_12 : Nat.ballotTriangle 14 12 = 90 :=
    ballotTriangle_eval (by decide) (by decide) (by decide)
  have hb15_12 : Nat.ballotTriangle 15 12 = 544 :=
    ballotTriangle_eval (by decide) (by decide) (by decide)
  have hb16_12 : Nat.ballotTriangle 16 12 = 2907 :=
    ballotTriangle_eval (by decide) (by decide) (by decide)
  have hb16_16 : Nat.ballotTriangle 16 16 = 1 := Nat.ballotTriangle_self (by decide)
  have ht15 : ∑ j ∈ Finset.Icc 2 ((15 + 1) / 4), Nat.ballotTriangle (15 + 1) (4 * j) =
      245157 + (2907 + 1) := by
    rw [show (15 + 1) / 4 = 4 by decide, show Finset.Icc 2 4 = {2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide), hb16_8, hb16_12, hb16_16]
  refine ⟨⟨smoothArithCount_two_one, arithCount_two_one⟩,
    ⟨smoothArithCount_two_two,
      arithCount_two_eval (by decide) hc2 hc1 hc0 hc3 (sum_tail_empty (by decide)) (by decide)⟩,
    ⟨smoothArithCount_two_three,
      arithCount_two_eval (by decide) hc3 hc2 hc1 hc4 (sum_tail_empty (by decide)) (by decide)⟩,
    ⟨smooth_two_eval (by decide) (by decide),
      arithCount_two_eval (by decide) hc4 hc3 hc2 hc5 (sum_tail_empty (by decide)) (by decide)⟩,
    ⟨smooth_two_eval (by decide) (by decide),
      arithCount_two_eval (by decide) hc5 hc4 hc3 hc6 (sum_tail_empty (by decide)) (by decide)⟩,
    ⟨smooth_two_eval (by decide) (by decide),
      arithCount_two_eval (by decide) hc6 hc5 hc4 hc7 (sum_tail_empty (by decide)) (by decide)⟩,
    ⟨smooth_two_eval (by decide) (by decide),
      arithCount_two_eval (by decide) hc7 hc6 hc5 hc8
        (sum_tail_one (by decide) (by decide) hb8_8) (by decide)⟩,
    ⟨smooth_two_eval (by decide) (by decide),
      arithCount_two_eval (by decide) hc8 hc7 hc6 hc9
        (sum_tail_one (by decide) (by decide) hb9_8) (by decide)⟩,
    ⟨smooth_two_eval (by decide) (by decide),
      arithCount_two_eval (by decide) hc9 hc8 hc7 hc10
        (sum_tail_one (by decide) (by decide) hb10_8) (by decide)⟩,
    ⟨smooth_two_eval (by decide) (by decide),
      arithCount_two_eval (by decide) hc10 hc9 hc8 hc11
        (sum_tail_one (by decide) (by decide) hb11_8) (by decide)⟩,
    ⟨smooth_two_eval (by decide) (by decide),
      arithCount_two_eval (by decide) hc11 hc10 hc9 hc12
        (sum_tail_two (by decide) (by decide) hb12_8 hb12_12) (by decide)⟩,
    ⟨smooth_two_eval (by decide) (by decide),
      arithCount_two_eval (by decide) hc12 hc11 hc10 hc13
        (sum_tail_two (by decide) (by decide) hb13_8 hb13_12) (by decide)⟩,
    ⟨smooth_two_eval (by decide) (by decide),
      arithCount_two_eval (by decide) hc13 hc12 hc11 hc14
        (sum_tail_two (by decide) (by decide) hb14_8 hb14_12) (by decide)⟩,
    ⟨smooth_two_eval (by decide) (by decide),
      arithCount_two_eval (by decide) hc14 hc13 hc12 hc15
        (sum_tail_two (by decide) (by decide) hb15_8 hb15_12) (by decide)⟩,
    ⟨smooth_two_eval (by decide) (by decide),
      arithCount_two_eval (by decide) hc15 hc14 hc13 hc16 ht15 (by decide)⟩⟩

end Papers.arxiv_1903_01398

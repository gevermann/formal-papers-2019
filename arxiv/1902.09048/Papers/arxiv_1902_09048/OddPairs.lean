module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitya Mani, Simon Rubinstein-Salzedo,
   "Diophantine Tuples over $\mathbb{Z}_p$", arXiv:1902.09048 (v1),
   https://arxiv.org/abs/1902.09048. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1902_09048.PairsAndTriadic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RingTheory.DiscreteValuationRing.Basic

/-!
# Odd-Characteristic Diophantine Pairs over $\mathcal{O}_K$ and $\mathbb{Z}_p$

This module formalizes §3 (Lemmas 3.3–3.7 and Theorem 3.1) and §7 Theorem 7.1 of
`arXiv:1902.09048` (`arXiv:1902.09048v1`), evaluating the general valuation-$\beta$ pair strata
$B_\beta(r)$ and the total densities $\mathrm{dioph}_2^r(\mathcal{O}_K)$ and
$\mathrm{dioph}_2^r(\mathbb{Z}_p)$ across all valuation parities and residue-character regimes in
odd residue characteristic, together with the $r = 0$ case and explicit $\mathbb{Z}_3$ /
$\mathcal{O}_{\mathbb{Q}_3}$ formalization-note witnesses, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1902_09048.pairGenValStratumLocalRing`,
  `Papers.arxiv_1902_09048.pairGenValStratumPadic`: general valuation-$\beta$ strata
  $B_\beta(r) = \{(a, b) : ab + r \ne 0,\, v(ab + r) = \beta,\, ab + r \in \square\}$ over
  $\mathcal{O}_K$ and $\mathbb{Z}_p$, bridged at $\beta = 2k$ to `pairValStratumLocalRing` and
  `pairValStratumPadic`.
* `Papers.arxiv_1902_09048.pairGenValStratumLocalRing_eq_empty_of_odd`,
  `Papers.arxiv_1902_09048.localRingProdMeasure_pairGenValStratum_of_odd`,
  `Papers.arxiv_1902_09048.localRingProdMeasure_pairGenValStratum_eq`,
  `Papers.arxiv_1902_09048.localRingProdMeasure_pairValStratum_of_lt`,
  `Papers.arxiv_1902_09048.localRingProdMeasure_pairValStratum_of_gt`,
  `Papers.arxiv_1902_09048.localRingProdMeasure_pairValStratum_of_eq_one`,
  `Papers.arxiv_1902_09048.localRingProdMeasure_pairValStratum_of_eq_neg_one`,
  `Papers.arxiv_1902_09048.padicProdMeasure_pairValStratum_eq_localRing`,
  `Papers.arxiv_1902_09048.padicProdMeasure_pairGenValStratum_eq_localRing`,
  `Papers.arxiv_1902_09048.padicProdMeasure_pairValStratum_of_lt`,
  `Papers.arxiv_1902_09048.padicProdMeasure_pairValStratum_of_gt`,
  `Papers.arxiv_1902_09048.padicProdMeasure_pairGenValStratum_of_odd`,
  `Papers.arxiv_1902_09048.padicProdMeasure_pairGenValStratum_eq`:
  $\mathcal{O}_K$ and $\mathbb{Z}_p$ stratum-measure formulas for Lemmas 3.5–3.7.
* `Papers.arxiv_1902_09048.diophLocalRing_two_eq_tsum_pairValStratum`,
  `Papers.arxiv_1902_09048.diophLocalRing_two_zero`,
  `Papers.arxiv_1902_09048.diophPadic_two_zero`: stratum-sum decomposition of
  $\mathrm{dioph}_2^r(\mathcal{O}_K)$ and exact evaluation at $r = 0$.
* `Papers.arxiv_1902_09048.diophLocalRing_two_of_odd_addVal`,
  `Papers.arxiv_1902_09048.diophLocalRing_two_of_even_addVal_chi_eq_one`,
  `Papers.arxiv_1902_09048.diophLocalRing_two_of_even_addVal_chi_eq_neg_one`,
  `Papers.arxiv_1902_09048.diophLocalRing_two_of_residueQuadChar_eq_one`,
  `Papers.arxiv_1902_09048.diophLocalRing_two_of_residueQuadChar_eq_neg_one`,
  `Papers.arxiv_1902_09048.diophLocalRing_two_one`,
  `Papers.arxiv_1902_09048.diophLocalRing_two_eq`: exact formulas for
  $\mathrm{dioph}_2^r(\mathcal{O}_K)$ (Theorem 7.1).
* `Papers.arxiv_1902_09048.diophPadic_two_of_quadraticChar_eq_one`,
  `Papers.arxiv_1902_09048.diophPadic_two_of_quadraticChar_eq_neg_one`,
  `Papers.arxiv_1902_09048.diophPadic_two_one`,
  `Papers.arxiv_1902_09048.diophPadic_two_of_odd_valuation`,
  `Papers.arxiv_1902_09048.diophPadic_two_of_even_valuation_eq_one`,
  `Papers.arxiv_1902_09048.diophPadic_two_of_even_valuation_eq_neg_one`,
  `Papers.arxiv_1902_09048.diophPadic_two_eq`: exact formulas for
  $\mathrm{dioph}_2^r(\mathbb{Z}_p)$ (Lemmas 3.3–3.4 and Theorem 3.1).
* `Papers.arxiv_1902_09048.padicProdMeasure_pairValStratum_three_three_one_ne_printed`,
  `Papers.arxiv_1902_09048.padicProdMeasure_pairGenValStratum_three_alpha_ne_printed`,
  `Papers.arxiv_1902_09048.diophPadic_two_three_three_ne_printed`,
  `Papers.arxiv_1902_09048.diophPadic_two_three_nine_ne_printed`,
  `Papers.arxiv_1902_09048.diophPadic_two_three_eighteen_ne_printed`,
  `Papers.arxiv_1902_09048.diophLocalRing_two_padicThree_ne_printed`: explicit $\mathbb{Z}_3$
  and $\mathcal{O}_{\mathbb{Q}_3}$ witnesses refuting the unamended expressions in Lemma 3.5,
  Lemma 3.7, Theorem 3.1, and Theorem 7.1 across every $\alpha > 0$ branch.

## Source correspondence

* §3, Lemmas 3.5–3.7 (`main.tex` lines 319–396): `pairGenValStratumLocalRing`,
  `pairGenValStratumPadic`, `localRingProdMeasure_pairValStratum_of_lt`,
  `localRingProdMeasure_pairValStratum_of_gt`, `localRingProdMeasure_pairValStratum_of_eq_one`,
  `localRingProdMeasure_pairValStratum_of_eq_neg_one`,
  `localRingProdMeasure_pairGenValStratum_of_odd`, `localRingProdMeasure_pairGenValStratum_eq`,
  `padicProdMeasure_pairValStratum_of_lt`, `padicProdMeasure_pairValStratum_of_gt`,
  `padicProdMeasure_pairGenValStratum_of_odd`, `padicProdMeasure_pairGenValStratum_eq`.
* §3, Lemmas 3.3–3.4 (`main.tex` lines 272–317) and Theorem 3.1 (`main.tex` lines 245–266,
  398–425): `diophPadic_two_*`.
* §7, Theorem 7.1 (`main.tex` lines 737–758): `diophLocalRing_two_*`.

## Formalization notes

* In `arXiv:1902.09048v1` §3, Lemma 3.5 (`main.tex` line 322), lifting
  $b' \pmod{p^{\beta + 1 - \alpha}}$ to $\pmod{p^{\beta + 1 - e_b}}$ yields $p^{e_a}$ lifts
  rather than $p^\alpha$, so the true stratum measure for $\beta > \alpha$ is
  $(\alpha + 1)(p - 1)^2 / (2 p^{\beta + 2})$ rather than
  $(p - 1)(p^{\alpha + 1} - 1) / (2 p^{\beta + 2})$. At $p = 3, r = 3$ ($\alpha = 1$),
  $\beta = 2$, the true measure is $4/81$ while the printed formula evaluates to $8/81$.
* In Theorem 3.1 (`main.tex` lines 254–259) and Lemma 3.7 (`main.tex` lines 364–365), the
  $\chi(s) = 1$ and $\chi(s) = -1$ branches are swapped relative to the proof of Lemma 3.7 and
  Theorem 7.1: at $p = 3, r = 9$ ($\alpha = 2, s = 1, (s/3) = 1$) we have $\mu(B_2) = 1/9 \ne 2/27$,
  and at $p = 3, r = 18$ ($\alpha = 2, s = 2, (s/3) = -1$) we have $\mu(B_2) = 2/27 \ne 1/9$
  (`padicProdMeasure_pairGenValStratum_three_alpha_ne_printed`).
* Consequently, in Theorem 3.1 (`main.tex` lines 252–259) and Theorem 7.1 (`main.tex` lines
  744–751), all three $\alpha > 0$ branches inherit the Lemma 3.5 lift-count slip (evaluating at
  $p = 3, r = 3$ to $1/3$ instead of $5/18$; at $p = 3, r = 9$ to $109/324$ in Theorem 3.1 and
  $121/324$ in Theorem 7.1 instead of $37/108$; and at $p = 3, r = 18$ to $121/324$ in Theorem 3.1
  and $109/324$ in Theorem 7.1 instead of $11/36$).
-/

public section

open MeasureTheory ValuativeRel IsNonarchimedeanLocalField
open scoped ENNReal BigOperators

namespace Papers.arxiv_1902_09048

/-! ### Section 3 Lemmas 3.5–3.7: Pair Stratum Measure Specializations -/

/-- General valuation-$\beta$ stratum
$B_\beta(r) = \{(a, b) \in \mathcal{O}_K^2 : ab + r \ne 0,\, v_\pi(ab + r) = \beta,\,
ab + r \in \square(\mathcal{O}_K)\}$ for $D(r)$ pairs over $\mathcal{O}_K$. -/
def pairGenValStratumLocalRing (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (r : 𝒪[K]) (β : ℕ) : Set (Fin 2 → 𝒪[K]) :=
  {a | a 0 * a 1 + r ≠ 0 ∧
    IsDiscreteValuationRing.addVal 𝒪[K] (a 0 * a 1 + r) = (β : ℕ) ∧ IsSquare (a 0 * a 1 + r)}

/-- Unfolding equation for `pairGenValStratumLocalRing`. -/
theorem pairGenValStratumLocalRing_def (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (r : 𝒪[K]) (β : ℕ) :
    pairGenValStratumLocalRing K r β =
      {a | a 0 * a 1 + r ≠ 0 ∧
        IsDiscreteValuationRing.addVal 𝒪[K] (a 0 * a 1 + r) = (β : ℕ) ∧
        IsSquare (a 0 * a 1 + r)} := by rfl

/-- Membership characterization for `pairGenValStratumLocalRing`. -/
@[simp, grind =]
theorem mem_pairGenValStratumLocalRing {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {r : 𝒪[K]} {β : ℕ}
    {a : Fin 2 → 𝒪[K]} :
    a ∈ pairGenValStratumLocalRing K r β ↔
      a 0 * a 1 + r ≠ 0 ∧ IsDiscreteValuationRing.addVal 𝒪[K] (a 0 * a 1 + r) = (β : ℕ) ∧
        IsSquare (a 0 * a 1 + r) := Iff.rfl

/-- At even valuations `2 * k`, `pairGenValStratumLocalRing` coincides with
`pairValStratumLocalRing`. -/
@[simp]
theorem pairGenValStratumLocalRing_two_mul (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (r : 𝒪[K]) (k : ℕ) :
    pairGenValStratumLocalRing K r (2 * k) = pairValStratumLocalRing K r k := by ext a; simp

/-- General valuation-$\beta$ stratum
$B_\beta(r) = \{(a, b) \in \mathbb{Z}_p^2 : ab + r \ne 0,\, v_p(ab + r) = \beta,\,
ab + r \in \square(\mathbb{Z}_p)\}$ for $D(r)$ pairs over $\mathbb{Z}_p$. -/
def pairGenValStratumPadic (p : ℕ) [Fact p.Prime] (r : ℤ_[p]) (β : ℕ) : Set (Fin 2 → ℤ_[p]) :=
  {a | a 0 * a 1 + r ≠ 0 ∧ (a 0 * a 1 + r).valuation = β ∧ IsSquare (a 0 * a 1 + r)}

/-- Unfolding equation for `pairGenValStratumPadic`. -/
theorem pairGenValStratumPadic_def (p : ℕ) [Fact p.Prime] (r : ℤ_[p]) (β : ℕ) :
    pairGenValStratumPadic p r β =
      {a | a 0 * a 1 + r ≠ 0 ∧ (a 0 * a 1 + r).valuation = β ∧ IsSquare (a 0 * a 1 + r)} := by rfl

/-- Membership characterization for `pairGenValStratumPadic`. -/
@[simp, grind =]
theorem mem_pairGenValStratumPadic {p : ℕ} [Fact p.Prime] {r : ℤ_[p]} {β : ℕ}
    {a : Fin 2 → ℤ_[p]} :
    a ∈ pairGenValStratumPadic p r β ↔
      a 0 * a 1 + r ≠ 0 ∧ (a 0 * a 1 + r).valuation = β ∧ IsSquare (a 0 * a 1 + r) := Iff.rfl

/-- At even valuations `2 * k`, `pairGenValStratumPadic` coincides with `pairValStratumPadic`. -/
@[simp]
theorem pairGenValStratumPadic_two_mul (p : ℕ) [Fact p.Prime] (r : ℤ_[p]) (k : ℕ) :
    pairGenValStratumPadic p r (2 * k) = pairValStratumPadic p r k := by ext a; simp

/-- In odd residue characteristic, any odd-valuation pair stratum over $\mathcal{O}_K$ is empty
because every nonzero square in $\mathcal{O}_K$ has even valuation. -/
theorem pairGenValStratumLocalRing_eq_empty_of_odd {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2)
    (r : 𝒪[K]) {β : ℕ} (hβ : Odd β) :
    pairGenValStratumLocalRing K r β = ∅ := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  ext a
  simp only [mem_pairGenValStratumLocalRing, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hne, hval, hsq⟩
  obtain ⟨n, _, _, hnval, hneven, _⟩ := (isSquare_localRing_of_ne_zero_iff hchar hπ hne).mp hsq
  have hβeq : β = n := Nat.cast_injective (hval.symm.trans hnval)
  exact (Nat.not_even_iff_odd.mpr hβ) (hβeq ▸ hneven)

/-- In odd residue characteristic, any odd-valuation pair stratum over $\mathcal{O}_K$ has Haar
product measure $0$. -/
theorem localRingProdMeasure_pairGenValStratum_of_odd {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2)
    (r : 𝒪[K]) {β : ℕ} (hβ : Odd β) :
    (localRingProdMeasure K 2).real (pairGenValStratumLocalRing K r β) = 0 := by
  rw [pairGenValStratumLocalRing_eq_empty_of_odd hchar r hβ, measureReal_empty]

/-- Stratum measure specialization when `2 * k < α`:
`(localRingProdMeasure K 2).real (pairValStratumLocalRing K r k) =
((2 * k + 1 : ℕ) : ℝ) * (q - 1)^2 / (2 * q^(2 * k + 2))`. -/
theorem localRingProdMeasure_pairValStratum_of_lt {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2)
    {π : 𝒪[K]} (hπ : Irreducible π) {r : 𝒪[K]} {α : ℕ} {s : 𝒪[K]ˣ}
    (hrs : r = (s : 𝒪[K]) * π ^ α) {k : ℕ} (hk : 2 * k < α) :
    (localRingProdMeasure K 2).real (pairValStratumLocalRing K r k) =
      ((2 * k + 1 : ℕ) : ℝ) * ((Nat.card 𝓀[K] : ℝ) - 1) ^ 2 /
        (2 * (Nat.card 𝓀[K] : ℝ) ^ (2 * k + 2)) := by
  rw [localRingProdMeasure_pairValStratum hchar hπ hrs k]
  split_ifs <;> first | rfl | omega

/-- Stratum measure specialization when `α < 2 * k`:
`(localRingProdMeasure K 2).real (pairValStratumLocalRing K r k) =
((α + 1 : ℕ) : ℝ) * (q - 1)^2 / (2 * q^(2 * k + 2))`. -/
theorem localRingProdMeasure_pairValStratum_of_gt {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2)
    {π : 𝒪[K]} (hπ : Irreducible π) {r : 𝒪[K]} {α : ℕ} {s : 𝒪[K]ˣ}
    (hrs : r = (s : 𝒪[K]) * π ^ α) {k : ℕ} (hk : α < 2 * k) :
    (localRingProdMeasure K 2).real (pairValStratumLocalRing K r k) =
      ((α + 1 : ℕ) : ℝ) * ((Nat.card 𝓀[K] : ℝ) - 1) ^ 2 /
        (2 * (Nat.card 𝓀[K] : ℝ) ^ (2 * k + 2)) := by
  rw [localRingProdMeasure_pairValStratum hchar hπ hrs k]
  split_ifs; rfl

/-- Stratum measure specialization when `α = 2 * k` and `residueQuadChar K s = 1`:
`(localRingProdMeasure K 2).real (pairValStratumLocalRing K r k) =
(α * (q - 1)^2 + q^2 + 1) / (2 * q^(α + 2))`. -/
theorem localRingProdMeasure_pairValStratum_of_eq_one {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2)
    {π : 𝒪[K]} (hπ : Irreducible π) {r : 𝒪[K]} {α : ℕ} {s : 𝒪[K]ˣ}
    (hrs : r = (s : 𝒪[K]) * π ^ α) {k : ℕ} (hk : α = 2 * k)
    (hs : residueQuadChar K s = 1) :
    (localRingProdMeasure K 2).real (pairValStratumLocalRing K r k) =
      ((α : ℝ) * ((Nat.card 𝓀[K] : ℝ) - 1) ^ 2 + (Nat.card 𝓀[K] : ℝ) ^ 2 + 1) /
        (2 * (Nat.card 𝓀[K] : ℝ) ^ (α + 2)) := by
  rw [localRingProdMeasure_pairValStratum hchar hπ hrs k]
  split_ifs <;> first | rfl | omega

/-- Stratum measure specialization when `α = 2 * k` and `residueQuadChar K s = -1`:
`(localRingProdMeasure K 2).real (pairValStratumLocalRing K r k) =
((α + 1 : ℕ) : ℝ) * (q - 1)^2 / (2 * q^(α + 2))`. -/
theorem localRingProdMeasure_pairValStratum_of_eq_neg_one {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2)
    {π : 𝒪[K]} (hπ : Irreducible π) {r : 𝒪[K]} {α : ℕ} {s : 𝒪[K]ˣ}
    (hrs : r = (s : 𝒪[K]) * π ^ α) {k : ℕ} (hk : α = 2 * k)
    (hs : residueQuadChar K s = -1) :
    (localRingProdMeasure K 2).real (pairValStratumLocalRing K r k) =
      ((α + 1 : ℕ) : ℝ) * ((Nat.card 𝓀[K] : ℝ) - 1) ^ 2 /
        (2 * (Nat.card 𝓀[K] : ℝ) ^ (α + 2)) := by
  rw [localRingProdMeasure_pairValStratum hchar hπ hrs k]
  split_ifs <;> first | rfl | omega

/-- Unified evaluation of the equal-valuation stratum $B_\alpha(r)$ over $\mathcal{O}_K$ across
all three parity and residue-character branches ($\alpha$ odd, $\alpha$ even with $\chi(s) = 1$,
and $\alpha$ even with $\chi(s) = -1$). -/
theorem localRingProdMeasure_pairGenValStratum_eq {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2)
    {π : 𝒪[K]} (hπ : Irreducible π) {r : 𝒪[K]} {α : ℕ} {s : 𝒪[K]ˣ}
    (hrs : r = (s : 𝒪[K]) * π ^ α) :
    (localRingProdMeasure K 2).real (pairGenValStratumLocalRing K r α) =
      if Odd α then 0
      else if residueQuadChar K s = 1 then
        ((α : ℝ) * ((Nat.card 𝓀[K] : ℝ) - 1) ^ 2 + (Nat.card 𝓀[K] : ℝ) ^ 2 + 1) /
          (2 * (Nat.card 𝓀[K] : ℝ) ^ (α + 2))
      else
        ((α + 1 : ℕ) : ℝ) * ((Nat.card 𝓀[K] : ℝ) - 1) ^ 2 /
          (2 * (Nat.card 𝓀[K] : ℝ) ^ (α + 2)) := by
  split_ifs with hodd hs1
  · exact localRingProdMeasure_pairGenValStratum_of_odd hchar r hodd
  · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hodd
    have hα : α = 2 * k := by omega
    rw [hα, pairGenValStratumLocalRing_two_mul,
      localRingProdMeasure_pairValStratum_of_eq_one hchar hπ (hα ▸ hrs) rfl hs1]
  · obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hodd
    have hα : α = 2 * k := by omega
    have hres_ne : IsLocalRing.residue 𝒪[K] (s : 𝒪[K]) ≠ 0 :=
      (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr s.isUnit
    have hsn1 : residueQuadChar K (s : 𝒪[K]) = -1 := by
      rw [residueQuadChar_def] at hs1 ⊢
      exact (finQuadChar_dichotomy hres_ne).resolve_left hs1
    rw [hα, pairGenValStratumLocalRing_two_mul,
      localRingProdMeasure_pairValStratum_of_eq_neg_one hchar hπ (hα ▸ hrs) rfl hsn1]

/-! ### Decomposition of $\mathrm{dioph}_2^r(\mathcal{O}_K)$ and the $r = 0$ Case -/

/-- Nullity of a single-coordinate zero hyperplane `{a : Fin 2 → 𝒪[K] | a i = 0}` under
`localRingProdMeasure K 2`. -/
private theorem localRingProdMeasure_real_coord_eq_zero {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (i : Fin 2) :
    (localRingProdMeasure K 2).real {a : Fin 2 → 𝒪[K] | a i = 0} = 0 := by
  let _ : MeasurableSpace 𝒪[K] := borel 𝒪[K]
  have _ := localRingProdMeasure_isProbabilityMeasure K 2
  set q : ℕ := Nat.card 𝓀[K]
  have hq_gt : 1 < q := Finite.one_lt_card
  set S : Set (Fin 2 → 𝒪[K]) := {a | a i = 0}
  have hle (n : ℕ) : (localRingProdMeasure K 2).real S ≤ (q : ℝ)⁻¹ ^ n := by
    let Q := 𝒪[K] ⧸ IsLocalRing.maximalIdeal 𝒪[K] ^ n
    let mk : 𝒪[K] →+* Q := Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[K] ^ n)
    let P : Set (Fin 2 → Q) := {b | b i = 0}
    have hsub : S ⊆ {a : Fin 2 → 𝒪[K] | (fun j ↦ mk (a j)) ∈ P} := by
      intro a ha
      change mk (a i) = 0
      rw [show a i = 0 from ha, map_zero]
    let j : Fin 2 := if i = 0 then 1 else 0
    have heqP : P ≃ Q :=
      { toFun := fun b ↦ b.1 j
        invFun := fun x ↦ ⟨fun k ↦ if k = i then 0 else x, by simp [P]⟩
        left_inv := fun b ↦ Subtype.ext <| funext fun k ↦ by
          have hb0 : b.1 i = 0 := b.2
          by_cases hki : k = i
          · subst hki; simpa using hb0.symm
          · have hkj : k = j := by fin_cases i <;> fin_cases k <;> simp_all [j]
            subst hkj; simp [hki]
        right_inv := fun x ↦ by fin_cases i <;> simp [j] }
    have hcardP : Nat.card P = q ^ n := by
      rw [Nat.card_congr heqP, natCard_quotient_maximalIdeal_pow_localRing]
    calc (localRingProdMeasure K 2).real S
        ≤ (localRingProdMeasure K 2).real {a : Fin 2 → 𝒪[K] | (fun j ↦ mk (a j)) ∈ P} :=
          measureReal_mono hsub
      _ = (Nat.card P : ℝ) / (q : ℝ) ^ (2 * n) :=
          localRingProdMeasure_real_preimage_quotient K 2 n P
      _ = (q : ℝ) ^ n / (q : ℝ) ^ (2 * n) := by rw [hcardP, Nat.cast_pow]
      _ = (q : ℝ)⁻¹ ^ n := by
          have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
          have h2n : (q : ℝ) ^ (2 * n) = (q : ℝ) ^ n * (q : ℝ) ^ n := by
            rw [← pow_add]; congr 1; omega
          have hqn : (q : ℝ) ^ n ≠ 0 := pow_ne_zero n hq0
          rw [h2n, inv_pow, div_eq_mul_inv, mul_inv]
          field_simp [hqn]
  refine le_antisymm ?_ measureReal_nonneg
  have hq_gt_real : (1 : ℝ) < (q : ℝ) := Nat.one_lt_cast.mpr hq_gt
  have hlim : Filter.Tendsto (fun n : ℕ ↦ (q : ℝ)⁻¹ ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hq_gt_real)
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Filter.Eventually.of_forall hle)

/-- Nullity of the zero locus `{a : Fin 2 → 𝒪[K] | a 0 * a 1 + r = 0}` for every `r : 𝒪[K]`. -/
private theorem localRingProdMeasure_real_mul_add_eq_zero_any
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (r : 𝒪[K]) :
    (localRingProdMeasure K 2).real {a : Fin 2 → 𝒪[K] | a 0 * a 1 + r = 0} = 0 := by
  by_cases hr : r = 0
  · subst hr
    let _ : MeasurableSpace 𝒪[K] := borel 𝒪[K]
    have _ := localRingProdMeasure_isProbabilityMeasure K 2
    have hsub : {a : Fin 2 → 𝒪[K] | a 0 * a 1 + 0 = 0} ⊆
        {a : Fin 2 → 𝒪[K] | a 0 = 0} ∪ {a : Fin 2 → 𝒪[K] | a 1 = 0} := by
      intro a ha
      have hmul : a 0 * a 1 = 0 := by simpa using ha
      exact mul_eq_zero.mp hmul
    refine le_antisymm ?_ measureReal_nonneg
    calc (localRingProdMeasure K 2).real {a : Fin 2 → 𝒪[K] | a 0 * a 1 + 0 = 0}
        ≤ (localRingProdMeasure K 2).real
            ({a : Fin 2 → 𝒪[K] | a 0 = 0} ∪ {a : Fin 2 → 𝒪[K] | a 1 = 0}) :=
          measureReal_mono hsub
      _ ≤ (localRingProdMeasure K 2).real {a : Fin 2 → 𝒪[K] | a 0 = 0} +
            (localRingProdMeasure K 2).real {a : Fin 2 → 𝒪[K] | a 1 = 0} :=
          measureReal_union_le _ _
      _ = 0 := by
          rw [localRingProdMeasure_real_coord_eq_zero 0,
            localRingProdMeasure_real_coord_eq_zero 1, add_zero]
  · exact localRingProdMeasure_real_mul_add_eq_zero hr

/-- Any congruence-class preimage modulo `𝓂[K] ^ n` in `(Fin m → 𝒪[K])` is open, hence
measurable in the product Borel σ-algebra. -/
private theorem measurableSet_preimage_quotient {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (m n : ℕ)
    (S : Set (Fin m → (𝒪[K] ⧸ IsLocalRing.maximalIdeal 𝒪[K] ^ n))) :
    @MeasurableSet (Fin m → 𝒪[K])
      (@MeasurableSpace.pi (Fin m) (fun _ ↦ 𝒪[K]) (fun _ ↦ borel 𝒪[K]))
      {a : Fin m → 𝒪[K] |
        (fun i ↦ Ideal.Quotient.mk (IsLocalRing.maximalIdeal 𝒪[K] ^ n) (a i)) ∈ S} := by
  classical
  let _ : MeasurableSpace 𝒪[K] := borel 𝒪[K]
  let _ : BorelSpace 𝒪[K] := ⟨rfl⟩
  let _ : MeasurableSpace (Fin m → 𝒪[K]) := borel (Fin m → 𝒪[K])
  let _ : BorelSpace (Fin m → 𝒪[K]) := ⟨rfl⟩
  let In : Ideal 𝒪[K] := IsLocalRing.maximalIdeal 𝒪[K] ^ n
  let Q := 𝒪[K] ⧸ In
  have _ : Finite Q := Nat.finite_of_card_ne_zero <| by
    rw [natCard_quotient_maximalIdeal_pow_localRing]; exact pow_ne_zero n Nat.card_pos.ne'
  let _ : Fintype Q := Fintype.ofFinite Q
  have hIn_open : IsOpen (In : Set 𝒪[K]) := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
    have hclosed : IsClosed (In : Set 𝒪[K]) := by
      rw [show (In : Set 𝒪[K]) = Set.range (fun x : 𝒪[K] ↦ ϖ ^ n * x) by
        ext; simp [In, hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
          dvd_def, eq_comm]]
      exact (isCompact_range (continuous_const.mul continuous_id)).isClosed
    have _ : In.toAddSubgroup.FiniteIndex :=
      ⟨by change Nat.card (𝒪[K] ⧸ In) ≠ 0; rw [natCard_quotient_maximalIdeal_pow_localRing]
          exact pow_ne_zero n Nat.card_pos.ne'⟩
    exact AddSubgroup.isOpen_of_isClosed_of_finiteIndex In.toAddSubgroup hclosed
  let φ : (Fin m → 𝒪[K]) →+ (Fin m → Q) :=
    AddMonoidHom.mk' (fun a i ↦ Ideal.Quotient.mk In (a i)) (fun _ _ ↦ by ext; simp)
  have hker_open : IsOpen (φ.ker : Set (Fin m → 𝒪[K])) := by
    rw [show (φ.ker : Set (Fin m → 𝒪[K])) = Set.univ.pi fun _ ↦ (In : Set 𝒪[K]) by
      ext a; change φ a = 0 ↔ _; simp [φ, funext_iff, Ideal.Quotient.eq_zero_iff_mem]]
    exact isOpen_set_pi Set.finite_univ fun _ _ ↦ hIn_open
  have hsurj : Function.Surjective φ := fun b ↦
    ⟨fun i ↦ (Ideal.Quotient.mk_surjective (b i)).choose,
     funext fun i ↦ (Ideal.Quotient.mk_surjective (b i)).choose_spec⟩
  have hfib_open (b : Fin m → Q) : IsOpen (φ ⁻¹' {b}) := by
    obtain ⟨a₀, rfl⟩ := hsurj b
    have hpre : φ ⁻¹' {φ a₀} = (fun a : Fin m → 𝒪[K] ↦ a - a₀) ⁻¹' (φ.ker : Set _) := by
      ext a
      simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, AddMonoidHom.mem_ker,
        map_sub, sub_eq_zero]
    rw [hpre]
    exact hker_open.preimage (continuous_id.sub continuous_const)
  rw [measurableSpace_pi_localRing_eq_borel]
  have hunion : {a : Fin m → 𝒪[K] | (fun i ↦ Ideal.Quotient.mk In (a i)) ∈ S} =
      ⋃ b ∈ S, φ ⁻¹' {b} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff,
      exists_prop]
    refine ⟨fun ha ↦ ⟨φ a, ha, rfl⟩, ?_⟩
    rintro ⟨b, hb, hba⟩
    have heq : (fun i ↦ Ideal.Quotient.mk In (a i)) = b := hba
    rwa [heq]
  rw [hunion]
  exact (isOpen_biUnion fun b _ ↦ hfib_open b).measurableSet

/-- Measurability of `pairValStratumLocalRing K r k` in odd residue characteristic. -/
private theorem measurableSet_pairValStratumLocalRing {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2)
    (r : 𝒪[K]) (k : ℕ) :
    @MeasurableSet (Fin 2 → 𝒪[K])
      (@MeasurableSpace.pi (Fin 2) (fun _ ↦ 𝒪[K]) (fun _ ↦ borel 𝒪[K]))
      (pairValStratumLocalRing K r k) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  let n : ℕ := 2 * k + 1
  let In := IsLocalRing.maximalIdeal 𝒪[K] ^ n
  let Q := 𝒪[K] ⧸ In
  let mk : 𝒪[K] →+* Q := Ideal.Quotient.mk In
  let SqSet : Set Q :=
    {y : Q | ∃ u : 𝒪[K], IsLocalRing.residue 𝒪[K] u ≠ 0 ∧
      IsSquare (IsLocalRing.residue 𝒪[K] u) ∧ mk (π ^ (2 * k) * u) = y}
  let P : Set (Fin 2 → Q) := {b | b 0 * b 1 + mk r ∈ SqSet}
  have hset : pairValStratumLocalRing K r k = {a : Fin 2 → 𝒪[K] | (fun i ↦ mk (a i)) ∈ P} := by
    ext a
    rw [mem_pairValStratumLocalRing, Set.mem_ofPred_eq]
    have hiff := addVal_eq_two_mul_and_isSquare_localRing_iff hchar hπ k (a 0 * a 1 + r)
    constructor
    · rintro ⟨_, hval, hsq⟩
      obtain ⟨u, hune, husq, hmem⟩ := hiff.mp ⟨hval, hsq⟩
      refine ⟨u, hune, husq, ?_⟩
      change mk (π ^ (2 * k) * u) = mk (a 0) * mk (a 1) + mk r
      rw [← map_mul, ← map_add]
      exact ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr hmem).symm
    · rintro ⟨u, hune, husq, hu_eq⟩
      change mk (π ^ (2 * k) * u) = mk (a 0) * mk (a 1) + mk r at hu_eq
      have hmem : a 0 * a 1 + r - π ^ (2 * k) * u ∈ In := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add, map_mul]
        exact sub_eq_zero.mpr hu_eq.symm
      obtain ⟨hval, hsq⟩ := hiff.mpr ⟨u, hune, husq, hmem⟩
      have hne : a 0 * a 1 + r ≠ 0 := fun h0 ↦ by
        rw [h0, IsDiscreteValuationRing.addVal_zero] at hval
        exact absurd hval.symm WithTop.coe_ne_top
      exact ⟨hne, hval, hsq⟩
  rw [hset]
  exact measurableSet_preimage_quotient 2 n P

/-- Partition of `diophTupleSet 2 r \ {a | a 0 * a 1 + r = 0}` into the even-valuation strata
`pairValStratumLocalRing K r k`. -/
private theorem diophTupleSet_two_sdiff_eq_iUnion_pairValStratum {K : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] (r : 𝒪[K]) :
    diophTupleSet 2 r \ {a : Fin 2 → 𝒪[K] | a 0 * a 1 + r = 0} =
      ⋃ k : ℕ, pairValStratumLocalRing K r k := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  ext a
  simp only [Set.mem_sdiff, mem_diophTupleSet, isDrTuple_two_iff, Set.mem_ofPred_eq,
    Set.mem_iUnion, mem_pairValStratumLocalRing]
  constructor
  · rintro ⟨⟨y, hy⟩, hne⟩
    have hy0 : y ≠ 0 := fun h0 ↦ hne (by simp [hy, h0])
    obtain ⟨k, u, hyu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy0 hπ
    have hmul : a 0 * a 1 + r = ((u * u : 𝒪[K]ˣ) : 𝒪[K]) * π ^ (2 * k) := by
      calc a 0 * a 1 + r = y * y := hy
        _ = ((u : 𝒪[K]) * π ^ k) * ((u : 𝒪[K]) * π ^ k) := by rw [hyu]
        _ = ((u * u : 𝒪[K]ˣ) : 𝒪[K]) * π ^ (2 * k) := by push_cast; ring
    have hval := IsDiscreteValuationRing.addVal_def (a 0 * a 1 + r) (u * u) hπ (2 * k) hmul
    exact ⟨k, hne, hval, ⟨y, hy⟩⟩
  · rintro ⟨_, hne, _, hsq⟩
    exact ⟨hsq, hne⟩

/-- Exact countable stratum-sum decomposition of `diophLocalRing K 2 r` for every `r : 𝒪[K]` in
odd residue characteristic (including `r = 0`). -/
theorem diophLocalRing_two_eq_tsum_pairValStratum {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2)
    (r : 𝒪[K]) :
    diophLocalRing K 2 r =
      ∑' k : ℕ, (localRingProdMeasure K 2).real (pairValStratumLocalRing K r k) := by
  let _ : MeasurableSpace 𝒪[K] := borel 𝒪[K]
  have _ := localRingProdMeasure_isProbabilityMeasure K 2
  have hzero := localRingProdMeasure_real_mul_add_eq_zero_any r
  have hsdiff :
      (localRingProdMeasure K 2).real
          (diophTupleSet 2 r \ {a : Fin 2 → 𝒪[K] | a 0 * a 1 + r = 0}) =
        (localRingProdMeasure K 2).real (diophTupleSet 2 r) :=
    measureReal_sdiff_null hzero
  have hdisj : Pairwise (Function.onFun Disjoint (pairValStratumLocalRing K r)) :=
    fun i j hij ↦ by
      rw [Function.onFun, Set.disjoint_left]
      intro a hai haj
      have hi := (mem_pairValStratumLocalRing.mp hai).2.1
      have hj := (mem_pairValStratumLocalRing.mp haj).2.1
      have heq : ((2 * i : ℕ) : ℕ∞) = ((2 * j : ℕ) : ℕ∞) := hi.symm.trans hj
      have h2ij : 2 * i = 2 * j := Nat.cast_injective heq
      exact hij (by omega)
  rw [diophLocalRing_eq_prodMeasure_real, ← hsdiff,
    diophTupleSet_two_sdiff_eq_iUnion_pairValStratum,
    localRingProdMeasure_real_iUnion_nat K 2
      (measurableSet_pairValStratumLocalRing hchar r) hdisj]

/-- Congruence invariance modulo `π ^ (2 * k + 1)` shows `pairValStratumLocalRing K 0 k =
pairValStratumLocalRing K (π ^ (2 * k + 1)) k`. -/
private theorem pairValStratumLocalRing_zero_eq {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2)
    {π : 𝒪[K]} (hπ : Irreducible π) (k : ℕ) :
    pairValStratumLocalRing K 0 k = pairValStratumLocalRing K (π ^ (2 * k + 1)) k := by
  ext a
  simp only [mem_pairValStratumLocalRing]
  have hiff1 := addVal_eq_two_mul_and_isSquare_localRing_iff hchar hπ k (a 0 * a 1 + 0)
  have hiff2 :=
    addVal_eq_two_mul_and_isSquare_localRing_iff hchar hπ k (a 0 * a 1 + π ^ (2 * k + 1))
  have hpi : π ^ (2 * k + 1) ∈ IsLocalRing.maximalIdeal 𝒪[K] ^ (2 * k + 1) := by
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  have hcongr (u : 𝒪[K]) :
      a 0 * a 1 + 0 - π ^ (2 * k) * u ∈ IsLocalRing.maximalIdeal 𝒪[K] ^ (2 * k + 1) ↔
        a 0 * a 1 + π ^ (2 * k + 1) - π ^ (2 * k) * u ∈
          IsLocalRing.maximalIdeal 𝒪[K] ^ (2 * k + 1) := by
    have heq : a 0 * a 1 + π ^ (2 * k + 1) - π ^ (2 * k) * u =
        (a 0 * a 1 + 0 - π ^ (2 * k) * u) + π ^ (2 * k + 1) := by ring
    rw [heq]
    constructor
    · intro h; exact (IsLocalRing.maximalIdeal 𝒪[K] ^ (2 * k + 1)).add_mem h hpi
    · intro h
      have hs := (IsLocalRing.maximalIdeal 𝒪[K] ^ (2 * k + 1)).sub_mem h hpi
      simpa using hs
  constructor
  · rintro ⟨_, hval, hsq⟩
    obtain ⟨u, hune, husq, hu⟩ := hiff1.mp ⟨hval, hsq⟩
    obtain ⟨hval2, hsq2⟩ := hiff2.mpr ⟨u, hune, husq, (hcongr u).mp hu⟩
    have hne2 : a 0 * a 1 + π ^ (2 * k + 1) ≠ 0 := fun h0 ↦ by
      rw [h0, IsDiscreteValuationRing.addVal_zero] at hval2
      exact absurd hval2.symm WithTop.coe_ne_top
    exact ⟨hne2, hval2, hsq2⟩
  · rintro ⟨_, hval2, hsq2⟩
    obtain ⟨u, hune, husq, hu2⟩ := hiff2.mp ⟨hval2, hsq2⟩
    obtain ⟨hval1, hsq1⟩ := hiff1.mpr ⟨u, hune, husq, (hcongr u).mpr hu2⟩
    have hne1 : a 0 * a 1 + 0 ≠ 0 := fun h0 ↦ by
      rw [h0, IsDiscreteValuationRing.addVal_zero] at hval1
      exact absurd hval1.symm WithTop.coe_ne_top
    exact ⟨hne1, hval1, hsq1⟩

/-- Positivity and denominator nonvanishing facts for `q = (Nat.card 𝓀[K] : ℝ)`. -/
private theorem natCard_residueField_gt_one_real (K : Type*) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] :
    (1 : ℝ) < (Nat.card 𝓀[K] : ℝ) :=
  Nat.one_lt_cast.mpr Finite.one_lt_card

/-- Exact evaluation of `HasSum (fun k : ℕ ↦ (2 * (k : ℝ) + 1) * q⁻¹ ^ (2 * k + 2))` for
`1 < q`. -/
private theorem hasSum_two_mul_add_one_mul_inv_pow {q : ℝ} (hq : 1 < q) :
    HasSum (fun k : ℕ ↦ (2 * (k : ℝ) + 1) * q⁻¹ ^ (2 * k + 2))
      ((q ^ 2 + 1) / (q ^ 2 - 1) ^ 2) := by
  let x : ℝ := (q ^ 2)⁻¹
  have hx_nonneg : 0 ≤ x := by positivity
  have hx_lt : x < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq (by norm_num))
  have hx_norm : ‖x‖ < 1 := by simpa [Real.norm_of_nonneg hx_nonneg] using hx_lt
  have h1 : HasSum (fun n : ℕ ↦ (n : ℝ) * x ^ n) (x / (1 - x) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hx_norm
  have h2 : HasSum (fun n : ℕ ↦ x ^ n) (1 - x)⁻¹ :=
    hasSum_geometric_of_lt_one hx_nonneg hx_lt
  have hcomb := ((h1.mul_left 2).add h2).mul_left x
  have hterm (k : ℕ) :
      x * (2 * ((k : ℝ) * x ^ k) + x ^ k) = (2 * (k : ℝ) + 1) * q⁻¹ ^ (2 * k + 2) := by
    have hpow : x ^ k = q⁻¹ ^ (2 * k) := by simp [x, pow_mul, inv_pow]
    have hxpow : x = q⁻¹ ^ 2 := by simp [x, inv_pow]
    rw [hpow, hxpow]
    have heq : q⁻¹ ^ 2 * q⁻¹ ^ (2 * k) = q⁻¹ ^ (2 * k + 2) := by rw [← pow_add]; ring_nf
    calc q⁻¹ ^ 2 * (2 * ((k : ℝ) * q⁻¹ ^ (2 * k)) + q⁻¹ ^ (2 * k))
        = (2 * (k : ℝ) + 1) * (q⁻¹ ^ 2 * q⁻¹ ^ (2 * k)) := by ring
      _ = (2 * (k : ℝ) + 1) * q⁻¹ ^ (2 * k + 2) := by rw [heq]
  have hq0 : q ≠ 0 := by linarith
  have hq2 : q ^ 2 - 1 ≠ 0 := by nlinarith
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx_lt.ne'
  have hsum_eq : x * (2 * (x / (1 - x) ^ 2) + (1 - x)⁻¹) = (q ^ 2 + 1) / (q ^ 2 - 1) ^ 2 := by
    simp only [x]
    field_simp [hq0, hq2, hx1]
    ring
  rw [hsum_eq] at hcomb
  simpa only [hterm] using hcomb

/-- Exact evaluation of `HasSum (fun k : ℕ ↦ q⁻¹ ^ (2 * k + 2)) (1 / (q ^ 2 - 1))` for `1 < q`. -/
private theorem hasSum_inv_pow_two_mul_add_two {q : ℝ} (hq : 1 < q) :
    HasSum (fun k : ℕ ↦ q⁻¹ ^ (2 * k + 2)) (1 / (q ^ 2 - 1)) := by
  let x : ℝ := (q ^ 2)⁻¹
  have hx_nonneg : 0 ≤ x := by positivity
  have hx_lt : x < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hq (by norm_num))
  have hgeom := (hasSum_geometric_of_lt_one hx_nonneg hx_lt).mul_left x
  have hterm (k : ℕ) : x * x ^ k = q⁻¹ ^ (2 * k + 2) := by
    have hpow : x ^ k = q⁻¹ ^ (2 * k) := by simp [x, pow_mul, inv_pow]
    have hxpow : x = q⁻¹ ^ 2 := by simp [x, inv_pow]
    rw [hpow, hxpow, ← pow_add]
    congr 1; omega
  have hq0 : q ≠ 0 := by linarith
  have hq2 : q ^ 2 - 1 ≠ 0 := by nlinarith
  have hx1 : 1 - x ≠ 0 := sub_ne_zero.mpr hx_lt.ne'
  have hsum_eq : x * (1 - x)⁻¹ = 1 / (q ^ 2 - 1) := by
    simp only [x]
    field_simp [hq0, hq2, hx1]
  rw [hsum_eq] at hgeom
  simpa only [hterm] using hgeom

/-- Algebraic simplification of `((q - 1) ^ 2 / 2) * ((q ^ 2 + 1) / (q ^ 2 - 1) ^ 2)` for
`1 < q`. -/
private theorem mul_tsum_zero_stratum_eq {q : ℝ} (hq : 1 < q) :
    ((q - 1) ^ 2 / 2) * ((q ^ 2 + 1) / (q ^ 2 - 1) ^ 2) =
      (q ^ 2 + 1) / (2 * (q + 1) ^ 2) := by
  have hq1 : q + 1 ≠ 0 := by linarith
  have hqm1 : q - 1 ≠ 0 := by linarith
  have hq2 : q ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp [hq1, hqm1, hq2]
  ring

/-- Exact Haar measure of Diophantine pairs at `r = 0` over $\mathcal{O}_K$ in odd residue
characteristic: $\mathrm{dioph}_2^0(\mathcal{O}_K) = (q^2 + 1) / (2 (q + 1)^2)$. -/
theorem diophLocalRing_two_zero {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2) :
    diophLocalRing K 2 0 =
      ((Nat.card 𝓀[K] : ℝ) ^ 2 + 1) / (2 * ((Nat.card 𝓀[K] : ℝ) + 1) ^ 2) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hq_gt := natCard_residueField_gt_one_real K
  set q : ℝ := (Nat.card 𝓀[K] : ℝ)
  have hterm (k : ℕ) :
      (localRingProdMeasure K 2).real (pairValStratumLocalRing K 0 k) =
        ((q - 1) ^ 2 / 2) * ((2 * (k : ℝ) + 1) * q⁻¹ ^ (2 * k + 2)) := by
    rw [pairValStratumLocalRing_zero_eq hchar hπ k]
    have hrs : π ^ (2 * k + 1) = ((1 : 𝒪[K]ˣ) : 𝒪[K]) * π ^ (2 * k + 1) := by simp
    rw [localRingProdMeasure_pairValStratum_of_lt hchar hπ hrs (by omega)]
    rw [show (Nat.card 𝓀[K] : ℝ) = q from rfl, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one, inv_pow]
    ring
  rw [diophLocalRing_two_eq_tsum_pairValStratum hchar 0]
  simp_rw [hterm, tsum_mul_left, (hasSum_two_mul_add_one_mul_inv_pow hq_gt).tsum_eq]
  exact mul_tsum_zero_stratum_eq hq_gt

/-- Exact Haar measure of Diophantine pairs at `r = 0` over $\mathbb{Z}_p$ for an odd prime $p$:
$\mathrm{dioph}_2^0(\mathbb{Z}_p) = (p^2 + 1) / (2 (p + 1)^2)$. -/
theorem diophPadic_two_zero {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    diophPadic 2 p 0 = ((p : ℝ) ^ 2 + 1) / (2 * ((p : ℝ) + 1) ^ 2) := by
  have hchar : ringChar 𝓀[ℚ_[p]] ≠ 2 := by rw [ringChar_residueField_padic p]; exact hp
  rw [diophPadic_eq_diophLocalRing, map_zero, diophLocalRing_two_zero hchar,
    Padic.natCard_residueField p]

/-! ### Section 3 & Theorem 7.1: Finite-Plus-Tail Summation and Exact Formulas -/

/-- Exact tail series `∑' k, (2*(k + j + 1) + 1) * q⁻¹ ^ (2*(k + j + 1) + 2)` for `1 < q`. -/
private theorem hasSum_two_mul_add_one_mul_inv_pow_add {q : ℝ} (hq : 1 < q) (j : ℕ) :
    HasSum (fun k : ℕ ↦ (2 * ((k + (j + 1) : ℕ) : ℝ) + 1) * q⁻¹ ^ (2 * (k + (j + 1)) + 2))
      (q⁻¹ ^ (2 * j + 2) *
        ((q ^ 2 + 1) / (q ^ 2 - 1) ^ 2 + (2 * (j : ℝ) + 2) / (q ^ 2 - 1))) := by
  have h1 := hasSum_two_mul_add_one_mul_inv_pow hq
  have h2 := (hasSum_inv_pow_two_mul_add_two hq).mul_left (2 * (j : ℝ) + 2)
  have hcomb := (h1.add h2).mul_left (q⁻¹ ^ (2 * j + 2))
  have hterm (k : ℕ) :
      q⁻¹ ^ (2 * j + 2) *
          ((2 * (k : ℝ) + 1) * q⁻¹ ^ (2 * k + 2) + (2 * (j : ℝ) + 2) * q⁻¹ ^ (2 * k + 2)) =
        (2 * ((k + (j + 1) : ℕ) : ℝ) + 1) * q⁻¹ ^ (2 * (k + (j + 1)) + 2) := by
    have hpow : q⁻¹ ^ (2 * j + 2) * q⁻¹ ^ (2 * k + 2) = q⁻¹ ^ (2 * (k + (j + 1)) + 2) := by
      rw [← pow_add]; congr 1; omega
    calc q⁻¹ ^ (2 * j + 2) *
            ((2 * (k : ℝ) + 1) * q⁻¹ ^ (2 * k + 2) + (2 * (j : ℝ) + 2) * q⁻¹ ^ (2 * k + 2))
        = (2 * (k : ℝ) + 1 + (2 * (j : ℝ) + 2)) * (q⁻¹ ^ (2 * j + 2) * q⁻¹ ^ (2 * k + 2)) := by
            ring
      _ = (2 * ((k + (j + 1) : ℕ) : ℝ) + 1) * q⁻¹ ^ (2 * (k + (j + 1)) + 2) := by
            rw [hpow, Nat.cast_add, Nat.cast_add, Nat.cast_one]; ring
  have hmul_eq :
      q⁻¹ ^ (2 * j + 2) *
          ((q ^ 2 + 1) / (q ^ 2 - 1) ^ 2 + (2 * (j : ℝ) + 2) * (1 / (q ^ 2 - 1))) =
        q⁻¹ ^ (2 * j + 2) *
          ((q ^ 2 + 1) / (q ^ 2 - 1) ^ 2 + (2 * (j : ℝ) + 2) / (q ^ 2 - 1)) := by
    ring
  rw [hmul_eq] at hcomb
  simpa only [hterm] using hcomb

/-- Exact shifted tail `HasSum (fun k ↦ q⁻¹ ^ (2 * (k + (j + 1)) + 2))` for `1 < q`. -/
private theorem hasSum_inv_pow_two_mul_add_two_add {q : ℝ} (hq : 1 < q) (j : ℕ) :
    HasSum (fun k : ℕ ↦ q⁻¹ ^ (2 * (k + (j + 1)) + 2)) (q⁻¹ ^ (2 * j + 2) / (q ^ 2 - 1)) := by
  have h := (hasSum_inv_pow_two_mul_add_two hq).mul_left (q⁻¹ ^ (2 * j + 2))
  have hterm (k : ℕ) : q⁻¹ ^ (2 * j + 2) * q⁻¹ ^ (2 * k + 2) = q⁻¹ ^ (2 * (k + (j + 1)) + 2) := by
    rw [← pow_add]; congr 1; omega
  have hsum : q⁻¹ ^ (2 * j + 2) * (1 / (q ^ 2 - 1)) = q⁻¹ ^ (2 * j + 2) / (q ^ 2 - 1) := by ring
  rw [hsum] at h
  simpa only [hterm] using h

/-- Unified finite-plus-tail summation lemma for a sequence `u : ℕ → ℝ` whose initial terms
`k ≤ j` equal `((q - 1) ^ 2 / 2) * (2 * k + 1) * q⁻¹ ^ (2 * k + 2)` and whose tail terms
`k ≥ j + 1` equal `C * ((q - 1) ^ 2 / 2) * q⁻¹ ^ (2 * k + 2)`. -/
private theorem tsum_head_add_const_tail {q C : ℝ} (hq : 1 < q) (j : ℕ) {u : ℕ → ℝ}
    (hhead : ∀ k ∈ Finset.range (j + 1),
      u k = ((q - 1) ^ 2 / 2) * ((2 * (k : ℝ) + 1) * q⁻¹ ^ (2 * k + 2)))
    (htail : ∀ k : ℕ,
      u (k + (j + 1)) = C * ((q - 1) ^ 2 / 2) * q⁻¹ ^ (2 * (k + (j + 1)) + 2)) :
    (∑' k : ℕ, u k) =
      ((q - 1) ^ 2 / 2) *
        ((q ^ 2 + 1) / (q ^ 2 - 1) ^ 2 -
          q⁻¹ ^ (2 * j + 2) * ((q ^ 2 + 1) / (q ^ 2 - 1) ^ 2 + (2 * (j : ℝ) + 2) / (q ^ 2 - 1))) +
        C * ((q - 1) ^ 2 / 2) * (q⁻¹ ^ (2 * j + 2) / (q ^ 2 - 1)) := by
  have htail_hasSum :
      HasSum (fun k : ℕ ↦ u (k + (j + 1)))
        (C * ((q - 1) ^ 2 / 2) * (q⁻¹ ^ (2 * j + 2) / (q ^ 2 - 1))) := by
    simp_rw [htail]
    exact (hasSum_inv_pow_two_mul_add_two_add hq j).mul_left _
  have hu_summ : Summable u := (summable_nat_add_iff (j + 1)).mp htail_hasSum.summable
  have hf_hasSum := hasSum_two_mul_add_one_mul_inv_pow hq
  have hft_hasSum := hasSum_two_mul_add_one_mul_inv_pow_add hq j
  have hfin_f :
      (∑ k ∈ Finset.range (j + 1), (2 * (k : ℝ) + 1) * q⁻¹ ^ (2 * k + 2)) =
        (q ^ 2 + 1) / (q ^ 2 - 1) ^ 2 -
          q⁻¹ ^ (2 * j + 2) *
            ((q ^ 2 + 1) / (q ^ 2 - 1) ^ 2 + (2 * (j : ℝ) + 2) / (q ^ 2 - 1)) := by
    have hsplit := hf_hasSum.summable.sum_add_tsum_nat_add (j + 1)
    rw [hf_hasSum.tsum_eq, hft_hasSum.tsum_eq] at hsplit
    linarith
  rw [← hu_summ.sum_add_tsum_nat_add (j + 1), Finset.sum_congr rfl hhead, ← Finset.mul_sum,
    hfin_f, htail_hasSum.tsum_eq]

/-- Finite-plus-tail stratum sum for odd `α = 2 * j + 1`. -/
private theorem tsum_pairValStratum_odd {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2)
    {π : 𝒪[K]} (hπ : Irreducible π) {r : 𝒪[K]} {α : ℕ} {s : 𝒪[K]ˣ}
    (hrs : r = (s : 𝒪[K]) * π ^ α) {j : ℕ} (hα : α = 2 * j + 1) :
    (∑' k : ℕ, (localRingProdMeasure K 2).real (pairValStratumLocalRing K r k)) =
      ((Nat.card 𝓀[K] : ℝ) ^ 2 + 1) / (2 * ((Nat.card 𝓀[K] : ℝ) + 1) ^ 2) *
        (1 - 1 / (Nat.card 𝓀[K] : ℝ) ^ (α + 1)) := by
  have hq_gt := natCard_residueField_gt_one_real K
  set q : ℝ := (Nat.card 𝓀[K] : ℝ)
  have hhead (k : ℕ) (hk : k ∈ Finset.range (j + 1)) :
      (localRingProdMeasure K 2).real (pairValStratumLocalRing K r k) =
        ((q - 1) ^ 2 / 2) * ((2 * (k : ℝ) + 1) * q⁻¹ ^ (2 * k + 2)) := by
    have hlt : 2 * k < α := by have := Finset.mem_range.mp hk; omega
    rw [localRingProdMeasure_pairValStratum_of_lt hchar hπ hrs hlt]
    rw [show (Nat.card 𝓀[K] : ℝ) = q from rfl, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one, inv_pow]
    ring
  have htail (k : ℕ) :
      (localRingProdMeasure K 2).real (pairValStratumLocalRing K r (k + (j + 1))) =
        ((α + 1 : ℕ) : ℝ) * ((q - 1) ^ 2 / 2) * q⁻¹ ^ (2 * (k + (j + 1)) + 2) := by
    have hgt : α < 2 * (k + (j + 1)) := by omega
    rw [localRingProdMeasure_pairValStratum_of_gt hchar hπ hrs hgt]
    rw [show (Nat.card 𝓀[K] : ℝ) = q from rfl, inv_pow]
    ring
  rw [tsum_head_add_const_tail hq_gt j hhead htail]
  have ha_real : ((α + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 2 := by rw [hα]; push_cast; ring
  have hpow : q⁻¹ ^ (2 * j + 2) = (q ^ (α + 1))⁻¹ := by
    rw [show 2 * j + 2 = α + 1 by omega, inv_pow]
  rw [ha_real, hpow]
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q + 1 ≠ 0 := by linarith
  have hqm1 : q - 1 ≠ 0 := by linarith
  have hq2 : q ^ 2 - 1 ≠ 0 := by nlinarith
  have hqa0 : q ^ (α + 1) ≠ 0 := pow_ne_zero _ hq0
  change _ = (q ^ 2 + 1) / (2 * (q + 1) ^ 2) * (1 - 1 / q ^ (α + 1))
  field_simp [hq0, hq1, hqm1, hq2, hqa0]
  ring

/-- Finite-plus-tail stratum sum for even `α = 2 * j` and `residueQuadChar K s = -1`. -/
private theorem tsum_pairValStratum_even_neg {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2)
    {π : 𝒪[K]} (hπ : Irreducible π) {r : 𝒪[K]} {α : ℕ} {s : 𝒪[K]ˣ}
    (hrs : r = (s : 𝒪[K]) * π ^ α) {j : ℕ} (hα : α = 2 * j) (hs : residueQuadChar K s = -1) :
    (∑' k : ℕ, (localRingProdMeasure K 2).real (pairValStratumLocalRing K r k)) =
      ((Nat.card 𝓀[K] : ℝ) ^ 2 + 1) / (2 * ((Nat.card 𝓀[K] : ℝ) + 1) ^ 2) -
        1 / (((Nat.card 𝓀[K] : ℝ) + 1) ^ 2 * (Nat.card 𝓀[K] : ℝ) ^ α) := by
  have hq_gt := natCard_residueField_gt_one_real K
  set q : ℝ := (Nat.card 𝓀[K] : ℝ)
  have hhead (k : ℕ) (hk : k ∈ Finset.range (j + 1)) :
      (localRingProdMeasure K 2).real (pairValStratumLocalRing K r k) =
        ((q - 1) ^ 2 / 2) * ((2 * (k : ℝ) + 1) * q⁻¹ ^ (2 * k + 2)) := by
    have hle : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rw [localRingProdMeasure_pairValStratum_of_eq_neg_one hchar hπ hrs hα hs]
      rw [show (Nat.card 𝓀[K] : ℝ) = q from rfl, hα, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one, inv_pow]
      ring
    · rw [localRingProdMeasure_pairValStratum_of_lt hchar hπ hrs (by omega)]
      rw [show (Nat.card 𝓀[K] : ℝ) = q from rfl, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one, inv_pow]
      ring
  have htail (k : ℕ) :
      (localRingProdMeasure K 2).real (pairValStratumLocalRing K r (k + (j + 1))) =
        ((α + 1 : ℕ) : ℝ) * ((q - 1) ^ 2 / 2) * q⁻¹ ^ (2 * (k + (j + 1)) + 2) := by
    have hgt : α < 2 * (k + (j + 1)) := by omega
    rw [localRingProdMeasure_pairValStratum_of_gt hchar hπ hrs hgt]
    rw [show (Nat.card 𝓀[K] : ℝ) = q from rfl, inv_pow]
    ring
  rw [tsum_head_add_const_tail hq_gt j hhead htail]
  have ha_real : ((α + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 1 := by rw [hα]; push_cast; ring
  have hpow : q⁻¹ ^ (2 * j + 2) = (q ^ 2)⁻¹ * (q ^ α)⁻¹ := by
    rw [show 2 * j + 2 = 2 + α by omega, pow_add, inv_pow, inv_pow]
  rw [ha_real, hpow]
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q + 1 ≠ 0 := by linarith
  have hqm1 : q - 1 ≠ 0 := by linarith
  have hq2 : q ^ 2 - 1 ≠ 0 := by nlinarith
  have hqa0 : q ^ α ≠ 0 := pow_ne_zero _ hq0
  change _ = (q ^ 2 + 1) / (2 * (q + 1) ^ 2) - 1 / ((q + 1) ^ 2 * q ^ α)
  field_simp [hq0, hq1, hqm1, hq2, hqa0]
  ring

/-- Exact Haar measure of Diophantine pairs over $\mathcal{O}_K$ when $r = s \pi^\alpha$ has odd
valuation $\alpha$ in odd residue characteristic. -/
theorem diophLocalRing_two_of_odd_addVal {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2)
    {π : 𝒪[K]} (hπ : Irreducible π) {r : 𝒪[K]} {α : ℕ} {s : 𝒪[K]ˣ}
    (hrs : r = (s : 𝒪[K]) * π ^ α) (hα : Odd α) :
    diophLocalRing K 2 r =
      ((Nat.card 𝓀[K] : ℝ) ^ 2 + 1) / (2 * ((Nat.card 𝓀[K] : ℝ) + 1) ^ 2) *
        (1 - 1 / (Nat.card 𝓀[K] : ℝ) ^ (α + 1)) := by
  obtain ⟨j, hj⟩ := hα
  rw [diophLocalRing_two_eq_tsum_pairValStratum hchar r]
  exact tsum_pairValStratum_odd hchar hπ hrs hj

/-- Exact Haar measure of Diophantine pairs over $\mathcal{O}_K$ when $r = s \pi^\alpha$ has
even valuation $\alpha$ and $\chi(s) = -1$ in odd residue characteristic. -/
theorem diophLocalRing_two_of_even_addVal_chi_eq_neg_one {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2)
    {π : 𝒪[K]} (hπ : Irreducible π) {r : 𝒪[K]} {α : ℕ} {s : 𝒪[K]ˣ}
    (hrs : r = (s : 𝒪[K]) * π ^ α) (hα : Even α) (hs : residueQuadChar K s = -1) :
    diophLocalRing K 2 r =
      ((Nat.card 𝓀[K] : ℝ) ^ 2 + 1) / (2 * ((Nat.card 𝓀[K] : ℝ) + 1) ^ 2) -
        1 / (((Nat.card 𝓀[K] : ℝ) + 1) ^ 2 * (Nat.card 𝓀[K] : ℝ) ^ α) := by
  obtain ⟨j, hj⟩ := hα
  rw [diophLocalRing_two_eq_tsum_pairValStratum hchar r]
  exact tsum_pairValStratum_even_neg hchar hπ hrs (j := j) (by omega) hs

/-- Exact Haar measure of Diophantine pairs over $\mathcal{O}_K$ when $r = s \pi^\alpha$ has
even valuation $\alpha$ and $\chi(s) = 1$ in odd residue characteristic. -/
theorem diophLocalRing_two_of_even_addVal_chi_eq_one {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2)
    {π : 𝒪[K]} (hπ : Irreducible π) {r : 𝒪[K]} {α : ℕ} {s : 𝒪[K]ˣ}
    (hrs : r = (s : 𝒪[K]) * π ^ α) (hα : Even α) (hs : residueQuadChar K s = 1) :
    diophLocalRing K 2 r =
      ((Nat.card 𝓀[K] : ℝ) ^ 2 + 1) / (2 * ((Nat.card 𝓀[K] : ℝ) + 1) ^ 2) +
        ((Nat.card 𝓀[K] : ℝ) ^ 2 + (Nat.card 𝓀[K] : ℝ) + 1) /
          (((Nat.card 𝓀[K] : ℝ) + 1) ^ 2 * (Nat.card 𝓀[K] : ℝ) ^ (α + 1)) := by
  obtain ⟨j, hj⟩ := hα
  have hα_eq : α = 2 * j := by omega
  have hq_gt := natCard_residueField_gt_one_real K
  set q : ℝ := (Nat.card 𝓀[K] : ℝ)
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q + 1 ≠ 0 := by linarith
  have hqm1 : q - 1 ≠ 0 := by linarith
  have hq2 : q ^ 2 - 1 ≠ 0 := by nlinarith
  have hqa0 : q ^ α ≠ 0 := pow_ne_zero _ hq0
  have hqa1 : q ^ (α + 1) ≠ 0 := pow_ne_zero _ hq0
  let u (k : ℕ) : ℝ := (localRingProdMeasure K 2).real (pairValStratumLocalRing K r k)
  let v (k : ℕ) : ℝ := if k = j then ((α + 1 : ℕ) : ℝ) * (q - 1) ^ 2 / (2 * q ^ (α + 2)) else u k
  have hdiff (k : ℕ) :
      u k = v k + if k = j then 1 / q ^ (α + 1) else 0 := by
    dsimp [u, v]
    split_ifs with hkj
    · subst hkj
      rw [localRingProdMeasure_pairValStratum_of_eq_one hchar hπ hrs hα_eq hs]
      rw [show (Nat.card 𝓀[K] : ℝ) = q from rfl, Nat.cast_add, Nat.cast_one]
      have hqa2 : q ^ (α + 2) ≠ 0 := pow_ne_zero _ hq0
      have hpow : q ^ (α + 2) = q ^ (α + 1) * q := by rw [pow_succ]
      field_simp [hq0, hqa1, hqa2]
      rw [hpow]; ring
    · ring
  have hv_head (k : ℕ) (hk : k ∈ Finset.range (j + 1)) :
      v k = ((q - 1) ^ 2 / 2) * ((2 * (k : ℝ) + 1) * q⁻¹ ^ (2 * k + 2)) := by
    have hle : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp [v, u]
    split_ifs with hkj
    · subst hkj
      rw [hα_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, inv_pow]
      ring
    · rw [localRingProdMeasure_pairValStratum_of_lt hchar hπ hrs (by omega)]
      rw [show (Nat.card 𝓀[K] : ℝ) = q from rfl, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_one, inv_pow]
      ring
  have hv_tail (k : ℕ) :
      v (k + (j + 1)) =
        ((α + 1 : ℕ) : ℝ) * ((q - 1) ^ 2 / 2) * q⁻¹ ^ (2 * (k + (j + 1)) + 2) := by
    have hne : k + (j + 1) ≠ j := by omega
    have hgt : α < 2 * (k + (j + 1)) := by omega
    dsimp [v, u]
    split_ifs with hkj
    · exact absurd hkj hne
    · rw [localRingProdMeasure_pairValStratum_of_gt hchar hπ hrs hgt]
      rw [show (Nat.card 𝓀[K] : ℝ) = q from rfl, inv_pow]
      ring
  have hv_summ : Summable v := by
    rw [← summable_nat_add_iff (j + 1)]
    simp_rw [hv_tail]
    exact ((hasSum_inv_pow_two_mul_add_two_add hq_gt j).mul_left _).summable
  have hv_sum :
      (∑' k : ℕ, v k) = (q ^ 2 + 1) / (2 * (q + 1) ^ 2) - 1 / ((q + 1) ^ 2 * q ^ α) := by
    rw [tsum_head_add_const_tail hq_gt j hv_head hv_tail]
    have ha_real : ((α + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 1 := by rw [hα_eq]; push_cast; ring
    have hpow : q⁻¹ ^ (2 * j + 2) = (q ^ 2)⁻¹ * (q ^ α)⁻¹ := by
      rw [show 2 * j + 2 = 2 + α by omega, pow_add, inv_pow, inv_pow]
    rw [ha_real, hpow]
    field_simp [hq0, hq1, hqm1, hq2, hqa0]
    ring
  have hdelta_hasSum : HasSum (fun k : ℕ ↦ if k = j then (1 / q ^ (α + 1) : ℝ) else 0)
      (1 / q ^ (α + 1)) := hasSum_ite_eq j (1 / q ^ (α + 1))
  rw [diophLocalRing_two_eq_tsum_pairValStratum hchar r]
  change (∑' k : ℕ, u k) = _
  simp_rw [hdiff]
  rw [hv_summ.tsum_add hdelta_hasSum.summable, hv_sum, hdelta_hasSum.tsum_eq]
  have hpow : q ^ (α + 1) = q ^ α * q := pow_succ q α
  field_simp [hq0, hq1, hqa0, hqa1]
  rw [hpow]
  ring

/-- Unit-square case (`α = 0`, `residueQuadChar K r = 1`):
$\mathrm{dioph}_2^r(\mathcal{O}_K) = 1 / 2 + 1 / (q (q + 1))$. -/
theorem diophLocalRing_two_of_residueQuadChar_eq_one {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2)
    {r : 𝒪[K]} (hr : residueQuadChar K r = 1) :
    diophLocalRing K 2 r = 1 / 2 + 1 / ((Nat.card 𝓀[K] : ℝ) * ((Nat.card 𝓀[K] : ℝ) + 1)) := by
  obtain ⟨hr_unit, _⟩ := (residueQuadChar_eq_one_iff hchar).mp hr
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hrs : r = (hr_unit.unit : 𝒪[K]) * π ^ 0 := by simp
  have hs : residueQuadChar K (hr_unit.unit : 𝒪[K]) = 1 := by simpa using hr
  rw [diophLocalRing_two_of_even_addVal_chi_eq_one hchar hπ hrs ⟨0, rfl⟩ hs]
  have hq_gt := natCard_residueField_gt_one_real K
  set q : ℝ := (Nat.card 𝓀[K] : ℝ)
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q + 1 ≠ 0 := by linarith
  rw [pow_one]
  field_simp [hq0, hq1]
  ring

/-- Unit-nonsquare case (`α = 0`, `residueQuadChar K r = -1`):
$\mathrm{dioph}_2^r(\mathcal{O}_K) = 1 / 2 - 1 / (q + 1)$. -/
theorem diophLocalRing_two_of_residueQuadChar_eq_neg_one {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2)
    {r : 𝒪[K]} (hr : residueQuadChar K r = -1) :
    diophLocalRing K 2 r = 1 / 2 - 1 / ((Nat.card 𝓀[K] : ℝ) + 1) := by
  obtain ⟨hr_unit, _⟩ := (residueQuadChar_eq_neg_one_iff hchar).mp hr
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[K]
  have hrs : r = (hr_unit.unit : 𝒪[K]) * π ^ 0 := by simp
  have hs : residueQuadChar K (hr_unit.unit : 𝒪[K]) = -1 := by simpa using hr
  rw [diophLocalRing_two_of_even_addVal_chi_eq_neg_one hchar hπ hrs ⟨0, rfl⟩ hs]
  have hq_gt := natCard_residueField_gt_one_real K
  set q : ℝ := (Nat.card 𝓀[K] : ℝ)
  have hq1 : q + 1 ≠ 0 := by linarith
  rw [pow_zero, mul_one]
  field_simp [hq1]
  ring

/-- Classical Diophantine pairs (`r = 1`) over $\mathcal{O}_K$ in odd residue characteristic:
$\mathrm{dioph}_2^1(\mathcal{O}_K) = 1 / 2 + 1 / (q (q + 1))$. -/
theorem diophLocalRing_two_one {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2) :
    diophLocalRing K 2 1 = 1 / 2 + 1 / ((Nat.card 𝓀[K] : ℝ) * ((Nat.card 𝓀[K] : ℝ) + 1)) :=
  diophLocalRing_two_of_residueQuadChar_eq_one hchar (residueQuadChar_one K)

/-- Unified exact evaluation of $\mathrm{dioph}_2^r(\mathcal{O}_K)$ in odd residue characteristic
for any $r = s \pi^\alpha$ ($s \in \mathcal{O}_K^\times$). -/
theorem diophLocalRing_two_eq {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (hchar : ringChar 𝓀[K] ≠ 2)
    {π : 𝒪[K]} (hπ : Irreducible π) {r : 𝒪[K]} {α : ℕ} {s : 𝒪[K]ˣ}
    (hrs : r = (s : 𝒪[K]) * π ^ α) :
    diophLocalRing K 2 r =
      if residueQuadChar K r = 1 then
        1 / 2 + 1 / ((Nat.card 𝓀[K] : ℝ) * ((Nat.card 𝓀[K] : ℝ) + 1))
      else if residueQuadChar K r = -1 then
        1 / 2 - 1 / ((Nat.card 𝓀[K] : ℝ) + 1)
      else if Odd α then
        ((Nat.card 𝓀[K] : ℝ) ^ 2 + 1) / (2 * ((Nat.card 𝓀[K] : ℝ) + 1) ^ 2) *
          (1 - 1 / (Nat.card 𝓀[K] : ℝ) ^ (α + 1))
      else if residueQuadChar K s = 1 then
        ((Nat.card 𝓀[K] : ℝ) ^ 2 + 1) / (2 * ((Nat.card 𝓀[K] : ℝ) + 1) ^ 2) +
          ((Nat.card 𝓀[K] : ℝ) ^ 2 + (Nat.card 𝓀[K] : ℝ) + 1) /
            (((Nat.card 𝓀[K] : ℝ) + 1) ^ 2 * (Nat.card 𝓀[K] : ℝ) ^ (α + 1))
      else
        ((Nat.card 𝓀[K] : ℝ) ^ 2 + 1) / (2 * ((Nat.card 𝓀[K] : ℝ) + 1) ^ 2) -
          1 / (((Nat.card 𝓀[K] : ℝ) + 1) ^ 2 * (Nat.card 𝓀[K] : ℝ) ^ α) := by
  split_ifs with hr1 hrn1 hodd hs1
  · exact diophLocalRing_two_of_residueQuadChar_eq_one hchar hr1
  · exact diophLocalRing_two_of_residueQuadChar_eq_neg_one hchar hrn1
  · exact diophLocalRing_two_of_odd_addVal hchar hπ hrs hodd
  · exact diophLocalRing_two_of_even_addVal_chi_eq_one hchar hπ hrs
      (Nat.not_odd_iff_even.mp hodd) hs1
  · have hres_ne : IsLocalRing.residue 𝒪[K] (s : 𝒪[K]) ≠ 0 :=
      (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr s.isUnit
    have hsn1 : residueQuadChar K (s : 𝒪[K]) = -1 := by
      rw [residueQuadChar_def] at hs1 ⊢
      exact (finQuadChar_dichotomy hres_ne).resolve_left hs1
    exact diophLocalRing_two_of_even_addVal_chi_eq_neg_one hchar hπ hrs
      (Nat.not_odd_iff_even.mp hodd) hsn1

/-! ### $\mathbb{Z}_p$ Specializations -/

/-- For an odd prime $p$ and $r \in \mathbb{Z}_p$ with $(r/p) = 1$,
$\mathrm{dioph}_2^r(\mathbb{Z}_p) = 1 / 2 + 1 / (p (p + 1))$. -/
theorem diophPadic_two_of_quadraticChar_eq_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {r : ℤ_[p]} (hr : quadraticChar (ZMod p) (PadicInt.toZMod r) = 1) :
    diophPadic 2 p r = 1 / 2 + 1 / ((p : ℝ) * ((p : ℝ) + 1)) := by
  have hchar : ringChar 𝓀[ℚ_[p]] ≠ 2 := by rw [ringChar_residueField_padic p]; exact hp
  have hrO : residueQuadChar ℚ_[p] ((Padic.integerRingEquiv p).symm r) = 1 := by
    rw [residueQuadChar_padic_eq, hr]
  rw [diophPadic_eq_diophLocalRing, diophLocalRing_two_of_residueQuadChar_eq_one hchar hrO,
    Padic.natCard_residueField p]

/-- For an odd prime $p$ and $r \in \mathbb{Z}_p$ with $(r/p) = -1$,
$\mathrm{dioph}_2^r(\mathbb{Z}_p) = 1 / 2 - 1 / (p + 1)$. -/
theorem diophPadic_two_of_quadraticChar_eq_neg_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {r : ℤ_[p]} (hr : quadraticChar (ZMod p) (PadicInt.toZMod r) = -1) :
    diophPadic 2 p r = 1 / 2 - 1 / ((p : ℝ) + 1) := by
  have hchar : ringChar 𝓀[ℚ_[p]] ≠ 2 := by rw [ringChar_residueField_padic p]; exact hp
  have hrO : residueQuadChar ℚ_[p] ((Padic.integerRingEquiv p).symm r) = -1 := by
    rw [residueQuadChar_padic_eq, hr]
  rw [diophPadic_eq_diophLocalRing, diophLocalRing_two_of_residueQuadChar_eq_neg_one hchar hrO,
    Padic.natCard_residueField p]

/-- Classical Diophantine pairs (`r = 1`) over $\mathbb{Z}_p$ for an odd prime $p$:
$\mathrm{dioph}_2^1(\mathbb{Z}_p) = 1 / 2 + 1 / (p (p + 1))$. -/
theorem diophPadic_two_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    diophPadic 2 p 1 = 1 / 2 + 1 / ((p : ℝ) * ((p : ℝ) + 1)) := by
  have hchar : ringChar 𝓀[ℚ_[p]] ≠ 2 := by rw [ringChar_residueField_padic p]; exact hp
  rw [diophPadic_eq_diophLocalRing, map_one, diophLocalRing_two_one hchar,
    Padic.natCard_residueField p]

/-- Helper lifting `r = (PadicInt.unitCoeff hr : ℤ_[p]) * p ^ r.valuation` to `𝒪[ℚ_[p]]`. -/
private theorem padic_integerRingEquiv_symm_unitCoeff_mul {p : ℕ} [Fact p.Prime]
    {r : ℤ_[p]} (hr : r ≠ 0) :
    (Padic.integerRingEquiv p).symm r =
      ((Units.map (Padic.integerRingEquiv p).symm.toMonoidHom
        (PadicInt.unitCoeff hr) : 𝒪[ℚ_[p]]ˣ) : 𝒪[ℚ_[p]]) *
        (p : 𝒪[ℚ_[p]]) ^ r.valuation := by
  have hspec := PadicInt.unitCoeff_spec hr
  have he := congrArg (Padic.integerRingEquiv p).symm hspec
  rw [map_mul, map_pow, map_natCast] at he
  exact he

/-- Exact measure $\mathrm{dioph}_2^r(\mathbb{Z}_p)$ when $v_p(r)$ is odd. -/
theorem diophPadic_two_of_odd_valuation {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {r : ℤ_[p]} (hr : r ≠ 0) (hval : Odd r.valuation) :
    diophPadic 2 p r =
      ((p : ℝ) ^ 2 + 1) / (2 * ((p : ℝ) + 1) ^ 2) *
        (1 - 1 / (p : ℝ) ^ (r.valuation + 1)) := by
  have hchar : ringChar 𝓀[ℚ_[p]] ≠ 2 := by rw [ringChar_residueField_padic p]; exact hp
  rw [diophPadic_eq_diophLocalRing,
    diophLocalRing_two_of_odd_addVal hchar (TauCeti.Padic.irreducible_natCast_self p)
      (padic_integerRingEquiv_symm_unitCoeff_mul hr) hval,
    Padic.natCard_residueField p]

/-- Exact measure $\mathrm{dioph}_2^r(\mathbb{Z}_p)$ when $v_p(r)$ is even and the unit part
is a quadratic residue modulo $p$. -/
theorem diophPadic_two_of_even_valuation_eq_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {r : ℤ_[p]} (hr : r ≠ 0) (hval : Even r.valuation)
    (hs : quadraticChar (ZMod p) (PadicInt.toZMod (PadicInt.unitCoeff hr : ℤ_[p])) = 1) :
    diophPadic 2 p r =
      ((p : ℝ) ^ 2 + 1) / (2 * ((p : ℝ) + 1) ^ 2) +
        ((p : ℝ) ^ 2 + (p : ℝ) + 1) /
          (((p : ℝ) + 1) ^ 2 * (p : ℝ) ^ (r.valuation + 1)) := by
  have hchar : ringChar 𝓀[ℚ_[p]] ≠ 2 := by rw [ringChar_residueField_padic p]; exact hp
  have hcoe : ((Units.map (Padic.integerRingEquiv p).symm.toMonoidHom
      (PadicInt.unitCoeff hr) : 𝒪[ℚ_[p]]ˣ) : 𝒪[ℚ_[p]]) =
        (Padic.integerRingEquiv p).symm (PadicInt.unitCoeff hr : ℤ_[p]) := rfl
  have hsO : residueQuadChar ℚ_[p]
      ((Units.map (Padic.integerRingEquiv p).symm.toMonoidHom
        (PadicInt.unitCoeff hr) : 𝒪[ℚ_[p]]ˣ) : 𝒪[ℚ_[p]]) = 1 := by
    rw [hcoe, residueQuadChar_padic_eq, hs]
  rw [diophPadic_eq_diophLocalRing,
    diophLocalRing_two_of_even_addVal_chi_eq_one hchar (TauCeti.Padic.irreducible_natCast_self p)
      (padic_integerRingEquiv_symm_unitCoeff_mul hr) hval hsO,
    Padic.natCard_residueField p]

/-- Exact measure $\mathrm{dioph}_2^r(\mathbb{Z}_p)$ when $v_p(r)$ is even and the unit part
is a quadratic nonresidue modulo $p$. -/
theorem diophPadic_two_of_even_valuation_eq_neg_one {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {r : ℤ_[p]} (hr : r ≠ 0) (hval : Even r.valuation)
    (hs : quadraticChar (ZMod p) (PadicInt.toZMod (PadicInt.unitCoeff hr : ℤ_[p])) = -1) :
    diophPadic 2 p r =
      ((p : ℝ) ^ 2 + 1) / (2 * ((p : ℝ) + 1) ^ 2) -
        1 / (((p : ℝ) + 1) ^ 2 * (p : ℝ) ^ r.valuation) := by
  have hchar : ringChar 𝓀[ℚ_[p]] ≠ 2 := by rw [ringChar_residueField_padic p]; exact hp
  have hcoe : ((Units.map (Padic.integerRingEquiv p).symm.toMonoidHom
      (PadicInt.unitCoeff hr) : 𝒪[ℚ_[p]]ˣ) : 𝒪[ℚ_[p]]) =
        (Padic.integerRingEquiv p).symm (PadicInt.unitCoeff hr : ℤ_[p]) := rfl
  have hsO : residueQuadChar ℚ_[p]
      ((Units.map (Padic.integerRingEquiv p).symm.toMonoidHom
        (PadicInt.unitCoeff hr) : 𝒪[ℚ_[p]]ˣ) : 𝒪[ℚ_[p]]) = -1 := by
    rw [hcoe, residueQuadChar_padic_eq, hs]
  rw [diophPadic_eq_diophLocalRing,
    diophLocalRing_two_of_even_addVal_chi_eq_neg_one hchar
      (TauCeti.Padic.irreducible_natCast_self p)
      (padic_integerRingEquiv_symm_unitCoeff_mul hr) hval hsO,
    Padic.natCard_residueField p]

/-- Unified exact evaluation of $\mathrm{dioph}_2^r(\mathbb{Z}_p)$ for an odd prime $p$ and any
nonzero $r \in \mathbb{Z}_p$. -/
theorem diophPadic_two_eq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {r : ℤ_[p]} (hr : r ≠ 0) :
    diophPadic 2 p r =
      if quadraticChar (ZMod p) (PadicInt.toZMod r) = 1 then
        1 / 2 + 1 / ((p : ℝ) * ((p : ℝ) + 1))
      else if quadraticChar (ZMod p) (PadicInt.toZMod r) = -1 then
        1 / 2 - 1 / ((p : ℝ) + 1)
      else if Odd r.valuation then
        ((p : ℝ) ^ 2 + 1) / (2 * ((p : ℝ) + 1) ^ 2) *
          (1 - 1 / (p : ℝ) ^ (r.valuation + 1))
      else if quadraticChar (ZMod p) (PadicInt.toZMod (PadicInt.unitCoeff hr : ℤ_[p])) = 1 then
        ((p : ℝ) ^ 2 + 1) / (2 * ((p : ℝ) + 1) ^ 2) +
          ((p : ℝ) ^ 2 + (p : ℝ) + 1) /
            (((p : ℝ) + 1) ^ 2 * (p : ℝ) ^ (r.valuation + 1))
      else
        ((p : ℝ) ^ 2 + 1) / (2 * ((p : ℝ) + 1) ^ 2) -
          1 / (((p : ℝ) + 1) ^ 2 * (p : ℝ) ^ r.valuation) := by
  split_ifs with hr1 hrn1 hodd hs1
  · exact diophPadic_two_of_quadraticChar_eq_one hp hr1
  · exact diophPadic_two_of_quadraticChar_eq_neg_one hp hrn1
  · exact diophPadic_two_of_odd_valuation hp hr hodd
  · exact diophPadic_two_of_even_valuation_eq_one hp hr (Nat.not_odd_iff_even.mp hodd) hs1
  · have hnz : PadicInt.toZMod (PadicInt.unitCoeff hr : ℤ_[p]) ≠ 0 :=
      isUnit_padicInt_iff_toZMod_ne_zero.mp (PadicInt.unitCoeff hr).isUnit
    have hsn1 : quadraticChar (ZMod p) (PadicInt.toZMod (PadicInt.unitCoeff hr : ℤ_[p])) = -1 :=
      (quadraticChar_dichotomy hnz).resolve_left hs1
    exact diophPadic_two_of_even_valuation_eq_neg_one hp hr (Nat.not_odd_iff_even.mp hodd) hsn1

/-! ### Public $\mathbb{Z}_p$ Stratum Measures and Explicit Formalization-Note Witnesses -/

/-- Exact compatibility between `padicProdMeasure 2 p` of `pairValStratumPadic p r k` and
`localRingProdMeasure ℚ_[p] 2` of `pairValStratumLocalRing` for odd primes `p`. -/
theorem padicProdMeasure_pairValStratum_eq_localRing {p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) (r : ℤ_[p]) (k : ℕ) :
    (padicProdMeasure 2 p).real (pairValStratumPadic p r k) =
      (localRingProdMeasure ℚ_[p] 2).real
        (pairValStratumLocalRing ℚ_[p] ((Padic.integerRingEquiv p).symm r) k) := by
  let _ : MeasurableSpace 𝒪[ℚ_[p]] := borel 𝒪[ℚ_[p]]
  let _ : BorelSpace 𝒪[ℚ_[p]] := ⟨rfl⟩
  let _ : MeasurableSpace ℤ_[p] := borel ℤ_[p]
  let _ : BorelSpace ℤ_[p] := ⟨rfl⟩
  have hmeas_padic :
      @MeasurableSet (Fin 2 → ℤ_[p])
        (@MeasurableSpace.pi (Fin 2) (fun _ ↦ ℤ_[p]) (fun _ ↦ borel ℤ_[p]))
        (pairValStratumPadic p r k) := by
    let P (b : Fin 2 → ZMod (p ^ (2 * k + 1))) : Prop :=
      ∃ c : ZMod p, c ≠ 0 ∧ IsSquare c ∧
        ∃ u : ℤ_[p], PadicInt.toZMod u = c ∧
          b 0 * b 1 + PadicInt.toZModPow (2 * k + 1) r =
            PadicInt.toZModPow (2 * k + 1) ((p : ℤ_[p]) ^ (2 * k) * u)
    have hset : pairValStratumPadic p r k =
        {a : Fin 2 → ℤ_[p] | P (fun i ↦ PadicInt.toZModPow (2 * k + 1) (a i))} := by
      ext a
      rw [mem_pairValStratumPadic,
        ne_zero_and_valuation_eq_two_mul_and_isSquare_padicInt_of_odd_iff hp k (a 0 * a 1 + r),
        Set.mem_ofPred_eq]
      simp [P, map_add, map_mul]
    rw [hset, measurableSpace_pi_padic_eq_borel]
    let _ : MeasurableSpace (Fin 2 → ℤ_[p]) := borel (Fin 2 → ℤ_[p])
    let _ : BorelSpace (Fin 2 → ℤ_[p]) := ⟨rfl⟩
    have hc : Continuous (fun a : Fin 2 → ℤ_[p] ↦ fun i ↦ PadicInt.toZModPow (2 * k + 1) (a i)) :=
      continuous_pi fun i ↦ (PadicInt.continuous_toZModPow (2 * k + 1)).comp (continuous_apply i)
    exact ((isOpen_discrete {b : Fin 2 → ZMod (p ^ (2 * k + 1)) | P b}).preimage hc).measurableSet
  have hm_map :
      @Measurable (Fin 2 → 𝒪[ℚ_[p]]) (Fin 2 → ℤ_[p])
        (@MeasurableSpace.pi (Fin 2) (fun _ ↦ 𝒪[ℚ_[p]]) (fun _ ↦ borel 𝒪[ℚ_[p]]))
        (@MeasurableSpace.pi (Fin 2) (fun _ ↦ ℤ_[p]) (fun _ ↦ borel ℤ_[p]))
        (fun a i ↦ Padic.integerRingEquiv p (a i)) := by
    rw [measurableSpace_pi_localRing_eq_borel, measurableSpace_pi_padic_eq_borel]
    let _ : MeasurableSpace (Fin 2 → 𝒪[ℚ_[p]]) := borel (Fin 2 → 𝒪[ℚ_[p]])
    let _ : BorelSpace (Fin 2 → 𝒪[ℚ_[p]]) := ⟨rfl⟩
    let _ : MeasurableSpace (Fin 2 → ℤ_[p]) := borel (Fin 2 → ℤ_[p])
    let _ : BorelSpace (Fin 2 → ℤ_[p]) := ⟨rfl⟩
    have hcont : Continuous (fun (a : Fin 2 → 𝒪[ℚ_[p]]) i ↦ Padic.integerRingEquiv p (a i)) :=
      continuous_pi fun i ↦ (continuous_integerRingEquiv p).comp (continuous_apply i)
    exact hcont.measurable
  have hpre :
      (fun a i ↦ Padic.integerRingEquiv p (a i)) ⁻¹' (pairValStratumPadic p r k) =
        pairValStratumLocalRing ℚ_[p] ((Padic.integerRingEquiv p).symm r) k := by
    ext a
    simp only [Set.mem_preimage, mem_pairValStratumPadic, mem_pairValStratumLocalRing]
    set e := (Padic.integerRingEquiv p).symm
    set y : ℤ_[p] := Padic.integerRingEquiv p (a 0) * Padic.integerRingEquiv p (a 1) + r
    have hmul : a 0 * a 1 + e r = e y := by simp [e, y, map_add, map_mul]
    rw [hmul]
    have hne_iff : e y ≠ 0 ↔ y ≠ 0 := map_ne_zero_iff e e.injective
    have hsq_iff : IsSquare (e y) ↔ IsSquare y :=
      ⟨fun ⟨z, hz⟩ ↦ ⟨Padic.integerRingEquiv p z, by
        simpa [e, map_mul] using congrArg (Padic.integerRingEquiv p) hz⟩,
       fun ⟨z, hz⟩ ↦ ⟨e z, by simp [← map_mul, hz]⟩⟩
    constructor
    · rintro ⟨hy0, hval, hsq⟩
      have he_eq := padic_integerRingEquiv_symm_unitCoeff_mul hy0
      have hadd := IsDiscreteValuationRing.addVal_def (e y)
        (Units.map e.toMonoidHom (PadicInt.unitCoeff hy0))
        (TauCeti.Padic.irreducible_natCast_self p) y.valuation he_eq
      rw [hval] at hadd
      exact ⟨hne_iff.mpr hy0, hadd, hsq_iff.mpr hsq⟩
    · rintro ⟨hey0, hadd, hsq⟩
      have hy0 : y ≠ 0 := hne_iff.mp hey0
      have he_eq := padic_integerRingEquiv_symm_unitCoeff_mul hy0
      have hadd' := IsDiscreteValuationRing.addVal_def (e y)
        (Units.map e.toMonoidHom (PadicInt.unitCoeff hy0))
        (TauCeti.Padic.irreducible_natCast_self p) y.valuation he_eq
      have hval : y.valuation = 2 * k := Nat.cast_injective (hadd'.symm.trans hadd)
      exact ⟨hy0, hval, hsq_iff.mp hsq⟩
  rw [measureReal_def, measureReal_def, ← map_integerRingEquiv_localRingProdMeasure 2 p,
    Measure.map_apply hm_map hmeas_padic, hpre]

/-- For an odd prime $p$, any odd-valuation pair stratum over $\mathbb{Z}_p$ is empty because
every nonzero square in $\mathbb{Z}_p$ has even $p$-adic valuation. -/
theorem pairGenValStratumPadic_eq_empty_of_odd {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (r : ℤ_[p]) {β : ℕ} (hβ : Odd β) :
    pairGenValStratumPadic p r β = ∅ := by
  ext a
  simp only [mem_pairGenValStratumPadic, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hne, hval, hsq⟩
  obtain ⟨heven, _⟩ := (isSquare_padicInt_of_odd_of_ne_zero_iff hp hne).mp hsq
  exact (Nat.not_even_iff_odd.mpr hβ) (hval ▸ heven)

/-- For an odd prime $p$, any odd-valuation pair stratum over $\mathbb{Z}_p$ has Haar product
measure $0$. -/
theorem padicProdMeasure_pairGenValStratum_of_odd {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (r : ℤ_[p]) {β : ℕ} (hβ : Odd β) :
    (padicProdMeasure 2 p).real (pairGenValStratumPadic p r β) = 0 := by
  rw [pairGenValStratumPadic_eq_empty_of_odd hp r hβ, measureReal_empty]

/-- Exact compatibility between `padicProdMeasure 2 p` of `pairGenValStratumPadic p r β` and
`localRingProdMeasure ℚ_[p] 2` of `pairGenValStratumLocalRing` for odd primes `p` and arbitrary
$\beta \in \mathbb{N}$. -/
theorem padicProdMeasure_pairGenValStratum_eq_localRing {p : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) (r : ℤ_[p]) (β : ℕ) :
    (padicProdMeasure 2 p).real (pairGenValStratumPadic p r β) =
      (localRingProdMeasure ℚ_[p] 2).real
        (pairGenValStratumLocalRing ℚ_[p] ((Padic.integerRingEquiv p).symm r) β) := by
  have hchar : ringChar 𝓀[ℚ_[p]] ≠ 2 := by rw [ringChar_residueField_padic p]; exact hp
  rcases Nat.even_or_odd β with ⟨k, hk⟩ | hodd
  · have hβ : β = 2 * k := by omega
    rw [hβ, pairGenValStratumPadic_two_mul, pairGenValStratumLocalRing_two_mul,
      padicProdMeasure_pairValStratum_eq_localRing hp r k]
  · rw [padicProdMeasure_pairGenValStratum_of_odd hp r hodd,
      localRingProdMeasure_pairGenValStratum_of_odd hchar _ hodd]

/-- Over $\mathbb{Z}_p$ for an odd prime $p$ and $r \ne 0$, when $2k < v_p(r)$, the Haar product
measure of $B_{2k}(r)$ equals $(2k + 1)(p - 1)^2 / (2 p^{2k + 2})$. -/
theorem padicProdMeasure_pairValStratum_of_lt {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {r : ℤ_[p]} (hr : r ≠ 0) {k : ℕ} (hk : 2 * k < r.valuation) :
    (padicProdMeasure 2 p).real (pairValStratumPadic p r k) =
      ((2 * k + 1 : ℕ) : ℝ) * ((p : ℝ) - 1) ^ 2 / (2 * (p : ℝ) ^ (2 * k + 2)) := by
  have hchar : ringChar 𝓀[ℚ_[p]] ≠ 2 := by rw [ringChar_residueField_padic p]; exact hp
  rw [padicProdMeasure_pairValStratum_eq_localRing hp r k,
    localRingProdMeasure_pairValStratum_of_lt hchar (TauCeti.Padic.irreducible_natCast_self p)
      (padic_integerRingEquiv_symm_unitCoeff_mul hr) hk,
    Padic.natCard_residueField p]

/-- Over $\mathbb{Z}_p$ for an odd prime $p$ and $r \ne 0$, when $v_p(r) < 2k$, the Haar product
measure of $B_{2k}(r)$ equals $(v_p(r) + 1)(p - 1)^2 / (2 p^{2k + 2})$. -/
theorem padicProdMeasure_pairValStratum_of_gt {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {r : ℤ_[p]} (hr : r ≠ 0) {k : ℕ} (hk : r.valuation < 2 * k) :
    (padicProdMeasure 2 p).real (pairValStratumPadic p r k) =
      ((r.valuation + 1 : ℕ) : ℝ) * ((p : ℝ) - 1) ^ 2 / (2 * (p : ℝ) ^ (2 * k + 2)) := by
  have hchar : ringChar 𝓀[ℚ_[p]] ≠ 2 := by rw [ringChar_residueField_padic p]; exact hp
  rw [padicProdMeasure_pairValStratum_eq_localRing hp r k,
    localRingProdMeasure_pairValStratum_of_gt hchar (TauCeti.Padic.irreducible_natCast_self p)
      (padic_integerRingEquiv_symm_unitCoeff_mul hr) hk,
    Padic.natCard_residueField p]

/-- Unified evaluation of the equal-valuation stratum $B_{v_p(r)}(r)$ over $\mathbb{Z}_p$ for an
odd prime $p$ and nonzero $r = p^\alpha s \in \mathbb{Z}_p$ across all three parity and
unit-character branches ($\alpha$ odd, $\alpha$ even with $(s/p) = 1$, and $\alpha$ even with
$(s/p) = -1$). -/
theorem padicProdMeasure_pairGenValStratum_eq {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {r : ℤ_[p]} (hr : r ≠ 0) :
    (padicProdMeasure 2 p).real (pairGenValStratumPadic p r r.valuation) =
      if Odd r.valuation then 0
      else if quadraticChar (ZMod p) (PadicInt.toZMod (PadicInt.unitCoeff hr : ℤ_[p])) = 1 then
        ((r.valuation : ℝ) * ((p : ℝ) - 1) ^ 2 + (p : ℝ) ^ 2 + 1) /
          (2 * (p : ℝ) ^ (r.valuation + 2))
      else
        ((r.valuation + 1 : ℕ) : ℝ) * ((p : ℝ) - 1) ^ 2 /
          (2 * (p : ℝ) ^ (r.valuation + 2)) := by
  have hchar : ringChar 𝓀[ℚ_[p]] ≠ 2 := by rw [ringChar_residueField_padic p]; exact hp
  have hcoe : ((Units.map (Padic.integerRingEquiv p).symm.toMonoidHom
      (PadicInt.unitCoeff hr) : 𝒪[ℚ_[p]]ˣ) : 𝒪[ℚ_[p]]) =
        (Padic.integerRingEquiv p).symm (PadicInt.unitCoeff hr : ℤ_[p]) := rfl
  rw [padicProdMeasure_pairGenValStratum_eq_localRing hp r r.valuation,
    localRingProdMeasure_pairGenValStratum_eq hchar (TauCeti.Padic.irreducible_natCast_self p)
      (padic_integerRingEquiv_symm_unitCoeff_mul hr),
    hcoe, residueQuadChar_padic_eq, Padic.natCard_residueField p]

/-- Over $\mathbb{Z}_3$ at $r = 3$ ($\alpha = 1$) and $\beta = 2$ ($k = 1$), the true Haar measure
of `pairValStratumPadic 3 3 1` is $4 / 81$, whereas the unamended formula
$(p - 1)(p^{\alpha + 1} - 1) / (2 p^{\beta + 2})$ evaluates to $8 / 81$. -/
theorem padicProdMeasure_pairValStratum_three_three_one_ne_printed :
    (padicProdMeasure 2 3).real (pairValStratumPadic 3 3 1) = 4 / 81 ∧
      (((3 : ℝ) - 1) * ((3 : ℝ) ^ (1 + 1) - 1)) / (2 * (3 : ℝ) ^ (2 + 2)) = 8 / 81 ∧
      (padicProdMeasure 2 3).real (pairValStratumPadic 3 3 1) ≠
        (((3 : ℝ) - 1) * ((3 : ℝ) ^ (1 + 1) - 1)) / (2 * (3 : ℝ) ^ (2 + 2)) := by
  have hr : (3 : ℤ_[3]) ≠ 0 := by exact_mod_cast (by norm_num : (3 : ℤ) ≠ 0)
  have hval : (3 : ℤ_[3]).valuation = 1 := PadicInt.valuation_p
  have htrue : (padicProdMeasure 2 3).real (pairValStratumPadic 3 3 1) = 4 / 81 := by
    rw [padicProdMeasure_pairValStratum_of_gt (p := 3) (by decide) hr
      (by rw [hval]; decide), hval]
    norm_num
  refine ⟨htrue, by norm_num, ?_⟩
  rw [htrue]
  norm_num

/-- Helper evaluating valuation and unit character of $18 = 2 \cdot 3^2 \in \mathbb{Z}_3$. -/
private theorem padicThree_eighteen_val_and_unit :
    (18 : ℤ_[3]) ≠ 0 ∧ (18 : ℤ_[3]).valuation = 2 ∧
      ∀ hr : (18 : ℤ_[3]) ≠ 0,
        quadraticChar (ZMod 3) (PadicInt.toZMod (PadicInt.unitCoeff hr : ℤ_[3])) = -1 := by
  have h3ne : (3 : ℤ_[3]) ≠ 0 := by exact_mod_cast (by norm_num : (3 : ℤ) ≠ 0)
  have h2ne : (2 : ℤ_[3]) ≠ 0 := by exact_mod_cast (by norm_num : (2 : ℤ) ≠ 0)
  have h9ne : ((3 : ℤ_[3]) ^ 2) ≠ 0 := pow_ne_zero 2 h3ne
  have h18eq : (18 : ℤ_[3]) = 2 * (3 : ℤ_[3]) ^ 2 := by norm_num
  have hr18 : (18 : ℤ_[3]) ≠ 0 := h18eq ▸ mul_ne_zero h2ne h9ne
  have h2to : PadicInt.toZMod (2 : ℤ_[3]) = (2 : ZMod 3) := map_ofNat PadicInt.toZMod 2
  have h2nz : (2 : ZMod 3) ≠ 0 := by decide
  have h2unit : IsUnit (2 : ℤ_[3]) := isUnit_padicInt_iff_toZMod_ne_zero.mpr (h2to ▸ h2nz)
  have hval2 : (2 : ℤ_[3]).valuation = 0 := PadicInt.valuation_eq_zero_of_isUnit h2unit
  have hv3 : (3 : ℤ_[3]).valuation = 1 := PadicInt.valuation_p
  have hval9 : ((3 : ℤ_[3]) ^ 2).valuation = 2 := by
    rw [sq, PadicInt.valuation_mul h3ne h3ne, hv3]
  have hval18 : (18 : ℤ_[3]).valuation = 2 := by
    rw [h18eq, PadicInt.valuation_mul h2ne h9ne, hval2, zero_add, hval9]
  have hq2 : quadraticChar (ZMod 3) (2 : ZMod 3) = -1 := by decide
  refine ⟨hr18, hval18, fun hr ↦ ?_⟩
  have hspec := PadicInt.unitCoeff_spec hr
  rw [hval18] at hspec
  have hu_eq : (PadicInt.unitCoeff hr : ℤ_[3]) = 2 :=
    mul_right_cancel₀ h9ne (hspec.symm.trans h18eq)
  rw [hu_eq, h2to, hq2]

/-- Over $\mathbb{Z}_3$, the equal-valuation strata $B_\alpha(r)$ at $r = 9$
($\alpha = 2, s = 1, (s/3) = 1$) and $r = 18$ ($\alpha = 2, s = 2, (s/3) = -1$) have measures
$\mu(B_2(9)) = 1 / 9 \ne 2 / 27$ and $\mu(B_2(18)) = 2 / 27 \ne 1 / 9$, refuting both transposed
even-valuation expressions in the unamended equal-valuation stratum formula. -/
theorem padicProdMeasure_pairGenValStratum_three_alpha_ne_printed :
    (padicProdMeasure 2 3).real (pairGenValStratumPadic 3 9 2) = 1 / 9 ∧
      (((2 + 1 : ℝ) * ((3 : ℝ) - 1) ^ 2) / (2 * (3 : ℝ) ^ (2 + 2 : ℕ))) = 2 / 27 ∧
      (padicProdMeasure 2 3).real (pairGenValStratumPadic 3 9 2) ≠
        (((2 + 1 : ℝ) * ((3 : ℝ) - 1) ^ 2) / (2 * (3 : ℝ) ^ (2 + 2 : ℕ))) ∧
      (padicProdMeasure 2 3).real (pairGenValStratumPadic 3 18 2) = 2 / 27 ∧
      (((2 : ℝ) * ((3 : ℝ) - 1) ^ 2 + (3 : ℝ) ^ 2 + 1) / (2 * (3 : ℝ) ^ (2 + 2 : ℕ))) = 1 / 9 ∧
      (padicProdMeasure 2 3).real (pairGenValStratumPadic 3 18 2) ≠
        (((2 : ℝ) * ((3 : ℝ) - 1) ^ 2 + (3 : ℝ) ^ 2 + 1) / (2 * (3 : ℝ) ^ (2 + 2 : ℕ))) := by
  have h3ne : (3 : ℤ_[3]) ≠ 0 := by exact_mod_cast (by norm_num : (3 : ℤ) ≠ 0)
  have hv3 : (3 : ℤ_[3]).valuation = 1 := PadicInt.valuation_p
  have h9eq : (9 : ℤ_[3]) = (3 : ℤ_[3]) ^ 2 := by norm_num
  have hr9 : (9 : ℤ_[3]) ≠ 0 := by exact_mod_cast (by norm_num : (9 : ℤ) ≠ 0)
  have hval9 : (9 : ℤ_[3]).valuation = 2 := by
    rw [h9eq, sq, PadicInt.valuation_mul h3ne h3ne, hv3]
  have hu9 : (PadicInt.unitCoeff hr9 : ℤ_[3]) = 1 :=
    mul_right_cancel₀ hr9 ((hval9 ▸ PadicInt.unitCoeff_spec hr9).symm.trans (by rw [h9eq, one_mul]))
  have hs9 : quadraticChar (ZMod 3) (PadicInt.toZMod (PadicInt.unitCoeff hr9 : ℤ_[3])) = 1 := by
    rw [hu9, map_one, map_one]
  have hnodd2 : ¬ Odd 2 := by decide
  have hB9 : (padicProdMeasure 2 3).real (pairGenValStratumPadic 3 9 2) = 1 / 9 := by
    have h := padicProdMeasure_pairGenValStratum_eq (p := 3) (by decide) hr9
    rw [hval9] at h; rw [h]; simp only [hnodd2, hs9, ↓reduceIte]; norm_num
  obtain ⟨hr18, hval18, hs18⟩ := padicThree_eighteen_val_and_unit
  have hs18_val := hs18 hr18
  have hB18 : (padicProdMeasure 2 3).real (pairGenValStratumPadic 3 18 2) = 2 / 27 := by
    have h := padicProdMeasure_pairGenValStratum_eq (p := 3) (by decide) hr18
    rw [hval18] at h; rw [h]; simp only [hnodd2, hs18_val, ↓reduceIte]; norm_num
  refine ⟨hB9, by norm_num, by rw [hB9]; norm_num, hB18, by norm_num, by rw [hB18]; norm_num⟩

/-- Over $\mathbb{Z}_3$ at $r = 3$ ($\alpha = 1$), $\mathrm{dioph}_2^3(\mathbb{Z}_3) = 5 / 18$,
whereas the unamended odd-valuation formula evaluates to $1 / 3$. -/
theorem diophPadic_two_three_three_ne_printed :
    diophPadic 2 3 3 = 5 / 18 ∧
      (1 / 2 - ((3 : ℝ) - 1) / (2 * ((3 : ℝ) + 1) ^ 2) -
        ((1 : ℝ) + 2) / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ) ^ (1 - 1 : ℕ)) -
        1 / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ) ^ (1 : ℕ)) +
        ((1 : ℝ) - 1) / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ) ^ (1 + 1 : ℕ))) = 1 / 3 ∧
      diophPadic 2 3 3 ≠
        1 / 2 - ((3 : ℝ) - 1) / (2 * ((3 : ℝ) + 1) ^ 2) -
          ((1 : ℝ) + 2) / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ) ^ (1 - 1 : ℕ)) -
          1 / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ) ^ (1 : ℕ)) +
          ((1 : ℝ) - 1) / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ) ^ (1 + 1 : ℕ)) := by
  have hr : (3 : ℤ_[3]) ≠ 0 := by exact_mod_cast (by norm_num : (3 : ℤ) ≠ 0)
  have hval : (3 : ℤ_[3]).valuation = 1 := PadicInt.valuation_p
  have htrue : diophPadic 2 3 3 = 5 / 18 := by
    rw [diophPadic_two_of_odd_valuation (p := 3) (by decide) hr (by rw [hval]; decide), hval]
    norm_num
  refine ⟨htrue, by norm_num, ?_⟩
  rw [htrue]; norm_num

/-- Over $\mathbb{Z}_3$ at $r = 9$ ($\alpha = 2$, $s = 1$, $(s/3) = 1$),
$\mathrm{dioph}_2^9(\mathbb{Z}_3) = 37 / 108$, whereas the two unamended even-valuation
formulas evaluate to $109 / 324$ and $121 / 324$. -/
theorem diophPadic_two_three_nine_ne_printed :
    diophPadic 2 3 9 = 37 / 108 ∧
      (1 / 2 + ((2 + 1 : ℝ) * ((3 : ℝ) - 1) ^ 2) / (2 * (3 : ℝ) ^ (2 + 2 : ℕ)) -
        (2 * (3 : ℝ) - 1) / (2 * ((3 : ℝ) + 1) ^ 2) + 1 / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ)) -
        ((2 : ℝ) + 1) / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ) ^ (2 - 2 : ℕ)) +
        ((2 : ℝ) - 1) / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ) ^ (2 : ℕ)) -
        1 / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ) ^ (2 + 1 : ℕ)) -
        1 / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ) ^ (2 + 2 : ℕ))) = 109 / 324 ∧
      (1 / 2 + ((2 : ℝ) * ((3 : ℝ) - 1) ^ 2 + (3 : ℝ) ^ 2 + 1) / (2 * (3 : ℝ) ^ (2 + 2 : ℕ)) -
        (2 * (3 : ℝ) - 1) / (2 * ((3 : ℝ) + 1) ^ 2) + 1 / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ)) -
        ((2 : ℝ) + 1) / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ) ^ (2 - 2 : ℕ)) +
        ((2 : ℝ) - 1) / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ) ^ (2 : ℕ)) -
        1 / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ) ^ (2 + 1 : ℕ)) -
        1 / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ) ^ (2 + 2 : ℕ))) = 121 / 324 ∧
      diophPadic 2 3 9 ≠
        1 / 2 + ((2 + 1 : ℝ) * ((3 : ℝ) - 1) ^ 2) / (2 * (3 : ℝ) ^ (2 + 2 : ℕ)) -
          (2 * (3 : ℝ) - 1) / (2 * ((3 : ℝ) + 1) ^ 2) + 1 / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ)) -
          ((2 : ℝ) + 1) / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ) ^ (2 - 2 : ℕ)) +
          ((2 : ℝ) - 1) / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ) ^ (2 : ℕ)) -
          1 / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ) ^ (2 + 1 : ℕ)) -
          1 / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ) ^ (2 + 2 : ℕ)) ∧
      diophPadic 2 3 9 ≠
        1 / 2 + ((2 : ℝ) * ((3 : ℝ) - 1) ^ 2 + (3 : ℝ) ^ 2 + 1) / (2 * (3 : ℝ) ^ (2 + 2 : ℕ)) -
          (2 * (3 : ℝ) - 1) / (2 * ((3 : ℝ) + 1) ^ 2) + 1 / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ)) -
          ((2 : ℝ) + 1) / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ) ^ (2 - 2 : ℕ)) +
          ((2 : ℝ) - 1) / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ) ^ (2 : ℕ)) -
          1 / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ) ^ (2 + 1 : ℕ)) -
          1 / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ) ^ (2 + 2 : ℕ)) := by
  have hrs : (Padic.integerRingEquiv 3).symm (9 : ℤ_[3]) =
      ((1 : 𝒪[ℚ_[3]]ˣ) : 𝒪[ℚ_[3]]) * (3 : 𝒪[ℚ_[3]]) ^ 2 := by
    change (Padic.integerRingEquiv 3).symm ((3 : ℤ_[3]) ^ 2) = _
    simp only [map_pow, map_ofNat, Units.val_one, one_mul]
  have hchar : ringChar 𝓀[ℚ_[3]] ≠ 2 := by rw [ringChar_residueField_padic 3]; decide
  have htrue : diophPadic 2 3 9 = 37 / 108 := by
    rw [diophPadic_eq_diophLocalRing, diophLocalRing_two_of_even_addVal_chi_eq_one hchar
      (TauCeti.Padic.irreducible_natCast_self 3) hrs (by decide) (by simp),
      Padic.natCard_residueField 3]
    norm_num
  refine ⟨htrue, by norm_num, by norm_num, ?_, ?_⟩ <;> (rw [htrue]; norm_num)

/-- Over $\mathbb{Z}_3$ at $r = 18 = 2 \cdot 3^2$ ($\alpha = 2 > 0$ even and $(s/3) = (2/3) = -1$),
$\mathrm{dioph}_2^{18}(\mathbb{Z}_3) = 11 / 36$, refuting both unamended even-valuation
nonresidue expressions ($121 / 324$ and $109 / 324$). -/
theorem diophPadic_two_three_eighteen_ne_printed :
    diophPadic 2 3 18 = 11 / 36 ∧
      (∃ hr : (18 : ℤ_[3]) ≠ 0,
        (18 : ℤ_[3]).valuation = 2 ∧
        quadraticChar (ZMod 3) (PadicInt.toZMod (PadicInt.unitCoeff hr : ℤ_[3])) = -1) ∧
      diophPadic 2 3 18 ≠
        1 / 2 + ((2 : ℝ) * ((3 : ℝ) - 1) ^ 2 + (3 : ℝ) ^ 2 + 1) / (2 * (3 : ℝ) ^ (2 + 2 : ℕ)) -
          (2 * (3 : ℝ) - 1) / (2 * ((3 : ℝ) + 1) ^ 2) + 1 / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ)) -
          ((2 : ℝ) + 1) / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ) ^ (2 - 2 : ℕ)) +
          ((2 : ℝ) - 1) / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ) ^ (2 : ℕ)) -
          1 / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ) ^ (2 + 1 : ℕ)) -
          1 / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ) ^ (2 + 2 : ℕ)) ∧
      diophPadic 2 3 18 ≠
        1 / 2 + ((2 + 1 : ℝ) * ((3 : ℝ) - 1) ^ 2) / (2 * (3 : ℝ) ^ (2 + 2 : ℕ)) -
          (2 * (3 : ℝ) - 1) / (2 * ((3 : ℝ) + 1) ^ 2) + 1 / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ)) -
          ((2 : ℝ) + 1) / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ) ^ (2 - 2 : ℕ)) +
          ((2 : ℝ) - 1) / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ) ^ (2 : ℕ)) -
          1 / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ) ^ (2 + 1 : ℕ)) -
          1 / (2 * ((3 : ℝ) + 1) ^ 2 * (3 : ℝ) ^ (2 + 2 : ℕ)) := by
  obtain ⟨hr18, hval18, hs18⟩ := padicThree_eighteen_val_and_unit
  have htrue : diophPadic 2 3 18 = 11 / 36 := by
    rw [diophPadic_two_of_even_valuation_eq_neg_one (p := 3) (by decide) hr18
      (by rw [hval18]; decide) (hs18 hr18), hval18]
    norm_num
  refine ⟨htrue, ⟨hr18, hval18, hs18 hr18⟩, ?_, ?_⟩ <;> (rw [htrue]; norm_num)

/-- Direct `diophLocalRing` counterexamples on $\mathcal{O}_{\mathbb{Q}_3}$ ($q = 3$) at
$r = 3$ ($\alpha = 1$ odd), $r = 9$ ($\alpha = 2$ even, $\chi(s) = 1$), and $r = 18$
($\alpha = 2$ even, $\chi(s) = -1$), refuting all three $\alpha > 0$ branches (`5/18 ≠ 1/3`,
`37/108 ≠ 121/324`, and `11/36 ≠ 109/324`). -/
theorem diophLocalRing_two_padicThree_ne_printed :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    diophLocalRing ℚ_[3] 2 3 = 5 / 18 ∧ diophLocalRing ℚ_[3] 2 3 ≠ 1 / 3 ∧
      diophLocalRing ℚ_[3] 2 9 = 37 / 108 ∧ diophLocalRing ℚ_[3] 2 9 ≠ 121 / 324 ∧
      diophLocalRing ℚ_[3] 2 18 = 11 / 36 ∧ diophLocalRing ℚ_[3] 2 18 ≠ 109 / 324 := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h3 : diophLocalRing ℚ_[3] 2 3 = 5 / 18 := by
    simpa only [diophPadic_eq_diophLocalRing, map_ofNat] using
      diophPadic_two_three_three_ne_printed.1
  have h9 : diophLocalRing ℚ_[3] 2 9 = 37 / 108 := by
    simpa only [diophPadic_eq_diophLocalRing, map_ofNat] using
      diophPadic_two_three_nine_ne_printed.1
  have h18 : diophLocalRing ℚ_[3] 2 18 = 11 / 36 := by
    simpa only [diophPadic_eq_diophLocalRing, map_ofNat] using
      diophPadic_two_three_eighteen_ne_printed.1
  refine ⟨h3, by rw [h3]; norm_num, h9, by rw [h9]; norm_num, h18, by rw [h18]; norm_num⟩

end Papers.arxiv_1902_09048

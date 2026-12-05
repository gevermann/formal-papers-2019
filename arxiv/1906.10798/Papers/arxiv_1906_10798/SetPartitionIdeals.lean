module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Szalay, "k-stretchability of
   entanglement, and the duality of k-separability and k-producibility", Quantum 3, 204 (2019)
   (accepted 2019-11-05; DOI: https://doi.org/10.22331/q-2019-12-02-204; arXiv:1906.10798,
   https://arxiv.org/abs/1906.10798). Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_1906_10798.PartitionHierarchy
public import Papers.arxiv_1906_10798.PosetCoarsening
public import Papers.arxiv_1906_10798.YoungStretchability

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Order.Partition.Finpartition

/-!
# Set-Partition Ideals, Filters, and Small-System Uniqueness

Formalization under standard Lean axioms of set-partition height, width, and rank,
`k`-partitionability, `k`-producibility, and `k`-stretchability ideals and filters on `SetPart L`,
chain equivalences, mutual inclusions Eqs. (59a)–(59f), uniqueness of `(partHeight, partWidth)` for
`n ≤ 6`, and formalization-notes witnesses from Szilárd Szalay, *"k-stretchability of
entanglement, and the duality of k-separability and k-producibility"* (*Quantum* 3, 204 (2019);
`arXiv:1906.10798`, Sections 4, 5.1, 5.3, 5.4, and 6).

## Main declarations

- `setPartHeight`, `setPartWidth`, `setPartRank`, `setPartHeight_strictAnti`,
  `setPartWidth_mono`, `setPartRank_strictMono`: height, width, and rank on `SetPart L` and
  their monotonicity under set-partition refinement.
- `kPartNonemptyIntIdeal`, `kProdNonemptyIntIdeal`, `kStrNonemptyIntIdeal`, `kPartIntFilter`,
  `kProdIntFilter`, `kStrIntFilter`, `kPartSetIdeal`, `kProdSetIdeal`, `kStrSetIdeal`,
  `kPartSetFilter`, `kProdSetFilter`, `kStrSetFilter`: nonempty ideals and filters for
  `k`-partitionability, `k`-producibility, and `k`-stretchability, together with `embedII`,
  `typeII`, and `typeIII` compatibility lemmas.
- `kPartSetIdeal_le_iff`, `kProdSetIdeal_le_iff`, `kStrSetIdeal_le_iff`,
  `kPartSetFilter_le_iff`, `kProdSetFilter_le_iff`, `kStrSetFilter_le_iff`,
  `kPartSetIdeal_le_kProdSetIdeal`, `kPartSetIdeal_le_kStrSetIdeal`,
  `kProdSetIdeal_le_kPartSetIdeal`, `kProdSetIdeal_le_kStrSetIdeal`,
  `kStrSetIdeal_le_kPartSetIdeal`, `kStrSetIdeal_le_kProdSetIdeal`: chain equivalences and
  mutual inclusions `Eq. (59a)–Eq. (59f)` on set-partition ideals and filters.
- `incomparable_of_ne_of_partHeight_eq`, `eq_of_partHeight_eq_of_partWidth_eq_of_le_six`:
  incomparability of distinct equal-height partitions and uniqueness of `(partHeight, partWidth)`
  for `n ≤ 6`.
- `erratum_PII_pinv_fin_three`, `erratum_eq_xiprodpch_typo`, `erratum_eq_Ckprodsep_filter_typo`:
  counterexamples to three source typos in *Quantum* 3, 204 (2019); `arXiv:1906.10798`.

## Source correspondence

- `dualPP.tex` (*Quantum* 3, 204 (2019), accepted 2019-11-05; `arXiv:1906.10798`):
  - Sections 5.1, 5.3, 5.4: `kPartSetIdeal`, `kProdSetIdeal`, `kStrSetIdeal`, `kPartSetFilter`,
    `kProdSetFilter`, `kStrSetFilter`, chain equivalences, and mutual inclusions Eqs. (59a)–(59f).
  - Section 6: `incomparable_of_ne_of_partHeight_eq`,
    `eq_of_partHeight_eq_of_partWidth_eq_of_le_six`.

## Formalization notes

- In `dualPP.tex` (*Quantum* 3, 204 (2019), accepted 2019-11-05; `arXiv:1906.10798`):
  1. Eq. (35) (line 1599) writes
     $P_{\mathrm{II\,pinv.}} = \{ \boldsymbol{\xi} \in \hat{P}_{\mathrm{II}} \mid
     \vee s^{-1}(s(\boldsymbol{\xi})) = \boldsymbol{\xi} \}$ with $\hat{P}_{\mathrm{II}}$ instead
     of $P_{\mathrm{II}}$ (`erratum_PII_pinv_fin_three`).
  2. Eq. (39b) (line 1692) writes $\hat{\boldsymbol{\xi}}_{l\text{-part}} \preceq
     \hat{\boldsymbol{\xi}}_{k\text{-prod}} \iff l \le k$ instead of
     $\hat{\boldsymbol{\xi}}_{l\text{-prod}}$ (`erratum_eq_xiprodpch_typo`).
  3. Eq. (45d) (line 1855) writes $\mathcal{C}_{k\text{-prod sep}} :=
     \mathcal{C}_{\hat{\underline{\boldsymbol{\xi}}}_{k\text{-part}}\text{-sep}}$ instead of
     $\hat{\underline{\boldsymbol{\xi}}}_{k\text{-prod}}$ (`erratum_eq_Ckprodsep_filter_typo`).
-/

@[expose] public section

namespace Papers.arxiv_1906_10798

open scoped Papers.arxiv_1906_10798

open Finset Multiset
/-! ### Section 4: `k`-partitionability, `k`-producibility, and `k`-stretchability on `SetPart` -/

section SetPartIdealsAndFilters

/-- Height $h(\xi) = |\xi|$ (number of blocks) of a set partition $\xi \in P_{\mathrm{I}}$. -/
def setPartHeight {L : Type*} [Fintype L] [DecidableEq L] (ξ : SetPart L) : ℕ :=
  partHeight (setPartType ξ)

/-- Width $w(\xi) = \max_{X \in \xi} |X|$ (maximum block size) of $\xi \in P_{\mathrm{I}}$. -/
def setPartWidth {L : Type*} [Fintype L] [DecidableEq L] (ξ : SetPart L) : ℕ :=
  partWidth (setPartType ξ)

/-- Rank $r(\xi) = w(\xi) - h(\xi)$ of a set partition $\xi \in P_{\mathrm{I}}$. -/
def setPartRank {L : Type*} [Fintype L] [DecidableEq L] (ξ : SetPart L) : ℤ :=
  partRank (setPartType ξ)

/-- `setPartHeight ξ` equals the number of blocks `ξ.parts.card`. -/
@[simp]
theorem setPartHeight_eq_card_parts {L : Type*} [Fintype L] [DecidableEq L] (ξ : SetPart L) :
    setPartHeight ξ = ξ.parts.card :=
  card_setPartType_parts ξ

/-- `setPartRank ξ` equals `(setPartWidth ξ : ℤ) - (setPartHeight ξ : ℤ)`. -/
theorem setPartRank_eq_sub {L : Type*} [Fintype L] [DecidableEq L] (ξ : SetPart L) :
    setPartRank ξ = (setPartWidth ξ : ℤ) - (setPartHeight ξ : ℤ) :=
  rfl

/-- Every block of `ξ` has cardinality at most `setPartWidth ξ`. -/
theorem le_setPartWidth {L : Type*} [Fintype L] [DecidableEq L]
    {ξ : SetPart L} {X : Finset L} (hX : X ∈ ξ.parts) :
    X.card ≤ setPartWidth ξ :=
  le_partWidth (setPartType_parts ξ ▸ Multiset.mem_map_of_mem Finset.card hX)

/-- If every block of `ξ` has cardinality at most `m`, then `setPartWidth ξ ≤ m`. -/
theorem setPartWidth_le {L : Type*} [Fintype L] [DecidableEq L]
    {ξ : SetPart L} {m : ℕ} (hm : ∀ X ∈ ξ.parts, X.card ≤ m) :
    setPartWidth ξ ≤ m :=
  partWidth_le fun _ hx => by
    rw [setPartType_parts, Multiset.mem_map] at hx
    obtain ⟨X, hX, rfl⟩ := hx
    exact hm X hX

/-- `setPartHeight` is strictly antitone under set-partition refinement. -/
theorem setPartHeight_strictAnti {L : Type*} [Fintype L] [DecidableEq L]
    {υ ξ : SetPart L} (h : υ < ξ) :
    setPartHeight ξ < setPartHeight υ := by
  rw [setPartHeight_eq_card_parts, setPartHeight_eq_card_parts]
  exact Nat.lt_of_le_of_ne (Finpartition.card_mono h.le) fun heq =>
    h.ne (Finpartition.eq_of_le_of_card_parts_le h.le heq.ge)

/-- `setPartHeight` is antitone under set-partition refinement. -/
theorem setPartHeight_anti {L : Type*} [Fintype L] [DecidableEq L]
    {υ ξ : SetPart L} (h : υ ≤ ξ) :
    setPartHeight ξ ≤ setPartHeight υ :=
  partHeight_anti (setPartType_mono_general h)

/-- `setPartWidth` is monotone under set-partition refinement. -/
theorem setPartWidth_mono {L : Type*} [Fintype L] [DecidableEq L]
    {υ ξ : SetPart L} (h : υ ≤ ξ) :
    setPartWidth υ ≤ setPartWidth ξ :=
  partWidth_mono (setPartType_mono_general h)

/-- `setPartRank` is strictly monotone under set-partition refinement. -/
theorem setPartRank_strictMono {L : Type*} [Fintype L] [DecidableEq L]
    {υ ξ : SetPart L} (h : υ < ξ) :
    setPartRank υ < setPartRank ξ :=
  partRank_strictMono (lt_of_le_of_ne (setPartType_mono_general h.le) fun heq =>
    (setPartHeight_strictAnti h).ne (congrArg partHeight heq).symm)

/-- `setPartRank` is monotone under set-partition refinement. -/
theorem setPartRank_mono {L : Type*} [Fintype L] [DecidableEq L]
    {υ ξ : SetPart L} (h : υ ≤ ξ) :
    setPartRank υ ≤ setPartRank ξ :=
  partRank_mono (setPartType_mono_general h)

/-- Nonempty `k`-partitionability ideal in `IntPartIdeal n`. -/
def kPartNonemptyIntIdeal (n k : ℕ) : IntPartIdeal n :=
  if hk : k ≤ n then ⟨kPartIntIdeal n k, kPartIntIdeal_nonempty hk⟩ else ⊥

/-- Nonempty `k`-producibility ideal in `IntPartIdeal n`. -/
def kProdNonemptyIntIdeal (n k : ℕ) : IntPartIdeal n :=
  if hn : n = 0 then ⊤
  else if hk : 1 ≤ k then ⟨kProdIntIdeal n k, kProdIntIdeal_nonempty (Nat.pos_of_ne_zero hn) hk⟩
  else ⊥

/-- Nonempty `k`-stretchability ideal in `IntPartIdeal n`. -/
def kStrNonemptyIntIdeal (n : ℕ) (k : ℤ) : IntPartIdeal n :=
  if hn : n = 0 then (if 0 ≤ k then ⊤ else ⊥)
  else if hk : -(n - 1 : ℤ) ≤ k then
    ⟨kStrIntIdeal n k, kStrIntIdeal_nonempty (Nat.pos_of_ne_zero hn) hk⟩
  else ⊥

/-- Membership in `kPartNonemptyIntIdeal n k` for `k ≤ n`. -/
@[simp, grind =]
theorem mem_kPartNonemptyIntIdeal_iff {n k : ℕ} (hk : k ≤ n) {p : IntPart n} :
    p ∈ kPartNonemptyIntIdeal n k ↔ k ≤ partHeight p := by
  rw [kPartNonemptyIntIdeal]
  split_ifs
  exact mem_kPartIntIdeal_iff

/-- Membership in `kProdNonemptyIntIdeal n k` for `1 ≤ k`. -/
@[simp, grind =]
theorem mem_kProdNonemptyIntIdeal_iff {n k : ℕ} (hk : 1 ≤ k) {p : IntPart n} :
    p ∈ kProdNonemptyIntIdeal n k ↔ partWidth p ≤ k := by
  rw [kProdNonemptyIntIdeal]
  split_ifs with hn
  · subst hn
    have h0 : partWidth p = 0 := by rw [partWidth_def, Nat.Partition.partition_zero_parts]; simp
    exact iff_of_true trivial (by omega)
  · exact mem_kProdIntIdeal_iff

/-- Membership in `kStrNonemptyIntIdeal n k` for `0 < n` and `-(n - 1 : ℤ) ≤ k`. -/
theorem mem_kStrNonemptyIntIdeal_iff {n : ℕ} (hn : 0 < n) {k : ℤ}
    (hk : -(n - 1 : ℤ) ≤ k) {p : IntPart n} :
    p ∈ kStrNonemptyIntIdeal n k ↔ partRank p ≤ k := by
  rw [kStrNonemptyIntIdeal]
  split_ifs with hn0
  · exact absurd hn0 hn.ne'
  · exact absurd hn0 hn.ne'
  · exact mem_kStrIntIdeal_iff

/-- `k`-partitionability filter $\hat{\underline{\boldsymbol{\xi}}}_{k\text{-part}} =
\uparrow\{\hat{\boldsymbol{\xi}}_{k\text{-part}}\}$ in `IntPartFilter n`. -/
def kPartIntFilter (n k : ℕ) : IntPartFilter n :=
  principalUpper (kPartNonemptyIntIdeal n k)

/-- `k`-producibility filter $\hat{\underline{\boldsymbol{\xi}}}_{k\text{-prod}} =
\uparrow\{\hat{\boldsymbol{\xi}}_{k\text{-prod}}\}$ in `IntPartFilter n`. -/
def kProdIntFilter (n k : ℕ) : IntPartFilter n :=
  principalUpper (kProdNonemptyIntIdeal n k)

/-- `k`-stretchability filter $\hat{\underline{\boldsymbol{\xi}}}_{k\text{-str}} =
\uparrow\{\hat{\boldsymbol{\xi}}_{k\text{-str}}\}$ in `IntPartFilter n`. -/
def kStrIntFilter (n : ℕ) (k : ℤ) : IntPartFilter n :=
  principalUpper (kStrNonemptyIntIdeal n k)

private lemma setPartType_bot_eq (L : Type*) [Fintype L] [DecidableEq L] :
    setPartType (⊥ : SetPart L) = ⊥ := by
  have hbot : (setPartType (⊥ : SetPart L)).parts = Multiset.replicate (Fintype.card L) 1 := by
    rw [setPartType_parts, Finpartition.parts_bot, Finset.map_val, Multiset.map_map]
    simp
  exact Nat.Partition.ext (hbot.trans (bot_parts (Fintype.card L)).symm)

/-- Nonempty `k`-partitionability ideal $\boldsymbol{\xi}_{k\text{-part}}$ in `SetPartIdeal L`. -/
def kPartSetIdeal (L : Type*) [Fintype L] [DecidableEq L] (k : ℕ) : SetPartIdeal L :=
  if hk : k ≤ Fintype.card L then
    { toLowerSet := ⟨{ξ : SetPart L | k ≤ setPartHeight ξ},
        fun _ _ h hξ => hξ.trans (setPartHeight_anti h)⟩
      nonempty' := ⟨⊥, by simp [hk]⟩ }
  else ⊥

/-- Nonempty `k`-producibility ideal $\boldsymbol{\xi}_{k\text{-prod}}$ in `SetPartIdeal L`. -/
def kProdSetIdeal (L : Type*) [Fintype L] [DecidableEq L] (k : ℕ) : SetPartIdeal L :=
  if hn : Fintype.card L = 0 then ⊤
  else if hk : 1 ≤ k then
    { toLowerSet := ⟨{ξ : SetPart L | setPartWidth ξ ≤ k},
        fun _ _ h hξ => (setPartWidth_mono h).trans hξ⟩
      nonempty' := ⟨⊥, by
        change partWidth (setPartType (⊥ : SetPart L)) ≤ k
        rw [setPartType_bot_eq, partWidth_bot (Nat.pos_of_ne_zero hn)]
        exact hk⟩ }
  else ⊥

/-- Nonempty `k`-stretchability ideal $\boldsymbol{\xi}_{k\text{-str}}$ in `SetPartIdeal L`. -/
def kStrSetIdeal (L : Type*) [Fintype L] [DecidableEq L] (k : ℤ) : SetPartIdeal L :=
  if hn : Fintype.card L = 0 then (if 0 ≤ k then ⊤ else ⊥)
  else if hk : -(Fintype.card L - 1 : ℤ) ≤ k then
    { toLowerSet := ⟨{ξ : SetPart L | setPartRank ξ ≤ k},
        fun _ _ h hξ => (setPartRank_mono h).trans hξ⟩
      nonempty' := ⟨⊥, by
        change partRank (setPartType (⊥ : SetPart L)) ≤ k
        rw [setPartType_bot_eq, partRank_bot (Nat.pos_of_ne_zero hn)]
        omega⟩ }
  else ⊥

private lemma setPart_eq_bot_of_setPartType_eq_bot {L : Type*} [Fintype L] [DecidableEq L]
    {ξ : SetPart L} (h : setPartType ξ = ⊥) : ξ = ⊥ := by
  symm
  apply Finpartition.eq_of_le_of_card_parts_le bot_le
  have hc : ξ.parts.card = Fintype.card L := by
    rw [← card_setPartType_parts, h, ← partHeight_def, partHeight_bot]
  rw [hc, Finpartition.card_bot, Finset.card_univ]

private lemma mem_bot_nonemptyLowerSet_iff {P : Type*} [PartialOrder P] [OrderBot P] (x : P) :
    x ∈ (⊥ : NonemptyLowerSet P) ↔ x = ⊥ := by
  change x ∈ principalLower (⊥ : P) ↔ x = ⊥
  rw [NonemptyLowerSet.mem_principalLower_iff, le_bot_iff]

/-- `embedII` maps `kPartNonemptyIntIdeal (Fintype.card L) k` to `kPartSetIdeal L k`. -/
@[simp]
theorem embedII_kPartNonemptyIntIdeal (L : Type*) [Fintype L] [DecidableEq L] (k : ℕ) :
    embedII (kPartNonemptyIntIdeal (Fintype.card L) k) = kPartSetIdeal L k := by
  apply NonemptyLowerSet.ext_set
  ext ξ
  change ξ ∈ embedII (kPartNonemptyIntIdeal (Fintype.card L) k) ↔ ξ ∈ kPartSetIdeal L k
  rw [mem_embedII_iff, kPartNonemptyIntIdeal, kPartSetIdeal]
  split_ifs
  · exact mem_kPartIntIdeal_iff
  · rw [mem_bot_nonemptyLowerSet_iff, mem_bot_nonemptyLowerSet_iff]
    exact ⟨setPart_eq_bot_of_setPartType_eq_bot, fun h => h ▸ setPartType_bot_eq L⟩

/-- `embedII` maps `kProdNonemptyIntIdeal (Fintype.card L) k` to `kProdSetIdeal L k`. -/
@[simp]
theorem embedII_kProdNonemptyIntIdeal (L : Type*) [Fintype L] [DecidableEq L] (k : ℕ) :
    embedII (kProdNonemptyIntIdeal (Fintype.card L) k) = kProdSetIdeal L k := by
  apply NonemptyLowerSet.ext_set
  ext ξ
  change ξ ∈ embedII (kProdNonemptyIntIdeal (Fintype.card L) k) ↔ ξ ∈ kProdSetIdeal L k
  rw [mem_embedII_iff, kProdNonemptyIntIdeal, kProdSetIdeal]
  split_ifs
  · exact iff_of_true trivial trivial
  · exact mem_kProdIntIdeal_iff
  · rw [mem_bot_nonemptyLowerSet_iff, mem_bot_nonemptyLowerSet_iff]
    exact ⟨setPart_eq_bot_of_setPartType_eq_bot, fun h => h ▸ setPartType_bot_eq L⟩

/-- `embedII` maps `kStrNonemptyIntIdeal (Fintype.card L) k` to `kStrSetIdeal L k`. -/
@[simp]
theorem embedII_kStrNonemptyIntIdeal (L : Type*) [Fintype L] [DecidableEq L] (k : ℤ) :
    embedII (kStrNonemptyIntIdeal (Fintype.card L) k) = kStrSetIdeal L k := by
  apply NonemptyLowerSet.ext_set
  ext ξ
  change ξ ∈ embedII (kStrNonemptyIntIdeal (Fintype.card L) k) ↔ ξ ∈ kStrSetIdeal L k
  rw [mem_embedII_iff, kStrNonemptyIntIdeal, kStrSetIdeal]
  split_ifs
  · exact iff_of_true trivial trivial
  · rw [mem_bot_nonemptyLowerSet_iff, mem_bot_nonemptyLowerSet_iff]
    exact ⟨setPart_eq_bot_of_setPartType_eq_bot, fun h => h ▸ setPartType_bot_eq L⟩
  · exact mem_kStrIntIdeal_iff
  · rw [mem_bot_nonemptyLowerSet_iff, mem_bot_nonemptyLowerSet_iff]
    exact ⟨setPart_eq_bot_of_setPartType_eq_bot, fun h => h ▸ setPartType_bot_eq L⟩

/-- `typeII` maps `kPartSetIdeal L k` to `kPartNonemptyIntIdeal (Fintype.card L) k`. -/
@[simp]
theorem typeII_kPartSetIdeal (L : Type*) [Fintype L] [DecidableEq L] (k : ℕ) :
    typeII (kPartSetIdeal L k) = kPartNonemptyIntIdeal (Fintype.card L) k := by
  rw [← embedII_kPartNonemptyIntIdeal, typeII_embedII]

/-- `typeII` maps `kProdSetIdeal L k` to `kProdNonemptyIntIdeal (Fintype.card L) k`. -/
@[simp]
theorem typeII_kProdSetIdeal (L : Type*) [Fintype L] [DecidableEq L] (k : ℕ) :
    typeII (kProdSetIdeal L k) = kProdNonemptyIntIdeal (Fintype.card L) k := by
  rw [← embedII_kProdNonemptyIntIdeal, typeII_embedII]

/-- `typeII` maps `kStrSetIdeal L k` to `kStrNonemptyIntIdeal (Fintype.card L) k`. -/
@[simp]
theorem typeII_kStrSetIdeal (L : Type*) [Fintype L] [DecidableEq L] (k : ℤ) :
    typeII (kStrSetIdeal L k) = kStrNonemptyIntIdeal (Fintype.card L) k := by
  rw [← embedII_kStrNonemptyIntIdeal, typeII_embedII]

/-- Membership in `kPartSetIdeal L k` for `k ≤ Fintype.card L`. -/
@[simp, grind =]
theorem mem_kPartSetIdeal_iff {L : Type*} [Fintype L] [DecidableEq L]
    {k : ℕ} (hk : k ≤ Fintype.card L) {ξ : SetPart L} :
    ξ ∈ kPartSetIdeal L k ↔ k ≤ setPartHeight ξ := by
  rw [← embedII_kPartNonemptyIntIdeal, mem_embedII_iff, mem_kPartNonemptyIntIdeal_iff hk]
  rfl

/-- Membership in `kProdSetIdeal L k` for `1 ≤ k`. -/
@[simp, grind =]
theorem mem_kProdSetIdeal_iff {L : Type*} [Fintype L] [DecidableEq L]
    {k : ℕ} (hk : 1 ≤ k) {ξ : SetPart L} :
    ξ ∈ kProdSetIdeal L k ↔ setPartWidth ξ ≤ k := by
  rw [← embedII_kProdNonemptyIntIdeal, mem_embedII_iff, mem_kProdNonemptyIntIdeal_iff hk]
  rfl

/-- Membership in `kStrSetIdeal L k` for `0 < Fintype.card L` and
`-(Fintype.card L - 1 : ℤ) ≤ k`. -/
theorem mem_kStrSetIdeal_iff {L : Type*} [Fintype L] [DecidableEq L]
    (hn : 0 < Fintype.card L) {k : ℤ} (hk : -(Fintype.card L - 1 : ℤ) ≤ k) {ξ : SetPart L} :
    ξ ∈ kStrSetIdeal L k ↔ setPartRank ξ ≤ k := by
  rw [← embedII_kStrNonemptyIntIdeal, mem_embedII_iff, mem_kStrNonemptyIntIdeal_iff hn hk]
  rfl

/-- For `k > Fintype.card L`, `kPartSetIdeal L k = ⊥`. -/
theorem kPartSetIdeal_eq_bot_of_lt {L : Type*} [Fintype L] [DecidableEq L]
    {k : ℕ} (hk : Fintype.card L < k) : kPartSetIdeal L k = ⊥ := by
  simp [kPartSetIdeal, Nat.not_le_of_lt hk]

/-- For `k ≤ 1` and `0 < Fintype.card L`, `kPartSetIdeal L k = ⊤`. -/
theorem kPartSetIdeal_eq_top_of_le_one {L : Type*} [Fintype L] [DecidableEq L]
    (hn : 0 < Fintype.card L) {k : ℕ} (hk : k ≤ 1) : kPartSetIdeal L k = ⊤ :=
  top_le_iff.mp fun ξ _ => (mem_kPartSetIdeal_iff (hk.trans hn)).mpr
    (hk.trans (partHeight_pos hn (setPartType ξ)))

/-- For `Fintype.card L > 0`, `kProdSetIdeal L 0 = ⊥`. -/
theorem kProdSetIdeal_zero {L : Type*} [Fintype L] [DecidableEq L]
    (hn : 0 < Fintype.card L) : kProdSetIdeal L 0 = ⊥ := by
  simp [kProdSetIdeal, hn.ne']

/-- For `k ≥ Fintype.card L`, `kProdSetIdeal L k = ⊤`. -/
theorem kProdSetIdeal_eq_top_of_le {L : Type*} [Fintype L] [DecidableEq L]
    {k : ℕ} (hk : Fintype.card L ≤ k) : kProdSetIdeal L k = ⊤ := by
  rcases Nat.eq_zero_or_pos (Fintype.card L) with hn0 | hn
  · simp [kProdSetIdeal, hn0]
  · exact top_le_iff.mp fun ξ _ => (mem_kProdSetIdeal_iff (hn.trans_le hk)).mpr
      ((partWidth_le_self _).trans hk)

/-- For `k < -(Fintype.card L - 1 : ℤ)` and `0 < Fintype.card L`, `kStrSetIdeal L k = ⊥`. -/
theorem kStrSetIdeal_eq_bot_of_lt {L : Type*} [Fintype L] [DecidableEq L]
    (hn : 0 < Fintype.card L) {k : ℤ} (hk : k < -(Fintype.card L - 1 : ℤ)) :
    kStrSetIdeal L k = ⊥ := by
  simp only [kStrSetIdeal, hn.ne', ↓reduceDIte]
  exact dite_eq_right (fun h => absurd hk (not_lt.mpr h))

/-- For `k ≥ (Fintype.card L - 1 : ℤ)` and `0 < Fintype.card L`, `kStrSetIdeal L k = ⊤`. -/
theorem kStrSetIdeal_eq_top_of_le {L : Type*} [Fintype L] [DecidableEq L]
    (hn : 0 < Fintype.card L) {k : ℤ} (hk : (Fintype.card L - 1 : ℤ) ≤ k) :
    kStrSetIdeal L k = ⊤ :=
  top_le_iff.mp fun ξ _ => (mem_kStrSetIdeal_iff hn (by omega)).mpr (by
    have hh := partHeight_pos hn (setPartType ξ)
    have hadd := partHeight_add_partWidth_le hn (setPartType ξ)
    change partRank (setPartType ξ) ≤ _; rw [partRank_def]; omega)

/-- `k`-partitionability filter $\underline{\boldsymbol{\xi}}_{k\text{-part}} =
\uparrow\{\boldsymbol{\xi}_{k\text{-part}}\}$ in `SetPartFilter L`. -/
def kPartSetFilter (L : Type*) [Fintype L] [DecidableEq L] (k : ℕ) : SetPartFilter L :=
  principalUpper (kPartSetIdeal L k)

/-- `k`-producibility filter $\underline{\boldsymbol{\xi}}_{k\text{-prod}} =
\uparrow\{\boldsymbol{\xi}_{k\text{-prod}}\}$ in `SetPartFilter L`. -/
def kProdSetFilter (L : Type*) [Fintype L] [DecidableEq L] (k : ℕ) : SetPartFilter L :=
  principalUpper (kProdSetIdeal L k)

/-- `k`-stretchability filter $\underline{\boldsymbol{\xi}}_{k\text{-str}} =
\uparrow\{\boldsymbol{\xi}_{k\text{-str}}\}$ in `SetPartFilter L`. -/
def kStrSetFilter (L : Type*) [Fintype L] [DecidableEq L] (k : ℤ) : SetPartFilter L :=
  principalUpper (kStrSetIdeal L k)

/-- `typeIII` maps `kPartSetFilter L k` to `kPartIntFilter (Fintype.card L) k`. -/
@[simp]
theorem typeIII_kPartSetFilter (L : Type*) [Fintype L] [DecidableEq L] (k : ℕ) :
    typeIII (kPartSetFilter L k) = kPartIntFilter (Fintype.card L) k := by
  rw [kPartSetFilter, typeIII_principalUpper, typeII_kPartSetIdeal, kPartIntFilter]

/-- `typeIII` maps `kProdSetFilter L k` to `kProdIntFilter (Fintype.card L) k`. -/
@[simp]
theorem typeIII_kProdSetFilter (L : Type*) [Fintype L] [DecidableEq L] (k : ℕ) :
    typeIII (kProdSetFilter L k) = kProdIntFilter (Fintype.card L) k := by
  rw [kProdSetFilter, typeIII_principalUpper, typeII_kProdSetIdeal, kProdIntFilter]

/-- `typeIII` maps `kStrSetFilter L k` to `kStrIntFilter (Fintype.card L) k`. -/
@[simp]
theorem typeIII_kStrSetFilter (L : Type*) [Fintype L] [DecidableEq L] (k : ℤ) :
    typeIII (kStrSetFilter L k) = kStrIntFilter (Fintype.card L) k := by
  rw [kStrSetFilter, typeIII_principalUpper, typeII_kStrSetIdeal, kStrIntFilter]

/-! #### Chain equivalences and mutual inclusions on ideals and filters -/

/-- Chain equivalence for `kPartNonemptyIntIdeal`: for `1 ≤ k, l ≤ n`,
`kPartNonemptyIntIdeal n l ≤ kPartNonemptyIntIdeal n k ↔ k ≤ l`. -/
theorem kPartNonemptyIntIdeal_le_iff {n k l : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hl1 : 1 ≤ l) (hln : l ≤ n) :
    kPartNonemptyIntIdeal n l ≤ kPartNonemptyIntIdeal n k ↔ k ≤ l := by
  refine ⟨fun h => ?_, fun hkl p hp => ?_⟩
  · have hsub : kPartIntIdeal n l ≤ kPartIntIdeal n k := fun p hp =>
      (mem_kPartNonemptyIntIdeal_iff hkn).mp (h ((mem_kPartNonemptyIntIdeal_iff hln).mpr hp))
    exact (kPartIntIdeal_le_iff hk1 hkn hl1 hln).mp hsub
  · rw [mem_kPartNonemptyIntIdeal_iff hln] at hp
    rw [mem_kPartNonemptyIntIdeal_iff hkn]
    omega

/-- Chain equivalence for `kProdNonemptyIntIdeal`: for `1 ≤ k, l ≤ n`,
`kProdNonemptyIntIdeal n l ≤ kProdNonemptyIntIdeal n k ↔ l ≤ k`. -/
theorem kProdNonemptyIntIdeal_le_iff {n k l : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hl1 : 1 ≤ l) (hln : l ≤ n) :
    kProdNonemptyIntIdeal n l ≤ kProdNonemptyIntIdeal n k ↔ l ≤ k := by
  refine ⟨fun h => ?_, fun hlk p hp => ?_⟩
  · have hsub : kProdIntIdeal n l ≤ kProdIntIdeal n k := fun p hp =>
      (mem_kProdNonemptyIntIdeal_iff hk1).mp (h ((mem_kProdNonemptyIntIdeal_iff hl1).mpr hp))
    exact (kProdIntIdeal_le_iff hk1 hkn hl1 hln).mp hsub
  · rw [mem_kProdNonemptyIntIdeal_iff hl1] at hp
    rw [mem_kProdNonemptyIntIdeal_iff hk1]
    omega

/-- Chain equivalence for `kStrNonemptyIntIdeal` on achieved ranks. -/
theorem kStrNonemptyIntIdeal_le_iff {n : ℕ} (hn : 0 < n) {k l : ℤ}
    (hk_low : -(n - 1 : ℤ) ≤ k) (hk_high : k ≤ (n - 1 : ℤ))
    (hl_low : -(n - 1 : ℤ) ≤ l) (hl_high : l ≤ (n - 1 : ℤ))
    (hl_ach : 2 ≤ n → l ≠ -(n - 2 : ℤ) ∧ l ≠ (n - 2 : ℤ)) :
    kStrNonemptyIntIdeal n l ≤ kStrNonemptyIntIdeal n k ↔ l ≤ k := by
  refine ⟨fun h => ?_, fun hlk p hp => ?_⟩
  · have hsub : kStrIntIdeal n l ≤ kStrIntIdeal n k := fun p hp =>
      (mem_kStrNonemptyIntIdeal_iff hn hk_low).mp
        (h ((mem_kStrNonemptyIntIdeal_iff hn hl_low).mpr hp))
    exact (kStrIntIdeal_le_iff hn hk_low hk_high hl_low hl_high hl_ach).mp hsub
  · rw [mem_kStrNonemptyIntIdeal_iff hn hl_low] at hp
    rw [mem_kStrNonemptyIntIdeal_iff hn hk_low]
    omega

/-- Chain equivalence for `kPartSetIdeal`: for `1 ≤ k, l ≤ Fintype.card L`,
`kPartSetIdeal L l ≤ kPartSetIdeal L k ↔ k ≤ l`. -/
theorem kPartSetIdeal_le_iff {L : Type*} [Fintype L] [DecidableEq L] {k l : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) (hl1 : 1 ≤ l) (hln : l ≤ Fintype.card L) :
    kPartSetIdeal L l ≤ kPartSetIdeal L k ↔ k ≤ l := by
  rw [← embedII_kPartNonemptyIntIdeal, ← embedII_kPartNonemptyIntIdeal,
    (embedII (L := L)).le_iff_le]
  exact kPartNonemptyIntIdeal_le_iff hk1 hkn hl1 hln

/-- Chain equivalence for `kProdSetIdeal`: for `1 ≤ k, l ≤ Fintype.card L`,
`kProdSetIdeal L l ≤ kProdSetIdeal L k ↔ l ≤ k`. -/
theorem kProdSetIdeal_le_iff {L : Type*} [Fintype L] [DecidableEq L] {k l : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) (hl1 : 1 ≤ l) (hln : l ≤ Fintype.card L) :
    kProdSetIdeal L l ≤ kProdSetIdeal L k ↔ l ≤ k := by
  rw [← embedII_kProdNonemptyIntIdeal, ← embedII_kProdNonemptyIntIdeal,
    (embedII (L := L)).le_iff_le]
  exact kProdNonemptyIntIdeal_le_iff hk1 hkn hl1 hln

/-- Chain equivalence for `kStrSetIdeal` on achieved ranks. -/
theorem kStrSetIdeal_le_iff {L : Type*} [Fintype L] [DecidableEq L]
    (hn : 0 < Fintype.card L) {k l : ℤ}
    (hk_low : -(Fintype.card L - 1 : ℤ) ≤ k) (hk_high : k ≤ (Fintype.card L - 1 : ℤ))
    (hl_low : -(Fintype.card L - 1 : ℤ) ≤ l) (hl_high : l ≤ (Fintype.card L - 1 : ℤ))
    (hl_ach : 2 ≤ Fintype.card L →
      l ≠ -(Fintype.card L - 2 : ℤ) ∧ l ≠ (Fintype.card L - 2 : ℤ)) :
    kStrSetIdeal L l ≤ kStrSetIdeal L k ↔ l ≤ k := by
  rw [← embedII_kStrNonemptyIntIdeal, ← embedII_kStrNonemptyIntIdeal,
    (embedII (L := L)).le_iff_le]
  exact kStrNonemptyIntIdeal_le_iff hn hk_low hk_high hl_low hl_high hl_ach

private lemma principalUpper_le_principalUpper_iff {P : Type*} [Preorder P] {a b : P} :
    principalUpper a ≤ principalUpper b ↔ b ≤ a :=
  ⟨fun h => h le_rfl, fun hba _ hax => hba.trans hax⟩

/-- Chain equivalence for `kPartIntFilter`: for `1 ≤ k, l ≤ n`,
`kPartIntFilter n l ≤ kPartIntFilter n k ↔ l ≤ k`. -/
theorem kPartIntFilter_le_iff {n k l : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hl1 : 1 ≤ l) (hln : l ≤ n) :
    kPartIntFilter n l ≤ kPartIntFilter n k ↔ l ≤ k := by
  rw [kPartIntFilter, kPartIntFilter, principalUpper_le_principalUpper_iff]
  exact kPartNonemptyIntIdeal_le_iff hl1 hln hk1 hkn

/-- Chain equivalence for `kProdIntFilter`: for `1 ≤ k, l ≤ n`,
`kProdIntFilter n l ≤ kProdIntFilter n k ↔ k ≤ l`. -/
theorem kProdIntFilter_le_iff {n k l : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hl1 : 1 ≤ l) (hln : l ≤ n) :
    kProdIntFilter n l ≤ kProdIntFilter n k ↔ k ≤ l := by
  rw [kProdIntFilter, kProdIntFilter, principalUpper_le_principalUpper_iff]
  exact kProdNonemptyIntIdeal_le_iff hl1 hln hk1 hkn

/-- Chain equivalence for `kStrIntFilter` on achieved ranks. -/
theorem kStrIntFilter_le_iff {n : ℕ} (hn : 0 < n) {k l : ℤ}
    (hk_low : -(n - 1 : ℤ) ≤ k) (hk_high : k ≤ (n - 1 : ℤ))
    (hl_low : -(n - 1 : ℤ) ≤ l) (hl_high : l ≤ (n - 1 : ℤ))
    (hk_ach : 2 ≤ n → k ≠ -(n - 2 : ℤ) ∧ k ≠ (n - 2 : ℤ)) :
    kStrIntFilter n l ≤ kStrIntFilter n k ↔ k ≤ l := by
  rw [kStrIntFilter, kStrIntFilter, principalUpper_le_principalUpper_iff]
  exact kStrNonemptyIntIdeal_le_iff hn hl_low hl_high hk_low hk_high hk_ach

/-- Chain equivalence for `kPartSetFilter`: for `1 ≤ k, l ≤ Fintype.card L`,
`kPartSetFilter L l ≤ kPartSetFilter L k ↔ l ≤ k`. -/
theorem kPartSetFilter_le_iff {L : Type*} [Fintype L] [DecidableEq L] {k l : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) (hl1 : 1 ≤ l) (hln : l ≤ Fintype.card L) :
    kPartSetFilter L l ≤ kPartSetFilter L k ↔ l ≤ k := by
  rw [kPartSetFilter, kPartSetFilter, principalUpper_le_principalUpper_iff]
  exact kPartSetIdeal_le_iff hl1 hln hk1 hkn

/-- Chain equivalence for `kProdSetFilter`: for `1 ≤ k, l ≤ Fintype.card L`,
`kProdSetFilter L l ≤ kProdSetFilter L k ↔ k ≤ l`. -/
theorem kProdSetFilter_le_iff {L : Type*} [Fintype L] [DecidableEq L] {k l : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card L) (hl1 : 1 ≤ l) (hln : l ≤ Fintype.card L) :
    kProdSetFilter L l ≤ kProdSetFilter L k ↔ k ≤ l := by
  rw [kProdSetFilter, kProdSetFilter, principalUpper_le_principalUpper_iff]
  exact kProdSetIdeal_le_iff hl1 hln hk1 hkn

/-- Chain equivalence for `kStrSetFilter` on achieved ranks. -/
theorem kStrSetFilter_le_iff {L : Type*} [Fintype L] [DecidableEq L]
    (hn : 0 < Fintype.card L) {k l : ℤ}
    (hk_low : -(Fintype.card L - 1 : ℤ) ≤ k) (hk_high : k ≤ (Fintype.card L - 1 : ℤ))
    (hl_low : -(Fintype.card L - 1 : ℤ) ≤ l) (hl_high : l ≤ (Fintype.card L - 1 : ℤ))
    (hk_ach : 2 ≤ Fintype.card L →
      k ≠ -(Fintype.card L - 2 : ℤ) ∧ k ≠ (Fintype.card L - 2 : ℤ)) :
    kStrSetFilter L l ≤ kStrSetFilter L k ↔ k ≤ l := by
  rw [kStrSetFilter, kStrSetFilter, principalUpper_le_principalUpper_iff]
  exact kStrSetIdeal_le_iff hn hl_low hl_high hk_low hk_high hk_ach

private lemma ceil_div_le_self {n k : ℕ} (hk : 1 ≤ k) :
    Nat.ceil ((n : ℝ) / k) ≤ n := by
  rw [Nat.ceil_le]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  rw [div_le_iff₀ hk_pos]
  nlinarith

private lemma ceil_sqrt_sq_add_sub_le {n : ℕ} (hn : 0 < n) {k : ℤ}
    (hk : -(n - 1 : ℤ) ≤ k) :
    Int.toNat ⌈(Real.sqrt ((k : ℝ) ^ 2 + 4 * n) - k) / 2⌉ ≤ n := by
  have hkR : -((n : ℝ) - 1) ≤ k := by exact_mod_cast hk
  have hnR : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hsqrt : Real.sqrt ((k : ℝ) ^ 2 + 4 * n) ≤ 2 * n + k := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hceil : ⌈(Real.sqrt ((k : ℝ) ^ 2 + 4 * n) - k) / 2⌉ ≤ (n : ℤ) := by
    rw [Int.ceil_le, Int.cast_natCast]
    linarith
  omega

private lemma kPartNonemptyIntIdeal_eq_bot {n k : ℕ} (hk : n < k) :
    kPartNonemptyIntIdeal n k = ⊥ := by
  have h : ¬ (k ≤ n) := by omega
  simp [kPartNonemptyIntIdeal, h]

private lemma kStrNonemptyIntIdeal_eq_bot {n : ℕ} (hn : 0 < n) {k : ℤ}
    (hk : k < -(n - 1 : ℤ)) :
    kStrNonemptyIntIdeal n k = ⊥ := by
  rw [kStrNonemptyIntIdeal]
  split_ifs <;> first | rfl | omega

/-- Mutual inclusion Eq. (59a) on `IntPartIdeal n`:
`kPartNonemptyIntIdeal n k ≤ kProdNonemptyIntIdeal n (n + 1 - k)`. -/
theorem kPartNonemptyIntIdeal_le_kProdNonemptyIntIdeal {n : ℕ} (hn : 0 < n) (k : ℕ) :
    kPartNonemptyIntIdeal n k ≤ kProdNonemptyIntIdeal n (n + 1 - k) := by
  rcases le_or_gt k n with hk | hk
  · have hk' : 1 ≤ n + 1 - k := by omega
    intro p hp
    rw [mem_kPartNonemptyIntIdeal_iff hk] at hp
    rw [mem_kProdNonemptyIntIdeal_iff hk']
    exact kPartIntIdeal_le_kProdIntIdeal hn hp
  · rw [kPartNonemptyIntIdeal_eq_bot hk]
    exact bot_le

/-- Mutual inclusion Eq. (59b) on `IntPartIdeal n`:
`kPartNonemptyIntIdeal n k ≤ kStrNonemptyIntIdeal n ((n : ℤ) + 1 - 2 * k)`. -/
theorem kPartNonemptyIntIdeal_le_kStrNonemptyIntIdeal {n : ℕ} (hn : 0 < n) (k : ℕ) :
    kPartNonemptyIntIdeal n k ≤ kStrNonemptyIntIdeal n ((n : ℤ) + 1 - 2 * k) := by
  rcases le_or_gt k n with hk | hk
  · have hk' : -(n - 1 : ℤ) ≤ (n : ℤ) + 1 - 2 * k := by omega
    intro p hp
    rw [mem_kPartNonemptyIntIdeal_iff hk] at hp
    rw [mem_kStrNonemptyIntIdeal_iff hn hk']
    exact kPartIntIdeal_le_kStrIntIdeal hn hp
  · rw [kPartNonemptyIntIdeal_eq_bot hk]
    exact bot_le

/-- Mutual inclusion Eq. (59c) on `IntPartIdeal n`:
`kProdNonemptyIntIdeal n k ≤ kPartNonemptyIntIdeal n (⌈n / k⌉₊)`. -/
theorem kProdNonemptyIntIdeal_le_kPartNonemptyIntIdeal {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k) :
    kProdNonemptyIntIdeal n k ≤ kPartNonemptyIntIdeal n (Nat.ceil ((n : ℝ) / k)) := by
  intro p hp
  rw [mem_kProdNonemptyIntIdeal_iff hk] at hp
  rw [mem_kPartNonemptyIntIdeal_iff (ceil_div_le_self hk)]
  exact kProdIntIdeal_le_kPartIntIdeal hn hk hp

/-- Mutual inclusion Eq. (59d) on `IntPartIdeal n`:
`kProdNonemptyIntIdeal n k ≤ kStrNonemptyIntIdeal n ((k : ℤ) - ⌈n / k⌉₊)`. -/
theorem kProdNonemptyIntIdeal_le_kStrNonemptyIntIdeal {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k) :
    kProdNonemptyIntIdeal n k ≤ kStrNonemptyIntIdeal n ((k : ℤ) - Nat.ceil ((n : ℝ) / k)) := by
  have hceil := ceil_div_le_self (n := n) hk
  have hk' : -(n - 1 : ℤ) ≤ (k : ℤ) - Nat.ceil ((n : ℝ) / k) := by omega
  intro p hp
  rw [mem_kProdNonemptyIntIdeal_iff hk] at hp
  rw [mem_kStrNonemptyIntIdeal_iff hn hk']
  exact kProdIntIdeal_le_kStrIntIdeal hn hk hp

/-- Mutual inclusion Eq. (59e) on `IntPartIdeal n` (unrounded square root):
`kStrNonemptyIntIdeal n k ≤ kPartNonemptyIntIdeal n (Int.toNat ⌈(√(k² + 4n) - k) / 2⌉)`. -/
theorem kStrNonemptyIntIdeal_le_kPartNonemptyIntIdeal_sqrt {n : ℕ} (hn : 0 < n) (k : ℤ) :
    kStrNonemptyIntIdeal n k ≤
      kPartNonemptyIntIdeal n (Int.toNat ⌈(Real.sqrt ((k : ℝ) ^ 2 + 4 * n) - k) / 2⌉) := by
  rcases le_or_gt (-(n - 1 : ℤ)) k with hk | hk
  · intro p hp
    rw [mem_kStrNonemptyIntIdeal_iff hn hk] at hp
    rw [mem_kPartNonemptyIntIdeal_iff (ceil_sqrt_sq_add_sub_le hn hk)]
    exact kStrIntIdeal_le_kPartIntIdeal_sqrt hn k hp
  · rw [kStrNonemptyIntIdeal_eq_bot hn hk]
    exact bot_le

private lemma ceil_sub_int_div_two_eq' (x : ℝ) (k : ℤ) :
    Int.ceil (((Int.ceil x : ℤ) - k : ℝ) / 2) = Int.ceil ((x - k) / 2) := by
  refine le_antisymm ?_ ?_ <;> rw [Int.ceil_le, div_le_iff₀ (by norm_num)]
  · have h1 := Int.le_ceil ((x - k) / 2)
    have h2R : ((Int.ceil x : ℤ) : ℝ) ≤ ((2 * Int.ceil ((x - k) / 2) + k : ℤ) : ℝ) := by
      exact_mod_cast Int.ceil_le.mpr (by push_cast; linarith)
    push_cast at h2R; linarith
  · have h1 := Int.le_ceil (((Int.ceil x : ℤ) - k : ℝ) / 2)
    have h2 := Int.le_ceil x
    linarith

/-- Mutual inclusion Eq. (59e) on `IntPartIdeal n` (outer ceiling):
`kStrNonemptyIntIdeal n k ≤ kPartNonemptyIntIdeal n (Int.toNat ⌈(⌈√(k² + 4n)⌉ - k) / 2⌉)`. -/
theorem kStrNonemptyIntIdeal_le_kPartNonemptyIntIdeal {n : ℕ} (hn : 0 < n) (k : ℤ) :
    kStrNonemptyIntIdeal n k ≤
      kPartNonemptyIntIdeal n
        (Int.toNat ⌈((⌈Real.sqrt ((k : ℝ) ^ 2 + 4 * n)⌉ : ℝ) - k) / 2⌉) := by
  rw [ceil_sub_int_div_two_eq']
  exact kStrNonemptyIntIdeal_le_kPartNonemptyIntIdeal_sqrt hn k

/-- Mutual inclusion Eq. (59f) on `IntPartIdeal n`:
`kStrNonemptyIntIdeal n k ≤ kProdNonemptyIntIdeal n (Int.toNat ⌊(n + 1 + k) / 2⌋)`. -/
theorem kStrNonemptyIntIdeal_le_kProdNonemptyIntIdeal {n : ℕ} (hn : 0 < n) (k : ℤ) :
    kStrNonemptyIntIdeal n k ≤
      kProdNonemptyIntIdeal n (Int.toNat ⌊((n : ℝ) + 1 + k) / 2⌋) := by
  rcases le_or_gt (-(n - 1 : ℤ)) k with hk | hk
  · have hfloor_pos : 1 ≤ Int.toNat ⌊((n : ℝ) + 1 + k) / 2⌋ := by
      have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1 + k) / 2 := by
        have hkR : -((n : ℝ) - 1) ≤ k := by exact_mod_cast hk
        linarith
      have hle : (1 : ℤ) ≤ ⌊((n : ℝ) + 1 + k) / 2⌋ :=
        Int.le_floor.mpr (by simpa using h1)
      omega
    intro p hp
    rw [mem_kStrNonemptyIntIdeal_iff hn hk] at hp
    rw [mem_kProdNonemptyIntIdeal_iff hfloor_pos]
    exact kStrIntIdeal_le_kProdIntIdeal hn k hp
  · rw [kStrNonemptyIntIdeal_eq_bot hn hk]
    exact bot_le

/-- Mutual inclusion Eq. (59a) on `SetPartIdeal L`:
`kPartSetIdeal L k ≤ kProdSetIdeal L (Fintype.card L + 1 - k)`. -/
theorem kPartSetIdeal_le_kProdSetIdeal {L : Type*} [Fintype L] [DecidableEq L]
    (hn : 0 < Fintype.card L) (k : ℕ) :
    kPartSetIdeal L k ≤ kProdSetIdeal L (Fintype.card L + 1 - k) := by
  simpa only [embedII_kPartNonemptyIntIdeal, embedII_kProdNonemptyIntIdeal] using
    (embedII (L := L)).monotone (kPartNonemptyIntIdeal_le_kProdNonemptyIntIdeal hn k)

/-- Mutual inclusion Eq. (59b) on `SetPartIdeal L`:
`kPartSetIdeal L k ≤ kStrSetIdeal L ((Fintype.card L : ℤ) + 1 - 2 * k)`. -/
theorem kPartSetIdeal_le_kStrSetIdeal {L : Type*} [Fintype L] [DecidableEq L]
    (hn : 0 < Fintype.card L) (k : ℕ) :
    kPartSetIdeal L k ≤ kStrSetIdeal L ((Fintype.card L : ℤ) + 1 - 2 * k) := by
  simpa only [embedII_kPartNonemptyIntIdeal, embedII_kStrNonemptyIntIdeal] using
    (embedII (L := L)).monotone (kPartNonemptyIntIdeal_le_kStrNonemptyIntIdeal hn k)

/-- Mutual inclusion Eq. (59c) on `SetPartIdeal L`:
`kProdSetIdeal L k ≤ kPartSetIdeal L (⌈Fintype.card L / k⌉₊)`. -/
theorem kProdSetIdeal_le_kPartSetIdeal {L : Type*} [Fintype L] [DecidableEq L]
    (hn : 0 < Fintype.card L) {k : ℕ} (hk : 1 ≤ k) :
    kProdSetIdeal L k ≤ kPartSetIdeal L (Nat.ceil ((Fintype.card L : ℝ) / k)) := by
  simpa only [embedII_kProdNonemptyIntIdeal, embedII_kPartNonemptyIntIdeal] using
    (embedII (L := L)).monotone (kProdNonemptyIntIdeal_le_kPartNonemptyIntIdeal hn hk)

/-- Mutual inclusion Eq. (59d) on `SetPartIdeal L`:
`kProdSetIdeal L k ≤ kStrSetIdeal L ((k : ℤ) - ⌈Fintype.card L / k⌉₊)`. -/
theorem kProdSetIdeal_le_kStrSetIdeal {L : Type*} [Fintype L] [DecidableEq L]
    (hn : 0 < Fintype.card L) {k : ℕ} (hk : 1 ≤ k) :
    kProdSetIdeal L k ≤
      kStrSetIdeal L ((k : ℤ) - Nat.ceil ((Fintype.card L : ℝ) / k)) := by
  simpa only [embedII_kProdNonemptyIntIdeal, embedII_kStrNonemptyIntIdeal] using
    (embedII (L := L)).monotone (kProdNonemptyIntIdeal_le_kStrNonemptyIntIdeal hn hk)

/-- Mutual inclusion Eq. (59e) on `SetPartIdeal L` (unrounded square root):
`kStrSetIdeal L k ≤ kPartSetIdeal L (Int.toNat ⌈(√(k² + 4n) - k) / 2⌉)`. -/
theorem kStrSetIdeal_le_kPartSetIdeal_sqrt {L : Type*} [Fintype L] [DecidableEq L]
    (hn : 0 < Fintype.card L) (k : ℤ) :
    kStrSetIdeal L k ≤
      kPartSetIdeal L
        (Int.toNat ⌈(Real.sqrt ((k : ℝ) ^ 2 + 4 * Fintype.card L) - k) / 2⌉) := by
  simpa only [embedII_kStrNonemptyIntIdeal, embedII_kPartNonemptyIntIdeal] using
    (embedII (L := L)).monotone (kStrNonemptyIntIdeal_le_kPartNonemptyIntIdeal_sqrt hn k)

/-- Mutual inclusion Eq. (59e) on `SetPartIdeal L` (outer ceiling):
`kStrSetIdeal L k ≤ kPartSetIdeal L (Int.toNat ⌈(⌈√(k² + 4n)⌉ - k) / 2⌉)`. -/
theorem kStrSetIdeal_le_kPartSetIdeal {L : Type*} [Fintype L] [DecidableEq L]
    (hn : 0 < Fintype.card L) (k : ℤ) :
    kStrSetIdeal L k ≤
      kPartSetIdeal L
        (Int.toNat ⌈((⌈Real.sqrt ((k : ℝ) ^ 2 + 4 * Fintype.card L)⌉ : ℝ) - k) / 2⌉) := by
  simpa only [embedII_kStrNonemptyIntIdeal, embedII_kPartNonemptyIntIdeal] using
    (embedII (L := L)).monotone (kStrNonemptyIntIdeal_le_kPartNonemptyIntIdeal hn k)

/-- Mutual inclusion Eq. (59f) on `SetPartIdeal L`:
`kStrSetIdeal L k ≤ kProdSetIdeal L (Int.toNat ⌊(Fintype.card L + 1 + k) / 2⌋)`. -/
theorem kStrSetIdeal_le_kProdSetIdeal {L : Type*} [Fintype L] [DecidableEq L]
    (hn : 0 < Fintype.card L) (k : ℤ) :
    kStrSetIdeal L k ≤
      kProdSetIdeal L (Int.toNat ⌊((Fintype.card L : ℝ) + 1 + k) / 2⌋) := by
  simpa only [embedII_kStrNonemptyIntIdeal, embedII_kProdNonemptyIntIdeal] using
    (embedII (L := L)).monotone (kStrNonemptyIntIdeal_le_kProdNonemptyIntIdeal hn k)

/-- Filter-level inclusion Eq. (59a) on `IntPartFilter n`. -/
theorem kProdIntFilter_le_kPartIntFilter {n : ℕ} (hn : 0 < n) (k : ℕ) :
    kProdIntFilter n (n + 1 - k) ≤ kPartIntFilter n k :=
  principalUpper_le_principalUpper_iff.mpr (kPartNonemptyIntIdeal_le_kProdNonemptyIntIdeal hn k)

/-- Filter-level inclusion Eq. (59b) on `IntPartFilter n`. -/
theorem kStrIntFilter_le_kPartIntFilter {n : ℕ} (hn : 0 < n) (k : ℕ) :
    kStrIntFilter n ((n : ℤ) + 1 - 2 * k) ≤ kPartIntFilter n k :=
  principalUpper_le_principalUpper_iff.mpr (kPartNonemptyIntIdeal_le_kStrNonemptyIntIdeal hn k)

/-- Filter-level inclusion Eq. (59c) on `IntPartFilter n`. -/
theorem kPartIntFilter_le_kProdIntFilter {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k) :
    kPartIntFilter n (Nat.ceil ((n : ℝ) / k)) ≤ kProdIntFilter n k :=
  principalUpper_le_principalUpper_iff.mpr (kProdNonemptyIntIdeal_le_kPartNonemptyIntIdeal hn hk)

/-- Filter-level inclusion Eq. (59d) on `IntPartFilter n`. -/
theorem kStrIntFilter_le_kProdIntFilter {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : 1 ≤ k) :
    kStrIntFilter n ((k : ℤ) - Nat.ceil ((n : ℝ) / k)) ≤ kProdIntFilter n k :=
  principalUpper_le_principalUpper_iff.mpr (kProdNonemptyIntIdeal_le_kStrNonemptyIntIdeal hn hk)

/-- Filter-level inclusion Eq. (59e) on `IntPartFilter n` (unrounded square root). -/
theorem kPartIntFilter_le_kStrIntFilter_sqrt {n : ℕ} (hn : 0 < n) (k : ℤ) :
    kPartIntFilter n (Int.toNat ⌈(Real.sqrt ((k : ℝ) ^ 2 + 4 * n) - k) / 2⌉) ≤
      kStrIntFilter n k :=
  principalUpper_le_principalUpper_iff.mpr
    (kStrNonemptyIntIdeal_le_kPartNonemptyIntIdeal_sqrt hn k)

/-- Filter-level inclusion Eq. (59e) on `IntPartFilter n` (outer ceiling). -/
theorem kPartIntFilter_le_kStrIntFilter {n : ℕ} (hn : 0 < n) (k : ℤ) :
    kPartIntFilter n (Int.toNat ⌈((⌈Real.sqrt ((k : ℝ) ^ 2 + 4 * n)⌉ : ℝ) - k) / 2⌉) ≤
      kStrIntFilter n k :=
  principalUpper_le_principalUpper_iff.mpr (kStrNonemptyIntIdeal_le_kPartNonemptyIntIdeal hn k)

/-- Filter-level inclusion Eq. (59f) on `IntPartFilter n`. -/
theorem kProdIntFilter_le_kStrIntFilter {n : ℕ} (hn : 0 < n) (k : ℤ) :
    kProdIntFilter n (Int.toNat ⌊((n : ℝ) + 1 + k) / 2⌋) ≤ kStrIntFilter n k :=
  principalUpper_le_principalUpper_iff.mpr (kStrNonemptyIntIdeal_le_kProdNonemptyIntIdeal hn k)

/-- Filter-level inclusion Eq. (59a) on `SetPartFilter L`. -/
theorem kProdSetFilter_le_kPartSetFilter {L : Type*} [Fintype L] [DecidableEq L]
    (hn : 0 < Fintype.card L) (k : ℕ) :
    kProdSetFilter L (Fintype.card L + 1 - k) ≤ kPartSetFilter L k :=
  principalUpper_le_principalUpper_iff.mpr (kPartSetIdeal_le_kProdSetIdeal hn k)

/-- Filter-level inclusion Eq. (59b) on `SetPartFilter L`. -/
theorem kStrSetFilter_le_kPartSetFilter {L : Type*} [Fintype L] [DecidableEq L]
    (hn : 0 < Fintype.card L) (k : ℕ) :
    kStrSetFilter L ((Fintype.card L : ℤ) + 1 - 2 * k) ≤ kPartSetFilter L k :=
  principalUpper_le_principalUpper_iff.mpr (kPartSetIdeal_le_kStrSetIdeal hn k)

/-- Filter-level inclusion Eq. (59c) on `SetPartFilter L`. -/
theorem kPartSetFilter_le_kProdSetFilter {L : Type*} [Fintype L] [DecidableEq L]
    (hn : 0 < Fintype.card L) {k : ℕ} (hk : 1 ≤ k) :
    kPartSetFilter L (Nat.ceil ((Fintype.card L : ℝ) / k)) ≤ kProdSetFilter L k :=
  principalUpper_le_principalUpper_iff.mpr (kProdSetIdeal_le_kPartSetIdeal hn hk)

/-- Filter-level inclusion Eq. (59d) on `SetPartFilter L`. -/
theorem kStrSetFilter_le_kProdSetFilter {L : Type*} [Fintype L] [DecidableEq L]
    (hn : 0 < Fintype.card L) {k : ℕ} (hk : 1 ≤ k) :
    kStrSetFilter L ((k : ℤ) - Nat.ceil ((Fintype.card L : ℝ) / k)) ≤ kProdSetFilter L k :=
  principalUpper_le_principalUpper_iff.mpr (kProdSetIdeal_le_kStrSetIdeal hn hk)

/-- Filter-level inclusion Eq. (59e) on `SetPartFilter L` (unrounded square root). -/
theorem kPartSetFilter_le_kStrSetFilter_sqrt {L : Type*} [Fintype L] [DecidableEq L]
    (hn : 0 < Fintype.card L) (k : ℤ) :
    kPartSetFilter L (Int.toNat ⌈(Real.sqrt ((k : ℝ) ^ 2 + 4 * Fintype.card L) - k) / 2⌉) ≤
      kStrSetFilter L k :=
  principalUpper_le_principalUpper_iff.mpr (kStrSetIdeal_le_kPartSetIdeal_sqrt hn k)

/-- Filter-level inclusion Eq. (59e) on `SetPartFilter L` (outer ceiling). -/
theorem kPartSetFilter_le_kStrSetFilter {L : Type*} [Fintype L] [DecidableEq L]
    (hn : 0 < Fintype.card L) (k : ℤ) :
    kPartSetFilter L
        (Int.toNat ⌈((⌈Real.sqrt ((k : ℝ) ^ 2 + 4 * Fintype.card L)⌉ : ℝ) - k) / 2⌉) ≤
      kStrSetFilter L k :=
  principalUpper_le_principalUpper_iff.mpr (kStrSetIdeal_le_kPartSetIdeal hn k)

/-- Filter-level inclusion Eq. (59f) on `SetPartFilter L`. -/
theorem kProdSetFilter_le_kStrSetFilter {L : Type*} [Fintype L] [DecidableEq L]
    (hn : 0 < Fintype.card L) (k : ℤ) :
    kProdSetFilter L (Int.toNat ⌊((Fintype.card L : ℝ) + 1 + k) / 2⌋) ≤ kStrSetFilter L k :=
  principalUpper_le_principalUpper_iff.mpr (kStrSetIdeal_le_kProdSetIdeal hn k)

/-! #### Section 6 remarks on height–width determination and incomparability -/

/-- Two distinct integer partitions of `n` having the same height are incomparable under
refinement. -/
theorem incomparable_of_ne_of_partHeight_eq {n : ℕ} {p q : Nat.Partition n}
    (hne : p ≠ q) (hh : partHeight p = partHeight q) :
    ¬ (p ≤ q) ∧ ¬ (q ≤ p) :=
  ⟨fun hpq => by have := partHeight_strictAnti (lt_of_le_of_ne hpq hne); omega,
   fun hqp => by have := partHeight_strictAnti (lt_of_le_of_ne hqp hne.symm); omega⟩

private lemma multiset_card_sum_le_two (s : Multiset ℕ) (hs : ∀ x ∈ s, x = 1 ∨ x = 2) :
    s.card = s.count 1 + s.count 2 ∧ s.sum = s.count 1 + 2 * s.count 2 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      obtain ⟨ih1, ih2⟩ := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
      rcases hs a (Multiset.mem_cons_self a s) with rfl | rfl
      · simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons_self,
          Multiset.count_cons_of_ne (by decide : 2 ≠ 1)]
        omega
      · simp only [Multiset.card_cons, Multiset.sum_cons, Multiset.count_cons_self,
          Multiset.count_cons_of_ne (by decide : 1 ≠ 2)]
        omega

private lemma eq_of_partWidth_le_two {n : ℕ} {p q : Nat.Partition n}
    (hh : partHeight p = partHeight q) (hwp : partWidth p ≤ 2) (hwq : partWidth q ≤ 2) :
    p = q := by
  have h12 : ∀ {r : Nat.Partition n}, partWidth r ≤ 2 → ∀ x ∈ r.parts, x = 1 ∨ x = 2 := by
    intro r hwr x hx
    have hpos := r.parts_pos hx
    have hle := (le_partWidth hx).trans hwr
    omega
  obtain ⟨hcp1, hcp2⟩ := multiset_card_sum_le_two p.parts (h12 hwp)
  obtain ⟨hcq1, hcq2⟩ := multiset_card_sum_le_two q.parts (h12 hwq)
  have hcard : p.parts.card = q.parts.card := hh
  have hsum : p.parts.sum = q.parts.sum := p.parts_sum.trans q.parts_sum.symm
  apply Nat.Partition.ext
  rw [Multiset.ext]
  intro m
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ 3 ≤ m) with rfl | rfl | rfl | hm3
  · simp
  · omega
  · omega
  · have hnp : m ∉ p.parts := fun h => by have := (le_partWidth h).trans hwp; omega
    have hnq : m ∉ q.parts := fun h => by have := (le_partWidth h).trans hwq; omega
    rw [Multiset.count_eq_zero_of_notMem hnp, Multiset.count_eq_zero_of_notMem hnq]

private lemma multiset_eq_replicate_of_sum_le_card (s : Multiset ℕ) (hs : ∀ x ∈ s, 1 ≤ x)
    (hsum : s.sum ≤ s.card) : s = Multiset.replicate s.card 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
      have ha : 1 ≤ a := hs a (Multiset.mem_cons_self a s)
      have hs' : ∀ x ∈ s, 1 ≤ x := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
      have hcard_le : s.card ≤ s.sum := by
        simpa using s.card_nsmul_le_sum (a := 1) hs'
      simp only [Multiset.sum_cons, Multiset.card_cons] at hsum
      have ha1 : a = 1 := by omega
      subst ha1
      simpa [Multiset.replicate_succ, Multiset.card_cons] using ih hs' (by omega)

private lemma eq_hook_of_add_eq {n : ℕ} (hn : 0 < n) {p q : Nat.Partition n}
    (hh : partHeight p = partHeight q) (hw : partWidth p = partWidth q)
    (hadd : partHeight p + partWidth p = n + 1) : p = q := by
  have hhook : ∀ {r : Nat.Partition n},
      partHeight r + partWidth r = n + 1 →
      r.parts = partWidth r ::ₘ Multiset.replicate (partHeight r - 1) 1 := by
    intro r hr
    obtain ⟨w, hw_mem, rfl⟩ := exists_mem_eq_partWidth hn r
    have hcons : partWidth r ::ₘ (r.parts.erase (partWidth r)) = r.parts :=
      Multiset.cons_erase hw_mem
    have hsum : partWidth r + (r.parts.erase (partWidth r)).sum = n := by
      simpa [r.parts_sum] using congrArg Multiset.sum hcons
    have hcard : (r.parts.erase (partWidth r)).card + 1 = partHeight r := by
      simpa [partHeight_def] using congrArg Multiset.card hcons
    have hrep := multiset_eq_replicate_of_sum_le_card (r.parts.erase (partWidth r))
      (fun x hx => r.parts_pos (Multiset.erase_subset _ _ hx)) (by omega)
    rw [← hcons, hrep, (by omega : (r.parts.erase (partWidth r)).card = partHeight r - 1)]
  apply Nat.Partition.ext
  rw [hhook hadd, hhook (by omega : partHeight q + partWidth q = n + 1), hh, hw]

private lemma six_three_three_parts {p : Nat.Partition 6}
    (hh : partHeight p = 3) (hw : partWidth p = 3) : p.parts = {3, 2, 1} := by
  obtain ⟨w, hw_mem, hw_eq⟩ := exists_mem_eq_partWidth (by decide : 0 < 6) p
  rw [hw] at hw_eq
  subst hw_eq
  set s := p.parts.erase 3
  have hcons : (3 ::ₘ s : Multiset ℕ) = p.parts := Multiset.cons_erase hw_mem
  have hsum : 3 + s.sum = 6 := by simpa [p.parts_sum] using congrArg Multiset.sum hcons
  have hcard : s.card + 1 = 3 := by
    have := congrArg Multiset.card hcons
    rw [Multiset.card_cons, ← partHeight_def, hh] at this
    exact this
  have hs_pos : ∀ x ∈ s, 1 ≤ x := fun x hx => p.parts_pos (Multiset.erase_subset _ _ hx)
  have hs_le : ∀ x ∈ s, x ≤ 3 := fun x hx =>
    hw ▸ le_partWidth (Multiset.erase_subset _ _ hx)
  have h2mem : 2 ∈ s := by
    by_contra h2
    have hno3 : 3 ∉ s := fun h3 => by
      have hcons3 : (3 ::ₘ (s.erase 3) : Multiset ℕ) = s := Multiset.cons_erase h3
      have hsum3 : 3 + (s.erase 3).sum = 3 := by
        have := congrArg Multiset.sum hcons3
        rw [Multiset.sum_cons] at this
        omega
      have hcard3 : (s.erase 3).card + 1 = 2 := by
        have := congrArg Multiset.card hcons3
        rw [Multiset.card_cons] at this
        omega
      obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < (s.erase 3).card)
      have hy_pos := hs_pos y (Multiset.erase_subset _ _ hy)
      have hy_le : y ≤ (s.erase 3).sum := Multiset.le_sum_of_mem hy
      omega
    have hall1 : ∀ x ∈ s, x = 1 := fun x hx => by
      have h1 := hs_pos x hx
      have h3 := hs_le x hx
      have hx2 : x ≠ 2 := fun h => h2 (h ▸ hx)
      have hx3 : x ≠ 3 := fun h => hno3 (h ▸ hx)
      omega
    have hs_rep : s = Multiset.replicate s.card 1 := Multiset.eq_replicate_card.mpr hall1
    have hsum2 : s.sum = 2 := by
      rw [hs_rep, Multiset.sum_replicate, smul_eq_mul, mul_one]; omega
    omega
  have hcons2 : (2 ::ₘ (s.erase 2) : Multiset ℕ) = s := Multiset.cons_erase h2mem
  have hcard2 : (s.erase 2).card = 1 := by
    have := congrArg Multiset.card hcons2
    rw [Multiset.card_cons] at this
    omega
  obtain ⟨z, hz⟩ := Multiset.card_eq_one.mp hcard2
  have hsum2 : 2 + (s.erase 2).sum = 3 := by
    have := congrArg Multiset.sum hcons2
    rw [Multiset.sum_cons] at this
    omega
  rw [hz, Multiset.sum_singleton] at hsum2
  obtain rfl : z = 1 := by omega
  rw [← hcons, ← hcons2, hz]
  rfl

/-- For `n ≤ 6`, an integer partition `p : Nat.Partition n` is uniquely determined by its height
and width `(partHeight p, partWidth p)`. -/
theorem eq_of_partHeight_eq_of_partWidth_eq_of_le_six {n : ℕ} (hn : n ≤ 6)
    {p q : Nat.Partition n} (hh : partHeight p = partHeight q)
    (hw : partWidth p = partWidth q) : p = q := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact Subsingleton.elim p q
  · rcases le_or_gt (partWidth p) 2 with hw2 | hw3
    · exact eq_of_partWidth_le_two hh hw2 (hw ▸ hw2)
    · rcases le_or_gt (partHeight p) 2 with hh2 | hh3
      · have hconj : p.conjugate = q.conjugate :=
          eq_of_partWidth_le_two (by simp [hw]) (by simp [hh2]) (by simp [← hh, hh2])
        simpa using congrArg Nat.Partition.conjugate hconj
      · have hsum_le := partHeight_add_partWidth_le hn_pos p
        rcases eq_or_lt_of_le hsum_le with hadd | hlt
        · exact eq_hook_of_add_eq hn_pos hh hw hadd
        · obtain rfl : n = 6 := by omega
          have hp3 : partHeight p = 3 := by omega
          have hw3' : partWidth p = 3 := by omega
          exact Nat.Partition.ext
            ((six_three_three_parts hp3 hw3').trans
              (six_three_three_parts (hh ▸ hp3) (hw ▸ hw3')).symm)

end SetPartIdealsAndFilters

/-! ### Section 5: Formalization notes counterexamples -/

section ErrataCounterexamples

/-- Counterexample set partition `12|3` of `Fin 3` used to witness non-permutation-invariant
ideals outside `P_II_pinv`. -/
def erratumSetPart12 : SetPart (Fin 3) :=
  Finpartition.ofExistsUnique ({{0, 1}, {2}} : Finset (Finset (Fin 3)))
    (by decide)
    (fun a _ => by
      fin_cases a
      · exact ⟨{0, 1}, by decide, fun y hy => by
          rcases Finset.mem_insert.mp hy.1 with rfl | hy1
          · rfl
          · exact absurd (Finset.mem_singleton.mp hy1 ▸ hy.2) (by decide)⟩
      · exact ⟨{0, 1}, by decide, fun y hy => by
          rcases Finset.mem_insert.mp hy.1 with rfl | hy1
          · rfl
          · exact absurd (Finset.mem_singleton.mp hy1 ▸ hy.2) (by decide)⟩
      · exact ⟨{2}, by decide, fun y hy => by
          rcases Finset.mem_insert.mp hy.1 with rfl | hy1
          · exact absurd hy.2 (by decide)
          · exact Finset.mem_singleton.mp hy1⟩)
    (by decide)

private structure FinPartThree where
  val : Fin 5
  deriving DecidableEq

private def finPartThreeEquivFinFive : FinPartThree ≃ Fin 5 where
  toFun := FinPartThree.val
  invFun := FinPartThree.mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

private instance : Fintype FinPartThree :=
  Fintype.ofEquiv (Fin 5) finPartThreeEquivFinFive.symm

private def finPartThreeLE (a b : FinPartThree) : Bool :=
  a.val == 0 || b.val == 4 || a.val == b.val

private instance : LE FinPartThree where
  le a b := finPartThreeLE a b = true

private instance : DecidableRel (· ≤ · : FinPartThree → FinPartThree → Prop) :=
  fun a b => inferInstanceAs (Decidable (finPartThreeLE a b = true))

private instance : PartialOrder FinPartThree where
  le_refl := by decide
  le_trans := by decide
  le_antisymm := by decide

private lemma setPart_part_eq_iff_exists {L : Type*} [Fintype L] [DecidableEq L]
    (ξ : SetPart L) (a b : L) :
    ξ.part a = ξ.part b ↔ ∃ B ∈ ξ.parts, a ∈ B ∧ b ∈ B := by
  constructor
  · intro hab
    exact ⟨ξ.part a, ξ.part_mem.2 (Finset.mem_univ a),
      ξ.mem_part_self.2 (Finset.mem_univ a), hab ▸ ξ.mem_part_self.2 (Finset.mem_univ b)⟩
  · rintro ⟨B, hB, ha, hb⟩
    exact (ξ.part_eq_of_mem hB ha).trans (ξ.part_eq_of_mem hB hb).symm

private lemma setPart_le_iff_part_eq {L : Type*} [Fintype L] [DecidableEq L]
    (υ ξ : SetPart L) :
    υ ≤ ξ ↔ ∀ x y : L, υ.part x = υ.part y → ξ.part x = ξ.part y := by
  constructor
  · intro h x y hxy
    obtain ⟨X, hX, hsub⟩ := h (υ.part_mem.2 (Finset.mem_univ x))
    have hxX : x ∈ X := hsub (υ.mem_part_self.2 (Finset.mem_univ x))
    have hyX : y ∈ X := hsub (hxy ▸ υ.mem_part_self.2 (Finset.mem_univ y))
    exact (ξ.part_eq_of_mem hX hxX).trans (ξ.part_eq_of_mem hX hyX).symm
  · intro h A hA
    obtain ⟨x, hxA⟩ := υ.nonempty_of_mem_parts hA
    have hAx : A = υ.part x := (υ.part_eq_of_mem hA hxA).symm
    refine ⟨ξ.part x, ξ.part_mem.2 (Finset.mem_univ x), fun y hyA => ?_⟩
    have hyx : υ.part y = υ.part x := (υ.part_eq_of_mem hA hyA).trans hAx
    exact (h y x hyx) ▸ ξ.mem_part_self.2 (Finset.mem_univ y)

private lemma setPart_ext_part_eq {L : Type*} [Fintype L] [DecidableEq L]
    {υ ξ : SetPart L} (h : ∀ x y : L, υ.part x = υ.part y ↔ ξ.part x = ξ.part y) :
    υ = ξ :=
  le_antisymm
    ((setPart_le_iff_part_eq υ ξ).mpr fun x y hxy => (h x y).mp hxy)
    ((setPart_le_iff_part_eq ξ υ).mpr fun x y hxy => (h x y).mpr hxy)

private def setPartThreeToFin (ξ : SetPart (Fin 3)) : FinPartThree :=
  let b01 := decide (ξ.part 0 = ξ.part 1)
  let b02 := decide (ξ.part 0 = ξ.part 2)
  let b12 := decide (ξ.part 1 = ξ.part 2)
  if b01 && b02 then ⟨4⟩
  else if b01 then ⟨1⟩
  else if b02 then ⟨2⟩
  else if b12 then ⟨3⟩
  else ⟨0⟩

private def finToSetPartThree (x : FinPartThree) : SetPart (Fin 3) :=
  match x.val.1 with
  | 0 => ⊥
  | 1 => erratumSetPart12
  | 2 => permSetPart (Equiv.swap 1 2) erratumSetPart12
  | 3 => permSetPart (Equiv.swap 0 2) erratumSetPart12
  | _ => ⊤

private def finSetPartParts (x : FinPartThree) : Finset (Finset (Fin 3)) :=
  match x.val with
  | ⟨0, _⟩ => {{0}, {1}, {2}}
  | ⟨1, _⟩ => {{0, 1}, {2}}
  | ⟨2, _⟩ => {{0, 2}, {1}}
  | ⟨3, _⟩ => {{1, 2}, {0}}
  | ⟨4, _⟩ => {{0, 1, 2}}

private lemma parts_finToSetPartThree (x : FinPartThree) :
    (finToSetPartThree x).parts = finSetPartParts x := by
  rcases x with ⟨k⟩
  fin_cases k
  · change (⊥ : SetPart (Fin 3)).parts = {{0}, {1}, {2}}
    rw [Finpartition.parts_bot]
    decide
  · rfl
  · simp only [finToSetPartThree, finSetPartParts, parts_permSetPart]
    decide
  · simp only [finToSetPartThree, finSetPartParts, parts_permSetPart]
    decide
  · change (⊤ : SetPart (Fin 3)).parts = {{0, 1, 2}}
    rw [Finpartition.parts_top (by decide : (Finset.univ : Finset (Fin 3)) ≠ ⊥)]
    decide

private lemma finToSetPartThree_part_eq_iff (x : FinPartThree) (a b : Fin 3) :
    (finToSetPartThree x).part a = (finToSetPartThree x).part b ↔
      ∃ B ∈ finSetPartParts x, a ∈ B ∧ b ∈ B := by
  rw [← parts_finToSetPartThree x]
  exact setPart_part_eq_iff_exists (finToSetPartThree x) a b

private lemma finToSetPartThree_left_inv (ξ : SetPart (Fin 3)) :
    finToSetPartThree (setPartThreeToFin ξ) = ξ := by
  apply setPart_ext_part_eq
  intro a b
  rw [finToSetPartThree_part_eq_iff]
  dsimp only [setPartThreeToFin]
  by_cases h01 : ξ.part 0 = ξ.part 1 <;>
    by_cases h02 : ξ.part 0 = ξ.part 2 <;>
    by_cases h12 : ξ.part 1 = ξ.part 2 <;>
    simp only [h01, h02, h12, decide_true, decide_false, Bool.and_self, Bool.and_true,
      Bool.and_false, ite_true]
  all_goals
    fin_cases a <;> fin_cases b <;>
      simp_all [finSetPartParts] <;>
      tauto

private lemma finToSetPartThree_right_inv (x : FinPartThree) :
    setPartThreeToFin (finToSetPartThree x) = x := by
  have h01 : decide ((finToSetPartThree x).part 0 = (finToSetPartThree x).part 1) =
      decide (∃ B ∈ finSetPartParts x, (0 : Fin 3) ∈ B ∧ (1 : Fin 3) ∈ B) :=
    decide_eq_decide.mpr (finToSetPartThree_part_eq_iff x 0 1)
  have h02 : decide ((finToSetPartThree x).part 0 = (finToSetPartThree x).part 2) =
      decide (∃ B ∈ finSetPartParts x, (0 : Fin 3) ∈ B ∧ (2 : Fin 3) ∈ B) :=
    decide_eq_decide.mpr (finToSetPartThree_part_eq_iff x 0 2)
  have h12 : decide ((finToSetPartThree x).part 1 = (finToSetPartThree x).part 2) =
      decide (∃ B ∈ finSetPartParts x, (1 : Fin 3) ∈ B ∧ (2 : Fin 3) ∈ B) :=
    decide_eq_decide.mpr (finToSetPartThree_part_eq_iff x 1 2)
  dsimp only [setPartThreeToFin]
  rw [h01, h02, h12]
  revert x
  decide

private def setPartThreeOrderIso : SetPart (Fin 3) ≃o FinPartThree where
  toEquiv :=
    { toFun := setPartThreeToFin
      invFun := finToSetPartThree
      left_inv := finToSetPartThree_left_inv
      right_inv := finToSetPartThree_right_inv }
  map_rel_iff' {υ ξ} := by
    change setPartThreeToFin υ ≤ setPartThreeToFin ξ ↔ υ ≤ ξ
    have hmem : ∀ x y : FinPartThree,
        x ≤ y ↔ ∀ a b : Fin 3,
          (∃ B ∈ finSetPartParts x, a ∈ B ∧ b ∈ B) →
          (∃ B ∈ finSetPartParts y, a ∈ B ∧ b ∈ B) := by
      decide
    have hυ : υ = finToSetPartThree (setPartThreeToFin υ) :=
      (finToSetPartThree_left_inv υ).symm
    have hξ : ξ = finToSetPartThree (setPartThreeToFin ξ) :=
      (finToSetPartThree_left_inv ξ).symm
    rw [hmem (setPartThreeToFin υ) (setPartThreeToFin ξ)]
    conv_rhs => rw [hυ, hξ]
    rw [setPart_le_iff_part_eq]
    simp_rw [finToSetPartThree_part_eq_iff]

private def intPartThreeEquivFinThree : IntPart 3 ≃ Fin 3 where
  toFun p := ⟨3 - partHeight p, by
    have h1 := partHeight_pos (by decide : 0 < 3) p
    omega⟩
  invFun i := match i.1 with
    | 0 => ⊥
    | 1 => hookPartition 3 2 (by decide) (by decide)
    | _ => ⊤
  left_inv p := by
    have h1 := partHeight_pos (by decide : 0 < 3) p
    have h2 := partHeight_le_self p
    rcases (by omega : partHeight p = 1 ∨ partHeight p = 2 ∨ partHeight p = 3) with h | h | h
    · simp only [h, (by decide : 3 - 1 = 2)]
      exact eq_of_partHeight_eq_of_partWidth_eq_of_le_six (by decide)
        ((partHeight_top (by decide : 0 < 3)).trans h.symm)
        (by
          obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp (h : p.parts.card = 1)
          have hsum := p.parts_sum
          rw [hx, Multiset.sum_singleton] at hsum
          subst hsum
          rw [partWidth_top 3, partWidth_def, hx]
          decide)
    · simp only [h, (by decide : 3 - 2 = 1)]
      exact eq_of_partHeight_eq_of_partWidth_eq_of_le_six (by decide)
        ((partHeight_hookPartition 3 2 (by decide) (by decide)).trans h.symm)
        (by
          have hle : partWidth p ≤ 2 := by
            have := partHeight_add_partWidth_le (by decide : 0 < 3) p
            omega
          have hge : 2 ≤ partWidth p := by
            have := le_partHeight_mul_partWidth p
            rw [h] at this
            omega
          rw [partWidth_hookPartition]
          omega)
    · simp only [h, Nat.sub_self]
      exact eq_of_partHeight_eq_of_partWidth_eq_of_le_six (by decide)
        ((partHeight_bot 3).trans h.symm)
        (by
          have := partHeight_add_partWidth_le (by decide : 0 < 3) p
          have := partWidth_pos (by decide : 0 < 3) p
          rw [partWidth_bot (by decide)]
          omega)
  right_inv i := by
    fin_cases i
    · ext; simp [partHeight_bot 3]
    · ext; simp [partHeight_hookPartition 3 2 (by decide) (by decide)]
    · ext; simp [partHeight_top (by decide : 0 < 3)]

private def finThreePosetOrderIso : IntPart 3 ≃o Fin 3 where
  toEquiv := intPartThreeEquivFinThree
  map_rel_iff' {p q} := by
    dsimp [intPartThreeEquivFinThree]
    change 3 - partHeight p ≤ 3 - partHeight q ↔ p ≤ q
    have h1 := partHeight_pos (by decide : 0 < 3) p
    have h2 := partHeight_pos (by decide : 0 < 3) q
    have h3 := partHeight_le_self p
    have h4 := partHeight_le_self q
    constructor
    · intro hle
      obtain rfl | hp2 | rfl : p = ⊤ ∨ partHeight p = 2 ∨ p = ⊥ := by
        rcases (by omega : partHeight p = 1 ∨ partHeight p = 2 ∨ partHeight p = 3) with h | h | h
        · exact Or.inl (intPartThreeEquivFinThree.injective
            (Fin.ext (by simp [intPartThreeEquivFinThree, h])))
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (intPartThreeEquivFinThree.injective
            (Fin.ext (by simp [intPartThreeEquivFinThree, h]))))
      · obtain rfl : q = ⊤ := intPartThreeEquivFinThree.injective (Fin.ext (by
          dsimp [intPartThreeEquivFinThree] at hle ⊢
          rw [partHeight_top (by decide : 0 < 3)] at hle ⊢
          omega))
        exact le_rfl
      · rcases (by omega : partHeight q = 1 ∨ partHeight q = 2 ∨ partHeight q = 3) with
          hq | hq | hq
        · obtain rfl : q = ⊤ := intPartThreeEquivFinThree.injective
            (Fin.ext (by simp [intPartThreeEquivFinThree, hq]))
          exact le_top
        · obtain rfl : q = p := intPartThreeEquivFinThree.injective
            (Fin.ext (by simp [intPartThreeEquivFinThree, hp2, hq]))
          exact le_rfl
        · omega
      · exact bot_le
    · intro hpq
      have ha := partHeight_anti hpq
      omega

private def nonemptyLowerSetOrderIso {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q) :
    NonemptyLowerSet P ≃o NonemptyLowerSet Q where
  toFun s :=
    { toLowerSet := ⟨e '' (s : Set P), fun a b hba ⟨x, hx, hxa⟩ =>
        ⟨e.symm b, s.lower (e.map_rel_iff.mp (by simpa [hxa] using hba)) hx, by simp⟩⟩
      nonempty' := s.nonempty.image e }
  invFun s :=
    { toLowerSet := ⟨e.symm '' (s : Set Q), fun a b hba ⟨x, hx, hxa⟩ =>
        ⟨e b, s.lower (e.symm.map_rel_iff.mp (by simpa [hxa] using hba)) hx, by simp⟩⟩
      nonempty' := s.nonempty.image e.symm }
  left_inv s := NonemptyLowerSet.ext_set (by
    change e.symm '' (e '' (s : Set P)) = (s : Set P)
    simp)
  right_inv s := NonemptyLowerSet.ext_set (by
    change e '' (e.symm '' (s : Set Q)) = (s : Set Q)
    simp)
  map_rel_iff' {s t} := by
    change (e '' (s : Set P) ⊆ e '' (t : Set P)) ↔ ((s : Set P) ⊆ (t : Set P))
    exact Set.image_subset_image_iff e.injective

private noncomputable def finThreeLowerSetEquiv : NonemptyLowerSet (Fin 3) ≃ Fin 3 where
  toFun s := by
    classical
    exact if (2 : Fin 3) ∈ s then 2
      else if (1 : Fin 3) ∈ s then 1
      else 0
  invFun := principalLower
  left_inv s := by
    classical
    obtain ⟨x, hx⟩ := s.nonempty
    have h0 : (0 : Fin 3) ∈ s := s.lower (Fin.zero_le x) hx
    apply NonemptyLowerSet.ext_set
    ext y
    dsimp
    split_ifs with h2 h1
    · refine ⟨fun hy => s.lower hy h2, fun _ => by fin_cases y <;> decide⟩
    · refine ⟨fun hy => s.lower hy h1, fun hy => ?_⟩
      fin_cases y
      · decide
      · decide
      · exact absurd hy h2
    · refine ⟨fun hy => s.lower hy h0, fun hy => ?_⟩
      fin_cases y
      · decide
      · exact absurd hy h1
      · exact absurd hy h2
  right_inv i := by
    dsimp
    split_ifs with h2 h1 <;>
      rw [NonemptyLowerSet.mem_principalLower_iff] at * <;>
      fin_cases i <;>
      simp_all [Fin.le_iff_val_le_val]

private def finPartThreeLowerPred (k : Fin 9) (x : FinPartThree) : Bool :=
  x.val.1 == 0 || k.1 == 8 ||
    (x.val.1 == 1 && k.1 % 2 == 1) ||
    (x.val.1 == 2 && (k.1 / 2) % 2 == 1) ||
    (x.val.1 == 3 && (k.1 / 4) % 2 == 1)

private lemma finPartThreeLowerPred_lower (k : Fin 9) {a b : FinPartThree}
    (hba : b ≤ a) (ha : finPartThreeLowerPred k a = true) :
    finPartThreeLowerPred k b = true := by
  rcases a with ⟨a⟩
  rcases b with ⟨b⟩
  change (b.1 == 0 || a.1 == 4 || b.1 == a.1) = true at hba
  simp only [Bool.or_eq_true, beq_iff_eq] at hba
  rcases hba with (h0 | h4) | hab
  · obtain rfl : b = 0 := Fin.ext h0
    simp [finPartThreeLowerPred]
  · obtain rfl : a = 4 := Fin.ext h4
    fin_cases b <;> · revert k ha; decide
  · obtain rfl : b = a := Fin.ext hab
    exact ha

private def finPartThreeLowerSet (k : Fin 9) : NonemptyLowerSet FinPartThree where
  toLowerSet := ⟨{x : FinPartThree | finPartThreeLowerPred k x = true},
    fun _ _ hba ha => finPartThreeLowerPred_lower k hba ha⟩
  nonempty' := ⟨⟨0⟩, by simp [finPartThreeLowerPred]⟩

@[simp]
private lemma mem_finPartThreeLowerSet_iff (k : Fin 9) (x : FinPartThree) :
    x ∈ finPartThreeLowerSet k ↔ finPartThreeLowerPred k x = true := Iff.rfl

private noncomputable def finPartThreeToFin (s : NonemptyLowerSet FinPartThree) : Fin 9 := by
  classical
  exact if (⟨4⟩ : FinPartThree) ∈ s then 8
    else if (⟨3⟩ : FinPartThree) ∈ s then
      if (⟨2⟩ : FinPartThree) ∈ s then (if (⟨1⟩ : FinPartThree) ∈ s then 7 else 6)
      else (if (⟨1⟩ : FinPartThree) ∈ s then 5 else 4)
    else
      if (⟨2⟩ : FinPartThree) ∈ s then (if (⟨1⟩ : FinPartThree) ∈ s then 3 else 2)
      else (if (⟨1⟩ : FinPartThree) ∈ s then 1 else 0)

private noncomputable def finPartThreeLowerSetEquiv : NonemptyLowerSet FinPartThree ≃ Fin 9 where
  toFun := finPartThreeToFin
  invFun := finPartThreeLowerSet
  left_inv s := by
    classical
    obtain ⟨x₀, hx₀⟩ := s.nonempty
    have h0x : (⟨0⟩ : FinPartThree) ≤ x₀ := by change (0 == 0 || _ || _) = true; simp
    have h0 : (⟨0⟩ : FinPartThree) ∈ s := s.lower h0x hx₀
    apply NonemptyLowerSet.ext_set
    ext y
    rcases y with ⟨y⟩
    by_cases h4 : (⟨4⟩ : FinPartThree) ∈ s
    · have h1 : (⟨1⟩ : FinPartThree) ∈ s := s.lower (by decide) h4
      have h2 : (⟨2⟩ : FinPartThree) ∈ s := s.lower (by decide) h4
      have h3 : (⟨3⟩ : FinPartThree) ∈ s := s.lower (by decide) h4
      change finPartThreeLowerPred _ ⟨y⟩ = true ↔ (⟨y⟩ : FinPartThree) ∈ s
      fin_cases y <;> simp [finPartThreeToFin, finPartThreeLowerPred, h4, h0, h1, h2, h3]
    · by_cases h1 : (⟨1⟩ : FinPartThree) ∈ s <;>
        by_cases h2 : (⟨2⟩ : FinPartThree) ∈ s <;>
        by_cases h3 : (⟨3⟩ : FinPartThree) ∈ s <;>
        · change finPartThreeLowerPred _ ⟨y⟩ = true ↔ (⟨y⟩ : FinPartThree) ∈ s
          fin_cases y <;> simp [finPartThreeToFin, finPartThreeLowerPred, h4, h0, h1, h2, h3]
  right_inv k := by
    fin_cases k <;>
      · simp only [finPartThreeToFin, mem_finPartThreeLowerSet_iff, finPartThreeLowerPred]
        norm_num

/-- Counterexample for Erratum 3a (`dualPP.tex` line 1599): on `Fin 3`, `SetPartIdeal (Fin 3)`
has `9` elements whereas `Set.range (embedII (L := Fin 3))` (`P_II_pinv`) has `3` elements
(`= Fintype.card (IntPartIdeal 3)`), and the principal ideal `principalLower erratumSetPart12`
(`12|3`) is not permutation-invariant and lies outside `Set.range (embedII (L := Fin 3))`, with
`embedII (typeII (principalLower erratumSetPart12)) ≠ principalLower erratumSetPart12`. -/
theorem erratum_PII_pinv_fin_three :
    Fintype.card (SetPartIdeal (Fin 3)) = 9 ∧
    Fintype.card (Set.range (embedII (L := Fin 3))) = 3 ∧
    Fintype.card (IntPartIdeal 3) = 3 ∧
    principalLower erratumSetPart12 ∉ Set.range (embedII (L := Fin 3)) ∧
    embedII (typeII (principalLower erratumSetPart12)) ≠ principalLower erratumSetPart12 ∧
    ¬ (∀ (σ : Equiv.Perm (Fin 3)) (ξ : SetPart (Fin 3)),
      ξ ∈ principalLower erratumSetPart12 → permSetPart σ ξ ∈ principalLower erratumSetPart12) := by
  have hcard_set : Fintype.card (SetPartIdeal (Fin 3)) = 9 := by
    have h1 : Fintype.card (SetPartIdeal (Fin 3)) = Fintype.card (NonemptyLowerSet FinPartThree) :=
      Fintype.card_congr (nonemptyLowerSetOrderIso setPartThreeOrderIso).toEquiv
    have h2 : Fintype.card (NonemptyLowerSet FinPartThree) = 9 :=
      (Fintype.card_congr finPartThreeLowerSetEquiv).trans (Fintype.card_fin 9)
    exact h1.trans h2
  have hcard_int : Fintype.card (IntPartIdeal 3) = 3 := by
    have h1 : Fintype.card (IntPartIdeal 3) = Fintype.card (NonemptyLowerSet (Fin 3)) :=
      Fintype.card_congr (nonemptyLowerSetOrderIso finThreePosetOrderIso).toEquiv
    have h2 : Fintype.card (NonemptyLowerSet (Fin 3)) = 3 :=
      (Fintype.card_congr finThreeLowerSetEquiv).trans (Fintype.card_fin 3)
    exact h1.trans h2
  have hcard_range : Fintype.card (Set.range (embedII (L := Fin 3))) = 3 := by
    have heq : Fintype.card (Set.range (embedII (L := Fin 3))) = Fintype.card (IntPartIdeal 3) :=
      Fintype.card_congr (downSetRangeOrderIso (setPartType (L := Fin 3))
        setPartType_surjective_general
        (coarsen_monotone_of_iff (setPartType (L := Fin 3))
          setPartType_le_iff_coarsenRel)).toEquiv.symm
    exact heq.trans hcard_int
  have hnot_perm : ¬ (∀ (σ : Equiv.Perm (Fin 3)) (ξ : SetPart (Fin 3)),
      ξ ∈ principalLower erratumSetPart12 →
        permSetPart σ ξ ∈ principalLower erratumSetPart12) := by
    intro hperm
    have hmem := hperm (Equiv.swap 1 2) erratumSetPart12
      (NonemptyLowerSet.mem_principalLower_iff.mpr le_rfl)
    change permSetPart (Equiv.swap 1 2) erratumSetPart12 ≤ erratumSetPart12 at hmem
    have h01 : ({0, 1} : Finset (Fin 3)) ∈ erratumSetPart12.parts := by
      change ({0, 1} : Finset (Fin 3)) ∈ ({{0, 1}, {2}} : Finset (Finset (Fin 3)))
      simp
    obtain ⟨B, hB, hsub⟩ := hmem (Finset.mem_map_of_mem _ h01)
    change ({0, 1} : Finset (Fin 3)).map (Equiv.swap (1 : Fin 3) 2).toEmbedding ⊆ B at hsub
    have h02 : ({0, 1} : Finset (Fin 3)).map (Equiv.swap (1 : Fin 3) 2).toEmbedding =
        ({0, 2} : Finset (Fin 3)) := by decide
    rw [h02] at hsub
    have hB' : B ∈ ({{0, 1}, {2}} : Finset (Finset (Fin 3))) := hB
    rcases Finset.mem_insert.mp hB' with rfl | hB''
    · exact absurd hsub (by decide)
    · rw [Finset.mem_singleton.mp hB''] at hsub
      exact absurd hsub (by decide)
  have hnot_mem : principalLower erratumSetPart12 ∉ Set.range (embedII (L := Fin 3)) := by
    rw [mem_range_embedII_iff_permInvariant]
    exact hnot_perm
  have hne_fix : embedII (typeII (principalLower erratumSetPart12)) ≠
      principalLower erratumSetPart12 := by
    intro heq
    exact hnot_mem ((mem_range_embedII_iff (principalLower erratumSetPart12)).mpr heq)
  exact ⟨hcard_set, hcard_range, hcard_int, hnot_mem, hne_fix, hnot_perm⟩

/-- Counterexample for Formalization Note 3 (`dualPP.tex` line 1692, Eq. (39b)): at
`n = 3, l = 1, k = 2`, we have `1 ≤ 2` and `kProdNonemptyIntIdeal 3 1 ≤ kProdNonemptyIntIdeal 3 2`,
yet `¬ (kPartNonemptyIntIdeal 3 1 ≤ kProdNonemptyIntIdeal 3 2)` because `(⊤ : IntPart 3) = {3}`
has height `1 ≥ 1` and width `3 > 2`. -/
theorem erratum_eq_xiprodpch_typo :
    1 ≤ 2 ∧
    ¬ (kPartNonemptyIntIdeal 3 1 ≤ kProdNonemptyIntIdeal 3 2) ∧
    kProdNonemptyIntIdeal 3 1 ≤ kProdNonemptyIntIdeal 3 2 := by
  refine ⟨by decide, fun hle => ?_,
    (kProdNonemptyIntIdeal_le_iff (by decide) (by decide) (by decide) (by decide)).mpr (by decide)⟩
  have htop_mem : (⊤ : IntPart 3) ∈ kPartNonemptyIntIdeal 3 1 := by
    rw [mem_kPartNonemptyIntIdeal_iff (by decide), partHeight_top (by decide)]
  have htop_prod : (⊤ : IntPart 3) ∈ kProdNonemptyIntIdeal 3 2 := hle htop_mem
  rw [mem_kProdNonemptyIntIdeal_iff (by decide), partWidth_top 3] at htop_prod
  omega

/-- Counterexample for Formalization Note 4 (`dualPP.tex` line 1855, Eq. (45d)): at
`n = 3, k = 1`, `kPartIntFilter 3 1 ≠ kProdIntFilter 3 1` because `kPartNonemptyIntIdeal 3 1 = ⊤`
whereas `kProdNonemptyIntIdeal 3 1 = ⊥`. -/
theorem erratum_eq_Ckprodsep_filter_typo :
    kPartIntFilter 3 1 ≠ kProdIntFilter 3 1 := by
  intro heq
  have hmem : kProdNonemptyIntIdeal 3 1 ∈ kProdIntFilter 3 1 :=
    NonemptyUpperSet.mem_principalUpper_iff.mpr le_rfl
  rw [← heq] at hmem
  have hle : kPartNonemptyIntIdeal 3 1 ≤ kProdNonemptyIntIdeal 3 1 :=
    NonemptyUpperSet.mem_principalUpper_iff.mp hmem
  have htop_mem : (⊤ : IntPart 3) ∈ kPartNonemptyIntIdeal 3 1 := by
    rw [mem_kPartNonemptyIntIdeal_iff (by decide), partHeight_top (by decide)]
  have htop_prod : (⊤ : IntPart 3) ∈ kProdNonemptyIntIdeal 3 1 := hle htop_mem
  rw [mem_kProdNonemptyIntIdeal_iff (by decide), partWidth_top 3] at htop_prod
  omega

end ErrataCounterexamples

end Papers.arxiv_1906_10798

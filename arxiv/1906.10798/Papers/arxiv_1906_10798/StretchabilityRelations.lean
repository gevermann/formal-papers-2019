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
public import Papers.arxiv_1906_10798.CorrelationMeasuresI
public import Papers.arxiv_1906_10798.CorrelationMeasuresII
public import Papers.arxiv_1906_10798.KPartitionability
public import Papers.arxiv_1906_10798.KProducibility
public import Papers.arxiv_1906_10798.KStretchability
public import Papers.arxiv_1906_10798.LevelIStates
public import Papers.arxiv_1906_10798.PartitionHierarchy
public import Papers.arxiv_1906_10798.PosetCoarsening
public import Papers.arxiv_1906_10798.QuantumChannels
public import Papers.arxiv_1906_10798.SetPartitionIdeals
public import Papers.arxiv_1906_10798.YoungStretchability

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Relations Between `k`-Partitionability, `k`-Producibility, and `k`-Stretchability

This module formalizes Section 5.4 of Szilárd Szalay,
*"k-stretchability of entanglement, and the duality of k-separability and k-producibility"*
(*Quantum* 3, 204 (2019); `arXiv:1906.10798`), together with concrete multi-qubit
(`Fin 3 → Fin 2`, `Fin 4 → Fin 2`) intended-domain and formalization-notes witnesses:

1. **State-space inclusions (Eq. (60))**: all twelve inclusions across
   `KPart*StateSet`, `KProd*StateSet`, and `KStr*StateSet` (both uncorrelated and separable,
   including both the unrounded square-root and outer-ceiling forms of `(56e)`).
2. **Correlation & entanglement bounds (Eq. (61))**: all twelve measure
   inequalities Eq. (61a)–Eq. (61l) across `kPartCorrelation`,
   `kProdCorrelation`, `kStrCorrelation`, `kPartEntanglement`, `kProdEntanglement`, and
   `kStrEntanglement`.
3. **Multi-qubit intended-domain witnesses**: explicit genuine multipartite qubit density matrices
   on `Fin 3 → Fin 2` and `Fin 4 → Fin 2` (`GHZ₃`, `Bell₁₂ ⊗ |0⟩₃`, `Bell₁₂ ⊗ Bell₃₄`,
   `GHZ₃ ⊗ |0⟩₄`) demonstrating strict `kPart`/`kProd`/`kStr` classification, non-vanishing
   correlations, and stretchability discrimination between equal-rank and unequal-rank products.
4. **State-space errata witnesses**: qubit witnesses demonstrating that (i) unguarded chain
   equivalences fail at the gap rank `k = 0` (`n = 2`), and (ii) unrounded half-integer bounds in
   Eq. (60)–Eq. (61) fail on `Fin 3 → Fin 2`.

## Main declarations

- `kPartUncorrStateSet_subset_kProdUncorrStateSet`,
  `kPartUncorrStateSet_subset_kStrUncorrStateSet`, `kProdUncorrStateSet_subset_kPartUncorrStateSet`,
  `kProdUncorrStateSet_subset_kStrUncorrStateSet`,
  `kStrUncorrStateSet_subset_kPartUncorrStateSet_sqrt`,
  `kStrUncorrStateSet_subset_kPartUncorrStateSet`,
  `kStrUncorrStateSet_subset_kProdUncorrStateSet`, plus the six `SepStateSet` counterparts:
  all 12 state-space inclusions Eq. (60).
- `kProdCorrelation_le_kPartCorrelation`, `kStrCorrelation_le_kPartCorrelation`,
  `kPartCorrelation_le_kProdCorrelation`, `kStrCorrelation_le_kProdCorrelation`,
  `kPartCorrelation_le_kStrCorrelation_sqrt`, `kPartCorrelation_le_kStrCorrelation`,
  `kProdCorrelation_le_kStrCorrelation`, plus the six `Entanglement` counterparts:
  all 12 measure inequalities Eq. (61).
- `finThreeGHZ_witness`, `finThreeBellProd_witness`, `finFourStretchability_witness`: genuine
  3-qubit and 4-qubit state-space witnesses.
- `erratum_twoQubit_gapRank_state_iff`, `erratum_threeQubit_halfInteger_state_bound`:
  state-space errata counterexamples.

## Source correspondence

- `dualPP.tex` (*Quantum* 3, 204 (2019), accepted 2019-11-05; `arXiv:1906.10798`): Section 5.4
  (Eq. (60), Eq. (61)).

## Formalization notes

- In `dualPP.tex` (*Quantum* 3, 204 (2019), accepted 2019-11-05; `arXiv:1906.10798`),
  Sections 5.3–5.4:
  1. Unguarded Eq. (53), Eq. (55a), and Eq. (55b)
     fail at gap rank `0` for `n = 2` (`erratum_twoQubit_gapRank_state_iff`).
  2. Unrounded half-integer indices `(n + 1 + k)/2` and `(⌈√(k² + 4n)⌉ - k)/2` in
     Eqs. (60e)–(60f)/(60k)–(60l) and (61e)–(61f)/(61k)–(61l)
     can be strict half-integers (`5/2` at `n = 3, k = 1`), with `1`-stretchable 3-qubit states
     belonging to `2`-prod but not `1`-prod (`erratum_threeQubit_halfInteger_state_bound`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_1906_10798

open Filter Matrix Topology
open scoped BigOperators ComplexOrder CStarAlgebra Kronecker MatrixOrder Matrix.Norms.L2Operator
open scoped Papers.arxiv_1906_10798

section StretchabilityRelations

/-! ### State-Space Inclusions (Eq. (60)) -/

/-- Eq. (60a) uncorrelated:
`\mathcal{D}_{k\text{-part unc}} \subseteq \mathcal{D}_{(n+1-k)\text{-prod unc}}`. -/
theorem kPartUncorrStateSet_subset_kProdUncorrStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (hn : 0 < Fintype.card L) (k : ℕ) :
    KPartUncorrStateSet α k ⊆ KProdUncorrStateSet α (Fintype.card L + 1 - k) :=
  xiIdealUncorrStateSet_mono α (kPartSetIdeal_le_kProdSetIdeal hn k)

/-- Eq. (60b) uncorrelated:
`\mathcal{D}_{k\text{-part unc}} \subseteq \mathcal{D}_{(n+1-2k)\text{-str unc}}`. -/
theorem kPartUncorrStateSet_subset_kStrUncorrStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (hn : 0 < Fintype.card L) (k : ℕ) :
    KPartUncorrStateSet α k ⊆ KStrUncorrStateSet α ((Fintype.card L : ℤ) + 1 - 2 * k) :=
  xiIdealUncorrStateSet_mono α (kPartSetIdeal_le_kStrSetIdeal hn k)

/-- Eq. (60c) uncorrelated:
`\mathcal{D}_{k\text{-prod unc}} \subseteq \mathcal{D}_{\lceil n/k \rceil\text{-part unc}}`. -/
theorem kProdUncorrStateSet_subset_kPartUncorrStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (hn : 0 < Fintype.card L) {k : ℕ} (hk : 1 ≤ k) :
    KProdUncorrStateSet α k ⊆ KPartUncorrStateSet α (Nat.ceil ((Fintype.card L : ℝ) / k)) :=
  xiIdealUncorrStateSet_mono α (kProdSetIdeal_le_kPartSetIdeal hn hk)

/-- Eq. (60d) uncorrelated:
`\mathcal{D}_{k\text{-prod unc}} \subseteq \mathcal{D}_{(k - \lceil n/k \rceil)\text{-str unc}}`.
-/
theorem kProdUncorrStateSet_subset_kStrUncorrStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (hn : 0 < Fintype.card L) {k : ℕ} (hk : 1 ≤ k) :
    KProdUncorrStateSet α k ⊆
      KStrUncorrStateSet α ((k : ℤ) - Nat.ceil ((Fintype.card L : ℝ) / k)) :=
  xiIdealUncorrStateSet_mono α (kProdSetIdeal_le_kStrSetIdeal hn hk)

/-- Eq. (60e) uncorrelated (unrounded square root):
`\mathcal{D}_{k\text{-str unc}} \subseteq
\mathcal{D}_{\lceil(\sqrt{k^2 + 4n} - k)/2\rceil\text{-part unc}}`. -/
theorem kStrUncorrStateSet_subset_kPartUncorrStateSet_sqrt {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (hn : 0 < Fintype.card L) (k : ℤ) :
    KStrUncorrStateSet α k ⊆
      KPartUncorrStateSet α
        (Int.toNat ⌈(Real.sqrt ((k : ℝ) ^ 2 + 4 * Fintype.card L) - k) / 2⌉) :=
  xiIdealUncorrStateSet_mono α (kStrSetIdeal_le_kPartSetIdeal_sqrt hn k)

/-- Eq. (60e) uncorrelated (outer ceiling):
`\mathcal{D}_{k\text{-str unc}} \subseteq
\mathcal{D}_{\lceil(\lceil\sqrt{k^2 + 4n}\rceil - k)/2\rceil\text{-part unc}}`. -/
theorem kStrUncorrStateSet_subset_kPartUncorrStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (hn : 0 < Fintype.card L) (k : ℤ) :
    KStrUncorrStateSet α k ⊆
      KPartUncorrStateSet α
        (Int.toNat ⌈((⌈Real.sqrt ((k : ℝ) ^ 2 + 4 * Fintype.card L)⌉ : ℝ) - k) / 2⌉) :=
  xiIdealUncorrStateSet_mono α (kStrSetIdeal_le_kPartSetIdeal hn k)

/-- Eq. (60f) uncorrelated:
`\mathcal{D}_{k\text{-str unc}} \subseteq
\mathcal{D}_{\lfloor(n + 1 + k)/2\rfloor\text{-prod unc}}`. -/
theorem kStrUncorrStateSet_subset_kProdUncorrStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (hn : 0 < Fintype.card L) (k : ℤ) :
    KStrUncorrStateSet α k ⊆
      KProdUncorrStateSet α (Int.toNat ⌊((Fintype.card L : ℝ) + 1 + k) / 2⌋) :=
  xiIdealUncorrStateSet_mono α (kStrSetIdeal_le_kProdSetIdeal hn k)

/-- Eq. (60g) separable:
`\mathcal{D}_{k\text{-part sep}} \subseteq \mathcal{D}_{(n+1-k)\text{-prod sep}}`. -/
theorem kPartSepStateSet_subset_kProdSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (hn : 0 < Fintype.card L) (k : ℕ) :
    KPartSepStateSet α k ⊆ KProdSepStateSet α (Fintype.card L + 1 - k) :=
  xiIdealSepStateSet_mono α (kPartSetIdeal_le_kProdSetIdeal hn k)

/-- Eq. (60h) separable:
`\mathcal{D}_{k\text{-part sep}} \subseteq \mathcal{D}_{(n+1-2k)\text{-str sep}}`. -/
theorem kPartSepStateSet_subset_kStrSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (hn : 0 < Fintype.card L) (k : ℕ) :
    KPartSepStateSet α k ⊆ KStrSepStateSet α ((Fintype.card L : ℤ) + 1 - 2 * k) :=
  xiIdealSepStateSet_mono α (kPartSetIdeal_le_kStrSetIdeal hn k)

/-- Eq. (60i) separable:
`\mathcal{D}_{k\text{-prod sep}} \subseteq \mathcal{D}_{\lceil n/k \rceil\text{-part sep}}`. -/
theorem kProdSepStateSet_subset_kPartSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (hn : 0 < Fintype.card L) {k : ℕ} (hk : 1 ≤ k) :
    KProdSepStateSet α k ⊆ KPartSepStateSet α (Nat.ceil ((Fintype.card L : ℝ) / k)) :=
  xiIdealSepStateSet_mono α (kProdSetIdeal_le_kPartSetIdeal hn hk)

/-- Eq. (60j) separable:
`\mathcal{D}_{k\text{-prod sep}} \subseteq \mathcal{D}_{(k - \lceil n/k \rceil)\text{-str sep}}`.
-/
theorem kProdSepStateSet_subset_kStrSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (hn : 0 < Fintype.card L) {k : ℕ} (hk : 1 ≤ k) :
    KProdSepStateSet α k ⊆
      KStrSepStateSet α ((k : ℤ) - Nat.ceil ((Fintype.card L : ℝ) / k)) :=
  xiIdealSepStateSet_mono α (kProdSetIdeal_le_kStrSetIdeal hn hk)

/-- Eq. (60k) separable (unrounded square root):
`\mathcal{D}_{k\text{-str sep}} \subseteq
\mathcal{D}_{\lceil(\sqrt{k^2 + 4n} - k)/2\rceil\text{-part sep}}`. -/
theorem kStrSepStateSet_subset_kPartSepStateSet_sqrt {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (hn : 0 < Fintype.card L) (k : ℤ) :
    KStrSepStateSet α k ⊆
      KPartSepStateSet α
        (Int.toNat ⌈(Real.sqrt ((k : ℝ) ^ 2 + 4 * Fintype.card L) - k) / 2⌉) :=
  xiIdealSepStateSet_mono α (kStrSetIdeal_le_kPartSetIdeal_sqrt hn k)

/-- Eq. (60k) separable (outer ceiling):
`\mathcal{D}_{k\text{-str sep}} \subseteq
\mathcal{D}_{\lceil(\lceil\sqrt{k^2 + 4n}\rceil - k)/2\rceil\text{-part sep}}`. -/
theorem kStrSepStateSet_subset_kPartSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (hn : 0 < Fintype.card L) (k : ℤ) :
    KStrSepStateSet α k ⊆
      KPartSepStateSet α
        (Int.toNat ⌈((⌈Real.sqrt ((k : ℝ) ^ 2 + 4 * Fintype.card L)⌉ : ℝ) - k) / 2⌉) :=
  xiIdealSepStateSet_mono α (kStrSetIdeal_le_kPartSetIdeal hn k)

/-- Eq. (60l) separable:
`\mathcal{D}_{k\text{-str sep}} \subseteq
\mathcal{D}_{\lfloor(n + 1 + k)/2\rfloor\text{-prod sep}}`. -/
theorem kStrSepStateSet_subset_kProdSepStateSet {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] (hn : 0 < Fintype.card L) (k : ℤ) :
    KStrSepStateSet α k ⊆
      KProdSepStateSet α (Int.toNat ⌊((Fintype.card L : ℝ) + 1 + k) / 2⌋) :=
  xiIdealSepStateSet_mono α (kStrSetIdeal_le_kProdSetIdeal hn k)

/-! ### Measure Inequalities (Eq. (61)) -/

/-- Eq. (61a): `C_{(n+1-k)\text{-prod}}(\rho) \le C_{k\text{-part}}(\rho)`. -/
theorem kProdCorrelation_le_kPartCorrelation {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (hn : 0 < Fintype.card L) (k : ℕ) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    kProdCorrelation α (Fintype.card L + 1 - k) ρ ≤ kPartCorrelation α k ρ :=
  xiIdealCorrelation_anti α (kPartSetIdeal_le_kProdSetIdeal hn k) hρ

/-- Eq. (61b): `C_{(n+1-2k)\text{-str}}(\rho) \le C_{k\text{-part}}(\rho)`. -/
theorem kStrCorrelation_le_kPartCorrelation {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (hn : 0 < Fintype.card L) (k : ℕ) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    kStrCorrelation α ((Fintype.card L : ℤ) + 1 - 2 * k) ρ ≤ kPartCorrelation α k ρ :=
  xiIdealCorrelation_anti α (kPartSetIdeal_le_kStrSetIdeal hn k) hρ

/-- Eq. (61c): `C_{\lceil n/k\rceil\text{-part}}(\rho) \le C_{k\text{-prod}}(\rho)`.
-/
theorem kPartCorrelation_le_kProdCorrelation {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (hn : 0 < Fintype.card L) {k : ℕ} (hk : 1 ≤ k) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    kPartCorrelation α (Nat.ceil ((Fintype.card L : ℝ) / k)) ρ ≤ kProdCorrelation α k ρ :=
  xiIdealCorrelation_anti α (kProdSetIdeal_le_kPartSetIdeal hn hk) hρ

/-- Eq. (61d):
`C_{(k - \lceil n/k\rceil)\text{-str}}(\rho) \le C_{k\text{-prod}}(\rho)`. -/
theorem kStrCorrelation_le_kProdCorrelation {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (hn : 0 < Fintype.card L) {k : ℕ} (hk : 1 ≤ k) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    kStrCorrelation α ((k : ℤ) - Nat.ceil ((Fintype.card L : ℝ) / k)) ρ ≤
      kProdCorrelation α k ρ :=
  xiIdealCorrelation_anti α (kProdSetIdeal_le_kStrSetIdeal hn hk) hρ

/-- Eq. (61e) (unrounded square root):
`C_{\lceil(\sqrt{k^2 + 4n} - k)/2\rceil\text{-part}}(\rho) \le C_{k\text{-str}}(\rho)`. -/
theorem kPartCorrelation_le_kStrCorrelation_sqrt {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (hn : 0 < Fintype.card L) (k : ℤ) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    kPartCorrelation α
        (Int.toNat ⌈(Real.sqrt ((k : ℝ) ^ 2 + 4 * Fintype.card L) - k) / 2⌉) ρ ≤
      kStrCorrelation α k ρ :=
  xiIdealCorrelation_anti α (kStrSetIdeal_le_kPartSetIdeal_sqrt hn k) hρ

/-- Eq. (61e) (outer ceiling):
`C_{\lceil(\lceil\sqrt{k^2 + 4n}\rceil - k)/2\rceil\text{-part}}(\rho) \le
C_{k\text{-str}}(\rho)`. -/
theorem kPartCorrelation_le_kStrCorrelation {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (hn : 0 < Fintype.card L) (k : ℤ) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    kPartCorrelation α
        (Int.toNat ⌈((⌈Real.sqrt ((k : ℝ) ^ 2 + 4 * Fintype.card L)⌉ : ℝ) - k) / 2⌉) ρ ≤
      kStrCorrelation α k ρ :=
  xiIdealCorrelation_anti α (kStrSetIdeal_le_kPartSetIdeal hn k) hρ

/-- Eq. (61f):
`C_{\lfloor(n + 1 + k)/2\rfloor\text{-prod}}(\rho) \le C_{k\text{-str}}(\rho)`. -/
theorem kProdCorrelation_le_kStrCorrelation {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (hn : 0 < Fintype.card L) (k : ℤ) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    kProdCorrelation α (Int.toNat ⌊((Fintype.card L : ℝ) + 1 + k) / 2⌋) ρ ≤
      kStrCorrelation α k ρ :=
  xiIdealCorrelation_anti α (kStrSetIdeal_le_kProdSetIdeal hn k) hρ

/-- Eq. (61g): `E_{(n+1-k)\text{-prod}}(\rho) \le E_{k\text{-part}}(\rho)`. -/
theorem kProdEntanglement_le_kPartEntanglement {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (hn : 0 < Fintype.card L) (k : ℕ) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    kProdEntanglement α (Fintype.card L + 1 - k) ρ ≤ kPartEntanglement α k ρ :=
  xiIdealEntanglement_anti α (kPartSetIdeal_le_kProdSetIdeal hn k) hρ

/-- Eq. (61h): `E_{(n+1-2k)\text{-str}}(\rho) \le E_{k\text{-part}}(\rho)`. -/
theorem kStrEntanglement_le_kPartEntanglement {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (hn : 0 < Fintype.card L) (k : ℕ) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    kStrEntanglement α ((Fintype.card L : ℤ) + 1 - 2 * k) ρ ≤ kPartEntanglement α k ρ :=
  xiIdealEntanglement_anti α (kPartSetIdeal_le_kStrSetIdeal hn k) hρ

/-- Eq. (61i): `E_{\lceil n/k\rceil\text{-part}}(\rho) \le E_{k\text{-prod}}(\rho)`.
-/
theorem kPartEntanglement_le_kProdEntanglement {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (hn : 0 < Fintype.card L) {k : ℕ} (hk : 1 ≤ k) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    kPartEntanglement α (Nat.ceil ((Fintype.card L : ℝ) / k)) ρ ≤ kProdEntanglement α k ρ :=
  xiIdealEntanglement_anti α (kProdSetIdeal_le_kPartSetIdeal hn hk) hρ

/-- Eq. (61j):
`E_{(k - \lceil n/k\rceil)\text{-str}}(\rho) \le E_{k\text{-prod}}(\rho)`. -/
theorem kStrEntanglement_le_kProdEntanglement {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (hn : 0 < Fintype.card L) {k : ℕ} (hk : 1 ≤ k) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    kStrEntanglement α ((k : ℤ) - Nat.ceil ((Fintype.card L : ℝ) / k)) ρ ≤
      kProdEntanglement α k ρ :=
  xiIdealEntanglement_anti α (kProdSetIdeal_le_kStrSetIdeal hn hk) hρ

/-- Eq. (61k) (unrounded square root):
`E_{\lceil(\sqrt{k^2 + 4n} - k)/2\rceil\text{-part}}(\rho) \le E_{k\text{-str}}(\rho)`. -/
theorem kPartEntanglement_le_kStrEntanglement_sqrt {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (hn : 0 < Fintype.card L) (k : ℤ) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    kPartEntanglement α
        (Int.toNat ⌈(Real.sqrt ((k : ℝ) ^ 2 + 4 * Fintype.card L) - k) / 2⌉) ρ ≤
      kStrEntanglement α k ρ :=
  xiIdealEntanglement_anti α (kStrSetIdeal_le_kPartSetIdeal_sqrt hn k) hρ

/-- Eq. (61k) (outer ceiling):
`E_{\lceil(\lceil\sqrt{k^2 + 4n}\rceil - k)/2\rceil\text{-part}}(\rho) \le
E_{k\text{-str}}(\rho)`. -/
theorem kPartEntanglement_le_kStrEntanglement {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (hn : 0 < Fintype.card L) (k : ℤ) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    kPartEntanglement α
        (Int.toNat ⌈((⌈Real.sqrt ((k : ℝ) ^ 2 + 4 * Fintype.card L)⌉ : ℝ) - k) / 2⌉) ρ ≤
      kStrEntanglement α k ρ :=
  xiIdealEntanglement_anti α (kStrSetIdeal_le_kPartSetIdeal hn k) hρ

/-- Eq. (61l):
`E_{\lfloor(n + 1 + k)/2\rfloor\text{-prod}}(\rho) \le E_{k\text{-str}}(\rho)`. -/
theorem kProdEntanglement_le_kStrEntanglement {L : Type*} [Fintype L] [DecidableEq L]
    (α : L → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    (hn : 0 < Fintype.card L) (k : ℤ) {ρ : H_L α} (hρ : ρ.IsDensityMatrix) :
    kProdEntanglement α (Int.toNat ⌊((Fintype.card L : ℝ) + 1 + k) / 2⌋) ρ ≤
      kStrEntanglement α k ρ :=
  xiIdealEntanglement_anti α (kStrSetIdeal_le_kProdSetIdeal hn k) hρ

/-! ### Multi-Qubit Intended-Domain Witnesses & State-Space Errata Counterexamples -/

private lemma qubitZero_ne_one {n : ℕ} (_i : Fin n) : (0 : Fin 2) ≠ (1 : Fin 2) := by
  decide

private lemma setPartHeight_le_of_mem_kPart {L : Type*} [Fintype L] [DecidableEq L]
    {α : L → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {a₀ a₁ : ∀ i : L, α i} (ha : ∀ i, a₀ i ≠ a₁ i) {υ : SetPart L}
    {k : ℕ} (hk : k ≤ Fintype.card L)
    (hmem : blockGHZProductState α a₀ a₁ υ ∈ KPartSepStateSet α k) :
    k ≤ υ.parts.card := by
  obtain ⟨hπ_pure, _⟩ := isPureState_and_mem_blockGHZProductState α ha υ
  rw [kPartSepStateSet_eq_xiIdeal, xiIdealSepStateSet_def,
    isPureState_mem_convexHull_iff (xiIdealUncorrStateSet_subset_fullStateSpace α _) hπ_pure,
    mem_xiIdealUncorrStateSet_iff] at hmem
  obtain ⟨ξ, hξ, hπ_ξ⟩ := hmem
  have hle : υ ≤ ξ := le_of_blockGHZProductState_mem_xiUncorrStateSet α ha hπ_ξ
  have hh_ξ : k ≤ ξ.parts.card := by
    rw [mem_kPartSetIdeal_iff hk, setPartHeight_eq_card_parts] at hξ
    exact hξ
  exact hh_ξ.trans (Finpartition.card_mono hle)

private lemma setPartWidth_le_of_mem_kProd {L : Type*} [Fintype L] [DecidableEq L]
    {α : L → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {a₀ a₁ : ∀ i : L, α i} (ha : ∀ i, a₀ i ≠ a₁ i) {υ : SetPart L}
    {k : ℕ} (hk : 1 ≤ k)
    (hmem : blockGHZProductState α a₀ a₁ υ ∈ KProdSepStateSet α k) :
    setPartWidth υ ≤ k := by
  obtain ⟨hπ_pure, _⟩ := isPureState_and_mem_blockGHZProductState α ha υ
  rw [kProdSepStateSet_eq_xiIdeal, xiIdealSepStateSet_def,
    isPureState_mem_convexHull_iff (xiIdealUncorrStateSet_subset_fullStateSpace α _) hπ_pure,
    mem_xiIdealUncorrStateSet_iff] at hmem
  obtain ⟨ξ, hξ, hπ_ξ⟩ := hmem
  have hle : υ ≤ ξ := le_of_blockGHZProductState_mem_xiUncorrStateSet α ha hπ_ξ
  have hw_ξ : setPartWidth ξ ≤ k := (mem_kProdSetIdeal_iff hk).mp hξ
  exact (setPartWidth_mono hle).trans hw_ξ

private lemma setPartRank_le_of_mem_kStr {L : Type*} [Fintype L] [DecidableEq L]
    {α : L → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {a₀ a₁ : ∀ i : L, α i} (ha : ∀ i, a₀ i ≠ a₁ i) {υ : SetPart L}
    (hn : 0 < Fintype.card L) {k : ℤ} (hk : -(Fintype.card L - 1 : ℤ) ≤ k)
    (hmem : blockGHZProductState α a₀ a₁ υ ∈ KStrSepStateSet α k) :
    setPartRank υ ≤ k := by
  obtain ⟨hπ_pure, _⟩ := isPureState_and_mem_blockGHZProductState α ha υ
  rw [kStrSepStateSet_eq_xiIdeal, xiIdealSepStateSet_def,
    isPureState_mem_convexHull_iff (xiIdealUncorrStateSet_subset_fullStateSpace α _) hπ_pure,
    mem_xiIdealUncorrStateSet_iff] at hmem
  obtain ⟨ξ, hξ, hπ_ξ⟩ := hmem
  have hle : υ ≤ ξ := le_of_blockGHZProductState_mem_xiUncorrStateSet α ha hπ_ξ
  have hr_ξ : setPartRank ξ ≤ k := (mem_kStrSetIdeal_iff hn hk).mp hξ
  exact (setPartRank_mono hle).trans hr_ξ

private lemma erratumSetPart12_card : erratumSetPart12.parts.card = 2 := by
  have heq : erratumSetPart12.parts = ({{0, 1}, {2}} : Finset (Finset (Fin 3))) := rfl
  rw [heq]
  decide

private lemma erratumSetPart12_width : setPartWidth erratumSetPart12 = 2 := by
  have heq : erratumSetPart12.parts = ({{0, 1}, {2}} : Finset (Finset (Fin 3))) := rfl
  refine le_antisymm (setPartWidth_le fun X hX => ?_) ?_
  · rw [heq] at hX
    rcases Finset.mem_insert.mp hX with rfl | hX'
    · decide
    · rw [Finset.mem_singleton.mp hX']; decide
  · have hmem : ({0, 1} : Finset (Fin 3)) ∈ erratumSetPart12.parts := by
      rw [heq]; exact Finset.mem_insert_self _ _
    exact (by decide : 2 = ({0, 1} : Finset (Fin 3)).card) ▸ le_setPartWidth hmem

private lemma erratumSetPart12_rank : setPartRank erratumSetPart12 = 0 := by
  rw [setPartRank_eq_sub, setPartHeight_eq_card_parts, erratumSetPart12_card,
    erratumSetPart12_width]
  omega

private def finFourPart22 : SetPart (Fin 4) :=
  Finpartition.ofExistsUnique ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))) (by decide)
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
      · exact ⟨{2, 3}, by decide, fun y hy => by
          rcases Finset.mem_insert.mp hy.1 with rfl | hy1
          · exact absurd hy.2 (by decide)
          · exact Finset.mem_singleton.mp hy1⟩
      · exact ⟨{2, 3}, by decide, fun y hy => by
          rcases Finset.mem_insert.mp hy.1 with rfl | hy1
          · exact absurd hy.2 (by decide)
          · exact Finset.mem_singleton.mp hy1⟩)
    (by decide)

private def finFourPart31 : SetPart (Fin 4) :=
  Finpartition.ofExistsUnique ({{0, 1, 2}, {3}} : Finset (Finset (Fin 4))) (by decide)
    (fun a _ => by
      fin_cases a
      · exact ⟨{0, 1, 2}, by decide, fun y hy => by
          rcases Finset.mem_insert.mp hy.1 with rfl | hy1
          · rfl
          · exact absurd (Finset.mem_singleton.mp hy1 ▸ hy.2) (by decide)⟩
      · exact ⟨{0, 1, 2}, by decide, fun y hy => by
          rcases Finset.mem_insert.mp hy.1 with rfl | hy1
          · rfl
          · exact absurd (Finset.mem_singleton.mp hy1 ▸ hy.2) (by decide)⟩
      · exact ⟨{0, 1, 2}, by decide, fun y hy => by
          rcases Finset.mem_insert.mp hy.1 with rfl | hy1
          · rfl
          · exact absurd (Finset.mem_singleton.mp hy1 ▸ hy.2) (by decide)⟩
      · exact ⟨{3}, by decide, fun y hy => by
          rcases Finset.mem_insert.mp hy.1 with rfl | hy1
          · exact absurd hy.2 (by decide)
          · exact Finset.mem_singleton.mp hy1⟩)
    (by decide)

private lemma finFourPart22_card : finFourPart22.parts.card = 2 := by
  have heq : finFourPart22.parts = ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))) := rfl
  rw [heq]; decide

private lemma finFourPart31_card : finFourPart31.parts.card = 2 := by
  have heq : finFourPart31.parts = ({{0, 1, 2}, {3}} : Finset (Finset (Fin 4))) := rfl
  rw [heq]; decide

private lemma finFourPart22_width : setPartWidth finFourPart22 = 2 := by
  have heq : finFourPart22.parts = ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))) := rfl
  refine le_antisymm (setPartWidth_le fun X hX => ?_) ?_
  · rw [heq] at hX
    rcases Finset.mem_insert.mp hX with rfl | hX'
    · decide
    · rw [Finset.mem_singleton.mp hX']; decide
  · have hmem : ({0, 1} : Finset (Fin 4)) ∈ finFourPart22.parts := by
      rw [heq]; exact Finset.mem_insert_self _ _
    exact (by decide : 2 = ({0, 1} : Finset (Fin 4)).card) ▸ le_setPartWidth hmem

private lemma finFourPart31_width : setPartWidth finFourPart31 = 3 := by
  have heq : finFourPart31.parts = ({{0, 1, 2}, {3}} : Finset (Finset (Fin 4))) := rfl
  refine le_antisymm (setPartWidth_le fun X hX => ?_) ?_
  · rw [heq] at hX
    rcases Finset.mem_insert.mp hX with rfl | hX'
    · decide
    · rw [Finset.mem_singleton.mp hX']; decide
  · have hmem : ({0, 1, 2} : Finset (Fin 4)) ∈ finFourPart31.parts := by
      rw [heq]; exact Finset.mem_insert_self _ _
    exact (by decide : 3 = ({0, 1, 2} : Finset (Fin 4)).card) ▸ le_setPartWidth hmem

/-- Three-qubit GHZ state `|000⟩ + |111⟩` (up to `1/√2`) belongs to the full `k`-part/prod/str
strict correlation/entanglement classes (`k = 1` part, `k = 3` prod, `k = 2` str) and satisfies
strict positivity `0 < kPartCorrelation ... 2` and `0 < kProdEntanglement ... 2`. -/
theorem finThreeGHZ_witness :
    let α : Fin 3 → Type := fun _ => Fin 2
    let ghz : H_L α :=
      blockGHZProductState α (fun _ : Fin 3 => (0 : Fin 2)) (fun _ : Fin 3 => (1 : Fin 2)) ⊤
    IsPureState ghz ∧
      ghz ∈ KPartUncorrStateSet α 1 ∧ ghz ∉ KPartSepStateSet α 2 ∧
      ghz ∈ KProdUncorrStateSet α 3 ∧ ghz ∉ KProdSepStateSet α 2 ∧
      ghz ∈ KStrUncorrStateSet α 2 ∧ ghz ∉ KStrSepStateSet α 1 ∧
      0 < kPartCorrelation α 2 ghz ∧ 0 < kProdEntanglement α 2 ghz := by
  intro α ghz
  obtain ⟨hpure, _⟩ := isPureState_and_mem_blockGHZProductState α qubitZero_ne_one
    (⊤ : SetPart (Fin 3))
  have hdm : ghz ∈ FullStateSpace α := hpure.isDensityMatrix
  have htop_h : (⊤ : SetPart (Fin 3)).parts.card = 1 := by
    rw [Finpartition.parts_top (by decide : (Finset.univ : Finset (Fin 3)) ≠ ⊥),
      Finset.card_singleton]
  have htop_w : setPartWidth (⊤ : SetPart (Fin 3)) = 3 := by
    refine le_antisymm (setPartWidth_le fun X hX => ?_) ?_
    · rw [Finpartition.parts_top (by decide : (Finset.univ : Finset (Fin 3)) ≠ ⊥),
        Finset.mem_singleton] at hX
      subst hX; decide
    · have hmem : (Finset.univ : Finset (Fin 3)) ∈ (⊤ : SetPart (Fin 3)).parts := by
        rw [Finpartition.parts_top (by decide : (Finset.univ : Finset (Fin 3)) ≠ ⊥),
          Finset.mem_singleton]
      exact (by decide : 3 = (Finset.univ : Finset (Fin 3)).card) ▸ le_setPartWidth hmem
  have htop_r : setPartRank (⊤ : SetPart (Fin 3)) = 2 := by
    rw [setPartRank_eq_sub, setPartHeight_eq_card_parts, htop_h, htop_w]; omega
  have hpart1 : ghz ∈ KPartUncorrStateSet α 1 := by
    rw [kPartUncorrStateSet_one α (by decide)]; exact hdm
  have hnot_part2 : ghz ∉ KPartSepStateSet α 2 := fun h => by
    have := setPartHeight_le_of_mem_kPart qubitZero_ne_one
      (by decide : 2 ≤ Fintype.card (Fin 3)) h
    omega
  have hprod3 : ghz ∈ KProdUncorrStateSet α 3 := by
    rw [kProdUncorrStateSet_eq_top_of_le α (by decide : Fintype.card (Fin 3) ≤ 3)]
    exact hdm
  have hnot_prod2 : ghz ∉ KProdSepStateSet α 2 := fun h => by
    have := setPartWidth_le_of_mem_kProd qubitZero_ne_one (by decide : 1 ≤ 2) h
    omega
  have hstr2 : ghz ∈ KStrUncorrStateSet α 2 := by
    rw [kStrUncorrStateSet_eq_top_of_le α (by decide : 0 < Fintype.card (Fin 3))
      (by decide : (Fintype.card (Fin 3) - 1 : ℤ) ≤ 2)]
    exact hdm
  have hnot_str1 : ghz ∉ KStrSepStateSet α 1 := fun h => by
    have := setPartRank_le_of_mem_kStr qubitZero_ne_one (by decide) (by decide : -2 ≤ (1 : ℤ)) h
    omega
  have hc2 : 0 < kPartCorrelation α 2 ghz := by
    refine lt_of_le_of_ne (kPartCorrelation_nonneg α 2 hpure.isDensityMatrix) (Ne.symm ?_)
    intro h0
    rw [kPartCorrelation_eq_zero_iff α 2 hpure.isDensityMatrix] at h0
    exact hnot_part2 (subset_convexHull ℝ _ h0)
  have he2 : 0 < kProdEntanglement α 2 ghz := by
    refine lt_of_le_of_ne (kProdEntanglement_nonneg α 2 hpure.isDensityMatrix) (Ne.symm ?_)
    intro h0
    rw [kProdEntanglement_eq_zero_iff α 2 hpure.isDensityMatrix] at h0
    exact hnot_prod2 h0
  exact ⟨hpure, hpart1, hnot_part2, hprod3, hnot_prod2, hstr2, hnot_str1, hc2, he2⟩

/-- Three-qubit Bell⊗`|0⟩` product state across `12|3` is strictly `2`-part / `2`-prod / `0`-str,
demonstrating non-trivial joint inhabitation of intermediate classes. -/
theorem finThreeBellProd_witness :
    let α : Fin 3 → Type := fun _ => Fin 2
    let ρ : H_L α :=
      blockGHZProductState α (fun _ : Fin 3 => (0 : Fin 2)) (fun _ : Fin 3 => (1 : Fin 2))
        erratumSetPart12
    IsPureState ρ ∧
      ρ ∈ KPartUncorrStateSet α 2 ∧ ρ ∉ KPartSepStateSet α 3 ∧
      ρ ∈ KProdUncorrStateSet α 2 ∧ ρ ∉ KProdSepStateSet α 1 ∧
      ρ ∈ KStrUncorrStateSet α 0 ∧ ρ ∉ KStrSepStateSet α (-1) := by
  intro α ρ
  obtain ⟨hpure, hmem⟩ := isPureState_and_mem_blockGHZProductState α qubitZero_ne_one
    erratumSetPart12
  have hh := erratumSetPart12_card
  have hw := erratumSetPart12_width
  have hr := erratumSetPart12_rank
  refine ⟨hpure, ?_, fun h => ?_, ?_, fun h => ?_, ?_, fun h => ?_⟩
  · exact (mem_kPartUncorrStateSet_iff α (by decide)).mpr ⟨erratumSetPart12, by omega, hmem⟩
  · have := setPartHeight_le_of_mem_kPart qubitZero_ne_one
      (by decide : 3 ≤ Fintype.card (Fin 3)) h
    omega
  · rw [mem_kProdUncorrStateSet_iff α (by decide)]
    exact ⟨erratumSetPart12, fun X hX => (le_setPartWidth hX).trans hw.le, hmem⟩
  · have := setPartWidth_le_of_mem_kProd qubitZero_ne_one (by decide : 1 ≤ 1) h
    omega
  · exact (mem_kStrUncorrStateSet_iff α (by decide) (by decide : -2 ≤ (0 : ℤ))).mpr
      ⟨erratumSetPart12, hr.le, hmem⟩
  · have := setPartRank_le_of_mem_kStr qubitZero_ne_one (by decide)
      (by decide : -2 ≤ (-1 : ℤ)) h
    omega

/-- Four-qubit comparison illustrating Section 5.3 stretchability sensitivity:
`Bell₁₂ ⊗ Bell₃₄` (`{2, 2}`) has rank `0`, whereas `GHZ₃ ⊗ |0⟩₄` (`{3, 1}`) has rank `1`;
hence both belong to `KPartUncorrStateSet 2`, yet `Bell₁₂ ⊗ Bell₃₄ ∈ KStrUncorrStateSet 0`
while `GHZ₃ ⊗ |0⟩₄ ∉ KStrSepStateSet 0`. -/
theorem finFourStretchability_witness :
    let α : Fin 4 → Type := fun _ => Fin 2
    ∃ (ξ₂₂ ξ₃₁ : SetPart (Fin 4)),
      ξ₂₂.parts.card = 2 ∧ setPartWidth ξ₂₂ = 2 ∧
      ξ₃₁.parts.card = 2 ∧ setPartWidth ξ₃₁ = 3 ∧
      let ρ₂₂ : H_L α :=
        blockGHZProductState α (fun _ : Fin 4 => (0 : Fin 2)) (fun _ : Fin 4 => (1 : Fin 2)) ξ₂₂
      let ρ₃₁ : H_L α :=
        blockGHZProductState α (fun _ : Fin 4 => (0 : Fin 2)) (fun _ : Fin 4 => (1 : Fin 2)) ξ₃₁
      ρ₂₂ ∈ KPartUncorrStateSet α 2 ∧ ρ₃₁ ∈ KPartUncorrStateSet α 2 ∧
        ρ₂₂ ∈ KStrUncorrStateSet α 0 ∧ ρ₃₁ ∉ KStrSepStateSet α 0 := by
  intro α
  refine ⟨finFourPart22, finFourPart31, finFourPart22_card, finFourPart22_width,
    finFourPart31_card, finFourPart31_width, ?_⟩
  obtain ⟨_, hmem₂₂⟩ := isPureState_and_mem_blockGHZProductState α qubitZero_ne_one finFourPart22
  obtain ⟨_, hmem₃₁⟩ := isPureState_and_mem_blockGHZProductState α qubitZero_ne_one finFourPart31
  have hr₂₂ : setPartRank finFourPart22 = 0 := by
    rw [setPartRank_eq_sub, setPartHeight_eq_card_parts, finFourPart22_card, finFourPart22_width]
    omega
  have hr₃₁ : setPartRank finFourPart31 = 1 := by
    rw [setPartRank_eq_sub, setPartHeight_eq_card_parts, finFourPart31_card, finFourPart31_width]
    omega
  refine ⟨(mem_kPartUncorrStateSet_iff α (by decide)).mpr
      ⟨finFourPart22, by rw [finFourPart22_card], hmem₂₂⟩,
    (mem_kPartUncorrStateSet_iff α (by decide)).mpr
      ⟨finFourPart31, by rw [finFourPart31_card], hmem₃₁⟩,
    (mem_kStrUncorrStateSet_iff α (by decide) (by decide : -3 ≤ (0 : ℤ))).mpr
      ⟨finFourPart22, hr₂₂.le, hmem₂₂⟩,
    fun h => ?_⟩
  have := setPartRank_le_of_mem_kStr qubitZero_ne_one (by decide) (by decide : -3 ≤ (0 : ℤ)) h
  omega

/-- Two-qubit state-space erratum witness: because rank `0` is unachieved for `n = 2`,
`KStrUncorrStateSet α 0 = KStrUncorrStateSet α (-1)` and
`KStrSepStateSet α 0 = KStrSepStateSet α (-1)`,
so the unguarded backward direction of Eq. (53) (and Eq. (55a),
Eq. (55b)) fails at `l = 0, k = -1`. -/
theorem erratum_twoQubit_gapRank_state_iff :
    let α : Fin 2 → Type := fun _ => Fin 2
    KStrUncorrStateSet α 0 ⊆ KStrUncorrStateSet α (-1) ∧
      KStrSepStateSet α 0 ⊆ KStrSepStateSet α (-1) ∧
      (∀ ρ : H_L α, ρ.IsDensityMatrix → kStrCorrelation α (-1) ρ ≤ kStrCorrelation α 0 ρ) ∧
      (∀ ρ : H_L α, ρ.IsDensityMatrix → kStrEntanglement α (-1) ρ ≤ kStrEntanglement α 0 ρ) ∧
      ¬ ((0 : ℤ) ≤ -1) := by
  intro α
  have hle_ideal : kStrSetIdeal (Fin 2) 0 ≤ kStrSetIdeal (Fin 2) (-1) := by
    rw [← embedII_kStrNonemptyIntIdeal, ← embedII_kStrNonemptyIntIdeal,
      (embedII (L := Fin 2)).le_iff_le]
    intro p hp
    have hbot : kStrIntIdeal 2 0 ≤ kStrIntIdeal 2 (-1) := erratum_kStrIntIdeal_chain_iff.2.2.2.1
    rw [mem_kStrNonemptyIntIdeal_iff (by decide) (by decide : -1 ≤ (0 : ℤ))] at hp
    rw [mem_kStrNonemptyIntIdeal_iff (by decide) (by decide : -1 ≤ (-1 : ℤ))]
    exact hbot hp
  exact ⟨xiIdealUncorrStateSet_mono α hle_ideal,
    xiIdealSepStateSet_mono α hle_ideal,
    fun ρ hρ => xiIdealCorrelation_anti α hle_ideal hρ,
    fun ρ hρ => xiIdealEntanglement_anti α hle_ideal hρ,
    by omega⟩

/-- Three-qubit state-space erratum witness: at `n = 3, k = 1`, `(n + 1 + k)/2 = 5/2` is not an
integer (`⌊5/2⌋ = 2`), and the Bell⊗`|0⟩` product state across `12|3` satisfies
`ρ ∈ KStrUncorrStateSet α 1 ∩ KProdUncorrStateSet α 2` while `ρ ∉ KProdSepStateSet α 1`. -/
theorem erratum_threeQubit_halfInteger_state_bound :
    let α : Fin 3 → Type := fun _ => Fin 2
    let ρ : H_L α :=
      blockGHZProductState α (fun _ : Fin 3 => (0 : Fin 2)) (fun _ : Fin 3 => (1 : Fin 2))
        erratumSetPart12
    Int.floor (((Fintype.card (Fin 3) : ℝ) + 1 + 1) / 2) = 2 ∧
      ρ ∈ KStrUncorrStateSet α 1 ∧ ρ ∈ KProdUncorrStateSet α 2 ∧ ρ ∉ KProdSepStateSet α 1 := by
  intro α ρ
  have hfl : Int.floor (((Fintype.card (Fin 3) : ℝ) + 1 + 1) / 2) = 2 := by
    rw [Fintype.card_fin, Int.floor_eq_iff]; constructor <;> norm_num
  obtain ⟨_, -, -, hprod2, hnot_prod1, hstr0, -⟩ := finThreeBellProd_witness
  have hstr1 : ρ ∈ KStrUncorrStateSet α 1 :=
    xiIdealUncorrStateSet_mono α (by
      rw [← embedII_kStrNonemptyIntIdeal, ← embedII_kStrNonemptyIntIdeal,
        (embedII (L := Fin 3)).le_iff_le]
      intro p hp
      rw [mem_kStrNonemptyIntIdeal_iff (by decide) (by decide : -2 ≤ (0 : ℤ))] at hp
      rw [mem_kStrNonemptyIntIdeal_iff (by decide) (by decide : -2 ≤ (1 : ℤ))]
      omega) hstr0
  exact ⟨hfl, hstr1, hprod2, hnot_prod1⟩

end StretchabilityRelations

end Papers.arxiv_1906_10798

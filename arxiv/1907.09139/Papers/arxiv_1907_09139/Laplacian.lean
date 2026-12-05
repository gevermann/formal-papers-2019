module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shrihari Sridharan, Sharvari Neetin
   Tikekar, "A Laplacian on the Full Shift Space", arXiv:1907.09139v5 (updated 2021-05-25),
   https://arxiv.org/abs/1907.09139. Original paper copyright (c) 2019 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1907_09139.GreensFunction
public import Papers.arxiv_1907_09139.HarmonicEnergy

/-!
# The Laplacian on the Full Shift Space and Dense Domain Inclusions

This module completes Sections 4 and 5 (finite Dirichlet-form characterization, energy-minimizer
extensions, uniqueness of energy-preserving extensions, and exact resistance comparison) and
formalizes Section 6 of Sridharan and Tikekar, *A Laplacian on the Full Shift Space*
(`arXiv:1907.09139v5`, updated 2021-05-25):

1. **Dirichlet forms and energy-minimizer extensions (Sections 4–5)**:
   the bundled bilinear energy form `energyFormBilin N m` on `VSet N m → ℝ`, its restriction
   compatibility `energyFormBilin_restrict`, instantiation of `Analysis.IsKigamiFiniteDirichletForm`
   (`isKigamiFiniteDirichletForm_energyFormBilin`), uniqueness of the energy-preserving extension
   (`eq_harmExtStep_of_energy_eq`), kernel characterization `dirichletEnergy N u = 0 ↔
   ∃ c, ∀ x, u x = c` on `C(Σ_N^+)`, general level-`m` energy-minimizer extension
   `energyMinimizerExt N m u`, and the Section 5 resistance comparison
   (`effResMetric_altZero_altOne_le_succ`).
2. **The Laplacian `Δ_μ` and its domain `D_μ` (Section 6)**:
   `HasLaplacian N u f` (`N^{m+1} H_m u(p) → f(p)` uniformly on `VNew N m`), uniqueness of `f`
   (`hasLaplacian_unique`), `domLaplacian N`, `laplacian N`, `IsHarmonic N`, and pointwise
   convergence along `approxNewSeq` (`tendsto_diffOp_of_hasLaplacian`).
3. **Harmonic approximation and dense inclusions (Section 6)**:
   uniform approximation of continuous functions by harmonic energy minimizers
   (`tendstoUniformly_energyMinimizerExt`), the analytic proof using `X_m^{-1} = -G_m` that
   `domLaplacian N ⊆ domEnergy N`, and density of `domLaplacian N` and `domEnergy N` in
   `C(Σ_N^+)`.

## Main declarations

- `Papers.arxiv_1907_09139.energyFormBilin`, `energyFormBilin_eq_neg_sum_diffOpLinear`,
  `energyFormBilin_restrict`, `isKigamiFiniteDirichletForm_energyFormBilin`,
  `eq_harmExtStep_of_energy_eq`, `dirichletEnergy_eq_zero_iff_const`.
- `Papers.arxiv_1907_09139.IsEnergyMinimizer`, `energyMinimizerExt`,
  `dirichletEnergy_energyMinimizerExt_le`.
- `Papers.arxiv_1907_09139.HasLaplacian`, `domLaplacian`, `laplacian`, `IsHarmonic`.
- `Papers.arxiv_1907_09139.hasLaplacian_unique`, `tendsto_diffOp_of_hasLaplacian`,
  `hasLaplacian_zero_of_isEnergyMinimizer`, `tendstoUniformly_energyMinimizerExt`,
  `domLaplacian_subset_domEnergy`.

## Source correspondence

- Compiled source: `main.tex` (`arXiv:1907.09139v5`, Sections 4, 5, and 6: Theorems 4.3–4.4,
  Section 5, Definition 6.1, Theorems 6.2–6.3, Lemma 6.4).

## Formalization notes

- Section 5 (`effResMetric_altZero_altOne_le_succ`): for alternating points `a, b ∈ V_m \ V_{m-1}`,
  the variational effective resistance is `(4m + 2) / N`, so the intermediate bound
  `R(a, b) > m + 1` in Section 5 fails for `N ≥ 4` (`m ≥ 1`) and `N = 3, m = 1`, while
  unboundedness of `V_*` holds for all `N ≥ 2` (see `README.md`, `## Formalization Notes`).
- Section 6 (`domLaplacian_subset_domEnergy`): the inclusion `D_μ ⊆ dom E` holds as stated and is
  proved directly via `X_m^{-1} = -G_m` (Lemma 7.1 / `XMat_mul_neg_GMat`) rather than via the
  continuity-modulus step in the source sketch.
-/

@[expose] public section

open Filter Finset Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1907_09139

/-! ### Dirichlet Forms, Uniqueness of Energy-Preserving Extensions, and Energy Minimizers -/

section SectionFourFiveCompletions

/-- The discrete bilinear energy form `E_{H_m}` restricted to `(VSet N m → ℝ)` as a bundled
bilinear map. -/
noncomputable def energyFormBilin (N m : ℕ) : (VSet N m → ℝ) →ₗ[ℝ] (VSet N m → ℝ) →ₗ[ℝ] ℝ :=
  Analysis.levelZeroEnergyBilin (HMatOnVSet N m)

/-- Definitional expansion of `energyFormBilin`. -/
theorem energyFormBilin_def (N m : ℕ) (u v : VSet N m → ℝ) :
    energyFormBilin N m u v = -∑ p : VSet N m, ∑ q : VSet N m, HMatOnVSet N m p q * u p * v q :=
  rfl

@[simp, grind =]
theorem energyFormBilin_apply (N m : ℕ) (u v : VSet N m → ℝ) :
    energyFormBilin N m u v = -∑ p : VSet N m, ∑ q : VSet N m, HMatOnVSet N m p q * u p * v q :=
  rfl

/-- Inner-product representation of `energyFormBilin N m` in terms of `diffOpLinear N m`. -/
theorem energyFormBilin_eq_neg_sum_diffOpLinear (N m : ℕ) (u v : VSet N m → ℝ) :
    energyFormBilin N m u v = -∑ p : VSet N m, u p * diffOpLinear N m v p := by
  rw [energyFormBilin_def, ← HMatOnVSet_mulVec_eq_diffOpLinear]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by ring

/-- Restriction compatibility between `energyFormBilin N m` on `VSet N m → ℝ` and
`energyForm N m` on `ShiftSpace N → ℝ`. -/
theorem energyFormBilin_restrict (N m : ℕ) (u v : ShiftSpace N → ℝ) :
    energyFormBilin N m (fun p ↦ u p.1) (fun p ↦ v p.1) = energyForm N m u v := by
  classical
  rw [energyFormBilin_eq_neg_sum_diffOpLinear, energyForm_def, ← Finset.sum_attach (VSet N m)]
  congr 1
  refine Finset.sum_congr rfl fun ⟨p, hp⟩ _ ↦ ?_
  rw [diffOpLinear_apply]
  congr 1
  rw [diffOp_eq_sum_HMat _ hp, diffOp_eq_sum_HMat _ hp]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  simp [hq]

/-- `energyFormBilin N m` is a Kigami finite Dirichlet form on `VSet N m` for all `N, m`. -/
theorem isKigamiFiniteDirichletForm_energyFormBilin (N m : ℕ) :
    Analysis.IsKigamiFiniteDirichletForm (energyFormBilin N m) :=
  Analysis.isKigamiFiniteDirichletForm_levelZeroEnergyBilin (isDiscreteLaplacian_HMatOnVSet N m)

/-- Uniqueness of energy-preserving one-step extension: any `v` agreeing with `u` on `VSet N m`
that satisfies `energy N (m + 1) v = energy N m u` must equal `harmExtStep N m u` on
`VSet N (m + 1)`. -/
theorem eq_harmExtStep_of_energy_eq (N m : ℕ) {u v : ShiftSpace N → ℝ}
    (hagree : ∀ p ∈ VSet N m, v p = u p)
    (henergy : energy N (m + 1) v = energy N m u) :
    ∀ p ∈ VSet N (m + 1), v p = harmExtStep N m u p := by
  have hprev : energy N m v = energy N m u := energy_congr hagree
  have heq_succ := energy_succ_eq N m v
  rw [henergy, hprev] at heq_succ
  have hzero : ∑ p ∈ VSet N (m + 1), ∑ q ∈ delNbhd N (m + 1) p, (v p - v q) ^ 2 = 0 := by
    linarith
  have hpair : ∀ p ∈ VSet N (m + 1), ∀ q ∈ delNbhd N (m + 1) p, v p = v q := by
    intro p hp q hq
    have hrow : ∑ q' ∈ delNbhd N (m + 1) p, (v p - v q') ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hzero p hp
    have hsq : (v p - v q) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hrow q hq
    linarith [sq_eq_zero_iff.mp hsq]
  intro p hp
  by_cases hpm : p ∈ VSet N m
  · exact (hagree p hpm).trans (harmExtStep_of_mem u hpm).symm
  · have hpar_del := mParent_mem_delNbhd (Nat.succ_pos m) ⟨hp, hpm⟩
    have hpar_mem := mParent_mem_VSet (Nat.succ_pos m) p
    rw [Nat.add_one_sub_one] at hpar_mem
    rw [hpair p hp (mParent (m + 1) p) hpar_del, hagree _ hpar_mem, harmExtStep_of_notMem u hpm]

/-- On `C(Σ_N^+)`, `dirichletEnergy N u = 0` iff `u` is constant (`1 ≤ N`). -/
theorem dirichletEnergy_eq_zero_iff_const {N : ℕ} (hN : 1 ≤ N) {u : ShiftSpace N → ℝ}
    (hu : Continuous u) :
    dirichletEnergy N u = 0 ↔ ∃ c : ℝ, ∀ x : ShiftSpace N, u x = c := by
  constructor
  · intro h0
    have hEm : ∀ m : ℕ, energy N m u = 0 := by
      intro m
      have hle : ENNReal.ofReal (energy N m u) ≤ 0 := by
        rw [← h0, dirichletEnergy_def]
        exact le_iSup (fun k ↦ ENNReal.ofReal (energy N k u)) m
      have hof : ENNReal.ofReal (energy N m u) = 0 := le_antisymm hle bot_le
      rw [ENNReal.ofReal_eq_zero] at hof
      exact le_antisymm hof (energy_nonneg N m u)
    let p₀ : ShiftSpace N := fixedPt ⟨0, hN⟩
    have hp₀_V0 : p₀ ∈ VSet N 0 := mem_VSet_zero.mpr ⟨⟨0, hN⟩, rfl⟩
    refine ⟨u p₀, ?_⟩
    have hVStar : ∀ p ∈ VStar N, u p = u p₀ := by
      intro p hp
      obtain ⟨m, hpm⟩ := mem_VStar_iff.mp hp
      obtain ⟨c, hc⟩ := (energy_eq_zero_iff_const N m u).mp (hEm m)
      rw [hc p hpm, hc p₀ (VSet_mono (Nat.zero_le m) hp₀_V0)]
    intro x
    have hcl : IsClosed { y : ShiftSpace N | u y = u p₀ } :=
      isClosed_eq hu continuous_const
    have hsub : VStar N ⊆ { y : ShiftSpace N | u y = u p₀ } := hVStar
    have hcl_sub : closure (VStar N) ⊆ { y : ShiftSpace N | u y = u p₀ } :=
      hcl.closure_subset_iff.mpr hsub
    rw [(dense_VStar N).closure_eq] at hcl_sub
    exact hcl_sub (Set.mem_univ x)
  · rintro ⟨c, hc⟩
    rw [dirichletEnergy_def]
    have h0 : ∀ m : ℕ, ENNReal.ofReal (energy N m u) = 0 := by
      intro m
      have he : energy N m u = 0 := (energy_eq_zero_iff_const N m u).mpr ⟨c, fun p _ ↦ hc p⟩
      rw [he, ENNReal.ofReal_zero]
    simp [h0]

/-- Equivalent boundary-value normalization for `effRes`:
`effRes N x y = inf { dirichletEnergy N u | u ∈ domEnergy N ∧ u x = 1 ∧ u y = 0 }`. -/
theorem effRes_eq_iInf_one_zero (N : ℕ) (x y : ShiftSpace N) :
    effRes N x y =
      ⨅ u ∈ { u : ShiftSpace N → ℝ | u ∈ domEnergy N ∧ u x = 1 ∧ u y = 0 },
        dirichletEnergy N u := by
  have hdir := dirichletEnergy_one_sub N
  refine le_antisymm ?_ ?_
  · refine le_iInf fun u ↦ le_iInf fun hu ↦ ?_
    refine iInf_le_of_le (fun z ↦ 1 - u z) (iInf_le_of_le
      ⟨⟨continuous_const.sub hu.1.1, hdir u ▸ hu.1.2⟩,
        by linarith [hu.2.1], by linarith [hu.2.2]⟩ ?_)
    rw [hdir u]
  · refine le_iInf fun u ↦ le_iInf fun hu ↦ ?_
    refine iInf_le_of_le (fun z ↦ 1 - u z) (iInf_le_of_le
      ⟨⟨continuous_const.sub hu.1.1, hdir u ▸ hu.1.2⟩,
        by linarith [hu.2.1], by linarith [hu.2.2]⟩ ?_)
    rw [hdir u]

/-- Resistance-bound counterexample: for `4 ≤ N` and `1 ≤ m` (and at equality for `N = 3, m = 1`),
the alternating points `altZero _ m` and `altOne _ m` lie in `VNew N m`, have distinct adjacent
coordinates and distinct prefixes `< m`, yet
`effResMetric N (altZero _ m) (altOne _ m) < ENNReal.ofReal (m + 1)`. -/
theorem effResMetric_altZero_altOne_le_succ {N m : ℕ} (hN : 4 ≤ N) (hm : 1 ≤ m) :
    effResMetric N (altZero (by omega : 2 ≤ N) m) (altOne (by omega : 2 ≤ N) m) <
      ENNReal.ofReal ((m : ℝ) + 1) := by
  rw [effResMetric_altZero_altOne (by omega) m, ENNReal.ofReal_lt_ofReal_iff (by positivity),
    div_lt_iff₀ (by positivity)]
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith

/-- Level-`m` energy-minimizer extension of `u : ShiftSpace N → ℝ`:
`energyMinimizerExt N m u x = ∑ p ∈ VSet N m, u p * chiCyl p m x`. -/
noncomputable def energyMinimizerExt (N m : ℕ) (u : ShiftSpace N → ℝ) (x : ShiftSpace N) : ℝ :=
  ∑ p ∈ VSet N m, u p * chiCyl p m x

/-- Definitional expansion of `energyMinimizerExt`. -/
theorem energyMinimizerExt_def (N m : ℕ) (u : ShiftSpace N → ℝ) (x : ShiftSpace N) :
    energyMinimizerExt N m u x = ∑ p ∈ VSet N m, u p * chiCyl p m x :=
  rfl

/-- Closed form: `energyMinimizerExt N m u x = u (approxSeq x m)`. -/
theorem energyMinimizerExt_eq_approxSeq (N m : ℕ) (u : ShiftSpace N → ℝ) (x : ShiftSpace N) :
    energyMinimizerExt N m u x = u (approxSeq x m) := by
  classical
  rw [energyMinimizerExt_def]
  have hterm : ∀ p ∈ VSet N m, u p * chiCyl p m x =
      if p = approxSeq x m then u (approxSeq x m) else 0 := by
    intro p hp
    by_cases hpx : p = approxSeq x m
    · rw [ite_eq_left hpx, hpx, chiCyl_approxSeq_eq_one, mul_one]
    · have h0 : chiCyl p m x = 0 := by
        rw [chiCyl_eq_zero_iff]
        intro hmem
        exact hpx (eq_approxSeq_of_chiCyl_eq_one hp (chiCyl_eq_one_iff.mpr hmem))
      rw [ite_eq_right hpx, h0, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left (approxSeq_mem_VSet x m)]

/-- `energyMinimizerExt N m u` agrees with `u` on `VSet N m`. -/
theorem energyMinimizerExt_eq_of_mem {N m : ℕ} (u : ShiftSpace N → ℝ) {p : ShiftSpace N}
    (hp : p ∈ VSet N m) :
    energyMinimizerExt N m u p = u p := by
  rw [energyMinimizerExt_eq_approxSeq]
  have heq : approxSeq p m = p :=
    eq_of_mem_VSet_of_eq_prefix (approxSeq_mem_VSet p m) hp fun i hi ↦ approxSeq_apply_of_le p hi
  rw [heq]

/-- `energyMinimizerExt N m u` is locally constant on cylinders of length `m + 1`. -/
theorem energyMinimizerExt_locally_constant (N m : ℕ) (u : ShiftSpace N → ℝ) :
    ∀ x y : ShiftSpace N, (∀ i < m + 1, x i = y i) →
      energyMinimizerExt N m u x = energyMinimizerExt N m u y := by
  intro x y hxy
  rw [energyMinimizerExt_eq_approxSeq, energyMinimizerExt_eq_approxSeq]
  congr 1
  ext i
  apply congrArg Fin.val
  by_cases hi : i ≤ m
  · rw [approxSeq_apply_of_le x hi, approxSeq_apply_of_le y hi]
    exact hxy i (Nat.lt_succ_of_le hi)
  · have hik : m ≤ i := le_of_not_ge hi
    rw [approxSeq_apply_of_ge x hik, approxSeq_apply_of_ge y hik]
    exact hxy m (Nat.lt_succ_self m)

/-- Continuity of `energyMinimizerExt N m u`. -/
theorem continuous_energyMinimizerExt (N m : ℕ) (u : ShiftSpace N → ℝ) :
    Continuous (energyMinimizerExt N m u) :=
  continuous_of_locally_constant (energyMinimizerExt_locally_constant N m u)

/-- Energy of `energyMinimizerExt N m u` at any level `n ≥ m` equals `energy N m u`. -/
theorem energy_energyMinimizerExt_eq (N m : ℕ) (u : ShiftSpace N → ℝ) {n : ℕ} (hmn : m ≤ n) :
    energy N n (energyMinimizerExt N m u) = energy N m u := by
  rw [energy_eq_of_locally_constant (energyMinimizerExt_locally_constant N m u) n hmn]
  exact energy_congr fun p hp ↦ energyMinimizerExt_eq_of_mem u hp

/-- Limiting energy of `energyMinimizerExt N m u` equals `ENNReal.ofReal (energy N m u)`. -/
theorem dirichletEnergy_energyMinimizerExt_eq (N m : ℕ) (u : ShiftSpace N → ℝ) :
    dirichletEnergy N (energyMinimizerExt N m u) = ENNReal.ofReal (energy N m u) := by
  rw [dirichletEnergy_def]
  refine le_antisymm (iSup_le fun n ↦ ?_) ?_
  · rcases le_total n m with hnm | hmn
    · exact ENNReal.ofReal_le_ofReal ((energy_mono hnm _).trans
        (energy_energyMinimizerExt_eq N m u le_rfl).le)
    · rw [energy_energyMinimizerExt_eq N m u hmn]
  · rw [← energy_energyMinimizerExt_eq N m u le_rfl]
    exact le_iSup (fun n ↦ ENNReal.ofReal (energy N n (energyMinimizerExt N m u))) m

/-- `energyMinimizerExt N m u` belongs to `domEnergy N`. -/
theorem energyMinimizerExt_mem_domEnergy (N m : ℕ) (u : ShiftSpace N → ℝ) :
    energyMinimizerExt N m u ∈ domEnergy N :=
  ⟨continuous_energyMinimizerExt N m u,
    (dirichletEnergy_energyMinimizerExt_eq N m u).symm ▸ ENNReal.ofReal_lt_top⟩

/-- Minimality of `energyMinimizerExt N m u`: among all `v` agreeing with `u` on `VSet N m`,
`dirichletEnergy N (energyMinimizerExt N m u) ≤ dirichletEnergy N v`. -/
theorem dirichletEnergy_energyMinimizerExt_le (N m : ℕ) {u v : ShiftSpace N → ℝ}
    (hagree : ∀ p ∈ VSet N m, v p = u p) :
    dirichletEnergy N (energyMinimizerExt N m u) ≤ dirichletEnergy N v := by
  rw [dirichletEnergy_energyMinimizerExt_eq,
    energy_congr (fun p hp ↦ (hagree p hp).symm), dirichletEnergy_def]
  exact le_iSup (fun k ↦ ENNReal.ofReal (energy N k v)) m

/-- An energy minimizer on `ShiftSpace N`: a function `h` that is constant on cylinder sets
`[p_0 ... p_n]` for some `n ≥ 0` and all `p ∈ VSet N n`. -/
def IsEnergyMinimizer (N : ℕ) (h : ShiftSpace N → ℝ) : Prop :=
  ∃ n : ℕ, ∀ p ∈ VSet N n, ∀ x ∈ PiNat.cylinder p (n + 1), h x = h p

/-- Definitional expansion of `IsEnergyMinimizer`. -/
theorem isEnergyMinimizer_def (N : ℕ) (h : ShiftSpace N → ℝ) :
    IsEnergyMinimizer N h =
      (∃ n : ℕ, ∀ p ∈ VSet N n, ∀ x ∈ PiNat.cylinder p (n + 1), h x = h p) :=
  rfl

/-- Characterization of `IsEnergyMinimizer`: `h` is an energy minimizer iff `h` is locally
constant on cylinders of length `n + 1` for some `n`. -/
theorem isEnergyMinimizer_iff_locally_constant (N : ℕ) (h : ShiftSpace N → ℝ) :
    IsEnergyMinimizer N h ↔
      ∃ n : ℕ, ∀ x y : ShiftSpace N, (∀ i < n + 1, x i = y i) → h x = h y := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, fun x y hxy ↦ ?_⟩
    have hx : x ∈ PiNat.cylinder (approxSeq x n) (n + 1) := by
      rw [PiNat.mem_cylinder_iff]
      intro i hi
      exact (approxSeq_apply_of_le x (Nat.lt_succ_iff.mp hi)).symm
    have hy : y ∈ PiNat.cylinder (approxSeq x n) (n + 1) := by
      rw [PiNat.mem_cylinder_iff]
      intro i hi
      rw [← hxy i hi, approxSeq_apply_of_le x (Nat.lt_succ_iff.mp hi)]
    rw [hn (approxSeq x n) (approxSeq_mem_VSet x n) x hx,
      hn (approxSeq x n) (approxSeq_mem_VSet x n) y hy]
  · rintro ⟨n, hn⟩
    refine ⟨n, fun p _ x hx ↦ ?_⟩
    exact hn x p (fun i hi ↦ PiNat.mem_cylinder_iff.mp hx i hi)

/-- `energyMinimizerExt N m u` is an energy minimizer. -/
theorem isEnergyMinimizer_energyMinimizerExt (N m : ℕ) (u : ShiftSpace N → ℝ) :
    IsEnergyMinimizer N (energyMinimizerExt N m u) :=
  (isEnergyMinimizer_iff_locally_constant N _).mpr ⟨m, energyMinimizerExt_locally_constant N m u⟩

end SectionFourFiveCompletions

/-! ### The Laplacian `Δ_μ` and Domain `D_μ` -/

section Laplacian

/-- Relation `HasLaplacian N u f`: `u, f ∈ C(Σ_N^+)` and
`max_{p ∈ V_m \ V_{m-1}} |N^{m+1} H_m u(p) - f(p)| → 0` as `m → ∞`. -/
def HasLaplacian (N : ℕ) (u f : ShiftSpace N → ℝ) : Prop :=
  Continuous u ∧ Continuous f ∧
    Tendsto (fun m : ℕ ↦
      (((VNew N (m + 1)).sup
        (fun p ↦ ‖(N : ℝ) ^ (m + 2) * diffOp N (m + 1) u p - f p‖₊) : ℝ≥0) : ℝ))
      atTop (𝓝 0)

/-- Definitional expansion of `HasLaplacian`. -/
theorem hasLaplacian_def (N : ℕ) (u f : ShiftSpace N → ℝ) :
    HasLaplacian N u f =
      (Continuous u ∧ Continuous f ∧
        Tendsto (fun m : ℕ ↦
          (((VNew N (m + 1)).sup
            (fun p ↦ ‖(N : ℝ) ^ (m + 2) * diffOp N (m + 1) u p - f p‖₊) : ℝ≥0) : ℝ))
          atTop (𝓝 0)) :=
  rfl

/-- Epsilon-delta characterization of `HasLaplacian N u f`. -/
theorem hasLaplacian_iff_forall {N : ℕ} {u f : ShiftSpace N → ℝ} :
    HasLaplacian N u f ↔ Continuous u ∧ Continuous f ∧
      ∀ ε > 0, ∃ M : ℕ, 1 ≤ M ∧ ∀ m ≥ M, ∀ p ∈ VNew N m,
        |(N : ℝ) ^ (m + 1) * diffOp N m u p - f p| < ε := by
  rw [HasLaplacian, Metric.tendsto_atTop]
  constructor
  · rintro ⟨hu, hf, hlim⟩
    refine ⟨hu, hf, fun ε hε ↦ ?_⟩
    obtain ⟨M₀, hM₀⟩ := hlim ε hε
    refine ⟨M₀ + 1, Nat.succ_pos M₀, fun m hm p hp ↦ ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m by omega)
    rw [Nat.add_comm 1 k] at hm hp ⊢
    have hkM : M₀ ≤ k := by omega
    have hlt := hM₀ k hkM
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)] at hlt
    rw [show k + 1 + 1 = k + 2 by omega]
    calc |(N : ℝ) ^ (k + 2) * diffOp N (k + 1) u p - f p|
        = (‖(N : ℝ) ^ (k + 2) * diffOp N (k + 1) u p - f p‖₊ : ℝ) := by
          rw [coe_nnNorm, Real.norm_eq_abs]
      _ ≤ (((VNew N (k + 1)).sup
            (fun q ↦ ‖(N : ℝ) ^ (k + 2) * diffOp N (k + 1) u q - f q‖₊) : ℝ≥0) : ℝ) :=
          NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun q ↦
            ‖(N : ℝ) ^ (k + 2) * diffOp N (k + 1) u q - f q‖₊) hp)
      _ < ε := hlt
  · rintro ⟨hu, hf, hfor⟩
    refine ⟨hu, hf, fun ε hε ↦ ?_⟩
    obtain ⟨M, hM1, hM⟩ := hfor ε hε
    refine ⟨M, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)]
    let ε' : ℝ≥0 := ⟨ε, hε.le⟩
    have hsup : (VNew N (k + 1)).sup
        (fun q ↦ ‖(N : ℝ) ^ (k + 2) * diffOp N (k + 1) u q - f q‖₊) < ε' := by
      rw [Finset.sup_lt_iff (show (0 : ℝ≥0) < ε' from hε)]
      intro p hp
      have h1 := hM (k + 1) (by omega) p hp
      rw [show k + 1 + 1 = k + 2 by omega] at h1
      change (‖(N : ℝ) ^ (k + 2) * diffOp N (k + 1) u p - f p‖₊ : ℝ) < (ε' : ℝ)
      rwa [coe_nnNorm, Real.norm_eq_abs]
    exact hsup

/-- Domain of the Laplacian `D_μ = { u ∈ C(Σ_N^+) | ∃ f ∈ C(Σ_N^+), HasLaplacian N u f }`. -/
def domLaplacian (N : ℕ) : Set (ShiftSpace N → ℝ) :=
  { u | ∃ f, HasLaplacian N u f }

/-- Definitional expansion of `domLaplacian`. -/
theorem domLaplacian_def (N : ℕ) :
    domLaplacian N = { u | ∃ f, HasLaplacian N u f } :=
  rfl

/-- Membership in `domLaplacian N`. -/
@[simp, grind =]
theorem mem_domLaplacian_iff {N : ℕ} {u : ShiftSpace N → ℝ} :
    u ∈ domLaplacian N ↔ ∃ f, HasLaplacian N u f :=
  Iff.rfl

/-- Harmonic functions on `ShiftSpace N`: `HasLaplacian N h 0`. -/
def IsHarmonic (N : ℕ) (h : ShiftSpace N → ℝ) : Prop :=
  HasLaplacian N h 0

/-- Definitional expansion of `IsHarmonic`. -/
theorem isHarmonic_def (N : ℕ) (h : ShiftSpace N → ℝ) :
    IsHarmonic N h = HasLaplacian N h 0 :=
  rfl

/-- Characterization of `IsHarmonic`. -/
@[simp, grind =]
theorem isHarmonic_iff {N : ℕ} {h : ShiftSpace N → ℝ} :
    IsHarmonic N h ↔ HasLaplacian N h 0 :=
  Iff.rfl

/-- For `2 ≤ N`, `HasLaplacian N u f`, and any `x : ShiftSpace N`, the rescaled difference
operators `(N : ℝ) ^ (m + 1) * diffOp N m u (approxNewSeq hN x m)` converge to `f x`. -/
theorem tendsto_diffOp_of_hasLaplacian {N : ℕ} (hN : 2 ≤ N) {u f : ShiftSpace N → ℝ}
    (hL : HasLaplacian N u f) (x : ShiftSpace N) :
    Tendsto (fun m : ℕ ↦ (N : ℝ) ^ (m + 1) * diffOp N m u (approxNewSeq hN x m))
      atTop (𝓝 (f x)) := by
  obtain ⟨_, hf, hfor⟩ := hasLaplacian_iff_forall.mp hL
  have hfx : Tendsto (fun m ↦ f (approxNewSeq hN x m)) atTop (𝓝 (f x)) :=
    (hf.tendsto x).comp (tendsto_approxNewSeq hN x)
  rw [Metric.tendsto_atTop] at hfx ⊢
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := hfx (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂1, hM₂⟩ := hfor (ε / 2) (half_pos hε)
  refine ⟨max M₁ M₂, fun m hm ↦ ?_⟩
  have hm1 : M₁ ≤ m := (le_max_left M₁ M₂).trans hm
  have hm2 : M₂ ≤ m := (le_max_right M₁ M₂).trans hm
  have hm_pos : 1 ≤ m := hM₂1.trans hm2
  have h1 := hM₁ m hm1
  have h2 := hM₂ m hm2 (approxNewSeq hN x m) (approxNewSeq_mem_VNew hN x hm_pos)
  rw [Real.dist_eq] at h1 ⊢
  calc |(N : ℝ) ^ (m + 1) * diffOp N m u (approxNewSeq hN x m) - f x|
      ≤ |(N : ℝ) ^ (m + 1) * diffOp N m u (approxNewSeq hN x m) -
          f (approxNewSeq hN x m)| +
        |f (approxNewSeq hN x m) - f x| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h2 h1
    _ = ε := add_halves ε

/-- Existential pointwise characterization: for any `x : ShiftSpace N`, there exists a sequence
`p m ∈ VNew N m` (`m ≥ 1`) with `p m → x` and `N^{m+1} H_m u(p m) → f x`. -/
theorem exists_seq_tendsto_diffOp_of_hasLaplacian {N : ℕ} (hN : 2 ≤ N)
    {u f : ShiftSpace N → ℝ} (hL : HasLaplacian N u f) (x : ShiftSpace N) :
    ∃ p : ℕ → ShiftSpace N, (∀ m ≥ 1, p m ∈ VNew N m) ∧ Tendsto p atTop (𝓝 x) ∧
      Tendsto (fun m : ℕ ↦ (N : ℝ) ^ (m + 1) * diffOp N m u (p m)) atTop (𝓝 (f x)) :=
  ⟨approxNewSeq hN x, fun _ hm ↦ approxNewSeq_mem_VNew hN x hm,
    tendsto_approxNewSeq hN x, tendsto_diffOp_of_hasLaplacian hN hL x⟩

/-- Uniqueness of the Laplacian `f` in `HasLaplacian N u f` when `2 ≤ N`. -/
theorem hasLaplacian_unique {N : ℕ} (hN : 2 ≤ N) {u f₁ f₂ : ShiftSpace N → ℝ}
    (h₁ : HasLaplacian N u f₁) (h₂ : HasLaplacian N u f₂) : f₁ = f₂ := by
  ext x
  exact tendsto_nhds_unique (tendsto_diffOp_of_hasLaplacian hN h₁ x)
    (tendsto_diffOp_of_hasLaplacian hN h₂ x)

/-- The Laplace operator `Δ_μ : (ShiftSpace N → ℝ) → (ShiftSpace N → ℝ)`, returning the unique
`f` witnessing `HasLaplacian N u f` on `domLaplacian N` (and `0` outside `domLaplacian N`). -/
noncomputable def laplacian (N : ℕ) (u : ShiftSpace N → ℝ) : ShiftSpace N → ℝ := by
  classical exact if h : u ∈ domLaplacian N then Classical.choose h else 0

/-- Definitional expansion of `laplacian`. -/
theorem laplacian_def (N : ℕ) (u : ShiftSpace N → ℝ) :
    laplacian N u = by classical exact if h : u ∈ domLaplacian N then Classical.choose h else 0 :=
  rfl

/-- For `2 ≤ N`, if `HasLaplacian N u f`, then `laplacian N u = f`. -/
theorem laplacian_eq_of_hasLaplacian {N : ℕ} (hN : 2 ≤ N) {u f : ShiftSpace N → ℝ}
    (hL : HasLaplacian N u f) : laplacian N u = f := by
  classical
  have hu : u ∈ domLaplacian N := ⟨f, hL⟩
  rw [laplacian, dite_eq_left hu]
  exact hasLaplacian_unique hN (Classical.choose_spec hu) hL

/-- For `u ∈ domLaplacian N`, `HasLaplacian N u (laplacian N u)`. -/
theorem hasLaplacian_laplacian {N : ℕ} {u : ShiftSpace N → ℝ} (hu : u ∈ domLaplacian N) :
    HasLaplacian N u (laplacian N u) := by
  classical
  rw [laplacian, dite_eq_left hu]
  exact Classical.choose_spec hu

/-- Addition rule for `HasLaplacian`. -/
theorem HasLaplacian.add {N : ℕ} {u₁ u₂ f₁ f₂ : ShiftSpace N → ℝ}
    (h₁ : HasLaplacian N u₁ f₁) (h₂ : HasLaplacian N u₂ f₂) :
    HasLaplacian N (u₁ + u₂) (f₁ + f₂) := by
  obtain ⟨hu₁, hf₁, hfor₁⟩ := hasLaplacian_iff_forall.mp h₁
  obtain ⟨hu₂, hf₂, hfor₂⟩ := hasLaplacian_iff_forall.mp h₂
  rw [hasLaplacian_iff_forall]
  refine ⟨hu₁.add hu₂, hf₁.add hf₂, fun ε hε ↦ ?_⟩
  obtain ⟨M₁, hM₁1, hM₁⟩ := hfor₁ (ε / 2) (half_pos hε)
  obtain ⟨M₂, hM₂1, hM₂⟩ := hfor₂ (ε / 2) (half_pos hε)
  refine ⟨max M₁ M₂, le_trans hM₁1 (le_max_left M₁ M₂), fun m hm p hp ↦ ?_⟩
  have hadd : diffOp N m (u₁ + u₂) p = diffOp N m u₁ p + diffOp N m u₂ p := by
    have hpV : p ∈ VSet N m := VNew_subset_VSet N m hp
    simp only [diffOp_eq_sum_HMat _ hpV, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have e1 := hM₁ m ((le_max_left M₁ M₂).trans hm) p hp
  have e2 := hM₂ m ((le_max_right M₁ M₂).trans hm) p hp
  calc |(N : ℝ) ^ (m + 1) * diffOp N m (u₁ + u₂) p - (f₁ + f₂) p|
      = |((N : ℝ) ^ (m + 1) * diffOp N m u₁ p - f₁ p) +
          ((N : ℝ) ^ (m + 1) * diffOp N m u₂ p - f₂ p)| := by
        rw [hadd, Pi.add_apply]; ring_nf
    _ ≤ |(N : ℝ) ^ (m + 1) * diffOp N m u₁ p - f₁ p| +
        |(N : ℝ) ^ (m + 1) * diffOp N m u₂ p - f₂ p| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add e1 e2
    _ = ε := add_halves ε

/-- Negation rule for `HasLaplacian`. -/
theorem HasLaplacian.neg {N : ℕ} {u f : ShiftSpace N → ℝ} (h : HasLaplacian N u f) :
    HasLaplacian N (-u) (-f) := by
  obtain ⟨hu, hf, hfor⟩ := hasLaplacian_iff_forall.mp h
  rw [hasLaplacian_iff_forall]
  refine ⟨hu.neg, hf.neg, fun ε hε ↦ ?_⟩
  obtain ⟨M, hM1, hM⟩ := hfor ε hε
  refine ⟨M, hM1, fun m hm p hp ↦ ?_⟩
  have hneg : diffOp N m (-u) p = -diffOp N m u p := by
    have hpV : p ∈ VSet N m := VNew_subset_VSet N m hp
    simp only [diffOp_eq_sum_HMat _ hpV, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  calc |(N : ℝ) ^ (m + 1) * diffOp N m (-u) p - (-f) p|
      = |-((N : ℝ) ^ (m + 1) * diffOp N m u p - f p)| := by
        rw [hneg, Pi.neg_apply]; ring_nf
    _ = |(N : ℝ) ^ (m + 1) * diffOp N m u p - f p| := abs_neg _
    _ < ε := hM m hm p hp

/-- Subtraction rule for `HasLaplacian`. -/
theorem HasLaplacian.sub {N : ℕ} {u₁ u₂ f₁ f₂ : ShiftSpace N → ℝ}
    (h₁ : HasLaplacian N u₁ f₁) (h₂ : HasLaplacian N u₂ f₂) :
    HasLaplacian N (u₁ - u₂) (f₁ - f₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- Scalar multiplication rule for `HasLaplacian`. -/
theorem HasLaplacian.smul {N : ℕ} (c : ℝ) {u f : ShiftSpace N → ℝ}
    (h : HasLaplacian N u f) :
    HasLaplacian N (c • u) (c • f) := by
  obtain ⟨hu, hf, hfor⟩ := hasLaplacian_iff_forall.mp h
  rw [hasLaplacian_iff_forall]
  refine ⟨continuous_const.mul hu, continuous_const.mul hf, fun ε hε ↦ ?_⟩
  rcases eq_or_ne c 0 with rfl | hc
  · refine ⟨1, le_rfl, fun m _ p hp ↦ ?_⟩
    have hpV : p ∈ VSet N m := VNew_subset_VSet N m hp
    simp [diffOp_eq_sum_HMat _ hpV, hε]
  · have hc_pos : 0 < |c| := abs_pos.mpr hc
    obtain ⟨M, hM1, hM⟩ := hfor (ε / |c|) (div_pos hε hc_pos)
    refine ⟨M, hM1, fun m hm p hp ↦ ?_⟩
    have hsmul : diffOp N m (c • u) p = c * diffOp N m u p := by
      have hpV : p ∈ VSet N m := VNew_subset_VSet N m hp
      simp only [diffOp_eq_sum_HMat _ hpV, Pi.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ by ring
    have h1 := hM m hm p hp
    calc |(N : ℝ) ^ (m + 1) * diffOp N m (c • u) p - (c • f) p|
        = |c * ((N : ℝ) ^ (m + 1) * diffOp N m u p - f p)| := by
          rw [hsmul, Pi.smul_apply, smul_eq_mul]; ring_nf
      _ = |c| * |(N : ℝ) ^ (m + 1) * diffOp N m u p - f p| := abs_mul _ _
      _ < |c| * (ε / |c|) := mul_lt_mul_of_pos_left h1 hc_pos
      _ = ε := mul_div_cancel₀ ε hc_pos.ne'

/-- Linearity of `laplacian N`: `Δ(u₁ + u₂) = Δ u₁ + Δ u₂` on `domLaplacian N` (`2 ≤ N`). -/
theorem laplacian_add {N : ℕ} (hN : 2 ≤ N) {u₁ u₂ : ShiftSpace N → ℝ}
    (h₁ : u₁ ∈ domLaplacian N) (h₂ : u₂ ∈ domLaplacian N) :
    laplacian N (u₁ + u₂) = laplacian N u₁ + laplacian N u₂ :=
  laplacian_eq_of_hasLaplacian hN ((hasLaplacian_laplacian h₁).add (hasLaplacian_laplacian h₂))

/-- Linearity of `laplacian N`: `Δ(c • u) = c • Δ u` on `domLaplacian N` (`2 ≤ N`). -/
theorem laplacian_smul {N : ℕ} (hN : 2 ≤ N) (c : ℝ) {u : ShiftSpace N → ℝ}
    (h : u ∈ domLaplacian N) :
    laplacian N (c • u) = c • laplacian N u :=
  laplacian_eq_of_hasLaplacian hN ((hasLaplacian_laplacian h).smul c)

/-- Every energy minimizer belongs to `domLaplacian N` and is harmonic (`Δ h = 0`). -/
theorem hasLaplacian_zero_of_isEnergyMinimizer {N : ℕ} {h : ShiftSpace N → ℝ}
    (hh : IsEnergyMinimizer N h) :
    IsHarmonic N h := by
  obtain ⟨n, hconst⟩ := (isEnergyMinimizer_iff_locally_constant N h).mp hh
  rw [IsHarmonic, hasLaplacian_iff_forall]
  refine ⟨continuous_of_locally_constant hconst, continuous_zero, fun ε hε ↦ ?_⟩
  refine ⟨n + 1, Nat.succ_pos n, fun m hm p hp ↦ ?_⟩
  have hpV : p ∈ VSet N m := VNew_subset_VSet N m hp
  have hdiff0 : diffOp N m h p = 0 := by
    rw [diffOp_eq_sum_sub h hpV]
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun q hq ↦ ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m by omega)
    rw [Nat.add_comm 1 k] at hp
    have hb : birthLevel N p = k + 1 := birthLevel_eq_iff hp
    have hik : i = k + 1 := by
      have := Finset.mem_Icc.mp hi
      omega
    subst hik
    have hrel := (mem_delNbhd_iff.mp hq).2.2
    rw [hconst q p fun j hj ↦ (hrel j (lt_of_lt_of_le hj (by omega))).symm, sub_self]
  simpa [hdiff0] using hε

/-- Any continuous `u : ShiftSpace N → ℝ` is uniformly approximated on `ShiftSpace N` by the
sequence of harmonic energy minimizers `energyMinimizerExt N m u`. -/
theorem tendstoUniformly_energyMinimizerExt {N : ℕ} {u : ShiftSpace N → ℝ} (hu : Continuous u) :
    TendstoUniformly (fun m : ℕ ↦ energyMinimizerExt N m u) u atTop := by
  let _ := shiftMetricSpace N
  have hunif : UniformContinuous u := CompactSpace.uniformContinuous_of_continuous hu
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp hunif ε hε
  have hpow : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hpow) δ hδ
  rw [eventually_atTop]
  refine ⟨M, fun m hm x ↦ ?_⟩
  have hm' : (1 / 2 : ℝ) ^ (m + 1) < δ := by
    have := hM m hm
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  rw [energyMinimizerExt_eq_approxSeq, Real.dist_eq]
  refine huc ?_
  rw [shiftMetricSpace_dist_eq, shiftDist_comm]
  have hmem : approxSeq x m ∈ PiNat.cylinder x m := by
    rw [PiNat.mem_cylinder_iff]
    intro i hi
    exact approxSeq_apply_of_le x hi.le
  exact lt_of_le_of_lt (mem_cylinder_iff_shiftDist_le.mp hmem) hm'

/-- Every `u ∈ domLaplacian N` belongs to `domEnergy N` (`D_μ ⊆ dom E`) when `2 ≤ N`. -/
theorem domLaplacian_subset_domEnergy {N : ℕ} (hN : 2 ≤ N) :
    domLaplacian N ⊆ domEnergy N := by
  classical
  rintro u ⟨f, hL⟩
  obtain ⟨hu, hf, hfor⟩ := hasLaplacian_iff_forall.mp hL
  refine ⟨hu, ?_⟩
  obtain ⟨Mf, hMf⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  have hMf_nn : 0 ≤ max Mf 0 := le_max_right Mf 0
  have hf_bd : ∀ x : ShiftSpace N, |f x| ≤ max Mf 0 := fun x ↦
    (Real.norm_eq_abs _ ▸ hMf x (Set.mem_univ x)).trans (le_max_left Mf 0)
  obtain ⟨M, hM1, hM⟩ := hfor 1 zero_lt_one
  set C : ℝ := max Mf 0 + 1
  have hC_pos : 0 ≤ C := by positivity
  have hdiff_bd : ∀ m ≥ M, ∀ p ∈ VNew N m,
      |diffOp N m u p| ≤ C / (N : ℝ) ^ (m + 1) := by
    intro m hm p hp
    have hm_pos : 1 ≤ m := hM1.trans hm
    have hNpow : (0 : ℝ) < (N : ℝ) ^ (m + 1) := by positivity
    have h1 := hM m hm p hp
    have h2 : |(N : ℝ) ^ (m + 1) * diffOp N m u p| ≤ C := by
      calc |(N : ℝ) ^ (m + 1) * diffOp N m u p|
          = |((N : ℝ) ^ (m + 1) * diffOp N m u p - f p) + f p| := by ring_nf
        _ ≤ |(N : ℝ) ^ (m + 1) * diffOp N m u p - f p| + |f p| := abs_add_le _ _
        _ ≤ 1 + max Mf 0 := add_le_add h1.le (hf_bd p)
        _ = C := by ring
    rw [abs_mul, abs_of_pos hNpow, mul_comm] at h2
    exact (le_div_iff₀ hNpow).mpr h2
  have hstep_bd : ∀ k : ℕ, M ≤ k + 1 → ∀ p ∈ VNew N (k + 1),
      |u p - u (mParent (k + 1) p)| ≤ C / (N : ℝ) ^ (k + 2) := by
    intro k hkM p hp
    let w : ShiftSpace N → ℝ := fun q ↦ u q - u (mParent (k + 1) q)
    have hXw : ∀ r ∈ VNew N (k + 1),
        ∑ s ∈ VNew N (k + 1), XMat N (k + 1) r s * w s = diffOp N (k + 1) u r := by
      intro r hr
      have hr_sdiff := mem_VNew_succ_iff.mp hr
      rw [← Finset.add_sum_erase (VNew N (k + 1)) (fun s ↦ XMat N (k + 1) r s * w s) hr,
        XMat_apply hr hr, ite_eq_left rfl]
      have hsub : newDelNbhd N (k + 1) r ⊆ (VNew N (k + 1)).erase r := fun s hs ↦
        Finset.mem_erase.mpr ⟨fun hEq ↦ (mem_delNbhd_iff.mp (mem_newDelNbhd_iff.mp hs).1).2.1 hEq,
          newDelNbhd_subset_VNew (Nat.succ_pos k) r hs⟩
      have hterm : ∀ s ∈ (VNew N (k + 1)).erase r,
          XMat N (k + 1) r s * w s =
            if s ∈ newDelNbhd N (k + 1) r then u s - u (mParent (k + 1) r) else 0 := by
        intro s hs
        rcases Finset.mem_erase.mp hs with ⟨hsr, hsV⟩
        rw [XMat_apply hr hsV, ite_eq_right hsr.symm]
        by_cases hnb : s ∈ newDelNbhd N (k + 1) r
        · rw [ite_eq_left hnb, ite_eq_left hnb, one_mul]
          dsimp [w]
          rw [mParent_eq_of_mem_newDelNbhd hnb]
        · rw [ite_eq_right hnb, ite_eq_right hnb, zero_mul]
      have hfilt : ((VNew N (k + 1)).erase r).filter (fun s ↦ s ∈ newDelNbhd N (k + 1) r) =
          newDelNbhd N (k + 1) r := by
        ext s; simp only [Finset.mem_filter]; exact ⟨And.right, fun h ↦ ⟨hsub h, h⟩⟩
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, hfilt, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, card_newDelNbhd (Nat.succ_pos k) hr_sdiff]
      have hdiff := diffOp_of_mem_VNew_succ u hr
      rw [delNbhd_eq_insert_newDelNbhd (Nat.succ_pos k) hr_sdiff,
        Finset.sum_insert (mParent_notMem_newDelNbhd (Nat.succ_pos k) r)] at hdiff
      dsimp [w]
      have hN1 : 1 ≤ N := by omega
      rw [Nat.cast_sub (by omega : 2 ≤ N)]
      rw [Nat.cast_sub hN1] at hdiff ⊢
      push_cast at hdiff ⊢
      linarith
    have hw_rep : w p = -∑ r ∈ VNew N (k + 1), GMat N (k + 1) p r * diffOp N (k + 1) u r := by
      have hsum :
          ∑ r ∈ VNew N (k + 1), (-GMat N (k + 1) p r) *
            ∑ s ∈ VNew N (k + 1), XMat N (k + 1) r s * w s =
          ∑ r ∈ VNew N (k + 1), (-GMat N (k + 1) p r) * diffOp N (k + 1) u r :=
        Finset.sum_congr rfl fun r hr ↦ by rw [hXw r hr]
      have hrearr :
          ∑ r ∈ VNew N (k + 1), (-GMat N (k + 1) p r) *
            ∑ s ∈ VNew N (k + 1), XMat N (k + 1) r s * w s =
          ∑ s ∈ VNew N (k + 1),
            (∑ r ∈ VNew N (k + 1), XMat N (k + 1) s r * (-GMat N (k + 1) p r)) * w s := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s hs ↦ ?_; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [XMat_symm N (k + 1) r s]; ring
      rw [hrearr] at hsum
      have hterm : ∀ s ∈ VNew N (k + 1),
          (∑ r ∈ VNew N (k + 1), XMat N (k + 1) s r * (-GMat N (k + 1) p r)) * w s =
            if s = p then w p else 0 := by
        intro s hs
        have hsymm :
            ∑ r ∈ VNew N (k + 1), XMat N (k + 1) s r * (-GMat N (k + 1) p r) =
            ∑ r ∈ VNew N (k + 1), XMat N (k + 1) s r * (-GMat N (k + 1) r p) :=
          Finset.sum_congr rfl fun r _ ↦ by rw [GMat_symm N k p r]
        rw [hsymm, XMat_mul_neg_GMat hN k hs hp]
        by_cases hsp : s = p
        · subst hsp; rw [ite_eq_left rfl, ite_eq_left rfl, one_mul]
        · rw [ite_eq_right hsp, ite_eq_right hsp, zero_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', ite_eq_left hp] at hsum
      rw [hsum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hGrow : ∑ r ∈ VNew N (k + 1), GMat N (k + 1) p r = 1 := by
      have hp_sdiff := mem_VNew_succ_iff.mp hp
      rw [← Finset.add_sum_erase (VNew N (k + 1)) (fun r ↦ GMat N (k + 1) p r) hp,
        GMat_diag hp]
      have hsub : newDelNbhd N (k + 1) p ⊆ (VNew N (k + 1)).erase p := fun r hr ↦
        Finset.mem_erase.mpr ⟨fun hEq ↦ (mem_delNbhd_iff.mp (mem_newDelNbhd_iff.mp hr).1).2.1 hEq,
          newDelNbhd_subset_VNew (Nat.succ_pos k) p hr⟩
      have hterm : ∀ r ∈ (VNew N (k + 1)).erase p,
          GMat N (k + 1) p r = if r ∈ newDelNbhd N (k + 1) p then (1 : ℝ) / N else 0 := by
        intro r hr
        rcases Finset.mem_erase.mp hr with ⟨hrp, hrV⟩
        by_cases hnb : r ∈ newDelNbhd N (k + 1) p
        · rw [ite_eq_left hnb, GMat_of_mem_newDelNbhd hp hrV hrp.symm hnb]
        · rw [ite_eq_right hnb, GMat_of_notMem_newDelNbhd hp hrV hrp.symm hnb]
      have hfilt : ((VNew N (k + 1)).erase p).filter (fun r ↦ r ∈ newDelNbhd N (k + 1) p) =
          newDelNbhd N (k + 1) p := by
        ext r; simp only [Finset.mem_filter]; exact ⟨And.right, fun h ↦ ⟨hsub h, h⟩⟩
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul,
        card_newDelNbhd (Nat.succ_pos k) hp_sdiff, Nat.cast_sub hN]
      have hNr : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hNr]
      ring
    calc |u p - u (mParent (k + 1) p)|
        = |w p| := rfl
      _ = |∑ r ∈ VNew N (k + 1), GMat N (k + 1) p r * diffOp N (k + 1) u r| := by
          rw [hw_rep, abs_neg]
      _ ≤ ∑ r ∈ VNew N (k + 1), |GMat N (k + 1) p r * diffOp N (k + 1) u r| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r ∈ VNew N (k + 1), GMat N (k + 1) p r * |diffOp N (k + 1) u r| := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (GMat_nonneg N (k + 1) p r)]
      _ ≤ ∑ r ∈ VNew N (k + 1), GMat N (k + 1) p r * (C / (N : ℝ) ^ (k + 2)) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (GMat_nonneg N (k + 1) p r)
          simpa [Nat.add_assoc] using hdiff_bd (k + 1) hkM r hr
      _ = (∑ r ∈ VNew N (k + 1), GMat N (k + 1) p r) * (C / (N : ℝ) ^ (k + 2)) :=
          (Finset.sum_mul _ _ _).symm
      _ = C / (N : ℝ) ^ (k + 2) := by rw [hGrow, one_mul]
  have hedge_bd : ∀ k : ℕ, M ≤ k + 1 → ∀ p ∈ VSet N (k + 1), ∀ q ∈ delNbhd N (k + 1) p,
      |u p - u q| ≤ 2 * C / (N : ℝ) ^ (k + 2) := by
    intro k hkM p hp q hq
    have hmP_eq : mParent (k + 1) q = mParent (k + 1) p := by
      refine eq_of_mem_VSet_of_eq_prefix (mParent_mem_VSet (Nat.succ_pos k) q)
        (mParent_mem_VSet (Nat.succ_pos k) p) fun i hi ↦ ?_
      have hik : i < k + 1 := Nat.lt_succ_of_le hi
      rw [mParent_apply_of_lt (k + 1) q hik, mParent_apply_of_lt (k + 1) p hik,
        (mem_delNbhd_iff.mp hq).2.2 i hik]
    have hpt_bd : ∀ z ∈ VSet N (k + 1),
        |u z - u (mParent (k + 1) z)| ≤ C / (N : ℝ) ^ (k + 2) := by
      intro z hz
      by_cases hzm : z ∈ VSet N k
      · have hpar_z : mParent (k + 1) z = z := by
          refine eq_of_mem_VSet_of_eq_prefix (by simpa using mParent_mem_VSet (Nat.succ_pos k) z)
            hzm fun i hi ↦ ?_
          rw [mParent_apply_of_lt (k + 1) z (Nat.lt_succ_of_le hi)]
        rw [hpar_z, sub_self, abs_zero]
        exact div_nonneg hC_pos (by positivity)
      · exact hstep_bd k hkM z (mem_VNew_succ_iff.mpr ⟨hz, hzm⟩)
    have hqV : q ∈ VSet N (k + 1) := (mem_delNbhd_iff.mp hq).1
    calc |u p - u q|
        = |(u p - u (mParent (k + 1) p)) - (u q - u (mParent (k + 1) q))| := by
          rw [hmP_eq]; ring_nf
      _ ≤ |u p - u (mParent (k + 1) p)| + |u q - u (mParent (k + 1) q)| := abs_sub _ _
      _ ≤ C / (N : ℝ) ^ (k + 2) + C / (N : ℝ) ^ (k + 2) :=
          add_le_add (hpt_bd p hp) (hpt_bd q hqV)
      _ = 2 * C / (N : ℝ) ^ (k + 2) := by ring
  have hlevel_bd : ∀ i : ℕ, M ≤ i → 1 ≤ i →
      (1 / 2 : ℝ) * ∑ p ∈ VSet N i, ∑ q ∈ delNbhd N i p, (u p - u q) ^ 2 ≤
        2 * C ^ 2 * ((N : ℝ) - 1) * ((N : ℝ)⁻¹) ^ (i + 1) := by
    intro i hiM hi1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi1
    rw [Nat.add_comm 1 k] at hiM ⊢
    have hterm : ∀ p ∈ VSet N (k + 1), ∀ q ∈ delNbhd N (k + 1) p,
        (u p - u q) ^ 2 ≤ (2 * C / (N : ℝ) ^ (k + 2)) ^ 2 := by
      intro p hp q hq
      rw [← sq_abs (u p - u q)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hedge_bd k hiM p hp q hq) 2
    have hsum_le :
        ∑ p ∈ VSet N (k + 1), ∑ q ∈ delNbhd N (k + 1) p, (u p - u q) ^ 2 ≤
        ((N : ℝ) ^ (k + 2)) * ((N : ℝ) - 1) * (2 * C / (N : ℝ) ^ (k + 2)) ^ 2 := by
      calc ∑ p ∈ VSet N (k + 1), ∑ q ∈ delNbhd N (k + 1) p, (u p - u q) ^ 2
          ≤ ∑ p ∈ VSet N (k + 1), ∑ _q ∈ delNbhd N (k + 1) p,
              (2 * C / (N : ℝ) ^ (k + 2)) ^ 2 :=
            Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ hterm p hp q hq
        _ = ∑ p ∈ VSet N (k + 1), ((N - 1 : ℕ) : ℝ) * (2 * C / (N : ℝ) ^ (k + 2)) ^ 2 := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            rw [Finset.sum_const, nsmul_eq_mul, card_delNbhd hp]
        _ = ((N : ℝ) ^ (k + 2)) * ((N : ℝ) - 1) * (2 * C / (N : ℝ) ^ (k + 2)) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, card_VSet, Nat.cast_pow,
              Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
            ring
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc (1 / 2 : ℝ) * ∑ p ∈ VSet N (k + 1), ∑ q ∈ delNbhd N (k + 1) p, (u p - u q) ^ 2
        ≤ (1 / 2 : ℝ) * (((N : ℝ) ^ (k + 2)) * ((N : ℝ) - 1) *
            (2 * C / (N : ℝ) ^ (k + 2)) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 2 * C ^ 2 * ((N : ℝ) - 1) * ((N : ℝ)⁻¹) ^ (k + 2) := by
          rw [inv_pow]
          field_simp [hNne]
  have hN1_nn : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  let B : ℝ := energy N M u + 2 * C ^ 2 * ((N : ℝ) - 1) * (1 - (N : ℝ)⁻¹)⁻¹
  have hEm_le : ∀ n : ℕ, energy N n u ≤ B := by
    intro n
    have hgeom : ∀ m : ℕ,
        ∑ i ∈ Finset.range m, ((N : ℝ)⁻¹) ^ i ≤ (1 - (N : ℝ)⁻¹)⁻¹ := by
      intro m
      have hinv_lt : (N : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hN)
      have hgeom_eq := geom_sum_eq (x := (N : ℝ)⁻¹) hinv_lt.ne m
      rw [hgeom_eq]
      have hpos1 : 0 < 1 - (N : ℝ)⁻¹ := sub_pos.mpr hinv_lt
      have hnum : 1 - ((N : ℝ)⁻¹) ^ m ≤ 1 := by
        linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹) m]
      rw [← neg_div_neg_eq, neg_sub, neg_sub, div_le_iff₀ hpos1, inv_mul_cancel₀ hpos1.ne']
      exact hnum
    rcases le_total n M with hnM | hMn
    · have hinv_lt : (N : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hN)
      have hpos1 : 0 < 1 - (N : ℝ)⁻¹ := sub_pos.mpr hinv_lt
      have h0 : 0 ≤ 2 * C ^ 2 * ((N : ℝ) - 1) * (1 - (N : ℝ)⁻¹)⁻¹ := by positivity
      exact (energy_mono hnM u).trans (le_add_of_nonneg_right h0)
    · have hsplit : Finset.Icc 1 n = Finset.Icc 1 M ∪ Finset.Icc (M + 1) n := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Icc (M + 1) n) := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        simp only [Finset.mem_Icc] at hi1 hi2; omega
      have hsum_Icc :
          energy N n u = energy N M u +
            (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc (M + 1) n,
              ∑ p ∈ VSet N i, ∑ q ∈ delNbhd N i p, (u p - u q) ^ 2 := by
        rw [energy_eq_sum_Icc N n u, energy_eq_sum_Icc N M u, hsplit, Finset.sum_union hdisj]
        ring
      rw [hsum_Icc, Finset.mul_sum]
      have htail :
          ∑ i ∈ Finset.Icc (M + 1) n,
            (1 / 2 : ℝ) * ∑ p ∈ VSet N i, ∑ q ∈ delNbhd N i p, (u p - u q) ^ 2 ≤
          2 * C ^ 2 * ((N : ℝ) - 1) * (1 - (N : ℝ)⁻¹)⁻¹ := by
        calc ∑ i ∈ Finset.Icc (M + 1) n,
              (1 / 2 : ℝ) * ∑ p ∈ VSet N i, ∑ q ∈ delNbhd N i p, (u p - u q) ^ 2
            ≤ ∑ i ∈ Finset.Icc (M + 1) n,
                2 * C ^ 2 * ((N : ℝ) - 1) * ((N : ℝ)⁻¹) ^ (i + 1) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hi' := Finset.mem_Icc.mp hi
              exact hlevel_bd i (by omega) (by omega)
          _ = 2 * C ^ 2 * ((N : ℝ) - 1) *
                ∑ i ∈ Finset.Icc (M + 1) n, ((N : ℝ)⁻¹) ^ (i + 1) := by
              rw [Finset.mul_sum]
          _ ≤ 2 * C ^ 2 * ((N : ℝ) - 1) * (1 - (N : ℝ)⁻¹)⁻¹ := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hsub : Finset.Icc (M + 1) n ⊆ Finset.range (n + 1) := fun i hi ↦
                Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
              calc ∑ i ∈ Finset.Icc (M + 1) n, ((N : ℝ)⁻¹) ^ (i + 1)
                  ≤ ∑ i ∈ Finset.range (n + 1), ((N : ℝ)⁻¹) ^ (i + 1) :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
                _ ≤ ∑ i ∈ Finset.range (n + 1), ((N : ℝ)⁻¹) ^ i := by
                    refine Finset.sum_le_sum fun i _ ↦ ?_
                    rw [pow_succ]
                    exact mul_le_of_le_one_right (by positivity)
                      (inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N by omega)))
                _ ≤ (1 - (N : ℝ)⁻¹)⁻¹ := hgeom (n + 1)
      linarith
  rw [dirichletEnergy_def]
  exact (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (hEm_le n)).trans_lt ENNReal.ofReal_lt_top

/-- The finite-energy domain `domEnergy N` is contained in `{ u | Continuous u }`. -/
theorem domEnergy_subset_continuous (N : ℕ) :
    domEnergy N ⊆ { u : ShiftSpace N → ℝ | Continuous u } :=
  fun _ hu ↦ hu.1

/-- Density of `domLaplacian N` and `domEnergy N` in `{ u | Continuous u }` with respect to the
uniform metric: for every `u ∈ C(Σ_N^+)` and `ε > 0`, there exists a harmonic function
`h ∈ domLaplacian N` (hence `h ∈ domEnergy N`) with `∀ x, |u x - h x| < ε`. -/
theorem exists_harmonic_uniform_lt {N : ℕ} {u : ShiftSpace N → ℝ} (hu : Continuous u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ShiftSpace N → ℝ,
      IsHarmonic N h ∧ h ∈ domLaplacian N ∧ h ∈ domEnergy N ∧
        ∀ x : ShiftSpace N, |u x - h x| < ε := by
  have hunif := Metric.tendstoUniformly_iff.mp (tendstoUniformly_energyMinimizerExt hu) ε hε
  obtain ⟨m, hm⟩ := hunif.exists
  refine ⟨energyMinimizerExt N m u, ?_, ⟨0, ?_⟩, energyMinimizerExt_mem_domEnergy N m u,
    fun x ↦ ?_⟩
  · exact hasLaplacian_zero_of_isEnergyMinimizer (isEnergyMinimizer_energyMinimizerExt N m u)
  · exact hasLaplacian_zero_of_isEnergyMinimizer (isEnergyMinimizer_energyMinimizerExt N m u)
  · simpa [Real.dist_eq] using hm x

end Laplacian

end Papers.arxiv_1907_09139

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Calogero, Farrin Payandeh, "Two
   Peculiar Classes of Solvable Systems Featuring 2 Dependent Variables Evolving in
   Discrete-Time via 2 Nonlinearly-Coupled First-Order Recursion Relations", arXiv:1904.02150
   (v1), https://arxiv.org/abs/1904.02150v1, DOI: https://doi.org/10.1080/14029251.2019.1640460.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1904_02150.Defs
public import Papers.arxiv_1904_02150.CoefficientSystem
public import Papers.arxiv_1904_02150.CubicSystems
public import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear Variable Transformation for the Second Main Discrete-Time System

Formalization of Section 3 (Part A, `main.tex` lines 730--825) in Calogero and Payandeh
(`arXiv:1904.02150v1`): the invertible linear change of variables (`zx`) as
`(ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)`, covariance between `cubicStep` and `linChangeStep`, repaired closed-form
forward and converse solvability ($k \neq 0$ and $k > 0$), $k = \pm 1$ specializations, and
non-degenerate errata counterexamples, proved under standard Lean axioms.

## Main declarations

* `linChangeInverse_linChangeForward`, `linChangeForward_linChangeInverse`, `linChangeEquiv`:
  Two-sided inverse identities and `(ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)` linear equivalence (`zx`).
* `linChangeF_comp_linChangeForward`, `linChangeForward_cubicStep`,
  `linChangeInverse_linChangeStep`, `linChangeEquiv_cubicStep`:
  Exact linear-form evaluation and step covariance between `cubicStep` and `linChangeStep`.
* `linChangeStep_ivp_sol`, `linChangeStep_ivp_sol_of_pos`, `linChangeBranchSol`,
  `linChangeStep_ivp_converse`, `linChangeStep_ivp_converse_of_pos`,
  `linChangeStep_distinct_branches`, `linChangeStep_nonvacuity`:
  Closed-form solvability, converse trajectories, branch distinctness, and non-vacuity.
* `linChangeEta1`, `linChangeEta2`, `linChangeQuadCoeff1`..`3`, `linChangeStep_one_quadForm`,
  `linChangeStep_neg_one_eq`, `linChangeEta2Paper_eq_linChangeEta2`, and errata witnesses
  (`linChangeEta1Paper_literal_counterexample`, `linChangeStepPaper_literal_counterexample`,
  `linChangeNegOnePaper_literal_counterexample`).

## Source correspondence & errata

* `main.tex` lines 740--825 (`zx`, `f12`, `theta`, `landa12`). Discrepancies in lines 771--824:
  (i) `linChangeFPaper` uses indices $1, 0$ and $+ \cdots A_{12}$; (ii) lines 792, 796 write
  $\eta_1, \dots, \eta_4$ for $\eta_{11}, \eta_{21}, \eta_{12}, \eta_{22}$; (iii) line 809 uses
  $-\theta_{1; 1, n; n} A_{21}$ in `linChangeEta1Paper` (line 812 for $\eta_{n2}$ is exact); and
  (iv) line 820 swaps the $k = -1$ denominator to $\lambda_1 z_1 + \lambda_2 z_2$.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_1904_02150

/-! ### Invertible Linear Change of Variables (`zx`) on `(ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)` -/

/-- When `linChangeDet A11 A12 A21 A22 ≠ 0`, `linChangeInverse` is a left inverse to
`linChangeForward`. -/
theorem linChangeInverse_linChangeForward {A11 A12 A21 A22 : ℂ}
    (hD : linChangeDet A11 A12 A21 A22 ≠ 0) (x : ℂ × ℂ) :
    linChangeInverse A11 A12 A21 A22 (linChangeForward A11 A12 A21 A22 x) = x := by
  have hD' : A11 * A22 - A12 * A21 ≠ 0 := by simpa only [linChangeDet_apply] using hD
  ext <;> simp only [linChangeInverse_fst, linChangeInverse_snd, linChangeForward_fst,
    linChangeForward_snd, linChangeDet_apply] <;>
    [rw [show A22 * (A11 * x.1 + A12 * x.2) - A12 * (A21 * x.1 + A22 * x.2) =
      (A11 * A22 - A12 * A21) * x.1 by ring];
     rw [show -A21 * (A11 * x.1 + A12 * x.2) + A11 * (A21 * x.1 + A22 * x.2) =
      (A11 * A22 - A12 * A21) * x.2 by ring]] <;>
    exact mul_div_cancel_left₀ _ hD'

/-- When `linChangeDet A11 A12 A21 A22 ≠ 0`, `linChangeInverse` is a right inverse to
`linChangeForward`. -/
theorem linChangeForward_linChangeInverse {A11 A12 A21 A22 : ℂ}
    (hD : linChangeDet A11 A12 A21 A22 ≠ 0) (z : ℂ × ℂ) :
    linChangeForward A11 A12 A21 A22 (linChangeInverse A11 A12 A21 A22 z) = z := by
  have hD' : A11 * A22 - A12 * A21 ≠ 0 := by simpa only [linChangeDet_apply] using hD
  ext <;> simp only [linChangeForward_fst, linChangeForward_snd, linChangeInverse_fst,
    linChangeInverse_snd, linChangeDet_apply] <;>
    [rw [show A11 * ((A22 * z.1 - A12 * z.2) / (A11 * A22 - A12 * A21)) +
        A12 * ((-A21 * z.1 + A11 * z.2) / (A11 * A22 - A12 * A21)) =
      ((A11 * A22 - A12 * A21) * z.1) / (A11 * A22 - A12 * A21) by ring];
     rw [show A21 * ((A22 * z.1 - A12 * z.2) / (A11 * A22 - A12 * A21)) +
        A22 * ((-A21 * z.1 + A11 * z.2) / (A11 * A22 - A12 * A21)) =
      ((A11 * A22 - A12 * A21) * z.2) / (A11 * A22 - A12 * A21) by ring]] <;>
    exact mul_div_cancel_left₀ _ hD'

/-- Canonical `ℂ`-linear equivalence `(ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)` realizing `zx` whenever
`linChangeDet A11 A12 A21 A22 ≠ 0`. -/
noncomputable def linChangeEquiv (A11 A12 A21 A22 : ℂ)
    (hD : linChangeDet A11 A12 A21 A22 ≠ 0) : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ) where
  toFun := linChangeForward A11 A12 A21 A22
  invFun := linChangeInverse A11 A12 A21 A22
  map_add' x y := by
    ext <;> simp only [linChangeForward_fst, linChangeForward_snd, Prod.fst_add, Prod.snd_add] <;>
      ring
  map_smul' c x := by
    ext <;> simp only [linChangeForward_fst, linChangeForward_snd, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, RingHom.id_apply] <;> ring
  left_inv := linChangeInverse_linChangeForward hD
  right_inv := linChangeForward_linChangeInverse hD

@[simp] theorem linChangeEquiv_apply (A11 A12 A21 A22 : ℂ)
    (hD : linChangeDet A11 A12 A21 A22 ≠ 0) (x : ℂ × ℂ) :
    linChangeEquiv A11 A12 A21 A22 hD x = linChangeForward A11 A12 A21 A22 x := by rfl

@[simp] theorem linChangeEquiv_symm_apply (A11 A12 A21 A22 : ℂ)
    (hD : linChangeDet A11 A12 A21 A22 ≠ 0) (z : ℂ × ℂ) :
    (linChangeEquiv A11 A12 A21 A22 hD).symm z = linChangeInverse A11 A12 A21 A22 z := by rfl

/-- Characterization of `linChangeForward x = z` via `linChangeInverse`. -/
theorem linChangeForward_eq_iff {A11 A12 A21 A22 : ℂ} (hD : linChangeDet A11 A12 A21 A22 ≠ 0)
    (x z : ℂ × ℂ) :
    linChangeForward A11 A12 A21 A22 x = z ↔ x = linChangeInverse A11 A12 A21 A22 z :=
  (linChangeEquiv A11 A12 A21 A22 hD).eq_symm_apply.symm

/-- Injectivity of `linChangeForward` whenever `linChangeDet A11 A12 A21 A22 ≠ 0`. -/
theorem linChangeForward_inj {A11 A12 A21 A22 : ℂ} (hD : linChangeDet A11 A12 A21 A22 ≠ 0) :
    Function.Injective (linChangeForward A11 A12 A21 A22) :=
  (linChangeEquiv A11 A12 A21 A22 hD).injective

/-- Expressing $2 x_1 + x_2$ in `z`-coordinates via `linChangeLambda1` and `linChangeLambda2`. -/
theorem two_mul_linChangeInverse_add (A11 A12 A21 A22 : ℂ) (z : ℂ × ℂ) :
    2 * (linChangeInverse A11 A12 A21 A22 z).1 + (linChangeInverse A11 A12 A21 A22 z).2 =
      (linChangeLambda2 A21 A22 * z.1 + linChangeLambda1 A11 A12 * z.2) /
        linChangeDet A11 A12 A21 A22 := by
  simp only [linChangeInverse_fst, linChangeInverse_snd, linChangeLambda1_apply,
    linChangeLambda2_apply]; ring

/-- Forward identity relating the $\lambda$-combination in `z` to $D (2 x_1 + x_2)$. -/
theorem linChangeLambda_comp_linChangeForward (A11 A12 A21 A22 : ℂ) (x : ℂ × ℂ) :
    linChangeLambda2 A21 A22 * (linChangeForward A11 A12 A21 A22 x).1 +
        linChangeLambda1 A11 A12 * (linChangeForward A11 A12 A21 A22 x).2 =
      linChangeDet A11 A12 A21 A22 * (2 * x.1 + x.2) := by
  simp only [linChangeLambda1_apply, linChangeLambda2_apply, linChangeForward_fst,
    linChangeForward_snd, linChangeDet_apply]; ring

/-! ### Exact Step Covariance Between `cubicStep` and `linChangeStep` -/

/-- Exact evaluation of `linChangeF` along `linChangeForward` for every index `n : ℕ`. -/
theorem linChangeF_comp_linChangeForward (a b S A11 A12 A21 A22 : ℂ) (k : ℤ) (n : ℕ)
    (x : ℂ × ℂ) :
    linChangeF a b S A11 A12 A21 A22 k n (linChangeForward A11 A12 A21 A22 x) =
      linChangeDet A11 A12 A21 A22 *
        ((-1 : ℂ) ^ k * a * (2 * x.1 + x.2) +
          (-1 : ℂ) ^ n * (n : ℂ) * S * b * (x.1 - x.2)) := by
  simp only [linChangeF_apply, linChangeForward_fst, linChangeForward_snd, linChangeDet_apply,
    thetaParam_apply, pow_succ]; ring

private lemma linChange_step_alg (D w : ℂ) (k : ℤ) (term1 term2 C1 C2 : ℂ)
    (hD : D ^ (-(k + 1)) * D ^ k * D = 1) :
    C1 * (w ^ k * term1) + C2 * (w ^ k * term2) =
      D ^ (-(k + 1)) * (D ^ k * w ^ k) * (C1 * (D * term1) + C2 * (D * term2)) := by
  rw [show D ^ (-(k + 1)) * (D ^ k * w ^ k) * (C1 * (D * term1) + C2 * (D * term2)) =
    (D ^ (-(k + 1)) * D ^ k * D) * (C1 * (w ^ k * term1) + C2 * (w ^ k * term2)) by ring, hD,
    one_mul]

/-- Exact step covariance conjugating `cubicStep` to `linChangeStep` under `linChangeForward` for
all integers $k \in \mathbb{Z}$ and all $x \in \mathbb{C} \times \mathbb{C}$ when
`linChangeDet ≠ 0`. -/
theorem linChangeForward_cubicStep (a b S : ℂ) {A11 A12 A21 A22 : ℂ}
    (hD : linChangeDet A11 A12 A21 A22 ≠ 0) (k : ℤ) (x : ℂ × ℂ) :
    linChangeForward A11 A12 A21 A22 (cubicStep a b S k x) =
      linChangeStep a b S A11 A12 A21 A22 k (linChangeForward A11 A12 A21 A22 x) := by
  have hlin : (2 * A22 - A21) * (linChangeForward A11 A12 A21 A22 x).1 +
        (A11 - 2 * A12) * (linChangeForward A11 A12 A21 A22 x).2 =
      linChangeDet A11 A12 A21 A22 * (2 * x.1 + x.2) := by
    simp only [linChangeForward_fst, linChangeForward_snd, linChangeDet_apply]; ring
  have hf1 : linChangeF a b S A11 A12 A21 A22 k 1 (linChangeForward A11 A12 A21 A22 x) =
      linChangeDet A11 A12 A21 A22 *
        ((-1 : ℂ) ^ k * a * (2 * x.1 + x.2) - S * b * (x.1 - x.2)) := by
    rw [linChangeF_comp_linChangeForward]; simp only [Nat.cast_one, pow_one, mul_one]; ring
  have hf2 : linChangeF a b S A11 A12 A21 A22 k 2 (linChangeForward A11 A12 A21 A22 x) =
      linChangeDet A11 A12 A21 A22 *
        ((-1 : ℂ) ^ k * a * (2 * x.1 + x.2) + 2 * S * b * (x.1 - x.2)) := by
    rw [linChangeF_comp_linChangeForward]; simp only [Nat.cast_ofNat, neg_one_sq, one_mul]
  have hD_pow : linChangeDet A11 A12 A21 A22 ^ (-(k + 1)) * linChangeDet A11 A12 A21 A22 ^ k *
      linChangeDet A11 A12 A21 A22 = 1 := by
    rw [← zpow_add₀ hD, show -(k + 1) + k = -1 by ring, zpow_neg_one, inv_mul_cancel₀ hD]
  ext
  · rw [linChangeForward_fst, cubicStep_fst, cubicStep_snd, linChangeStep_fst, hlin, mul_zpow,
      hf1, hf2]; exact linChange_step_alg _ _ k _ _ A11 A12 hD_pow
  · rw [linChangeForward_snd, cubicStep_fst, cubicStep_snd, linChangeStep_snd, hlin, mul_zpow,
      hf1, hf2]; exact linChange_step_alg _ _ k _ _ A21 A22 hD_pow

/-- Inverse covariance conjugating `linChangeStep` back to `cubicStep` via `linChangeInverse`
whenever `linChangeDet A11 A12 A21 A22 ≠ 0`. -/
theorem linChangeInverse_linChangeStep (a b S : ℂ) {A11 A12 A21 A22 : ℂ}
    (hD : linChangeDet A11 A12 A21 A22 ≠ 0) (k : ℤ) (z : ℂ × ℂ) :
    linChangeInverse A11 A12 A21 A22 (linChangeStep a b S A11 A12 A21 A22 k z) =
      cubicStep a b S k (linChangeInverse A11 A12 A21 A22 z) := by
  have h := congrArg (linChangeInverse A11 A12 A21 A22)
    (linChangeForward_cubicStep a b S hD k (linChangeInverse A11 A12 A21 A22 z))
  rw [linChangeInverse_linChangeForward hD, linChangeForward_linChangeInverse hD] at h
  exact h.symm

/-- Covariance expressed directly in terms of the linear equivalence `linChangeEquiv`. -/
theorem linChangeEquiv_cubicStep (a b S : ℂ) {A11 A12 A21 A22 : ℂ}
    (hD : linChangeDet A11 A12 A21 A22 ≠ 0) (k : ℤ) (x : ℂ × ℂ) :
    linChangeEquiv A11 A12 A21 A22 hD (cubicStep a b S k x) =
      linChangeStep a b S A11 A12 A21 A22 k (linChangeEquiv A11 A12 A21 A22 hD x) := by
  simp only [linChangeEquiv_apply]
  exact linChangeForward_cubicStep a b S hD k x

/-! ### Closed-Form Initial-Value Solvability for `linChangeStep` -/

private lemma linChange_inv_evolvesBy {a b A11 A12 A21 A22 : ℂ} {k : ℤ} {S : ℕ → ℂ}
    {z : ℕ → ℂ × ℂ} (hD : linChangeDet A11 A12 A21 A22 ≠ 0)
    (hz : EvolvesBy (fun ℓ ↦ linChangeStep a b (S ℓ) A11 A12 A21 A22 k) z) :
    EvolvesBy (fun ℓ ↦ cubicStep a b (S ℓ) k)
      (fun ℓ ↦ linChangeInverse A11 A12 A21 A22 (z ℓ)) :=
  (evolvesBy_iff _ _).mpr fun ℓ ↦ by
    rw [(evolvesBy_iff _ _).mp hz ℓ, linChangeInverse_linChangeStep _ _ _ hD]

/-- Repaired forward closed-form solvability theorem for `linChangeStep` ($k \neq 0$):
every trajectory solving `linChangeStep` is given by `linChangeForward` applied to
`cubicRootFormula (±1)` along `coeffSolSpec`, with distinct branches if $x_{0,1} \neq x_{0,2}$. -/
theorem linChangeStep_ivp_sol {a b A11 A12 A21 A22 : ℂ} {k : ℤ} {S : ℕ → ℂ} {z0 : ℂ × ℂ}
    {z : ℕ → ℂ × ℂ} (hD : linChangeDet A11 A12 A21 A22 ≠ 0) (hk : k ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : (a / b) ^ 2 ≠ 1)
    (hw0 : 2 * (linChangeInverse A11 A12 A21 A22 z0).1 +
      (linChangeInverse A11 A12 A21 A22 z0).2 ≠ 0)
    (hS : IsSignSeq S) (hz0 : z 0 = z0)
    (hz : EvolvesBy (fun ℓ ↦ linChangeStep a b (S ℓ) A11 A12 A21 A22 k) z) :
    let x0 := linChangeInverse A11 A12 A21 A22 z0
    let y := coeffSolSpec (3 * a) (3 * b) (3 * (a ^ 2 - b ^ 2)) k (cubicVieta12 x0)
    (∀ ℓ, cubicVieta12 (linChangeInverse A11 A12 A21 A22 (z ℓ)) = y ℓ) ∧
      (∀ ℓ, z ℓ = linChangeForward A11 A12 A21 A22 (cubicRootFormula 1 (y ℓ)) ∨
        z ℓ = linChangeForward A11 A12 A21 A22 (cubicRootFormula (-1) (y ℓ))) ∧
      (x0.1 ≠ x0.2 → ∀ ℓ, (y ℓ).1 ^ 2 - 3 * (y ℓ).2 ≠ 0 ∧
        (linChangeInverse A11 A12 A21 A22 (z ℓ)).1 ≠
          (linChangeInverse A11 A12 A21 A22 (z ℓ)).2 ∧
        linChangeForward A11 A12 A21 A22 (cubicRootFormula 1 (y ℓ)) ≠
          linChangeForward A11 A12 A21 A22 (cubicRootFormula (-1) (y ℓ))) := by
  have hprop := proposition_2_4_repaired hk ha hb hab hw0 hS (congrArg _ hz0)
    (linChange_inv_evolvesBy hD hz)
  refine ⟨hprop.1, fun ℓ ↦ ?_, fun hdiff ℓ ↦ ?_⟩
  · rcases hprop.2.1 ℓ with h1 | h1 <;>
      [exact Or.inl ((linChangeForward_eq_iff hD _ (z ℓ)).mpr h1.symm).symm;
       exact Or.inr ((linChangeForward_eq_iff hD _ (z ℓ)).mpr h1.symm).symm]
  · exact ⟨(hprop.2.2 hdiff ℓ).1, (hprop.2.2 hdiff ℓ).2.1,
      fun heq ↦ (hprop.2.2 hdiff ℓ).2.2 (linChangeForward_inj hD heq)⟩

/-- Polynomial-exponent counterpart of `linChangeStep_ivp_sol` for $k > 0$: requires only
`linChangeDet ≠ 0`, `b ≠ 0`, and `(a / b)^2 ≠ 1`. -/
theorem linChangeStep_ivp_sol_of_pos (a : ℂ) {b A11 A12 A21 A22 : ℂ} {k : ℤ} {S : ℕ → ℂ}
    {z0 : ℂ × ℂ} {z : ℕ → ℂ × ℂ} (hD : linChangeDet A11 A12 A21 A22 ≠ 0) (hk : 0 < k)
    (hb : b ≠ 0) (hab : (a / b) ^ 2 ≠ 1) (hS : IsSignSeq S) (hz0 : z 0 = z0)
    (hz : EvolvesBy (fun ℓ ↦ linChangeStep a b (S ℓ) A11 A12 A21 A22 k) z) :
    let x0 := linChangeInverse A11 A12 A21 A22 z0
    let y := coeffSolSpec (3 * a) (3 * b) (3 * (a ^ 2 - b ^ 2)) k (cubicVieta12 x0)
    (∀ ℓ, cubicVieta12 (linChangeInverse A11 A12 A21 A22 (z ℓ)) = y ℓ) ∧
      (∀ ℓ, z ℓ = linChangeForward A11 A12 A21 A22 (cubicRootFormula 1 (y ℓ)) ∨
        z ℓ = linChangeForward A11 A12 A21 A22 (cubicRootFormula (-1) (y ℓ))) := by
  have hprop := proposition_2_4_repaired_of_pos a hk hb hab hS
    (congrArg (linChangeInverse A11 A12 A21 A22) hz0) (linChange_inv_evolvesBy hD hz)
  refine ⟨hprop.1, fun ℓ ↦ ?_⟩
  rcases hprop.2 ℓ with h1 | h1 <;>
    [exact Or.inl ((linChangeForward_eq_iff hD _ (z ℓ)).mpr h1.symm).symm;
     exact Or.inr ((linChangeForward_eq_iff hD _ (z ℓ)).mpr h1.symm).symm]

/-- Closed-form branch trajectory for `linChangeStep` via `cubicBranchSol`. -/
noncomputable def linChangeBranchSol (a b A11 A12 A21 A22 : ℂ) (k : ℤ) (T : ℕ → ℂ)
    (z0 : ℂ × ℂ) (ℓ : ℕ) : ℂ × ℂ :=
  linChangeForward A11 A12 A21 A22
    (cubicBranchSol a b k T (linChangeInverse A11 A12 A21 A22 z0) ℓ)

@[simp] theorem linChangeBranchSol_apply (a b A11 A12 A21 A22 : ℂ) (k : ℤ) (T : ℕ → ℂ)
    (z0 : ℂ × ℂ) (ℓ : ℕ) :
    linChangeBranchSol a b A11 A12 A21 A22 k T z0 ℓ =
      linChangeForward A11 A12 A21 A22
        (cubicBranchSol a b k T (linChangeInverse A11 A12 A21 A22 z0) ℓ) := by rfl

/-- Initial value of `linChangeBranchSol` at $\ell = 0$ when `linChangeDet ≠ 0`. -/
theorem linChangeBranchSol_zero (a b : ℂ) {A11 A12 A21 A22 : ℂ}
    (hD : linChangeDet A11 A12 A21 A22 ≠ 0) (k : ℤ) (T : ℕ → ℂ) (z0 : ℂ × ℂ) :
    linChangeBranchSol a b A11 A12 A21 A22 k T z0 0 = z0 := by
  rw [linChangeBranchSol_apply, cubicBranchSol_zero, linChangeForward_linChangeInverse hD]

/-- Closed-form expression for `linChangeBranchSol` at step $\ell + 1$. -/
theorem linChangeBranchSol_succ (a b A11 A12 A21 A22 : ℂ) (k : ℤ) (T : ℕ → ℂ)
    (z0 : ℂ × ℂ) (ℓ : ℕ) :
    linChangeBranchSol a b A11 A12 A21 A22 k T z0 (ℓ + 1) =
      linChangeForward A11 A12 A21 A22 (cubicRootFormula (T ℓ)
        (coeffSolSpec (3 * a) (3 * b) (3 * (a ^ 2 - b ^ 2)) k
          (cubicVieta12 (linChangeInverse A11 A12 A21 A22 z0)) (ℓ + 1))) := by
  rw [linChangeBranchSol_apply, cubicBranchSol_succ]

private lemma linChange_branch_evolvesBy {a b A11 A12 A21 A22 : ℂ} {k : ℤ} {T S : ℕ → ℂ}
    {z0 : ℂ × ℂ} (hD : linChangeDet A11 A12 A21 A22 ≠ 0)
    (hx : EvolvesBy (fun ℓ ↦ cubicStep a b (S ℓ) k)
      (cubicBranchSol a b k T (linChangeInverse A11 A12 A21 A22 z0))) :
    EvolvesBy (fun ℓ ↦ linChangeStep a b (S ℓ) A11 A12 A21 A22 k)
      (linChangeBranchSol a b A11 A12 A21 A22 k T z0) :=
  (evolvesBy_iff _ _).mpr fun ℓ ↦ by
    simp only [linChangeBranchSol_apply, (evolvesBy_iff _ _).mp hx ℓ,
      linChangeForward_cubicStep _ _ _ hD]

/-- Converse to `linChangeStep_ivp_sol`: any `T` induces a trajectory solving `linChangeStep`. -/
theorem linChangeStep_ivp_converse {a b A11 A12 A21 A22 : ℂ} {k : ℤ} (T : ℕ → ℂ) {z0 : ℂ × ℂ}
    (hD : linChangeDet A11 A12 A21 A22 ≠ 0) (hk : k ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : (a / b) ^ 2 ≠ 1)
    (hw0 : 2 * (linChangeInverse A11 A12 A21 A22 z0).1 +
      (linChangeInverse A11 A12 A21 A22 z0).2 ≠ 0) (hT : IsSignSeq T) :
    linChangeBranchSol a b A11 A12 A21 A22 k T z0 0 = z0 ∧ ∃ S : ℕ → ℂ, IsSignSeq S ∧
      EvolvesBy (fun ℓ ↦ linChangeStep a b (S ℓ) A11 A12 A21 A22 k)
        (linChangeBranchSol a b A11 A12 A21 A22 k T z0) := by
  rcases proposition_2_4_repaired_converse T hk ha hb hab hw0 hT with ⟨_, S, hS, hx⟩
  exact ⟨linChangeBranchSol_zero a b hD k T z0, S, hS, linChange_branch_evolvesBy hD hx⟩

/-- Positive-$k$ converse to `linChangeStep_ivp_sol_of_pos`. -/
theorem linChangeStep_ivp_converse_of_pos (a : ℂ) {b A11 A12 A21 A22 : ℂ} {k : ℤ}
    (T : ℕ → ℂ) {z0 : ℂ × ℂ} (hD : linChangeDet A11 A12 A21 A22 ≠ 0) (hk : 0 < k)
    (hb : b ≠ 0) (hab : (a / b) ^ 2 ≠ 1) (hT : IsSignSeq T) :
    linChangeBranchSol a b A11 A12 A21 A22 k T z0 0 = z0 ∧ ∃ S : ℕ → ℂ, IsSignSeq S ∧
      EvolvesBy (fun ℓ ↦ linChangeStep a b (S ℓ) A11 A12 A21 A22 k)
        (linChangeBranchSol a b A11 A12 A21 A22 k T z0) := by
  rcases proposition_2_4_repaired_converse_of_pos (x0 := linChangeInverse A11 A12 A21 A22 z0)
      a T hk hb hab hT with ⟨_, S, hS, hx⟩
  exact ⟨linChangeBranchSol_zero a b hD k T z0, S, hS, linChange_branch_evolvesBy hD hx⟩

/-- Distinctness of the constant $+1$ and $-1$ closed-form branches of `linChangeBranchSol` at
all $\ell \ge 1$ when $x_{0,1} \neq x_{0,2}$. -/
theorem linChangeStep_distinct_branches {a b A11 A12 A21 A22 : ℂ} {k : ℤ} {z0 : ℂ × ℂ}
    (hD : linChangeDet A11 A12 A21 A22 ≠ 0) (hk : k ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : (a / b) ^ 2 ≠ 1)
    (hw0 : 2 * (linChangeInverse A11 A12 A21 A22 z0).1 +
      (linChangeInverse A11 A12 A21 A22 z0).2 ≠ 0)
    (hdiff : (linChangeInverse A11 A12 A21 A22 z0).1 ≠
      (linChangeInverse A11 A12 A21 A22 z0).2) :
    let zPos := linChangeBranchSol a b A11 A12 A21 A22 k (fun _ ↦ 1) z0
    let zNeg := linChangeBranchSol a b A11 A12 A21 A22 k (fun _ ↦ -1) z0
    zPos 0 = z0 ∧ zNeg 0 = z0 ∧
      (∃ S : ℕ → ℂ, IsSignSeq S ∧
        EvolvesBy (fun ℓ ↦ linChangeStep a b (S ℓ) A11 A12 A21 A22 k) zPos) ∧
      (∃ S : ℕ → ℂ, IsSignSeq S ∧
        EvolvesBy (fun ℓ ↦ linChangeStep a b (S ℓ) A11 A12 A21 A22 k) zNeg) ∧
      (∀ ℓ, (linChangeInverse A11 A12 A21 A22 (zPos ℓ)).1 ≠
          (linChangeInverse A11 A12 A21 A22 (zPos ℓ)).2 ∧
        (linChangeInverse A11 A12 A21 A22 (zNeg ℓ)).1 ≠
          (linChangeInverse A11 A12 A21 A22 (zNeg ℓ)).2) ∧ (∀ ℓ, 1 ≤ ℓ → zPos ℓ ≠ zNeg ℓ) := by
  rcases proposition_2_4_distinct_branches hk ha hb hab hw0 hdiff with
    ⟨_, _, ⟨S1, hS1, hx1⟩, ⟨S2, hS2, hx2⟩, hroot, hne⟩
  refine ⟨linChangeBranchSol_zero a b hD k _ z0, linChangeBranchSol_zero a b hD k _ z0,
    ⟨S1, hS1, linChange_branch_evolvesBy hD hx1⟩, ⟨S2, hS2, linChange_branch_evolvesBy hD hx2⟩,
    fun ℓ ↦ by simpa only [linChangeBranchSol_apply, linChangeInverse_linChangeForward hD]
      using hroot ℓ, fun ℓ hℓ heq ↦ hne ℓ hℓ (linChangeForward_inj hD heq)⟩

/-- Joint non-vacuity witness for `linChangeStep_ivp_sol` on a non-diagonal matrix (`det = 1`). -/
theorem linChangeStep_nonvacuity :
    let S : ℕ → ℂ := fun _ ↦ 1
    let z0 : ℂ × ℂ := (4, 3)
    let z : ℕ → ℂ × ℂ := fun ℓ ↦ Nat.iterate (linChangeStep 1 2 1 2 1 1 1 1) ℓ z0
    linChangeDet 2 1 1 1 ≠ 0 ∧ (1 : ℤ) ≠ 0 ∧ (1 : ℂ) ≠ 0 ∧ (2 : ℂ) ≠ 0 ∧ ((1 : ℂ) / 2) ^ 2 ≠ 1 ∧
      2 * (linChangeInverse 2 1 1 1 z0).1 + (linChangeInverse 2 1 1 1 z0).2 ≠ 0 ∧
      (linChangeInverse 2 1 1 1 z0).1 ≠ (linChangeInverse 2 1 1 1 z0).2 ∧
      IsSignSeq S ∧ z 0 = z0 ∧ EvolvesBy (fun ℓ ↦ linChangeStep 1 2 (S ℓ) 2 1 1 1 1) z := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_,
    (isSignSeq_iff _).mpr fun _ ↦ isSign_one, rfl,
    (evolvesBy_iff _ _).mpr fun ℓ ↦ Function.iterate_succ_apply' _ ℓ (4, 3)⟩ <;>
  · simp only [linChangeInverse_fst, linChangeInverse_snd, linChangeDet_apply]; norm_num

/-! ### Special Cases $k = 1$ and $k = -1$ and Section 3 Errata Counterexamples -/

/-- Exact $\eta_{n1} = \theta_{1; 2, n; n} A_{22} - \theta_{1; 1, n; n+1} A_{21}$ ($k = 1$). -/
noncomputable def linChangeEta1 (a b S A21 A22 : ℂ) (n : ℕ) : ℂ :=
  thetaParam a b S 1 2 n n * A22 - thetaParam a b S 1 1 n (n + 1) * A21

@[simp] theorem linChangeEta1_apply (a b S A21 A22 : ℂ) (n : ℕ) :
    linChangeEta1 a b S A21 A22 n =
      thetaParam a b S 1 2 n n * A22 - thetaParam a b S 1 1 n (n + 1) * A21 := by rfl

/-- Exact $\eta_{n2} = \theta_{1; 1, n; n+1} A_{11} - \theta_{1; 2, n; n} A_{12}$ ($k = 1$). -/
noncomputable def linChangeEta2 (a b S A11 A12 : ℂ) (n : ℕ) : ℂ :=
  thetaParam a b S 1 1 n (n + 1) * A11 - thetaParam a b S 1 2 n n * A12

@[simp] theorem linChangeEta2_apply (a b S A11 A12 : ℂ) (n : ℕ) :
    linChangeEta2 a b S A11 A12 n =
      thetaParam a b S 1 1 n (n + 1) * A11 - thetaParam a b S 1 2 n n * A12 := by rfl

/-- At $k = 1$, `linChangeF` evaluates to `linChangeEta1 * z.1 + linChangeEta2 * z.2`. -/
theorem linChangeF_one_eq_eta (a b S A11 A12 A21 A22 : ℂ) (n : ℕ) (z : ℂ × ℂ) :
    linChangeF a b S A11 A12 A21 A22 1 n z =
      linChangeEta1 a b S A21 A22 n * z.1 + linChangeEta2 a b S A11 A12 n * z.2 := by
  simp only [linChangeF_apply, linChangeEta1_apply, linChangeEta2_apply]

/-- Quadratic coefficient $a_{m1}$ of $z_1^2$ at $k = 1$ for matrix row `(An1, An2)`. -/
noncomputable def linChangeQuadCoeff1 (a b S A11 A12 A21 A22 An1 An2 : ℂ) : ℂ :=
  linChangeDet A11 A12 A21 A22 ^ (-2 : ℤ) * linChangeLambda2 A21 A22 *
    (An1 * linChangeEta1 a b S A21 A22 1 + An2 * linChangeEta1 a b S A21 A22 2)

@[simp] theorem linChangeQuadCoeff1_apply (a b S A11 A12 A21 A22 An1 An2 : ℂ) :
    linChangeQuadCoeff1 a b S A11 A12 A21 A22 An1 An2 =
      linChangeDet A11 A12 A21 A22 ^ (-2 : ℤ) * linChangeLambda2 A21 A22 *
        (An1 * linChangeEta1 a b S A21 A22 1 + An2 * linChangeEta1 a b S A21 A22 2) := by rfl

/-- Quadratic coefficient $a_{m2}$ of $z_2^2$ at $k = 1$ for matrix row `(An1, An2)`. -/
noncomputable def linChangeQuadCoeff2 (a b S A11 A12 A21 A22 An1 An2 : ℂ) : ℂ :=
  linChangeDet A11 A12 A21 A22 ^ (-2 : ℤ) * linChangeLambda1 A11 A12 *
    (An1 * linChangeEta2 a b S A11 A12 1 + An2 * linChangeEta2 a b S A11 A12 2)

@[simp] theorem linChangeQuadCoeff2_apply (a b S A11 A12 A21 A22 An1 An2 : ℂ) :
    linChangeQuadCoeff2 a b S A11 A12 A21 A22 An1 An2 =
      linChangeDet A11 A12 A21 A22 ^ (-2 : ℤ) * linChangeLambda1 A11 A12 *
        (An1 * linChangeEta2 a b S A11 A12 1 + An2 * linChangeEta2 a b S A11 A12 2) := by rfl

/-- Cross-term quadratic coefficient $a_{m3}$ of $z_1 z_2$ at $k = 1$ for row `(An1, An2)`. -/
noncomputable def linChangeQuadCoeff3 (a b S A11 A12 A21 A22 An1 An2 : ℂ) : ℂ :=
  linChangeDet A11 A12 A21 A22 ^ (-2 : ℤ) *
    (linChangeLambda1 A11 A12 *
        (An1 * linChangeEta1 a b S A21 A22 1 + An2 * linChangeEta1 a b S A21 A22 2) +
      linChangeLambda2 A21 A22 *
        (An1 * linChangeEta2 a b S A11 A12 1 + An2 * linChangeEta2 a b S A11 A12 2))

@[simp] theorem linChangeQuadCoeff3_apply (a b S A11 A12 A21 A22 An1 An2 : ℂ) :
    linChangeQuadCoeff3 a b S A11 A12 A21 A22 An1 An2 =
      linChangeDet A11 A12 A21 A22 ^ (-2 : ℤ) * (linChangeLambda1 A11 A12 *
          (An1 * linChangeEta1 a b S A21 A22 1 + An2 * linChangeEta1 a b S A21 A22 2) +
        linChangeLambda2 A21 A22 *
          (An1 * linChangeEta2 a b S A11 A12 1 + An2 * linChangeEta2 a b S A11 A12 2)) := by rfl

/-- Exact quadratic form for `linChangeStep` at $k = 1$ (`main.tex` lines 788--813). -/
theorem linChangeStep_one_quadForm (a b S A11 A12 A21 A22 : ℂ) (z : ℂ × ℂ) :
    linChangeStep a b S A11 A12 A21 A22 1 z =
      (linChangeQuadCoeff1 a b S A11 A12 A21 A22 A11 A12 * z.1 ^ 2 +
         linChangeQuadCoeff2 a b S A11 A12 A21 A22 A11 A12 * z.2 ^ 2 +
         linChangeQuadCoeff3 a b S A11 A12 A21 A22 A11 A12 * z.1 * z.2,
       linChangeQuadCoeff1 a b S A11 A12 A21 A22 A21 A22 * z.1 ^ 2 +
         linChangeQuadCoeff2 a b S A11 A12 A21 A22 A21 A22 * z.2 ^ 2 +
         linChangeQuadCoeff3 a b S A11 A12 A21 A22 A21 A22 * z.1 * z.2) := by
  have hexp : -((1 : ℤ) + 1) = (-2 : ℤ) := by norm_num
  ext <;> simp only [linChangeStep_fst, linChangeStep_snd, linChangeF_one_eq_eta,
    linChangeQuadCoeff1_apply, linChangeQuadCoeff2_apply, linChangeQuadCoeff3_apply,
    linChangeLambda1_apply, linChangeLambda2_apply, zpow_one, hexp] <;> ring

/-- Literal printed expression for $\eta_{n1}$ from `main.tex` line 809. -/
noncomputable def linChangeEta1Paper (a b S A21 A22 : ℂ) (n : ℕ) : ℂ :=
  -thetaParam a b S 1 1 n n * A21 - thetaParam a b S 0 2 n (n + 1) * A22

@[simp] theorem linChangeEta1Paper_apply (a b S A21 A22 : ℂ) (n : ℕ) :
    linChangeEta1Paper a b S A21 A22 n =
      -thetaParam a b S 1 1 n n * A21 - thetaParam a b S 0 2 n (n + 1) * A22 := by rfl

/-- Literal printed expression for $\eta_{n2}$ from `main.tex` line 812. -/
noncomputable def linChangeEta2Paper (a b S A11 A12 : ℂ) (n : ℕ) : ℂ :=
  -thetaParam a b S 0 1 n n * A11 + thetaParam a b S 0 2 n (n + 1) * A12

@[simp] theorem linChangeEta2Paper_apply (a b S A11 A12 : ℂ) (n : ℕ) :
    linChangeEta2Paper a b S A11 A12 n =
      -thetaParam a b S 0 1 n n * A11 + thetaParam a b S 0 2 n (n + 1) * A12 := by rfl

/-- Printed `linChangeEta2Paper` (`main.tex` line 812) agrees identically with `linChangeEta2`. -/
theorem linChangeEta2Paper_eq_linChangeEta2 (a b S A11 A12 : ℂ) (n : ℕ) :
    linChangeEta2Paper a b S A11 A12 n = linChangeEta2 a b S A11 A12 n := by
  simp only [linChangeEta2Paper_apply, linChangeEta2_apply, thetaParam_apply, pow_succ]
  norm_num; ring

/-- Non-degenerate witness showing `linChangeEta1Paper` (`main.tex` line 809) differs from
`linChangeEta1`. -/
theorem linChangeEta1Paper_literal_counterexample :
    linChangeDet 2 1 1 1 ≠ 0 ∧ (1 : ℂ) ≠ 0 ∧ (2 : ℂ) ≠ 0 ∧ ((1 : ℂ) / 2) ^ 2 ≠ 1 ∧
      IsSign (1 : ℂ) ∧ linChangeEta1Paper 1 2 1 1 1 1 ≠ linChangeEta1 1 2 1 1 1 1 := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num, isSign_one, ?_⟩ <;>
  · simp only [linChangeDet_apply, linChangeEta1Paper_apply, linChangeEta1_apply,
      thetaParam_apply]; norm_num

/-- Exact rational specialization of `linChangeStep` at $k = -1$ (`main.tex` lines 818--824,
with repaired denominator $\lambda_2 z_1 + \lambda_1 z_2$). -/
theorem linChangeStep_neg_one_eq (a b S A11 A12 A21 A22 : ℂ) (z : ℂ × ℂ) :
    linChangeStep a b S A11 A12 A21 A22 (-1) z =
      ((A11 * linChangeF a b S A11 A12 A21 A22 (-1) 1 z +
          A12 * linChangeF a b S A11 A12 A21 A22 (-1) 2 z) /
         (linChangeLambda2 A21 A22 * z.1 + linChangeLambda1 A11 A12 * z.2),
       (A21 * linChangeF a b S A11 A12 A21 A22 (-1) 1 z +
          A22 * linChangeF a b S A11 A12 A21 A22 (-1) 2 z) /
         (linChangeLambda2 A21 A22 * z.1 + linChangeLambda1 A11 A12 * z.2)) := by
  have hexp : -((-1 : ℤ) + 1) = (0 : ℤ) := by norm_num
  ext <;> simp only [linChangeStep_fst, linChangeStep_snd, linChangeLambda1_apply,
    linChangeLambda2_apply, hexp, zpow_zero, one_mul, zpow_neg_one] <;> ring

/-- Non-degenerate witness (`det = 1`) certifying that `linChangeStepPaper` (`f12`) disagrees
with `linChangeForward` of `cubicStep`. -/
theorem linChangeStepPaper_literal_counterexample :
    let x : ℂ × ℂ := (1, 2)
    linChangeDet 2 1 1 1 ≠ 0 ∧ (1 : ℂ) ≠ 0 ∧ (2 : ℂ) ≠ 0 ∧ ((1 : ℂ) / 2) ^ 2 ≠ 1 ∧
      IsSign (1 : ℂ) ∧ 2 * x.1 + x.2 ≠ 0 ∧ x.1 ≠ x.2 ∧
      linChangeForward 2 1 1 1 (cubicStep 1 2 1 1 x) ≠
        linChangeStepPaper 1 2 1 2 1 1 1 1 (linChangeForward 2 1 1 1 x) := by
  refine ⟨by simp only [linChangeDet_apply]; norm_num, by norm_num, by norm_num, by norm_num,
    isSign_one, by norm_num, by norm_num, fun heq ↦ ?_⟩
  have h1 := congrArg Prod.fst heq
  simp only [linChangeForward_fst, linChangeForward_snd, cubicStep_fst, cubicStep_snd,
    linChangeStepPaper_fst, linChangeFPaper_apply, thetaParam_apply, linChangeDet_apply] at h1
  norm_num at h1

/-- Literal printed $k = -1$ rational step (`main.tex` lines 819--821) with repaired `linChangeF`
numerator and swapped denominator $\lambda_1 z_1 + \lambda_2 z_2$. -/
noncomputable def linChangeStepNegOnePaper (a b S A11 A12 A21 A22 : ℂ) (z : ℂ × ℂ) :
    ℂ × ℂ :=
  ((A11 * linChangeF a b S A11 A12 A21 A22 (-1) 1 z +
      A12 * linChangeF a b S A11 A12 A21 A22 (-1) 2 z) /
     (linChangeLambda1 A11 A12 * z.1 + linChangeLambda2 A21 A22 * z.2),
   (A21 * linChangeF a b S A11 A12 A21 A22 (-1) 1 z +
      A22 * linChangeF a b S A11 A12 A21 A22 (-1) 2 z) /
     (linChangeLambda1 A11 A12 * z.1 + linChangeLambda2 A21 A22 * z.2))

@[simp] theorem linChangeStepNegOnePaper_fst (a b S A11 A12 A21 A22 : ℂ) (z : ℂ × ℂ) :
    (linChangeStepNegOnePaper a b S A11 A12 A21 A22 z).1 =
      (A11 * linChangeF a b S A11 A12 A21 A22 (-1) 1 z +
          A12 * linChangeF a b S A11 A12 A21 A22 (-1) 2 z) /
        (linChangeLambda1 A11 A12 * z.1 + linChangeLambda2 A21 A22 * z.2) := by rfl

@[simp] theorem linChangeStepNegOnePaper_snd (a b S A11 A12 A21 A22 : ℂ) (z : ℂ × ℂ) :
    (linChangeStepNegOnePaper a b S A11 A12 A21 A22 z).2 =
      (A21 * linChangeF a b S A11 A12 A21 A22 (-1) 1 z +
          A22 * linChangeF a b S A11 A12 A21 A22 (-1) 2 z) /
        (linChangeLambda1 A11 A12 * z.1 + linChangeLambda2 A21 A22 * z.2) := by rfl

/-- Non-degenerate witness (`det = 1`) certifying that the printed denominator
$\lambda_1 z_1 + \lambda_2 z_2$ (`main.tex` line 820) disagrees with `linChangeStep ... (-1)` and
`linChangeForward ... (cubicStep ... (-1))` even when `f_n` is repaired. -/
theorem linChangeNegOnePaper_literal_counterexample :
    let x : ℂ × ℂ := (1, 2)
    let z := linChangeForward 2 1 1 1 x
    linChangeDet 2 1 1 1 ≠ 0 ∧ (1 : ℂ) ≠ 0 ∧ (2 : ℂ) ≠ 0 ∧ ((1 : ℂ) / 2) ^ 2 ≠ 1 ∧
      IsSign (1 : ℂ) ∧ 2 * x.1 + x.2 ≠ 0 ∧ x.1 ≠ x.2 ∧
      linChangeLambda2 1 1 * z.1 + linChangeLambda1 2 1 * z.2 ≠ 0 ∧
      linChangeLambda1 2 1 * z.1 + linChangeLambda2 1 1 * z.2 ≠ 0 ∧
      linChangeStepNegOnePaper 1 2 1 2 1 1 1 z ≠ linChangeStep 1 2 1 2 1 1 1 (-1) z ∧
      linChangeStepNegOnePaper 1 2 1 2 1 1 1 z ≠
        linChangeForward 2 1 1 1 (cubicStep 1 2 1 (-1) x) := by
  have hD : linChangeDet 2 1 1 1 ≠ 0 := by simp only [linChangeDet_apply]; norm_num
  have hne : linChangeStepNegOnePaper 1 2 1 2 1 1 1 (linChangeForward 2 1 1 1 (1, 2)) ≠
      linChangeStep 1 2 1 2 1 1 1 (-1) (linChangeForward 2 1 1 1 (1, 2)) := by
    intro heq; have h1 := congrArg Prod.fst heq
    simp only [linChangeStepNegOnePaper_fst, linChangeStep_fst, linChangeForward_fst,
      linChangeForward_snd, linChangeLambda1_apply, linChangeLambda2_apply, linChangeF_apply,
      thetaParam_apply, linChangeDet_apply] at h1; norm_num at h1
  refine ⟨hD, by norm_num, by norm_num, by norm_num, isSign_one, by norm_num, by norm_num, ?_, ?_,
    hne, by rw [linChangeForward_cubicStep 1 2 1 hD (-1) (1, 2)]; exact hne⟩ <;>
  · simp only [linChangeForward_fst, linChangeForward_snd, linChangeLambda1_apply,
      linChangeLambda2_apply]; norm_num

end Papers.arxiv_1904_02150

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
public import Papers.arxiv_1904_02150.QuadraticSystems
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear-Quadratic Variable Transformation and Repaired First Main Result

Complete formalization of the erratum counterexample for the literal Vieta formulation of
Proposition 2.2 in Calogero and Payandeh (`arXiv:1904.02150v1`), the invertible five-parameter
linear-quadratic variable transformation (`yz`, `d`, `g123`), the step covariance identity, the
sharp repaired forward and converse initial-value theorems for `linQuadStep`, the Vieta
specialization recovering the monic quadratic root formula, and a concrete non-vacuity witness,
all proved under standard Lean axioms.

## Main results

* `proposition_2_2_literal_counterexample`, `proposition_2_2_literal_ivp_counterexample`:
  Non-degenerate witnesses certifying that `linQuadStep` does not match `quadVieta` or
  `quadRootFormula` with `coeffSolSpec` at $\gamma = a^2 - b^2$ for generic
  `(B1, B2, C1, C2, C3)`.
* `linQuadMap_linQuadInverse`, `exists_sign_linQuadInverse_linQuadMap`, `linQuadMap_eq_iff`:
  Exact right-inversion and two-branch fiber characterization of `linQuadMap` via
  `linQuadInverse`.
* `linQuadStep_sec3_eq`, `linQuadStep_sec3_one_eq`, `linQuadStep_sec3_neg_one_eq`:
  Section 3 `(yz)`--`(g123)` reformulation of `linQuadStep` and its $k = \pm 1$ specializations.
* `linQuadMap_linQuadStep`, `linQuadMap_linQuadStep_of_nonneg`, `proposition_2_2_repaired`,
  `proposition_2_2_repaired_of_pos`, `proposition_2_2_repaired_two_branches`:
  Covariance under `linQuadMap` and sharp repaired forward closed-form theorems ($k \neq 0$ and
  polynomial $k > 0$).
* `linQuadBranchSol`, `proposition_2_2_repaired_converse`,
  `proposition_2_2_repaired_converse_of_pos`:
  Explicit branch-selection trajectories and converse existence of a sign sequence `S`.
* `linQuadInverse_vieta_eq_quadRootFormula`, `proposition_2_2_vieta_specialization`,
  `proposition_2_2_repaired_nonvacuity`:
  Vieta quadratic root specialization and joint non-vacuity witness.

## Source correspondence

* Section 2, Proposition 2.2 (`main.tex`, lines 581--595) and equation `gammaCase1` (`main.tex`,
  lines 574--576): literal Vieta claim and its sharp repair via `linQuadMap` and `linQuadGamma`.
* Section 3, equations `yz`--`g123` (`main.tex`, lines 830--912): linear-quadratic map, two-branch
  quadratic inversion, equivalent `(d, g1, g2, g3)` step form, and $k = \pm 1$ specializations.

## Formalization Notes

Proposition 2.2 in `main.tex` (`lines 581--590`) states that `linQuadStep` (`1x12tilde`) is
solved via `quadVieta` (`Poly1y2x1x2`, `1xnel`) and `coeffSolSpec` with `gammaCase1`
($\gamma = a^2 - b^2$). That holds only at the Vieta specialization $(B_1, B_2) = (-1, -1)$,
$(C_1, C_2, C_3) = (0, 0, 1)$; for general `(B1, B2, C1, C2, C3)`, the invariant map is
`linQuadMap` (`yz`) and the induced parameter is `linQuadGamma`, as derived in Section 3
(`main.tex`, lines 830--891).
-/

public section

namespace Papers.arxiv_1904_02150

/-! ### Internal Complex Square-Root, Sign, and Algebraic Helpers -/

private lemma complex_sqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [sqrt_eq_exp hz, sq, ← Complex.exp_add, add_halves, Complex.exp_log hz]

private lemma sign_sq {S : ℂ} (hS : IsSign S) : S ^ 2 = 1 := by
  rcases (isSign_iff S).mp hS with rfl | rfl <;> norm_num

private lemma eq_sign_mul_sqrt_of_sq_eq {u w : ℂ} (h : u ^ 2 = w) :
    ∃ S : ℂ, IsSign S ∧ u = S * Complex.sqrt w := by
  have hsq : u ^ 2 = Complex.sqrt w ^ 2 := by rw [h, complex_sqrt_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hu | hu
  · exact ⟨1, isSign_one, by simp [hu]⟩
  · exact ⟨-1, isSign_neg_one, by simp [hu]⟩

private lemma quadVieta_eq_of_unorderedPair_eq {x y : ℂ × ℂ}
    (h : unorderedPair x = unorderedPair y) : quadVieta x = quadVieta y := by
  simp only [unorderedPair_apply, Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · ext <;> simp only [quadVieta_fst, quadVieta_snd, h1, h2]
  · ext <;> simp only [quadVieta_fst, quadVieta_snd, h1, h2] <;> ring

private lemma zpow_add_one_eq {k : ℤ} {w : ℂ} (hk : k ≠ -1 ∨ w ≠ 0) :
    w ^ k * w = w ^ (1 + k) := by
  by_cases hw : w = 0
  · have hk1 : k ≠ -1 := hk.resolve_right (not_not.mpr hw)
    rw [hw, mul_zero, zero_zpow _ (by omega)]
  · rw [add_comm 1 k, zpow_add₀ hw, zpow_one]

private lemma zpow_two_mul_add_two_eq {k : ℤ} {w : ℂ} (hk : k ≠ -1 ∨ w ≠ 0) :
    w ^ (2 * k) * w ^ 2 = w ^ (2 * (1 + k)) := by
  by_cases hw : w = 0
  · have hk1 : k ≠ -1 := hk.resolve_right (not_not.mpr hw)
    rw [hw, zero_pow (by positivity), mul_zero, zero_zpow _ (by omega)]
  · have hsplit : 2 * (1 + k) = 2 * k + (2 : ℕ) := by push_cast; ring
    rw [hsplit, zpow_add₀ hw, zpow_natCast]

private lemma linQuad_disc_identity (B1 B2 C1 C2 C3 : ℂ) (z : ℂ × ℂ) :
    (linQuadG2 B1 B2 C1 C3 * z.1 + linQuadG3 B1 B2 C2 C3 * z.2) ^ 2 =
      (C3 ^ 2 - 4 * C1 * C2) * (linQuadMap B1 B2 C1 C2 C3 z).1 ^ 2 +
        4 * linQuadDenom B1 B2 C1 C2 C3 * (linQuadMap B1 B2 C1 C2 C3 z).2 := by
  simp only [linQuadG2_apply, linQuadG3_apply, linQuadMap_fst, linQuadMap_snd,
    linQuadDenom_apply]
  ring

private lemma linQuad_quad_eval_eq (B1 : ℂ) {B2 : ℂ} (C1 C2 C3 z1 : ℂ) (y : ℂ × ℂ)
    (hB2 : B2 ≠ 0) :
    C1 * z1 ^ 2 + C2 * ((y.1 - B1 * z1) / B2) ^ 2 + C3 * z1 * ((y.1 - B1 * z1) / B2) - y.2 =
      (linQuadDenom B1 B2 C1 C2 C3 / B2 ^ 2) * z1 ^ 2 +
        ((B2 * C3 - 2 * B1 * C2) * y.1 / B2 ^ 2) * z1 +
        ((C2 * y.1 ^ 2 - B2 ^ 2 * y.2) / B2 ^ 2) := by
  rw [linQuadDenom_apply]; field_simp [hB2]; ring

/-! ### Literal Counterexample for the Unrepaired Vieta Claim -/

/-- Concrete non-degenerate witness certifying that for general parameters
`(B1, B2, C1, C2, C3) = (1, 2, 1, 1, 0)` and `a = 1, b = 2, α = 2, β = 4, k = 1, S = 1,
x0 = (1, 1)`, all non-degeneracy hypotheses hold, yet `quadVieta (linQuadStep ...)` disagrees with
`coeffSolSpec α β (a^2 - b^2) k (quadVieta x0) 1` and `unorderedPair (linQuadStep ...)` disagrees
with `unorderedPair (quadRootFormula 1 ...)`. -/
theorem proposition_2_2_literal_counterexample :
    let x1 := linQuadStep (2 * 1) (2 * 2) 1 2 1 1 0 1 1 (1, 1)
    let y1 := coeffSolSpec (2 * 1) (2 * 2) ((1 : ℂ) ^ 2 - 2 ^ 2) 1 (quadVieta (1, 1)) 1
    (2 : ℂ) ≠ 0 ∧ linQuadDenom 1 2 1 1 0 ≠ 0 ∧ (2 * 1 : ℂ) ≠ 0 ∧ (2 * 2 : ℂ) ≠ 0 ∧
      ((2 * 1 : ℂ) / (2 * 2)) ^ 2 ≠ 1 ∧ -((1 : ℂ) + 1) ≠ 0 ∧
      (1 : ℂ) * 1 + 2 * 1 ≠ 0 ∧ IsSign 1 ∧
      quadVieta x1 ≠ y1 ∧ unorderedPair x1 ≠ unorderedPair (quadRootFormula 1 y1) := by
  dsimp only
  have hvieta :
      quadVieta (linQuadStep (2 * 1) (2 * 2) 1 2 1 1 0 1 1 (1, 1)) ≠
        coeffSolSpec (2 * 1) (2 * 2) ((1 : ℂ) ^ 2 - 2 ^ 2) 1 (quadVieta (1, 1)) 1 := by
    intro heq
    have hfst := congrArg Prod.fst heq
    simp only [quadVieta_fst, linQuadStep_fst, linQuadStep_snd, linQuadE11_apply,
      linQuadE12_apply, linQuadE21_apply, linQuadE22_apply, linQuadD_apply, linQuadDenom_apply,
      linQuadG1_apply, linQuadG2_apply, linQuadG3_apply, coeffSolSpec_fst, coeffSolY1_apply]
      at hfst
    norm_num at hfst
  have hpair :
      unorderedPair (linQuadStep (2 * 1) (2 * 2) 1 2 1 1 0 1 1 (1, 1)) ≠
        unorderedPair (quadRootFormula 1
          (coeffSolSpec (2 * 1) (2 * 2) ((1 : ℂ) ^ 2 - 2 ^ 2) 1 (quadVieta (1, 1)) 1)) := by
    intro hup
    apply hvieta
    have hv := quadVieta_eq_of_unorderedPair_eq hup
    rwa [quadVieta_quadRootFormula isSign_one] at hv
  refine ⟨by norm_num, ?_, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    isSign_one, hvieta, hpair⟩
  simp only [linQuadDenom_apply]; norm_num

/-- Trajectory-level counterexample extending `proposition_2_2_literal_counterexample`: the orbit
obtained by iterating `linQuadStep` with constant sign `1` fails the literal Vieta and
unordered-pair claims at step `1`. -/
theorem proposition_2_2_literal_ivp_counterexample :
    let S : ℕ → ℂ := fun _ ↦ 1
    let x : ℕ → ℂ × ℂ := fun ℓ ↦ Nat.iterate (linQuadStep 2 4 1 2 1 1 0 1 1) ℓ (1, 1)
    let y1 := coeffSolSpec 2 4 ((1 : ℂ) ^ 2 - 2 ^ 2) 1 (quadVieta (1, 1)) 1
    IsSignSeq S ∧ x 0 = (1, 1) ∧
      EvolvesBy (fun ℓ ↦ linQuadStep 2 4 1 2 1 1 0 (S ℓ) 1) x ∧
      quadVieta (x 1) ≠ y1 ∧ unorderedPair (x 1) ≠ unorderedPair (quadRootFormula 1 y1) := by
  dsimp only
  have hc := proposition_2_2_literal_counterexample
  have h2 : (2 : ℂ) * 1 = 2 := by norm_num
  have h4 : (2 : ℂ) * 2 = 4 := by norm_num
  refine ⟨(isSignSeq_iff _).mpr fun _ ↦ isSign_one, rfl,
    (evolvesBy_iff _ _).mpr fun ℓ ↦ Function.iterate_succ_apply' _ ℓ (1, 1), ?_, ?_⟩
  · simpa only [Function.iterate_one, h2, h4] using hc.2.2.2.2.2.2.2.2.1
  · simpa only [Function.iterate_one, h2, h4] using hc.2.2.2.2.2.2.2.2.2

/-! ### Linear-Quadratic Map, Two-Branch Inversion, and Equivalent Step Forms -/

/-- Exact right inverse property of `linQuadInverse`: whenever `B2 ≠ 0`,
`linQuadDenom B1 B2 C1 C2 C3 ≠ 0`, and `IsSign S`, `linQuadMap` cancels `linQuadInverse`. -/
theorem linQuadMap_linQuadInverse {B1 B2 C1 C2 C3 S : ℂ} (hB2 : B2 ≠ 0)
    (hDen : linQuadDenom B1 B2 C1 C2 C3 ≠ 0) (hS : IsSign S) (y : ℂ × ℂ) :
    linQuadMap B1 B2 C1 C2 C3 (linQuadInverse B1 B2 C1 C2 C3 S y) = y := by
  set f := linQuadDenom B1 B2 C1 C2 C3 / B2 ^ 2
  set g := (B2 * C3 - 2 * B1 * C2) * y.1 / B2 ^ 2
  set h := (C2 * y.1 ^ 2 - B2 ^ 2 * y.2) / B2 ^ 2
  set Γ := Complex.sqrt (g ^ 2 - 4 * f * h)
  set z1 := (-g + S * Γ) / (2 * f)
  have hf : f ≠ 0 := div_ne_zero hDen (pow_ne_zero 2 hB2)
  have hΓ : Γ ^ 2 = g ^ 2 - 4 * f * h := complex_sqrt_sq (g ^ 2 - 4 * f * h)
  have hlin : 2 * f * z1 + g = S * Γ := by dsimp only [z1]; field_simp [hf]; ring
  have hquad4 : 4 * f * (f * z1 ^ 2 + g * z1 + h) = 0 := by
    calc
      4 * f * (f * z1 ^ 2 + g * z1 + h) = (2 * f * z1 + g) ^ 2 - (g ^ 2 - 4 * f * h) := by ring
      _ = (S ^ 2 - 1) * Γ ^ 2 := by rw [hlin, ← hΓ]; ring
      _ = 0 := by rw [sign_sq hS]; ring
  have hquad : f * z1 ^ 2 + g * z1 + h = 0 := (mul_eq_zero.mp hquad4).resolve_left (by simp [hf])
  have hdiff := linQuad_quad_eval_eq B1 C1 C2 C3 z1 y hB2
  ext
  · simp only [linQuadMap_fst, linQuadInverse_snd, linQuadInverse_fst]; field_simp [hB2]; ring
  · simp only [linQuadMap_snd, linQuadInverse_snd, linQuadInverse_fst]
    exact sub_eq_zero.mp (hdiff.trans hquad)

/-- Exact left inverse up to sign: whenever `B2 ≠ 0` and `linQuadDenom B1 B2 C1 C2 C3 ≠ 0`,
every `z : ℂ × ℂ` is recovered from `linQuadMap B1 B2 C1 C2 C3 z` via `linQuadInverse` for
some sign `S = ± 1`. -/
theorem exists_sign_linQuadInverse_linQuadMap {B1 B2 C1 C2 C3 : ℂ} (hB2 : B2 ≠ 0)
    (hDen : linQuadDenom B1 B2 C1 C2 C3 ≠ 0) (z : ℂ × ℂ) :
    ∃ S : ℂ, IsSign S ∧ linQuadInverse B1 B2 C1 C2 C3 S (linQuadMap B1 B2 C1 C2 C3 z) = z := by
  set y := linQuadMap B1 B2 C1 C2 C3 z
  set f := linQuadDenom B1 B2 C1 C2 C3 / B2 ^ 2
  set g := (B2 * C3 - 2 * B1 * C2) * y.1 / B2 ^ 2
  set h := (C2 * y.1 ^ 2 - B2 ^ 2 * y.2) / B2 ^ 2
  have hf : f ≠ 0 := div_ne_zero hDen (pow_ne_zero 2 hB2)
  have hz2 : z.2 = (y.1 - B1 * z.1) / B2 := by
    simp only [y, linQuadMap_fst]; field_simp [hB2]; ring
  have hquad : f * z.1 ^ 2 + g * z.1 + h = 0 := by
    have hdiff := linQuad_quad_eval_eq B1 C1 C2 C3 z.1 y hB2
    rw [← hz2] at hdiff
    exact hdiff.symm.trans (by simp only [y, linQuadMap_snd, sub_self])
  have hsq : (2 * f * z.1 + g) ^ 2 = g ^ 2 - 4 * f * h := by
    calc
      (2 * f * z.1 + g) ^ 2 = 4 * f * (f * z.1 ^ 2 + g * z.1 + h) + (g ^ 2 - 4 * f * h) := by
        ring
      _ = g ^ 2 - 4 * f * h := by rw [hquad]; ring
  rcases eq_sign_mul_sqrt_of_sq_eq hsq with ⟨S, hS, hlin⟩
  have hz1 : (-g + S * Complex.sqrt (g ^ 2 - 4 * f * h)) / (2 * f) = z.1 := by
    rw [← hlin]; field_simp [hf]; ring
  refine ⟨S, hS, ?_⟩
  ext
  · simpa only [linQuadInverse_fst] using hz1
  · simp only [linQuadInverse_snd]
    have hz1' : (linQuadInverse B1 B2 C1 C2 C3 S y).1 = z.1 := by
      simpa only [linQuadInverse_fst] using hz1
    rw [hz1', ← hz2]

/-- Two-branch fiber characterization of `linQuadMap`: when `B2 ≠ 0` and
`linQuadDenom B1 B2 C1 C2 C3 ≠ 0`, `linQuadMap B1 B2 C1 C2 C3 z = y` holds if and only if
`z` equals one of the two branches `linQuadInverse ... 1 y` or `linQuadInverse ... (-1) y`. -/
theorem linQuadMap_eq_iff {B1 B2 C1 C2 C3 : ℂ} (hB2 : B2 ≠ 0)
    (hDen : linQuadDenom B1 B2 C1 C2 C3 ≠ 0) (z y : ℂ × ℂ) :
    linQuadMap B1 B2 C1 C2 C3 z = y ↔
      z = linQuadInverse B1 B2 C1 C2 C3 1 y ∨ z = linQuadInverse B1 B2 C1 C2 C3 (-1) y := by
  constructor
  · intro hy
    rcases exists_sign_linQuadInverse_linQuadMap hB2 hDen z with ⟨S, hS, hinv⟩
    rw [hy] at hinv
    rcases (isSign_iff S).mp hS with rfl | rfl
    · exact Or.inl hinv.symm
    · exact Or.inr hinv.symm
  · rintro (rfl | rfl)
    · exact linQuadMap_linQuadInverse hB2 hDen isSign_one y
    · exact linQuadMap_linQuadInverse hB2 hDen isSign_neg_one y

/-- Equivalent `(d, g1, g2, g3)` step form of `linQuadStep` whenever `B2 ≠ 0`. -/
theorem linQuadStep_sec3_eq (α β B1 B2 C1 C2 C3 S : ℂ) (hB2 : B2 ≠ 0) (k : ℤ) (z : ℂ × ℂ) :
    linQuadStep α β B1 B2 C1 C2 C3 S k z =
      (linQuadD B1 B2 C1 C2 C3 * (B1 * z.1 + B2 * z.2) ^ k *
         (α * linQuadG1 B1 B2 C2 C3 * (B1 * z.1 + B2 * z.2) +
           S * β * B2 * (linQuadG2 B1 B2 C1 C3 * z.1 + linQuadG3 B1 B2 C2 C3 * z.2)),
       B2⁻¹ * (B1 * z.1 + B2 * z.2) ^ k *
         (α * (1 - B1 * linQuadD B1 B2 C1 C2 C3 * linQuadG1 B1 B2 C2 C3) *
             (B1 * z.1 + B2 * z.2) -
           B1 * linQuadD B1 B2 C1 C2 C3 * S * β * B2 *
             (linQuadG2 B1 B2 C1 C3 * z.1 + linQuadG3 B1 B2 C2 C3 * z.2))) := by
  ext
  · simp only [linQuadStep_fst, linQuadE11_apply, linQuadE12_apply]; ring
  · simp only [linQuadStep_snd, linQuadE21_apply, linQuadE22_apply]; field_simp [hB2]; ring

/-- Polynomial specialization at $k = 1$ of the `(d, g1, g2, g3)` step form. -/
theorem linQuadStep_sec3_one_eq (α β B1 B2 C1 C2 C3 S : ℂ) (hB2 : B2 ≠ 0) (z : ℂ × ℂ) :
    linQuadStep α β B1 B2 C1 C2 C3 S 1 z =
      (linQuadD B1 B2 C1 C2 C3 * (B1 * z.1 + B2 * z.2) *
         (α * linQuadG1 B1 B2 C2 C3 * (B1 * z.1 + B2 * z.2) +
           S * β * B2 * (linQuadG2 B1 B2 C1 C3 * z.1 + linQuadG3 B1 B2 C2 C3 * z.2)),
       B2⁻¹ * (B1 * z.1 + B2 * z.2) *
         (α * (1 - B1 * linQuadD B1 B2 C1 C2 C3 * linQuadG1 B1 B2 C2 C3) *
             (B1 * z.1 + B2 * z.2) -
           B1 * linQuadD B1 B2 C1 C2 C3 * S * β * B2 *
             (linQuadG2 B1 B2 C1 C3 * z.1 + linQuadG3 B1 B2 C2 C3 * z.2))) := by
  rw [linQuadStep_sec3_eq α β B1 B2 C1 C2 C3 S hB2 1 z, zpow_one]

/-- Rational linear-fractional specialization at $k = -1$ of the `(d, g1, g2, g3)` step form. -/
theorem linQuadStep_sec3_neg_one_eq (α β B1 B2 C1 C2 C3 S : ℂ) (hB2 : B2 ≠ 0) (z : ℂ × ℂ) :
    linQuadStep α β B1 B2 C1 C2 C3 S (-1) z =
      (linQuadD B1 B2 C1 C2 C3 *
         (α * linQuadG1 B1 B2 C2 C3 * (B1 * z.1 + B2 * z.2) +
           S * β * B2 * (linQuadG2 B1 B2 C1 C3 * z.1 + linQuadG3 B1 B2 C2 C3 * z.2)) /
         (B1 * z.1 + B2 * z.2),
       B2⁻¹ *
         (α * (1 - B1 * linQuadD B1 B2 C1 C2 C3 * linQuadG1 B1 B2 C2 C3) *
             (B1 * z.1 + B2 * z.2) -
           B1 * linQuadD B1 B2 C1 C2 C3 * S * β * B2 *
             (linQuadG2 B1 B2 C1 C3 * z.1 + linQuadG3 B1 B2 C2 C3 * z.2)) /
         (B1 * z.1 + B2 * z.2)) := by
  rw [linQuadStep_sec3_eq α β B1 B2 C1 C2 C3 S hB2 (-1) z, zpow_neg_one]
  ext <;> dsimp only <;> ring

/-! ### Linear-Quadratic Covariance and Repaired Forward Theorems -/

private lemma linQuadMap_linQuadStep_snd_inner (α β B1 B2 C1 C2 C3 : ℂ) {S : ℂ}
    (hB2 : B2 ≠ 0) (hDen : linQuadDenom B1 B2 C1 C2 C3 ≠ 0) (hS : IsSign S) (z : ℂ × ℂ) :
    let d := linQuadD B1 B2 C1 C2 C3
    let g1 := linQuadG1 B1 B2 C2 C3
    let G := linQuadG2 B1 B2 C1 C3 * z.1 + linQuadG3 B1 B2 C2 C3 * z.2
    let w := B1 * z.1 + B2 * z.2
    let u1 := d * (α * g1 * w + S * β * B2 * G)
    let u2 := B2⁻¹ * (α * (1 - B1 * d * g1) * w - B1 * d * S * β * B2 * G)
    C1 * u1 ^ 2 + C2 * u2 ^ 2 + C3 * u1 * u2 =
      β ^ 2 * (C1 * z.1 ^ 2 + C2 * z.2 ^ 2 + C3 * z.1 * z.2) +
        linQuadGamma α β B1 B2 C1 C2 C3 * w ^ 2 := by
  intro d g1 G w u1 u2
  dsimp only [u1, u2, d, g1, G, w]
  rcases (isSign_iff S).mp hS with rfl | rfl <;>
    · simp only [linQuadD_apply, linQuadGamma_apply, linQuadG1_apply, linQuadG2_apply,
        linQuadG3_apply]
      field_simp [hB2, hDen]
      rw [linQuadDenom_apply]
      ring

/-- Fundamental linear-quadratic covariance identity: away from the $k = -1$ singularity
`B1 * z.1 + B2 * z.2 = 0`, `linQuadMap` conjugates `linQuadStep` to `coeffStep` with
parameters `(q, r) = (2 * k, 2 * (1 + k))` and `γ = linQuadGamma α β B1 B2 C1 C2 C3`. -/
theorem linQuadMap_linQuadStep (α β : ℂ) {B1 B2 C1 C2 C3 S : ℂ} (hB2 : B2 ≠ 0)
    (hDen : linQuadDenom B1 B2 C1 C2 C3 ≠ 0) (hS : IsSign S) {k : ℤ} {z : ℂ × ℂ}
    (hk : k ≠ -1 ∨ B1 * z.1 + B2 * z.2 ≠ 0) :
    linQuadMap B1 B2 C1 C2 C3 (linQuadStep α β B1 B2 C1 C2 C3 S k z) =
      coeffStep α β (linQuadGamma α β B1 B2 C1 C2 C3) k (2 * k) (2 * (1 + k))
        (linQuadMap B1 B2 C1 C2 C3 z) := by
  rw [linQuadStep_sec3_eq α β B1 B2 C1 C2 C3 S hB2 k z]
  set d := linQuadD B1 B2 C1 C2 C3
  set g1 := linQuadG1 B1 B2 C2 C3
  set G := linQuadG2 B1 B2 C1 C3 * z.1 + linQuadG3 B1 B2 C2 C3 * z.2
  set w := B1 * z.1 + B2 * z.2
  set u1 := d * (α * g1 * w + S * β * B2 * G)
  set u2 := B2⁻¹ * (α * (1 - B1 * d * g1) * w - B1 * d * S * β * B2 * G)
  have hinner := linQuadMap_linQuadStep_snd_inner α β B1 B2 C1 C2 C3 hB2 hDen hS z
  have hu : B1 * u1 + B2 * u2 = α * w := by dsimp only [u1, u2]; field_simp [hB2]; ring
  have h1 : B1 * (w ^ k * u1) + B2 * (w ^ k * u2) = α * w ^ (1 + k) := by
    calc
      B1 * (w ^ k * u1) + B2 * (w ^ k * u2) = w ^ k * (B1 * u1 + B2 * u2) := by ring
      _ = α * (w ^ k * w) := by rw [hu]; ring
      _ = α * w ^ (1 + k) := by rw [zpow_add_one_eq hk]
  have hpow2k : (w ^ k) ^ 2 = w ^ (2 * k) := by
    rw [← zpow_natCast (w ^ k) 2, ← zpow_mul]; congr 1; push_cast; ring
  have h2 :
      C1 * (w ^ k * u1) ^ 2 + C2 * (w ^ k * u2) ^ 2 + C3 * (w ^ k * u1) * (w ^ k * u2) =
        β ^ 2 * (C1 * z.1 ^ 2 + C2 * z.2 ^ 2 + C3 * z.1 * z.2) * w ^ (2 * k) +
          linQuadGamma α β B1 B2 C1 C2 C3 * w ^ (2 * (1 + k)) := by
    calc
      C1 * (w ^ k * u1) ^ 2 + C2 * (w ^ k * u2) ^ 2 + C3 * (w ^ k * u1) * (w ^ k * u2) =
          (w ^ k) ^ 2 * (C1 * u1 ^ 2 + C2 * u2 ^ 2 + C3 * u1 * u2) := by ring
      _ = β ^ 2 * (C1 * z.1 ^ 2 + C2 * z.2 ^ 2 + C3 * z.1 * z.2) * w ^ (2 * k) +
            linQuadGamma α β B1 B2 C1 C2 C3 * (w ^ (2 * k) * w ^ 2) := by
        rw [hpow2k, hinner]; ring
      _ = β ^ 2 * (C1 * z.1 ^ 2 + C2 * z.2 ^ 2 + C3 * z.1 * z.2) * w ^ (2 * k) +
            linQuadGamma α β B1 B2 C1 C2 C3 * w ^ (2 * (1 + k)) := by
        rw [zpow_two_mul_add_two_eq hk]
  ext
  · simp only [linQuadMap_fst, coeffStep_fst]
    exact Eq.trans (by dsimp only [u1, u2, d, g1, G, w]; ring) h1
  · simp only [linQuadMap_snd, coeffStep_snd, linQuadMap_fst]
    exact Eq.trans (by dsimp only [u1, u2, d, g1, G, w]; ring) h2

/-- Covariance of `linQuadStep` under `linQuadMap` in the nonnegative-exponent regime `0 ≤ k`,
without any nonzero condition on `B1 * z.1 + B2 * z.2`. -/
theorem linQuadMap_linQuadStep_of_nonneg (α β : ℂ) {B1 B2 C1 C2 C3 S : ℂ} (hB2 : B2 ≠ 0)
    (hDen : linQuadDenom B1 B2 C1 C2 C3 ≠ 0) (hS : IsSign S) {k : ℤ} (hk : 0 ≤ k)
    (z : ℂ × ℂ) :
    linQuadMap B1 B2 C1 C2 C3 (linQuadStep α β B1 B2 C1 C2 C3 S k z) =
      coeffStep α β (linQuadGamma α β B1 B2 C1 C2 C3) k (2 * k) (2 * (1 + k))
        (linQuadMap B1 B2 C1 C2 C3 z) :=
  linQuadMap_linQuadStep α β hB2 hDen hS (Or.inl (by omega))

/-- Sharp repaired forward closed-form theorem for `linQuadStep`: for any `k ≠ 0`, `B2 ≠ 0`,
`linQuadDenom ≠ 0`, `α ≠ 0`, `β ≠ 0`, `(α / β)^2 ≠ 1`, `B1 * x0.1 + B2 * x0.2 ≠ 0`, and any
trajectory starting at `x0` and evolving under an arbitrary sign sequence `S`, its `linQuadMap`
image evolves via `coeffSolSpec` with `linQuadGamma`, and at every time `ℓ` the state `x ℓ`
lies in the two-element fiber of `linQuadInverse` over `coeffSolSpec`. -/
theorem proposition_2_2_repaired {α β B1 B2 C1 C2 C3 : ℂ} {k : ℤ} {S : ℕ → ℂ} {x0 : ℂ × ℂ}
    {x : ℕ → ℂ × ℂ} (hk : k ≠ 0) (hB2 : B2 ≠ 0) (hDen : linQuadDenom B1 B2 C1 C2 C3 ≠ 0)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : (α / β) ^ 2 ≠ 1) (hy1 : B1 * x0.1 + B2 * x0.2 ≠ 0)
    (hS : IsSignSeq S) (hx0 : x 0 = x0)
    (hx : EvolvesBy (fun ℓ ↦ linQuadStep α β B1 B2 C1 C2 C3 (S ℓ) k) x) :
    (∀ ℓ, linQuadMap B1 B2 C1 C2 C3 (x ℓ) =
        coeffSolSpec α β (linQuadGamma α β B1 B2 C1 C2 C3) k
          (linQuadMap B1 B2 C1 C2 C3 x0) ℓ) ∧
      (∀ ℓ, ∃ S' : ℂ, IsSign S' ∧
        x ℓ = linQuadInverse B1 B2 C1 C2 C3 S'
          (coeffSolSpec α β (linQuadGamma α β B1 B2 C1 C2 C3) k
            (linQuadMap B1 B2 C1 C2 C3 x0) ℓ)) := by
  let γ := linQuadGamma α β B1 B2 C1 C2 C3
  let y : ℕ → ℂ × ℂ := fun ℓ ↦ linQuadMap B1 B2 C1 C2 C3 (x ℓ)
  have hx_step : ∀ ℓ, x (ℓ + 1) = linQuadStep α β B1 B2 C1 C2 C3 (S ℓ) k (x ℓ) :=
    (evolvesBy_iff _ _).mp hx
  have hS_step : ∀ ℓ, IsSign (S ℓ) := (isSignSeq_iff S).mp hS
  have hy_ind :
      ∀ ℓ, (y ℓ).1 ≠ 0 ∧ y (ℓ + 1) = coeffStep α β γ k (2 * k) (2 * (1 + k)) (y ℓ) := by
    intro ℓ
    induction ℓ with
    | zero =>
      have hy0_ne : (y 0).1 ≠ 0 := by simpa only [y, hx0, linQuadMap_fst] using hy1
      refine ⟨hy0_ne, ?_⟩
      dsimp only [y] at hy0_ne ⊢
      rw [hx_step 0, linQuadMap_linQuadStep α β hB2 hDen (hS_step 0)
        (Or.inr (by simpa only [linQuadMap_fst] using hy0_ne))]
    | succ n ih =>
      have hyn1 : (y (n + 1)).1 ≠ 0 := by
        rw [ih.2, coeffStep_fst]; exact mul_ne_zero hα (zpow_ne_zero _ ih.1)
      refine ⟨hyn1, ?_⟩
      dsimp only [y] at hyn1 ⊢
      rw [hx_step (n + 1), linQuadMap_linQuadStep α β hB2 hDen (hS_step (n + 1))
        (Or.inr (by simpa only [linQuadMap_fst] using hyn1))]
  have hy_sol : ∀ ℓ, linQuadMap B1 B2 C1 C2 C3 (x ℓ) =
      coeffSolSpec α β γ k (linQuadMap B1 B2 C1 C2 C3 x0) ℓ :=
    eq_coeffSolSpec_of_evolvesBy hk hα hβ (by simpa only [linQuadMap_fst] using hy1) hαβ
      (congrArg (linQuadMap B1 B2 C1 C2 C3) hx0) ((evolvesBy_iff _ _).mpr fun ℓ ↦ (hy_ind ℓ).2)
  refine ⟨hy_sol, fun ℓ ↦ ?_⟩
  rcases exists_sign_linQuadInverse_linQuadMap hB2 hDen (x ℓ) with ⟨S', hS', hinv⟩
  rw [hy_sol ℓ] at hinv
  exact ⟨S', hS', hinv.symm⟩

/-- Polynomial-exponent repaired forward theorem (`0 < k`, `B2 ≠ 0`, `linQuadDenom ≠ 0`,
`β ≠ 0`, `(α / β)^2 ≠ 1`), requiring no nonzero hypothesis on `α` or `B1 * x0.1 + B2 * x0.2`. -/
theorem proposition_2_2_repaired_of_pos (α : ℂ) {β B1 B2 C1 C2 C3 : ℂ} {k : ℤ} {S : ℕ → ℂ}
    {x0 : ℂ × ℂ} {x : ℕ → ℂ × ℂ} (hk : 0 < k) (hB2 : B2 ≠ 0)
    (hDen : linQuadDenom B1 B2 C1 C2 C3 ≠ 0) (hβ : β ≠ 0) (hαβ : (α / β) ^ 2 ≠ 1)
    (hS : IsSignSeq S) (hx0 : x 0 = x0)
    (hx : EvolvesBy (fun ℓ ↦ linQuadStep α β B1 B2 C1 C2 C3 (S ℓ) k) x) :
    (∀ ℓ, linQuadMap B1 B2 C1 C2 C3 (x ℓ) =
        coeffSolSpec α β (linQuadGamma α β B1 B2 C1 C2 C3) k
          (linQuadMap B1 B2 C1 C2 C3 x0) ℓ) ∧
      (∀ ℓ, ∃ S' : ℂ, IsSign S' ∧
        x ℓ = linQuadInverse B1 B2 C1 C2 C3 S'
          (coeffSolSpec α β (linQuadGamma α β B1 B2 C1 C2 C3) k
            (linQuadMap B1 B2 C1 C2 C3 x0) ℓ)) := by
  let γ := linQuadGamma α β B1 B2 C1 C2 C3
  have hy_evol : EvolvesBy (fun _ ↦ coeffStep α β γ k (2 * k) (2 * (1 + k)))
      (fun ℓ ↦ linQuadMap B1 B2 C1 C2 C3 (x ℓ)) :=
    (evolvesBy_iff _ _).mpr fun ℓ ↦ by
      rw [(evolvesBy_iff _ _).mp hx ℓ,
        linQuadMap_linQuadStep_of_nonneg α β hB2 hDen ((isSignSeq_iff S).mp hS ℓ) hk.le]
  have hy_sol : ∀ ℓ, linQuadMap B1 B2 C1 C2 C3 (x ℓ) =
      coeffSolSpec α β γ k (linQuadMap B1 B2 C1 C2 C3 x0) ℓ :=
    eq_coeffSolSpec_of_evolvesBy_of_pos α γ hk hβ hαβ
      (congrArg (linQuadMap B1 B2 C1 C2 C3) hx0) hy_evol
  refine ⟨hy_sol, fun ℓ ↦ ?_⟩
  rcases exists_sign_linQuadInverse_linQuadMap hB2 hDen (x ℓ) with ⟨S', hS', hinv⟩
  rw [hy_sol ℓ] at hinv
  exact ⟨S', hS', hinv.symm⟩

/-- Explicit two-branch dichotomy deduced from `proposition_2_2_repaired`: every state `x ℓ`
equals `linQuadInverse ... 1 (y ℓ)` or `linQuadInverse ... (-1) (y ℓ)`. -/
theorem proposition_2_2_repaired_two_branches {α β B1 B2 C1 C2 C3 : ℂ} {k : ℤ} {S : ℕ → ℂ}
    {x0 : ℂ × ℂ} {x : ℕ → ℂ × ℂ} (hk : k ≠ 0) (hB2 : B2 ≠ 0)
    (hDen : linQuadDenom B1 B2 C1 C2 C3 ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hαβ : (α / β) ^ 2 ≠ 1) (hy1 : B1 * x0.1 + B2 * x0.2 ≠ 0) (hS : IsSignSeq S)
    (hx0 : x 0 = x0) (hx : EvolvesBy (fun ℓ ↦ linQuadStep α β B1 B2 C1 C2 C3 (S ℓ) k) x)
    (ℓ : ℕ) :
    let y := coeffSolSpec α β (linQuadGamma α β B1 B2 C1 C2 C3) k
      (linQuadMap B1 B2 C1 C2 C3 x0) ℓ
    x ℓ = linQuadInverse B1 B2 C1 C2 C3 1 y ∨ x ℓ = linQuadInverse B1 B2 C1 C2 C3 (-1) y :=
  (linQuadMap_eq_iff hB2 hDen (x ℓ) _).mp
    ((proposition_2_2_repaired hk hB2 hDen hα hβ hαβ hy1 hS hx0 hx).1 ℓ)

/-! ### Branch Selection Trajectories and Converse Theorems -/

/-- Trajectory obtained by applying `linQuadInverse` along an arbitrary branch sign sequence
`T : ℕ → ℂ` to `coeffSolSpec` for `ℓ ≥ 1`, starting at `x0`. -/
noncomputable def linQuadBranchSol (α β B1 B2 C1 C2 C3 : ℂ) (k : ℤ) (T : ℕ → ℂ)
    (x0 : ℂ × ℂ) : ℕ → ℂ × ℂ
  | 0 => x0
  | ℓ + 1 =>
    linQuadInverse B1 B2 C1 C2 C3 (T ℓ)
      (coeffSolSpec α β (linQuadGamma α β B1 B2 C1 C2 C3) k
        (linQuadMap B1 B2 C1 C2 C3 x0) (ℓ + 1))

@[simp]
theorem linQuadBranchSol_zero (α β B1 B2 C1 C2 C3 : ℂ) (k : ℤ) (T : ℕ → ℂ) (x0 : ℂ × ℂ) :
    linQuadBranchSol α β B1 B2 C1 C2 C3 k T x0 0 = x0 := by rfl

@[simp]
theorem linQuadBranchSol_succ (α β B1 B2 C1 C2 C3 : ℂ) (k : ℤ) (T : ℕ → ℂ) (x0 : ℂ × ℂ)
    (ℓ : ℕ) :
    linQuadBranchSol α β B1 B2 C1 C2 C3 k T x0 (ℓ + 1) =
      linQuadInverse B1 B2 C1 C2 C3 (T ℓ)
        (coeffSolSpec α β (linQuadGamma α β B1 B2 C1 C2 C3) k
          (linQuadMap B1 B2 C1 C2 C3 x0) (ℓ + 1)) := by rfl

private lemma linQuadBranchSol_step_exists {α β B1 B2 C1 C2 C3 : ℂ} {k : ℤ}
    (hB2 : B2 ≠ 0) (hDen : linQuadDenom B1 B2 C1 C2 C3 ≠ 0) {z w y0 y1 : ℂ × ℂ}
    (hy0 : linQuadMap B1 B2 C1 C2 C3 z = y0) (hy1 : linQuadMap B1 B2 C1 C2 C3 w = y1)
    (hstep : y1 = coeffStep α β (linQuadGamma α β B1 B2 C1 C2 C3) k (2 * k) (2 * (1 + k)) y0)
    (hk : k ≠ -1 ∨ y0.1 ≠ 0) :
    ∃ S : ℂ, IsSign S ∧ w = linQuadStep α β B1 B2 C1 C2 C3 S k z := by
  let D := linQuadDenom B1 B2 C1 C2 C3
  let g2 := linQuadG2 B1 B2 C1 C3
  let g3 := linQuadG3 B1 B2 C2 C3
  let lhs := 2 * D * w.1 + (B2 * C3 - 2 * B1 * C2) * (α * y0.1 ^ (1 + k))
  let rhs0 := β * y0.1 ^ k * B2 * (g2 * z.1 + g3 * z.2)
  have hy1_1 : y1.1 = α * y0.1 ^ (1 + k) := by
    have h := congrArg Prod.fst hstep; simpa only [coeffStep_fst] using h
  have hy1_2 : y1.2 = β ^ 2 * y0.2 * y0.1 ^ (2 * k) +
      linQuadGamma α β B1 B2 C1 C2 C3 * y0.1 ^ (2 * (1 + k)) := by
    have h := congrArg Prod.snd hstep; simpa only [coeffStep_snd] using h
  have hlin_w : B1 * w.1 + B2 * w.2 = α * y0.1 ^ (1 + k) := by
    have h := congrArg Prod.fst hy1; simpa only [linQuadMap_fst, hy1_1] using h
  have hlhs_w : lhs = B2 * (g2 * w.1 + g3 * w.2) := by
    dsimp only [lhs, D, g2, g3]
    rw [← hlin_w, linQuadDenom_apply, linQuadG2_apply, linQuadG3_apply]; ring
  have hdisc_w :
      (g2 * w.1 + g3 * w.2) ^ 2 = (C3 ^ 2 - 4 * C1 * C2) * y1.1 ^ 2 + 4 * D * y1.2 := by
    simpa only [hy1, D, g2, g3] using linQuad_disc_identity B1 B2 C1 C2 C3 w
  have hdisc_z :
      (g2 * z.1 + g3 * z.2) ^ 2 = (C3 ^ 2 - 4 * C1 * C2) * y0.1 ^ 2 + 4 * D * y0.2 := by
    simpa only [hy0, D, g2, g3] using linQuad_disc_identity B1 B2 C1 C2 C3 z
  have hpow2k : (y0.1 ^ k) ^ 2 = y0.1 ^ (2 * k) := by
    rw [← zpow_natCast (y0.1 ^ k) 2, ← zpow_mul]; congr 1; push_cast; ring
  have hsq : lhs ^ 2 = rhs0 ^ 2 := by
    rw [hlhs_w, mul_pow, hdisc_w, hy1_1, hy1_2, ← zpow_add_one_eq hk,
      ← zpow_two_mul_add_two_eq hk]
    have halg :
        (C3 ^ 2 - 4 * C1 * C2) * (α * (y0.1 ^ k * y0.1)) ^ 2 +
            4 * D * (β ^ 2 * y0.2 * y0.1 ^ (2 * k) +
              linQuadGamma α β B1 B2 C1 C2 C3 * (y0.1 ^ (2 * k) * y0.1 ^ 2)) =
          β ^ 2 * (y0.1 ^ k) ^ 2 * ((C3 ^ 2 - 4 * C1 * C2) * y0.1 ^ 2 + 4 * D * y0.2) := by
      dsimp only [D]
      rw [mul_pow, mul_pow, hpow2k, linQuadGamma_apply]
      field_simp [hDen]; ring
    rw [halg, ← hdisc_z]; dsimp only [rhs0]; ring
  have hS_ex : ∃ S : ℂ, IsSign S ∧ lhs = S * rhs0 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · exact ⟨1, isSign_one, by simpa only [one_mul] using h⟩
    · exact ⟨-1, isSign_neg_one, by simpa only [neg_one_mul] using h⟩
  rcases hS_ex with ⟨S, hS, hlhs_eq⟩
  refine ⟨S, hS, ?_⟩
  let w' := linQuadStep α β B1 B2 C1 C2 C3 S k z
  have hlin_z : B1 * z.1 + B2 * z.2 = y0.1 := by
    have h := congrArg Prod.fst hy0; simpa only [linQuadMap_fst] using h
  have hw'_1 :
      2 * D * w'.1 + (B2 * C3 - 2 * B1 * C2) * (α * y0.1 ^ (1 + k)) = S * rhs0 := by
    have hw'_step := congrArg Prod.fst (linQuadStep_sec3_eq α β B1 B2 C1 C2 C3 S hB2 k z)
    dsimp only [w'] at hw'_step ⊢
    rw [hw'_step, hlin_z, ← zpow_add_one_eq hk]
    dsimp only [D, rhs0, g2, g3]
    rw [linQuadD_apply, linQuadG1_apply]; field_simp [hDen]; ring
  have hfst : w.1 = w'.1 := by
    have hdiff : 2 * D * (w.1 - w'.1) = 0 := by
      calc
        2 * D * (w.1 - w'.1) =
            lhs - (2 * D * w'.1 + (B2 * C3 - 2 * B1 * C2) * (α * y0.1 ^ (1 + k))) := by
          dsimp only [lhs]; ring
        _ = 0 := by rw [hlhs_eq, hw'_1, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero two_ne_zero hDen))
  have hy1_w' : linQuadMap B1 B2 C1 C2 C3 w' = y1 := by
    dsimp only [w']; rw [linQuadMap_linQuadStep α β hB2 hDen hS (by rwa [hlin_z]), hy0, ← hstep]
  have hlin_w' : B1 * w'.1 + B2 * w'.2 = α * y0.1 ^ (1 + k) := by
    have h := congrArg Prod.fst hy1_w'; simpa only [linQuadMap_fst, hy1_1] using h
  have hsnd : w.2 = w'.2 := by
    have hdiff : B2 * (w.2 - w'.2) = 0 := by
      calc
        B2 * (w.2 - w'.2) =
            (B1 * w.1 + B2 * w.2) - (B1 * w'.1 + B2 * w'.2) + B1 * (w'.1 - w.1) := by ring
        _ = 0 := by rw [hlin_w, hlin_w', hfst]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hB2)
  exact Prod.ext hfst hsnd

private lemma linQuadBranchSol_converse_aux {α β B1 B2 C1 C2 C3 : ℂ} {k : ℤ} {T : ℕ → ℂ}
    {x0 : ℂ × ℂ} (hB2 : B2 ≠ 0) (hDen : linQuadDenom B1 B2 C1 C2 C3 ≠ 0) (hT : IsSignSeq T)
    (hy_evol : ∀ ℓ,
      coeffSolSpec α β (linQuadGamma α β B1 B2 C1 C2 C3) k
          (linQuadMap B1 B2 C1 C2 C3 x0) (ℓ + 1) =
        coeffStep α β (linQuadGamma α β B1 B2 C1 C2 C3) k (2 * k) (2 * (1 + k))
          (coeffSolSpec α β (linQuadGamma α β B1 B2 C1 C2 C3) k
            (linQuadMap B1 B2 C1 C2 C3 x0) ℓ))
    (hk_loc : ∀ ℓ, k ≠ -1 ∨ (coeffSolSpec α β (linQuadGamma α β B1 B2 C1 C2 C3) k
      (linQuadMap B1 B2 C1 C2 C3 x0) ℓ).1 ≠ 0) :
    linQuadBranchSol α β B1 B2 C1 C2 C3 k T x0 0 = x0 ∧
      ∃ S : ℕ → ℂ, IsSignSeq S ∧
        EvolvesBy (fun ℓ ↦ linQuadStep α β B1 B2 C1 C2 C3 (S ℓ) k)
          (linQuadBranchSol α β B1 B2 C1 C2 C3 k T x0) := by
  let γ := linQuadGamma α β B1 B2 C1 C2 C3
  let x := linQuadBranchSol α β B1 B2 C1 C2 C3 k T x0
  let y := coeffSolSpec α β γ k (linQuadMap B1 B2 C1 C2 C3 x0)
  have hx_map : ∀ ℓ, linQuadMap B1 B2 C1 C2 C3 (x ℓ) = y ℓ := fun ℓ ↦ by
    cases ℓ with
    | zero => exact (coeffSolSpec_zero α β γ k (linQuadMap B1 B2 C1 C2 C3 x0)).symm
    | succ n => exact linQuadMap_linQuadInverse hB2 hDen ((isSignSeq_iff T).mp hT n) (y (n + 1))
  have hstep_ex :
      ∀ ℓ, ∃ S : ℂ, IsSign S ∧ x (ℓ + 1) = linQuadStep α β B1 B2 C1 C2 C3 S k (x ℓ) :=
    fun ℓ ↦ linQuadBranchSol_step_exists hB2 hDen (hx_map ℓ) (hx_map (ℓ + 1)) (hy_evol ℓ)
      (hk_loc ℓ)
  refine ⟨rfl, fun ℓ ↦ Classical.choose (hstep_ex ℓ),
    (isSignSeq_iff _).mpr fun ℓ ↦ (Classical.choose_spec (hstep_ex ℓ)).1,
    (evolvesBy_iff _ _).mpr fun ℓ ↦ (Classical.choose_spec (hstep_ex ℓ)).2⟩

/-- Converse to `proposition_2_2_repaired`: for any branch sign sequence `T : ℕ → ℂ` satisfying
`IsSignSeq T`, the explicit trajectory `linQuadBranchSol α β B1 B2 C1 C2 C3 k T x0` starts at
`x0` and solves `linQuadStep α β B1 B2 C1 C2 C3 (S ℓ) k` for a suitable sign sequence
`S : ℕ → ℂ`. -/
theorem proposition_2_2_repaired_converse {α β B1 B2 C1 C2 C3 : ℂ} {k : ℤ} {T : ℕ → ℂ}
    {x0 : ℂ × ℂ} (hk : k ≠ 0) (hB2 : B2 ≠ 0) (hDen : linQuadDenom B1 B2 C1 C2 C3 ≠ 0)
    (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : (α / β) ^ 2 ≠ 1) (hy1 : B1 * x0.1 + B2 * x0.2 ≠ 0)
    (hT : IsSignSeq T) :
    linQuadBranchSol α β B1 B2 C1 C2 C3 k T x0 0 = x0 ∧
      ∃ S : ℕ → ℂ, IsSignSeq S ∧
        EvolvesBy (fun ℓ ↦ linQuadStep α β B1 B2 C1 C2 C3 (S ℓ) k)
          (linQuadBranchSol α β B1 B2 C1 C2 C3 k T x0) := by
  have hy0_ne : (linQuadMap B1 B2 C1 C2 C3 x0).1 ≠ 0 := by
    simpa only [linQuadMap_fst] using hy1
  exact linQuadBranchSol_converse_aux hB2 hDen hT
    ((evolvesBy_iff _ _).mp (coeffSolSpec_evolvesBy hk hα hβ hy0_ne hαβ))
    fun ℓ ↦ Or.inr (by
      simp only [coeffSolSpec_fst, coeffSolY1_apply]
      exact mul_ne_zero (zpow_ne_zero _ hα) (zpow_ne_zero _ hy0_ne))

/-- Converse to `proposition_2_2_repaired_of_pos`: in the polynomial-exponent regime `0 < k`,
for any branch sign sequence `T`, `linQuadBranchSol` starts at `x0` and solves `linQuadStep`
for a suitable sign sequence `S`, without requiring `α ≠ 0` or `B1 * x0.1 + B2 * x0.2 ≠ 0`. -/
theorem proposition_2_2_repaired_converse_of_pos (α : ℂ) {β B1 B2 C1 C2 C3 : ℂ} {k : ℤ}
    {T : ℕ → ℂ} {x0 : ℂ × ℂ} (hk : 0 < k) (hB2 : B2 ≠ 0)
    (hDen : linQuadDenom B1 B2 C1 C2 C3 ≠ 0) (hβ : β ≠ 0) (hαβ : (α / β) ^ 2 ≠ 1)
    (hT : IsSignSeq T) :
    linQuadBranchSol α β B1 B2 C1 C2 C3 k T x0 0 = x0 ∧
      ∃ S : ℕ → ℂ, IsSignSeq S ∧
        EvolvesBy (fun ℓ ↦ linQuadStep α β B1 B2 C1 C2 C3 (S ℓ) k)
          (linQuadBranchSol α β B1 B2 C1 C2 C3 k T x0) :=
  linQuadBranchSol_converse_aux hB2 hDen hT
    ((evolvesBy_iff _ _).mp (coeffSolSpec_evolvesBy_of_pos α _ hk hβ hαβ _))
    fun _ ↦ Or.inl (by omega)

/-! ### Vieta Specialization and Non-Vacuity Witness -/

/-- At the Vieta parameter choice `(B1, B2) = (-1, -1)`, `(C1, C2, C3) = (0, 0, 1)`, the inversion
map `linQuadInverse` coincides identically with `quadRootFormula`. -/
theorem linQuadInverse_vieta_eq_quadRootFormula (S : ℂ) (y : ℂ × ℂ) :
    linQuadInverse (-1) (-1) 0 0 1 S y = quadRootFormula S y := by
  ext
  · simp only [linQuadInverse_fst, linQuadDenom_apply, quadRootFormula_fst]; norm_num; ring
  · simp only [linQuadInverse_snd, linQuadInverse_fst, linQuadDenom_apply, quadRootFormula_snd]
    norm_num; ring

/-- Specialization of `proposition_2_2_repaired` to `(B1, B2) = (-1, -1)`,
`(C1, C2, C3) = (0, 0, 1)`, `α = 2 * a`, `β = 2 * b`, recovering the exact Vieta coefficient
trajectory, `quadRootFormula`, and unordered root pair. -/
theorem proposition_2_2_vieta_specialization {a b : ℂ} {k : ℤ} {S : ℕ → ℂ} {x0 : ℂ × ℂ}
    {x : ℕ → ℂ × ℂ} (hk : k ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hab : (a / b) ^ 2 ≠ 1)
    (hx0_sum : -(x0.1 + x0.2) ≠ 0) (hS : IsSignSeq S) (hx0 : x 0 = x0)
    (hx : EvolvesBy (fun ℓ ↦ linQuadStep (2 * a) (2 * b) (-1) (-1) 0 0 1 (S ℓ) k) x) :
    (∀ ℓ, quadVieta (x ℓ) =
        coeffSolSpec (2 * a) (2 * b) (a ^ 2 - b ^ 2) k (quadVieta x0) ℓ) ∧
      (∀ ℓ, ∃ S' : ℂ, IsSign S' ∧
        x ℓ = quadRootFormula S'
          (coeffSolSpec (2 * a) (2 * b) (a ^ 2 - b ^ 2) k (quadVieta x0) ℓ)) ∧
      (∀ ℓ, unorderedPair (x ℓ) =
        unorderedPair (quadRootFormula 1
          (coeffSolSpec (2 * a) (2 * b) (a ^ 2 - b ^ 2) k (quadVieta x0) ℓ))) := by
  have hvp0 := linQuadMap_vieta_params x0 a b
  have hDen : linQuadDenom (-1) (-1) 0 0 1 ≠ 0 := by rw [hvp0.2.1]; norm_num
  have h2ab : ((2 * a) / (2 * b)) ^ 2 ≠ 1 := by rwa [mul_div_mul_left a b two_ne_zero]
  have hy1 : (-1 : ℂ) * x0.1 + (-1 : ℂ) * x0.2 ≠ 0 := by
    rw [show (-1 : ℂ) * x0.1 + (-1 : ℂ) * x0.2 = -(x0.1 + x0.2) by ring]; exact hx0_sum
  have hrep := proposition_2_2_repaired hk (by norm_num) hDen (mul_ne_zero two_ne_zero ha)
    (mul_ne_zero two_ne_zero hb) h2ab hy1 hS hx0 hx
  have hsol_v : ∀ ℓ, quadVieta (x ℓ) =
      coeffSolSpec (2 * a) (2 * b) (a ^ 2 - b ^ 2) k (quadVieta x0) ℓ := fun ℓ ↦ by
    have hvp := linQuadMap_vieta_params (x ℓ) a b
    simpa only [hvp.1, hvp0.1, hvp0.2.2] using hrep.1 ℓ
  refine ⟨hsol_v, fun ℓ ↦ ?_, fun ℓ ↦ unorderedPair_eq_of_quadVieta (hsol_v ℓ)⟩
  rcases hrep.2 ℓ with ⟨S', hS', hinv⟩
  refine ⟨S', hS', ?_⟩
  simpa only [hvp0.1, hvp0.2.2, linQuadInverse_vieta_eq_quadRootFormula] using hinv

/-- Joint non-vacuity witness showing all hypotheses of `proposition_2_2_repaired` hold
simultaneously on `(B1, B2, C1, C2, C3) = (1, 2, 1, 1, 0)`, `α = 2`, `β = 4`, `k = 1`,
`x0 = (1, 1)`, and constant sign `S ℓ = 1`. -/
theorem proposition_2_2_repaired_nonvacuity :
    let S : ℕ → ℂ := fun _ ↦ 1
    let x : ℕ → ℂ × ℂ := fun ℓ ↦ Nat.iterate (linQuadStep 2 4 1 2 1 1 0 1 1) ℓ (1, 1)
    (1 : ℤ) ≠ 0 ∧ (2 : ℂ) ≠ 0 ∧ linQuadDenom 1 2 1 1 0 ≠ 0 ∧ (2 : ℂ) ≠ 0 ∧ (4 : ℂ) ≠ 0 ∧
      ((2 : ℂ) / 4) ^ 2 ≠ 1 ∧ (1 : ℂ) * 1 + 2 * 1 ≠ 0 ∧ IsSignSeq S ∧ x 0 = (1, 1) ∧
      EvolvesBy (fun ℓ ↦ linQuadStep 2 4 1 2 1 1 0 (S ℓ) 1) x := by
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, by norm_num, by norm_num, by norm_num,
    (isSignSeq_iff _).mpr fun _ ↦ isSign_one, rfl,
    (evolvesBy_iff _ _).mpr fun ℓ ↦ Function.iterate_succ_apply' _ ℓ (1, 1)⟩
  simp only [linQuadDenom_apply]; norm_num

end Papers.arxiv_1904_02150

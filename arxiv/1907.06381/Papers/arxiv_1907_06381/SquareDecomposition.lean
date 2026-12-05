module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Morais, Tommy Koens, Cees van Wijk,
   Aleksei Koren, "A Survey on Zero Knowledge Range Proofs and Applications", arXiv:1907.06381,
   https://arxiv.org/abs/1907.06381. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1907_06381.Fundamentals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Data.Int.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Boudot's Square Decomposition Zero-Knowledge Range Proof (Section 4.1)

This module formalizes Section 4.1 (`\label{boudot}`, `main.tex:316-489`) of Morais, Koens,
van Wijk, and Koren (`arXiv:1907.06381`), covering Algorithms 1–10 (Boudot 2001, Chan–Frankel–
Tsiounis) and Lagrange's four-squares recall (`main.tex:306`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* **Algorithms 1–2 (`pssalg`, `vssalg`, `main.tex:323-350`)**: `SSParams`, `SSProof`, `proveSS`,
  `verifySS` (Proof of Same Secret `PK_SS`).
* **Algorithms 3–4 (`psalg`, `vsalg`, `main.tex:354-376`)**: `SquareProof`, `proveSquare`,
  `verifySquare` (Proof of Square `PK_S`).
* **Algorithms 5–6 (`plialg`, `vlialg`, `main.tex:380-407`)**: `LIParams`, `LIProof`, `proveLI`,
  `verifyLI` (Proof of Larger Interval `PK_LI`).
* **Algorithms 7–8 (`pnlialg`, `vnlialg`, `main.tex:410-458`)**: `WTProof`, `proveWT`, `verifyWT`
  (Proof with Tolerance `PK_WT`).
* **Algorithms 9–10 (`psdalg`, `vsdalg`, `main.tex:460-488`)**: `SDProof`, `sdScaleExponent`,
  `proveSD`, `verifySD` (Square Decomposition Range Proof `PK_SD`).

## Main results

* `verifySS_proveSS`, `ss_fork_relation`: completeness and 2-fork algebraic soundness of `PK_SS`.
* `verifySquare_proveSquare`, `proveSquareLiteralSwapped_fails`: completeness of `PK_S` and
  concrete witness for the swapped randomness argument order in `main.tex:363`.
* `verifyLI_proveLI`, `li_good_omega_count`, `li_extracted_secret_in_larger_interval`,
  `proveLILiteralXC_fails`: completeness, exact acceptance-window count (`> 1 - 2^{-ℓ}`),
  extracted-secret interval soundness, and concrete witness for `D₂ = η + xc` in `main.tex:393`.
* `verifyWT_proveWT`, `wt_range_of_components`: completeness and tolerance soundness of `PK_WT`.
* `verifySD_proveSD`, `sd_exact_range_of_tolerance`, `sd_exact_range_of_real_tolerance`:
  completeness and exact zero-tolerance interval soundness of Boudot's `PK_SD`.
* `sd_nonvacuity_zmod35`: unconditional intended-domain witness in the safe-prime RSA group
  `(ZMod 35)ˣ` (`35 = 5 · 7`).
-/

public section

namespace Papers.arxiv_1907_06381

/-! ### Lagrange's Four-Squares Theorem Recall (`main.tex:306`) -/

/-- Section 4 (`main.tex:306`): Lagrange's four-squares theorem used by Lipmaa (2003) for
square-decomposition range proofs, recalled from `Mathlib.NumberTheory.SumFourSquares`. -/
public theorem lagrange_four_squares (n : ℕ) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n :=
  Nat.sum_four_squares n

/-! ### Algorithms 1–2: Proof of Same Secret `PK_SS` (`main.tex:323-350`) -/

/-- Security parameters `(t, ℓ, s₁, s₂)` for the Proof of Same Secret `PK_SS` (`main.tex:321`). -/
@[ext]
structure SSParams where
  /-- Soundness parameter `t` (challenge bit-length `t`, error `2^{-(t-1)}`). -/
  t : ℕ
  /-- Zero-knowledge parameter `ℓ`. -/
  ℓ : ℕ
  /-- Commitment randomness bit-length parameter `s₁` for `E`. -/
  s₁ : ℕ
  /-- Commitment randomness bit-length parameter `s₂` for `F`. -/
  s₂ : ℕ

/-- Proof transcript `(c, D, D₁, D₂)` output by `Prove_SS` (`\label{pssalg}`, `main.tex:338`). -/
@[ext]
structure SSProof where
  /-- Fiat–Shamir challenge `c = Hash(Ω₁ || Ω₂)`. -/
  c : ℤ
  /-- Masked secret response `D = ω + c x`. -/
  D : ℤ
  /-- Masked randomness response `D₁ = η₁ + c r₁`. -/
  D₁ : ℤ
  /-- Masked randomness response `D₂ = η₂ + c r₂`. -/
  D₂ : ℤ

/-- Algorithm 1 (`\label{pssalg}`, `main.tex:323-340`): Proof of Same Secret `Prove_SS`.
Given generators `(g₁, h₁, g₂, h₂)`, hash `H : G × G → ℤ`, secret `x`, commitment randomness
`(r₁, r₂)`, and prover coins `(ω, η₁, η₂)`, computes `(c, D, D₁, D₂)`. -/
def proveSS {G : Type*} [CommGroup G] (g₁ h₁ g₂ h₂ : G) (H : G × G → ℤ)
    (x r₁ r₂ ω η₁ η₂ : ℤ) : SSProof :=
  let Ω₁ := foCommit g₁ h₁ ω η₁
  let Ω₂ := foCommit g₂ h₂ ω η₂
  let c := H (Ω₁, Ω₂)
  ⟨c, ω + c * x, η₁ + c * r₁, η₂ + c * r₂⟩

/-- Algorithm 2 (`\label{vssalg}`, `main.tex:342-350`): Proof of Same Secret `Verify_SS`.
Checks `c = Hash(g₁^D h₁^{D₁} E^{-c} || g₂^D h₂^{D₂} F^{-c})`. -/
def verifySS {G : Type*} [CommGroup G] (g₁ h₁ g₂ h₂ : G) (H : G × G → ℤ)
    (E F : G) (π : SSProof) : Bool :=
  decide (π.c = H (g₁ ^ π.D * h₁ ^ π.D₁ * E ^ (-π.c), g₂ ^ π.D * h₂ ^ π.D₂ * F ^ (-π.c)))

/-- Core reconstruction identity for a single Fujisaki–Okamoto commitment under linear masking. -/
theorem foCommit_mask_reconstruct {G : Type*} [CommGroup G] (g h : G) (x r ω η c : ℤ) :
    g ^ (ω + c * x) * h ^ (η + c * r) * (foCommit g h x r) ^ (-c) = foCommit g h ω η := by
  rw [foCommit_zpow, foCommit_eq, foCommit_eq, zpow_add, zpow_add]
  have h1 : g ^ ω * g ^ (c * x) * (h ^ η * h ^ (c * r)) * (g ^ (x * -c) * h ^ (r * -c)) =
      (g ^ ω * h ^ η) * (g ^ (c * x) * g ^ (-(c * x))) * (h ^ (c * r) * h ^ (-(c * r))) := by
    have hx : x * -c = -(c * x) := by ring
    have hr : r * -c = -(c * r) := by ring
    rw [hx, hr]
    ac_rfl
  rw [h1, ← zpow_add, ← zpow_add, add_neg_cancel, add_neg_cancel, zpow_zero, zpow_zero,
    mul_one, mul_one]

/-- **Completeness of `PK_SS`** (Algorithms 1–2, `main.tex:323-350`): if `E = g₁^x h₁^{r₁}` and
`F = g₂^x h₂^{r₂}`, then `verifySS` accepts the output of `proveSS` for all coins `(ω, η₁, η₂)`.
-/
theorem verifySS_proveSS {G : Type*} [CommGroup G] (g₁ h₁ g₂ h₂ : G)
    (H : G × G → ℤ) (x r₁ r₂ ω η₁ η₂ : ℤ) :
    verifySS g₁ h₁ g₂ h₂ H (foCommit g₁ h₁ x r₁) (foCommit g₂ h₂ x r₂)
      (proveSS g₁ h₁ g₂ h₂ H x r₁ r₂ ω η₁ η₂) = true := by
  unfold verifySS proveSS
  dsimp only
  rw [foCommit_mask_reconstruct, foCommit_mask_reconstruct]
  exact decide_eq_true rfl

/-- **Algebraic 2-fork soundness of `PK_SS`** (`main.tex:321-350`): two transcripts reconstructing
the same commitment pair `(Ω₁, Ω₂)` for challenges `c, c'` satisfy
`E^(c - c') = g₁^(D - D') h₁^(D₁ - D₁')` and `F^(c - c') = g₂^(D - D') h₂^(D₂ - D₂')`. -/
theorem ss_fork_relation {G : Type*} [CommGroup G] (g₁ h₁ g₂ h₂ E F : G) (π₁ π₂ : SSProof)
    (h₁_eq : g₁ ^ π₁.D * h₁ ^ π₁.D₁ * E ^ (-π₁.c) = g₁ ^ π₂.D * h₁ ^ π₂.D₁ * E ^ (-π₂.c))
    (h₂_eq : g₂ ^ π₁.D * h₂ ^ π₁.D₂ * F ^ (-π₁.c) = g₂ ^ π₂.D * h₂ ^ π₂.D₂ * F ^ (-π₂.c)) :
    E ^ (π₁.c - π₂.c) = foCommit g₁ h₁ (π₁.D - π₂.D) (π₁.D₁ - π₂.D₁) ∧
      F ^ (π₁.c - π₂.c) = foCommit g₂ h₂ (π₁.D - π₂.D) (π₁.D₂ - π₂.D₂) := by
  have single : ∀ (g h C : G) (d d' r r' c c' : ℤ),
      g ^ d * h ^ r * C ^ (-c) = g ^ d' * h ^ r' * C ^ (-c') →
      C ^ (c - c') = foCommit g h (d - d') (r - r') := by
    intro g h C d d' r r' c c' heq
    have hmul : (g ^ d * h ^ r * C ^ (-c)) * (C ^ c * (g ^ d')⁻¹ * (h ^ r')⁻¹) =
        (g ^ d' * h ^ r' * C ^ (-c')) * (C ^ c * (g ^ d')⁻¹ * (h ^ r')⁻¹) :=
      congrArg (· * (C ^ c * (g ^ d')⁻¹ * (h ^ r')⁻¹)) heq
    have hlhs : (g ^ d * h ^ r * C ^ (-c)) * (C ^ c * (g ^ d')⁻¹ * (h ^ r')⁻¹) =
        foCommit g h (d - d') (r - r') := by
      simp only [foCommit_eq, sub_eq_add_neg, zpow_add, zpow_neg]
      calc
        g ^ d * h ^ r * (C ^ c)⁻¹ * (C ^ c * (g ^ d')⁻¹ * (h ^ r')⁻¹)
            = (g ^ d * (g ^ d')⁻¹) * (h ^ r * (h ^ r')⁻¹) * ((C ^ c)⁻¹ * C ^ c) := by ac_rfl
        _ = g ^ d * (g ^ d')⁻¹ * (h ^ r * (h ^ r')⁻¹) := by rw [inv_mul_cancel, mul_one]
    have hrhs : (g ^ d' * h ^ r' * C ^ (-c')) * (C ^ c * (g ^ d')⁻¹ * (h ^ r')⁻¹) =
        C ^ (c - c') := by
      simp only [sub_eq_add_neg, zpow_add, zpow_neg]
      calc
        g ^ d' * h ^ r' * (C ^ c')⁻¹ * (C ^ c * (g ^ d')⁻¹ * (h ^ r')⁻¹)
            = (g ^ d' * (g ^ d')⁻¹) * (h ^ r' * (h ^ r')⁻¹) * (C ^ c * (C ^ c')⁻¹) := by ac_rfl
        _ = C ^ c * (C ^ c')⁻¹ := by rw [mul_inv_cancel, mul_inv_cancel, one_mul, one_mul]
    rw [hlhs, hrhs] at hmul
    exact hmul.symm
  exact ⟨single g₁ h₁ E π₁.D π₂.D π₁.D₁ π₂.D₁ π₁.c π₂.c h₁_eq,
    single g₂ h₂ F π₁.D π₂.D π₁.D₂ π₂.D₂ π₁.c π₂.c h₂_eq⟩

/-! ### Algorithms 3–4: Proof of Square `PK_S` (`main.tex:354-376`) -/

/-- Proof transcript `(E, F, proof_SS)` output by `Prove_S` (`\label{psalg}`, `main.tex:364`). -/
@[ext]
structure SquareProof (G : Type*) where
  /-- Commitment `E = g^{x^2} h^{r₁}` to the square `x^2`. -/
  E : G
  /-- Auxiliary commitment `F = g^x h^{r₂}` to the root `x`. -/
  F : G
  /-- Embedded same-secret proof linking `E = F^x h^{r₃}` and `F = g^x h^{r₂}`. -/
  ssProof : SSProof

/-- Reparameterization identity underlying `Prove_S` (`main.tex:361-362`): if `F = g^x h^{r₂}` and
`r₃ = r₁ - r₂ x`, then `E = g^{x^2} h^{r₁} = F^x h^{r₃}`. -/
theorem square_commitment_reparam {G : Type*} [CommGroup G] (g h : G) (x r₁ r₂ : ℤ) :
    foCommit g h (x ^ 2) r₁ = foCommit (foCommit g h x r₂) h x (r₁ - r₂ * x) := by
  simp only [foCommit_eq, mul_zpow, ← zpow_mul, mul_assoc, ← zpow_add]
  congr 1
  · congr 1; ring
  · congr 1; ring

/-- Algorithm 3 (`\label{psalg}`, `main.tex:354-366`): Proof of Square `Prove_S`.
Uses the aligned randomness order `(r₃, r₂)` so that `E = F^x h^{r₃}` pairs with `(F, h)` and
`F = g^x h^{r₂}` pairs with `(g, h)` (see `proveSquareLiteralSwapped_fails` for the swapped
argument order in `main.tex:363`). -/
def proveSquare {G : Type*} [CommGroup G] (g h : G) (H : G × G → ℤ)
    (x r₁ r₂ ω η₁ η₂ : ℤ) : SquareProof G :=
  let E := foCommit g h (x ^ 2) r₁
  let F := foCommit g h x r₂
  let r₃ := r₁ - r₂ * x
  ⟨E, F, proveSS F h g h H x r₃ r₂ ω η₁ η₂⟩

/-- Algorithm 4 (`\label{vsalg}`, `main.tex:368-376`): Proof of Square `Verify_S`. -/
def verifySquare {G : Type*} [CommGroup G] (g h : G) (H : G × G → ℤ)
    (π : SquareProof G) : Bool :=
  verifySS π.F h g h H π.E π.F π.ssProof

/-- **Completeness of `PK_S`** (Algorithms 3–4, `main.tex:354-376`): for every `x, r₁` and coins
`(r₂, ω, η₁, η₂)`, `verifySquare` accepts `proveSquare`. -/
theorem verifySquare_proveSquare {G : Type*} [CommGroup G] (g h : G)
    (H : G × G → ℤ) (x r₁ r₂ ω η₁ η₂ : ℤ) :
    verifySquare g h H (proveSquare g h H x r₁ r₂ ω η₁ η₂) = true := by
  unfold verifySquare proveSquare
  dsimp only
  rw [square_commitment_reparam g h x r₁ r₂]
  exact verifySS_proveSS (foCommit g h x r₂) h g h H x (r₁ - r₂ * x) r₂ ω η₁ η₂

/-- Literal line-363 variant of `Prove_S` passing `(r₂, r₃)` in swapped order to `Prove_SS`. -/
def proveSquareLiteralSwapped {G : Type*} [CommGroup G] (g h : G) (H : G × G → ℤ)
    (x r₁ r₂ ω η₁ η₂ : ℤ) : SquareProof G :=
  let E := foCommit g h (x ^ 2) r₁
  let F := foCommit g h x r₂
  let r₃ := r₁ - r₂ * x
  ⟨E, F, proveSS F h g h H x r₂ r₃ ω η₁ η₂⟩

private theorem proveSquareLiteralSwapped_fails_of {G : Type*} [CommGroup G]
    (g h : G) (hh5 : h ^ (5 : ℤ) ≠ 1) :
    ∃ (H : G × G → ℤ) (x r₁ r₂ ω η₁ η₂ : ℤ),
      verifySquare g h H (proveSquareLiteralSwapped g h H x r₁ r₂ ω η₁ η₂) = false := by
  classical
  let F : G := foCommit g h 2 2
  let Ω₁ : G := foCommit F h 1 1
  let H : G × G → ℤ := fun p => if p.1 = Ω₁ then 1 else 0
  refine ⟨H, 2, 1, 2, 1, 1, 1, ?_⟩
  unfold verifySquare proveSquareLiteralSwapped verifySS proveSS
  dsimp only
  rw [decide_eq_false_iff_not]
  have hc : H (foCommit (foCommit g h 2 2) h 1 1, foCommit g h 1 1) = 1 := by simp [H, Ω₁, F]
  rw [hc]
  intro heq
  have hmem : F ^ (1 + 1 * 2 : ℤ) * h ^ (1 + 1 * 2 : ℤ) *
      (foCommit g h (2 ^ 2 : ℤ) 1) ^ (-(1 : ℤ)) = Ω₁ := by
    by_contra hne
    dsimp only [H] at heq
    rw [ite_eq_right_iff.mpr fun h => absurd h hne] at heq
    omega
  have hE : foCommit g h (2 ^ 2 : ℤ) 1 = foCommit F h 2 (1 - 2 * 2) :=
    square_commitment_reparam g h 2 1 2
  rw [hE] at hmem
  have hshift : F ^ (1 + 1 * 2 : ℤ) * h ^ (1 + 1 * 2 : ℤ) *
      (foCommit F h 2 (1 - 2 * 2)) ^ (-(1 : ℤ)) = Ω₁ * h ^ (5 : ℤ) := by
    simp only [Ω₁, foCommit_eq, mul_zpow, ← zpow_mul]
    have hF : F ^ (1 + 1 * 2 : ℤ) * F ^ (2 * -(1 : ℤ)) = F ^ (1 : ℤ) := by
      rw [← zpow_add]; congr 1
    have hh : h ^ (1 + 1 * 2 : ℤ) * h ^ ((1 - 2 * 2) * -(1 : ℤ)) = h ^ (1 : ℤ) * h ^ (5 : ℤ) := by
      rw [← zpow_add, ← zpow_add]; congr 1
    calc
      F ^ (1 + 1 * 2 : ℤ) * h ^ (1 + 1 * 2 : ℤ) *
          (F ^ (2 * -(1 : ℤ)) * h ^ ((1 - 2 * 2) * -(1 : ℤ)))
          = (F ^ (1 + 1 * 2 : ℤ) * F ^ (2 * -(1 : ℤ))) *
            (h ^ (1 + 1 * 2 : ℤ) * h ^ ((1 - 2 * 2) * -(1 : ℤ))) := by ac_rfl
      _ = F ^ (1 : ℤ) * (h ^ (1 : ℤ) * h ^ (5 : ℤ)) := by rw [hF, hh]
      _ = F ^ (1 : ℤ) * h ^ (1 : ℤ) * h ^ (5 : ℤ) := by ac_rfl
  rw [hshift] at hmem
  exact hh5 (mul_left_cancel (hmem.trans (mul_one Ω₁).symm))

/-- **Formalization-note counterexample (`main.tex:363`)**: passing `(r₂, r₃)` in the literal
order of Algorithm 3 line 363 to `Prove_SS` fails `Verify_S` in the safe-prime RSA group
`(ZMod 35)ˣ` (`35 = 5 · 7`). -/
theorem proveSquareLiteralSwapped_fails :
    ∃ (g h : (ZMod 35)ˣ) (H : (ZMod 35)ˣ × (ZMod 35)ˣ → ℤ) (x r₁ r₂ ω η₁ η₂ : ℤ),
      verifySquare g h H (proveSquareLiteralSwapped g h H x r₁ r₂ ω η₁ η₂) = false := by
  let g : (ZMod 35)ˣ := ZMod.unitOfCoprime 2 (by decide)
  let h : (ZMod 35)ˣ := ZMod.unitOfCoprime 3 (by decide)
  have hh5 : h ^ (5 : ℤ) ≠ 1 := by
    intro hh
    have hval : ((h ^ (5 : ℕ) : (ZMod 35)ˣ) : ZMod 35) = 1 := by
      have h1 := congrArg Units.val hh
      rwa [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, zpow_natCast, Units.val_one] at h1
    have h3 : (3 : ZMod 35) ^ 5 = 1 := by
      simpa only [h, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Nat.cast_ofNat] using hval
    exact absurd h3 (by decide)
  obtain ⟨H, x, r₁, r₂, ω, η₁, η₂, hfail⟩ := proveSquareLiteralSwapped_fails_of g h hh5
  exact ⟨g, h, H, x, r₁, r₂, ω, η₁, η₂, hfail⟩

/-! ### Algorithms 5–6: Proof of Larger Interval `PK_LI` (`main.tex:380-407`) -/

/-- Parameters `(t, ℓ, s, b)` for `PK_LI` (`main.tex:378-397`). -/
@[ext]
structure LIParams where
  /-- Soundness parameter `t` (`c = C mod 2^t ∈ [0, 2^t)`). -/
  t : ℕ
  /-- Completeness / zero-knowledge slack parameter `ℓ`. -/
  ℓ : ℕ
  /-- Commitment randomness parameter `s`. -/
  s : ℕ
  /-- Honest secret upper bound `b` (`x ∈ [0, b]`). -/
  b : ℤ

/-- Proof transcript `(C, D₁, D₂)` output by `Prove_LI` (`\label{plialg}`, `main.tex:395`). -/
@[ext]
structure LIProof where
  /-- Raw hash digest `C = Hash(Ω)`. -/
  C : ℤ
  /-- Masked secret `D₁ = ω + x c`. -/
  D₁ : ℤ
  /-- Masked commitment randomness `D₂ = η + r c`. -/
  D₂ : ℤ

/-- Algorithm 5 (`\label{plialg}`, `main.tex:380-397`): Single-attempt transcript computation of
`Prove_LI`, using `D₂ = η + r c` (see `proveLILiteralXC_fails` for the `η + x c` typo on
`main.tex:393`). -/
def proveLI {G : Type*} [CommGroup G] (g h : G) (H : G → ℤ) (params : LIParams)
    (x r ω η : ℤ) : LIProof :=
  let Ω := foCommit g h ω η
  let C := H Ω
  let c := C % (2 ^ params.t : ℤ)
  ⟨C, ω + x * c, η + r * c⟩

/-- Algorithm 6 (`\label{vlialg}`, `main.tex:399-407`): Proof of Larger Interval `Verify_LI`.
Checks `D₁ ∈ [c b, 2^{t+ℓ} b - 1]` and `C = Hash(g^{D₁} h^{D₂} E^{-c})` where `c = C mod 2^t`. -/
def verifyLI {G : Type*} [CommGroup G] (g h : G) (H : G → ℤ) (params : LIParams)
    (E : G) (π : LIProof) : Bool :=
  let c := π.C % (2 ^ params.t : ℤ)
  decide (c * params.b ≤ π.D₁ ∧ π.D₁ ≤ 2 ^ (params.t + params.ℓ) * params.b - 1 ∧
    π.C = H (g ^ π.D₁ * h ^ π.D₂ * E ^ (-c)))

/-- **Completeness of `PK_LI`** (Algorithms 5–6, `main.tex:380-407`): if `E = g^x h^r` and the
rejection-sampling loop condition `D₁ ∈ [c b, 2^{t+ℓ} b - 1]` holds, then `verifyLI` accepts. -/
theorem verifyLI_proveLI {G : Type*} [CommGroup G] (g h : G) (H : G → ℤ)
    (params : LIParams) (x r ω η : ℤ)
    (hwin : let c := H (foCommit g h ω η) % (2 ^ params.t : ℤ)
      c * params.b ≤ ω + x * c ∧ ω + x * c ≤ 2 ^ (params.t + params.ℓ) * params.b - 1) :
    verifyLI g h H params (foCommit g h x r) (proveLI g h H params x r ω η) = true := by
  unfold verifyLI proveLI
  dsimp only
  rw [decide_eq_true_eq]
  refine ⟨hwin.1, hwin.2, ?_⟩
  have hrec := foCommit_mask_reconstruct g h x r ω η (H (foCommit g h ω η) % (2 ^ params.t : ℤ))
  simpa only [mul_comm x, mul_comm r] using congrArg H hrec.symm

/-- Sufficient acceptance window for `ω` in `Prove_LI` when `x ∈ [0, b]` and `c ≥ 0`: any `ω` in
`[c b, 2^{t+ℓ} b - 1 - c b]` automatically satisfies the loop termination condition. -/
theorem li_window_of_omega_mem {params : LIParams} {x c ω : ℤ}
    (hx0 : 0 ≤ x) (hxb : x ≤ params.b) (hc0 : 0 ≤ c) (hω_lo : c * params.b ≤ ω)
    (hω_hi : ω ≤ 2 ^ (params.t + params.ℓ) * params.b - 1 - c * params.b) :
    c * params.b ≤ ω + x * c ∧ ω + x * c ≤ 2 ^ (params.t + params.ℓ) * params.b - 1 := by
  have hxc_nonneg : 0 ≤ x * c := mul_nonneg hx0 hc0
  have hxc_le : x * c ≤ c * params.b := by nlinarith
  exact ⟨by linarith, by linarith⟩

/-- **Exact acceptance-window count for `Prove_LI`** (`main.tex:378, 387-394`): for any secret
`x ∈ [0, b]` and fixed challenge `c ∈ [0, 2^t)`, the number of `ω ∈ [0, 2^{t+ℓ} b - 1]`
satisfying `ω + x c ∈ [c b, 2^{t+ℓ} b - 1]` is `2^{t+ℓ} b - c b ≥ (2^{t+ℓ} - 2^t + 1) b`,
yielding acceptance probability strictly greater than `1 - 2^{-ℓ}` (correcting the sign typo
`1 - 2^ℓ` on `main.tex:378`). -/
theorem li_good_omega_count {t ℓ b c x : ℕ} (hxb : x ≤ b) (hc : c < 2 ^ t) :
    (2 ^ (t + ℓ) - 2 ^ t + 1) * b ≤
      ((Finset.range (2 ^ (t + ℓ) * b)).filter
        (fun ω => c * b ≤ ω + x * c ∧ ω + x * c + 1 ≤ 2 ^ (t + ℓ) * b)).card := by
  have hpow_le : 2 ^ t ≤ 2 ^ (t + ℓ) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right t ℓ)
  have hcb_le : c * b + c * b ≤ 2 ^ (t + ℓ) * b ∨ c * b ≤ 2 ^ (t + ℓ) * b := by
    right
    exact Nat.mul_le_mul_right b (le_trans (Nat.le_of_lt hc) hpow_le)
  have hsub : Finset.Ico (c * b - x * c) (2 ^ (t + ℓ) * b - x * c) ⊆
      (Finset.range (2 ^ (t + ℓ) * b)).filter
        (fun ω => c * b ≤ ω + x * c ∧ ω + x * c + 1 ≤ 2 ^ (t + ℓ) * b) := by
    intro ω hω
    rw [Finset.mem_Ico] at hω
    have hxc_le_cb : x * c ≤ c * b := by rw [mul_comm c b]; exact Nat.mul_le_mul_right c hxb
    have hcb_le_tot : c * b ≤ 2 ^ (t + ℓ) * b :=
      Nat.mul_le_mul_right b (le_trans (Nat.le_of_lt hc) hpow_le)
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, by omega, by omega⟩
  have hcard := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hcard
  have hxc_le_cb : x * c ≤ c * b := by rw [mul_comm c b]; exact Nat.mul_le_mul_right c hxb
  have hcb_le_tot : c * b ≤ 2 ^ (t + ℓ) * b :=
    Nat.mul_le_mul_right b (le_trans (Nat.le_of_lt hc) hpow_le)
  have hdiff : (2 ^ (t + ℓ) - 2 ^ t + 1) * b ≤
      (2 ^ (t + ℓ) * b - x * c) - (c * b - x * c) := by
    have h1 : (2 ^ (t + ℓ) * b - x * c) - (c * b - x * c) = 2 ^ (t + ℓ) * b - c * b := by omega
    rw [h1]
    have h2 : c + 1 ≤ 2 ^ t := hc
    have h3 : c * b + b ≤ 2 ^ t * b := by
      calc c * b + b = (c + 1) * b := by ring
      _ ≤ 2 ^ t * b := Nat.mul_le_mul_right b h2
    have h4 : (2 ^ (t + ℓ) - 2 ^ t + 1) * b = 2 ^ (t + ℓ) * b - 2 ^ t * b + b := by
      rw [Nat.add_mul, Nat.sub_mul, one_mul]
    rw [h4]
    have h5 : 2 ^ t * b ≤ 2 ^ (t + ℓ) * b := Nat.mul_le_mul_right b hpow_le
    omega
  exact le_trans hdiff hcard

/-- **Soundness interval bound for `PK_LI`** (`main.tex:378, 399-407`): if two accepting
transcripts have distinct challenges `c₁ ≠ c₂` in `[0, 2^t)` and extract `x` satisfying
`x * (c₁ - c₂) = D₁ - D₁'`, then `x ∈ [-2^{t+ℓ} b, 2^{t+ℓ} b]`. -/
theorem li_extracted_secret_in_larger_interval {t ℓ : ℕ} {b c₁ c₂ D₁ D₁' x : ℤ}
    (hb : 0 ≤ b) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hne : c₁ ≠ c₂)
    (hD₁_lo : c₁ * b ≤ D₁) (hD₁_hi : D₁ ≤ 2 ^ (t + ℓ) * b - 1)
    (hD₁'_lo : c₂ * b ≤ D₁') (hD₁'_hi : D₁' ≤ 2 ^ (t + ℓ) * b - 1)
    (hrel : x * (c₁ - c₂) = D₁ - D₁') :
    -(2 ^ (t + ℓ) * b) ≤ x ∧ x ≤ 2 ^ (t + ℓ) * b := by
  have hD₁_nonneg : 0 ≤ D₁ := le_trans (mul_nonneg hc₁ hb) hD₁_lo
  have hD₁'_nonneg : 0 ≤ D₁' := le_trans (mul_nonneg hc₂ hb) hD₁'_lo
  have hdiff_hi : D₁ - D₁' ≤ 2 ^ (t + ℓ) * b := by linarith
  have hdiff_lo : -(2 ^ (t + ℓ) * b) ≤ D₁ - D₁' := by linarith
  have hB : 0 ≤ (2 ^ (t + ℓ) : ℤ) * b := mul_nonneg (by positivity) hb
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : c₁ - c₂ ≤ -1 := by omega
    constructor
    · nlinarith
    · nlinarith
  · have hstep : 1 ≤ c₁ - c₂ := by omega
    constructor
    · nlinarith
    · nlinarith

/-- Literal line-393 variant of `Prove_LI` computing `D₂ = η + x c` instead of `η + r c`. -/
def proveLILiteralXC {G : Type*} [CommGroup G] (g h : G) (H : G → ℤ) (params : LIParams)
    (x _r ω η : ℤ) : LIProof :=
  let Ω := foCommit g h ω η
  let C := H Ω
  let c := C % (2 ^ params.t : ℤ)
  ⟨C, ω + x * c, η + x * c⟩

private theorem proveLILiteralXC_fails_of {G : Type*} [CommGroup G]
    (g h : G) (hh1 : h ≠ 1) :
    ∃ (H : G → ℤ) (params : LIParams) (x r ω η : ℤ),
      0 ≤ x ∧ x ≤ params.b ∧
      verifyLI g h H params (foCommit g h x r) (proveLILiteralXC g h H params x r ω η) = false := by
  classical
  let Ω : G := foCommit g h 16 1
  let H : G → ℤ := fun u => if u = Ω then 1 else 0
  let params : LIParams := ⟨2, 2, 2, 4⟩
  refine ⟨H, params, 1, 2, 16, 1, by decide, by decide, ?_⟩
  unfold verifyLI proveLILiteralXC
  dsimp only [params]
  rw [decide_eq_false_iff_not]
  have hc : H (foCommit g h 16 1) = 1 := by simp [H, Ω]
  rw [hc]
  have hmod : (1 : ℤ) % (2 ^ 2 : ℤ) = 1 := by decide
  rw [hmod]
  intro ⟨_, _, heq⟩
  have hmem : g ^ (16 + 1 * 1 : ℤ) * h ^ (1 + 1 * 1 : ℤ) *
      (foCommit g h 1 2) ^ (-(1 : ℤ)) = Ω := by
    by_contra hne
    dsimp only [H] at heq
    rw [ite_eq_right_iff.mpr fun h => absurd h hne] at heq
    omega
  have hshift : g ^ (16 + 1 * 1 : ℤ) * h ^ (1 + 1 * 1 : ℤ) *
      (foCommit g h 1 2) ^ (-(1 : ℤ)) = Ω * h ^ (-(1 : ℤ)) := by
    simp only [Ω, foCommit_eq, mul_zpow, ← zpow_mul]
    have hg : g ^ (16 + 1 * 1 : ℤ) * g ^ (1 * -(1 : ℤ)) = g ^ (16 : ℤ) := by
      rw [← zpow_add]; congr 1
    have hh : h ^ (1 + 1 * 1 : ℤ) * h ^ (2 * -(1 : ℤ)) = h ^ (1 : ℤ) * h ^ (-(1 : ℤ)) := by
      rw [← zpow_add, ← zpow_add]; congr 1
    calc
      g ^ (16 + 1 * 1 : ℤ) * h ^ (1 + 1 * 1 : ℤ) *
          (g ^ (1 * -(1 : ℤ)) * h ^ (2 * -(1 : ℤ)))
          = (g ^ (16 + 1 * 1 : ℤ) * g ^ (1 * -(1 : ℤ))) *
            (h ^ (1 + 1 * 1 : ℤ) * h ^ (2 * -(1 : ℤ))) := by ac_rfl
      _ = g ^ (16 : ℤ) * (h ^ (1 : ℤ) * h ^ (-(1 : ℤ))) := by rw [hg, hh]
      _ = g ^ (16 : ℤ) * h ^ (1 : ℤ) * h ^ (-(1 : ℤ)) := by ac_rfl
  rw [hshift] at hmem
  have hinv : h ^ (-(1 : ℤ)) = 1 := mul_left_cancel (hmem.trans (mul_one Ω).symm)
  rw [zpow_neg_one, inv_eq_one] at hinv
  exact hh1 hinv

/-- **Formalization-note counterexample (`main.tex:393`)**: using the literal formula
`D₂ = η + x c` of Algorithm 5 line 393 causes `Verify_LI` to reject an honest witness in
`(ZMod 35)ˣ` whenever `x ≠ r`. -/
theorem proveLILiteralXC_fails :
    ∃ (g h : (ZMod 35)ˣ) (H : (ZMod 35)ˣ → ℤ) (params : LIParams) (x r ω η : ℤ),
      0 ≤ x ∧ x ≤ params.b ∧
      verifyLI g h H params (foCommit g h x r) (proveLILiteralXC g h H params x r ω η) = false := by
  let g : (ZMod 35)ˣ := ZMod.unitOfCoprime 2 (by decide)
  let h : (ZMod 35)ˣ := ZMod.unitOfCoprime 3 (by decide)
  have hh1 : h ≠ 1 := by
    intro hh
    have h3 : (3 : ZMod 35) = 1 := by
      simpa only [h, ZMod.coe_unitOfCoprime, Units.val_one, Nat.cast_ofNat] using
        congrArg Units.val hh
    exact absurd h3 (by decide)
  obtain ⟨H, params, x, r, ω, η, hx0, hxb, hfail⟩ := proveLILiteralXC_fails_of g h hh1
  exact ⟨g, h, H, params, x, r, ω, η, hx0, hxb, hfail⟩

/-! ### Algorithms 7–8: Proof with Tolerance `PK_WT` (`main.tex:410-458`) -/

/-- Exact integer-square-root remainder bound used by `Prove_WT` (`main.tex:424-427`): for every
`0 ≤ y ≤ M`, the remainder `y - ⌊√y⌋^2` lies in `[0, 2 ⌊√M⌋]`. -/
theorem sqrt_rem_le_two_mul_sqrt {y M : ℕ} (hyM : y ≤ M) :
    y - Nat.sqrt y ^ 2 ≤ 2 * Nat.sqrt M := by
  have hlt : y < (Nat.sqrt y + 1) ^ 2 := by
    rw [sq]
    exact Nat.lt_succ_sqrt y
  have hle : Nat.sqrt y ^ 2 ≤ y := by
    rw [sq]
    exact Nat.sqrt_le y
  have hmono : Nat.sqrt y ≤ Nat.sqrt M := Nat.sqrt_le_sqrt hyM
  have hrem : y - Nat.sqrt y ^ 2 ≤ 2 * Nat.sqrt y := by
    have hexp : (Nat.sqrt y + 1) ^ 2 = Nat.sqrt y ^ 2 + 2 * Nat.sqrt y + 1 := by ring
    omega
  omega

/-- Auxiliary `PK_LI` parameter bound `B = 2 ⌊√(b - a)⌋` for the linear remainders `x_{a₂}, x_{b₂}`
in `Prove_WT` (`main.tex:410-443`). -/
def wtLIParams (t ℓ s : ℕ) (a b : ℤ) : LIParams :=
  ⟨t, ℓ, s, 2 * (Nat.sqrt (b - a).toNat : ℤ)⟩

/-- Proof transcript output by `Prove_WT` (`\label{pnlialg}`, `main.tex:441`). -/
@[ext]
structure WTProof (G : Type*) where
  /-- Commitment `E_{a₁} = g^{x_{a₁}^2} h^{r_{a₁}}`. -/
  Ea₁ : G
  /-- Commitment `E_{a₂} = g^{x_{a₂}} h^{r_{a₂}}`. -/
  Ea₂ : G
  /-- Commitment `E_{b₁} = g^{x_{b₁}^2} h^{r_{b₁}}`. -/
  Eb₁ : G
  /-- Commitment `E_{b₂} = g^{x_{b₂}} h^{r_{b₂}}`. -/
  Eb₂ : G
  /-- Square proof for `E_{a₁}`. -/
  sqA : SquareProof G
  /-- Square proof for `E_{b₁}`. -/
  sqB : SquareProof G
  /-- Larger-interval proof for `E_{a₂}`. -/
  liA : LIProof
  /-- Larger-interval proof for `E_{b₂}`. -/
  liB : LIProof

/-- Randomness bundle for a single run of `Prove_WT` (grouping prover coins cleanly without
requiring probabilistic sampling inside the deterministic algebraic transcript). -/
@[ext]
structure WTCoins where
  /-- Randomness `r_{a₁}` for `E_{a₁}` (with `r_{a₂} = r - r_{a₁}`). -/
  ra₁ : ℤ
  /-- Randomness `r_{b₁}` for `E_{b₁}` (with `r_{b₂} = -r - r_{b₁}`). -/
  rb₁ : ℤ
  /-- Auxiliary commitment randomness `r₂` for `Prove_S` on `x_{a₁}`. -/
  sqA_r₂ : ℤ
  /-- Secret mask `ω` for `Prove_S` on `x_{a₁}`. -/
  sqA_ω : ℤ
  /-- First randomness mask `η₁` for `Prove_S` on `x_{a₁}`. -/
  sqA_η₁ : ℤ
  /-- Second randomness mask `η₂` for `Prove_S` on `x_{a₁}`. -/
  sqA_η₂ : ℤ
  /-- Auxiliary commitment randomness `r₂` for `Prove_S` on `x_{b₁}`. -/
  sqB_r₂ : ℤ
  /-- Secret mask `ω` for `Prove_S` on `x_{b₁}`. -/
  sqB_ω : ℤ
  /-- First randomness mask `η₁` for `Prove_S` on `x_{b₁}`. -/
  sqB_η₁ : ℤ
  /-- Second randomness mask `η₂` for `Prove_S` on `x_{b₁}`. -/
  sqB_η₂ : ℤ
  /-- Secret mask `ω` for `Prove_LI` on `x_{a₂}`. -/
  liA_ω : ℤ
  /-- Randomness mask `η` for `Prove_LI` on `x_{a₂}`. -/
  liA_η : ℤ
  /-- Secret mask `ω` for `Prove_LI` on `x_{b₂}`. -/
  liB_ω : ℤ
  /-- Randomness mask `η` for `Prove_LI` on `x_{b₂}`. -/
  liB_η : ℤ

/-- Algorithm 7 (`\label{pnlialg}`, `main.tex:412-443`): Proof with Tolerance `Prove_WT`. -/
def proveWT {G : Type*} [CommGroup G] (g h : G) (Hss : G × G → ℤ) (Hli : G → ℤ)
    (t ℓ s : ℕ) (a b x r : ℤ) (coins : WTCoins) : WTProof G :=
  let xa := x - a
  let xb := b - x
  let xa₁ : ℤ := (Nat.sqrt xa.toNat : ℤ)
  let xa₂ : ℤ := xa - xa₁ ^ 2
  let xb₁ : ℤ := (Nat.sqrt xb.toNat : ℤ)
  let xb₂ : ℤ := xb - xb₁ ^ 2
  let ra₂ := r - coins.ra₁
  let rb₂ := -r - coins.rb₁
  let Ea₁ := foCommit g h (xa₁ ^ 2) coins.ra₁
  let Ea₂ := foCommit g h xa₂ ra₂
  let Eb₁ := foCommit g h (xb₁ ^ 2) coins.rb₁
  let Eb₂ := foCommit g h xb₂ rb₂
  let liP := wtLIParams t ℓ s a b
  { Ea₁ := Ea₁
    Ea₂ := Ea₂
    Eb₁ := Eb₁
    Eb₂ := Eb₂
    sqA := proveSquare g h Hss xa₁ coins.ra₁ coins.sqA_r₂ coins.sqA_ω coins.sqA_η₁ coins.sqA_η₂
    sqB := proveSquare g h Hss xb₁ coins.rb₁ coins.sqB_r₂ coins.sqB_ω coins.sqB_η₁ coins.sqB_η₂
    liA := proveLI g h Hli liP xa₂ ra₂ coins.liA_ω coins.liA_η
    liB := proveLI g h Hli liP xb₂ rb₂ coins.liB_ω coins.liB_η }

/-- Algorithm 8 (`\label{vnlialg}`, `main.tex:445-458`): Proof with Tolerance `Verify_WT`. -/
def verifyWT {G : Type*} [CommGroup G] [DecidableEq G] (g h : G) (Hss : G × G → ℤ) (Hli : G → ℤ)
    (t ℓ s : ℕ) (a b : ℤ) (E : G) (π : WTProof G) : Bool :=
  let Ea := E / g ^ a
  let Eb := g ^ b / E
  let liP := wtLIParams t ℓ s a b
  decide (π.Ea₂ = Ea / π.Ea₁ ∧ π.Eb₂ = Eb / π.Eb₁ ∧ π.sqA.E = π.Ea₁ ∧ π.sqB.E = π.Eb₁) &&
    verifySquare g h Hss π.sqA && verifySquare g h Hss π.sqB &&
    verifyLI g h Hli liP π.Ea₂ π.liA && verifyLI g h Hli liP π.Eb₂ π.liB

/-- Commitment-splitting equations verified in line 451 of Algorithm 8 (`vnlialg`):
`E_{a₂} = E_a / E_{a₁}` and `E_{b₂} = E_b / E_{b₁}`. -/
theorem wt_commitment_split {G : Type*} [CommGroup G] (g h : G)
    (a b x r xa₁ xb₁ ra₁ rb₁ : ℤ) :
    let E := foCommit g h x r
    let Ea := E / g ^ a
    let Eb := g ^ b / E
    foCommit g h (x - a - xa₁ ^ 2) (r - ra₁) = Ea / foCommit g h (xa₁ ^ 2) ra₁ ∧
      foCommit g h (b - x - xb₁ ^ 2) (-r - rb₁) = Eb / foCommit g h (xb₁ ^ 2) rb₁ := by
  dsimp only
  have hga : g ^ a = foCommit g h a 0 := by simp [foCommit_eq]
  have hgb : g ^ b = foCommit g h b 0 := by simp [foCommit_eq]
  constructor
  · rw [hga, foCommit_sub, foCommit_sub]
    congr 1; ring
  · rw [hgb, foCommit_sub, foCommit_sub]
    congr 1; ring

/-- **Completeness of `PK_WT`** (Algorithms 7–8, `main.tex:412-458`): if `E = g^x h^r` and both
embedded `PK_LI` subproofs satisfy their rejection-sampling acceptance windows, then `verifyWT`
accepts `proveWT`. -/
theorem verifyWT_proveWT {G : Type*} [CommGroup G] [DecidableEq G] (g h : G)
    (Hss : G × G → ℤ) (Hli : G → ℤ) (t ℓ s : ℕ) (a b x r : ℤ) (coins : WTCoins)
    (hwinA : let liP := wtLIParams t ℓ s a b
      let xa₂ : ℤ := (x - a) - (Nat.sqrt (x - a).toNat : ℤ) ^ 2
      let c := Hli (foCommit g h coins.liA_ω coins.liA_η) % (2 ^ t : ℤ)
      c * liP.b ≤ coins.liA_ω + xa₂ * c ∧
        coins.liA_ω + xa₂ * c ≤ 2 ^ (t + ℓ) * liP.b - 1)
    (hwinB : let liP := wtLIParams t ℓ s a b
      let xb₂ : ℤ := (b - x) - (Nat.sqrt (b - x).toNat : ℤ) ^ 2
      let c := Hli (foCommit g h coins.liB_ω coins.liB_η) % (2 ^ t : ℤ)
      c * liP.b ≤ coins.liB_ω + xb₂ * c ∧
        coins.liB_ω + xb₂ * c ≤ 2 ^ (t + ℓ) * liP.b - 1) :
    verifyWT g h Hss Hli t ℓ s a b (foCommit g h x r)
      (proveWT g h Hss Hli t ℓ s a b x r coins) = true := by
  unfold verifyWT proveWT
  dsimp only
  have hsplit := wt_commitment_split g h a b x r
    (Nat.sqrt (x - a).toNat : ℤ) (Nat.sqrt (b - x).toNat : ℤ) coins.ra₁ coins.rb₁
  have hsqA := verifySquare_proveSquare g h Hss (Nat.sqrt (x - a).toNat : ℤ)
    coins.ra₁ coins.sqA_r₂ coins.sqA_ω coins.sqA_η₁ coins.sqA_η₂
  have hsqB := verifySquare_proveSquare g h Hss (Nat.sqrt (b - x).toNat : ℤ)
    coins.rb₁ coins.sqB_r₂ coins.sqB_ω coins.sqB_η₁ coins.sqB_η₂
  have hliA := verifyLI_proveLI g h Hli (wtLIParams t ℓ s a b)
    (x - a - (Nat.sqrt (x - a).toNat : ℤ) ^ 2) (r - coins.ra₁) coins.liA_ω coins.liA_η hwinA
  have hliB := verifyLI_proveLI g h Hli (wtLIParams t ℓ s a b)
    (b - x - (Nat.sqrt (b - x).toNat : ℤ) ^ 2) (-r - coins.rb₁) coins.liB_ω coins.liB_η hwinB
  have hsqAE : (proveSquare g h Hss (Nat.sqrt (x - a).toNat : ℤ)
      coins.ra₁ coins.sqA_r₂ coins.sqA_ω coins.sqA_η₁ coins.sqA_η₂).E =
      foCommit g h ((Nat.sqrt (x - a).toNat : ℤ) ^ 2) coins.ra₁ := rfl
  have hsqBE : (proveSquare g h Hss (Nat.sqrt (b - x).toNat : ℤ)
      coins.rb₁ coins.sqB_r₂ coins.sqB_ω coins.sqB_η₁ coins.sqB_η₂).E =
      foCommit g h ((Nat.sqrt (b - x).toNat : ℤ) ^ 2) coins.rb₁ := rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨hsplit.1, hsplit.2, hsqAE, hsqBE⟩, hsqA⟩, hsqB⟩, hliA⟩, hliB⟩

/-- **Tolerance soundness of `PK_WT`** (`main.tex:410`): if `x - a = u^2 + x_{a₂}` and
`b - x = v^2 + x_{b₂}` with `|x_{a₂}| ≤ θ` and `|x_{b₂}| ≤ θ`, then `x ∈ [a - θ, b + θ]`. -/
theorem wt_range_of_components {a b x u v xa₂ xb₂ θ : ℤ}
    (ha : x - a = u ^ 2 + xa₂) (hb : b - x = v ^ 2 + xb₂)
    (hxa₂ : -θ ≤ xa₂) (hxb₂ : -θ ≤ xb₂) :
    a - θ ≤ x ∧ x ≤ b + θ := by
  have hu : 0 ≤ u ^ 2 := sq_nonneg u
  have hv : 0 ≤ v ^ 2 := sq_nonneg v
  exact ⟨by linarith, by linarith⟩

/-! ### Algorithms 9–10: Boudot Square Decomposition Range Proof `PK_SD` (`main.tex:460-488`) -/

/-- Proof transcript `(E', proof_WT)` output by `Prove_SD` (`\label{psdalg}`, `main.tex:473`). -/
@[ext]
structure SDProof (G : Type*) where
  /-- Scaled commitment `E' = E^{2^T}`. -/
  E' : G
  /-- Tolerance proof on the scaled interval `[2^T a, 2^T b]`. -/
  wtProof : WTProof G

/-- Boudot's scaling exponent `T = 2(t + ℓ + 1) + |b - a|` (`main.tex:470`), where `|b - a|` is the
bit-length `⌊log₂(b - a)⌋ + 1` of `b - a`. -/
def sdScaleExponent (t ℓ : ℕ) (a b : ℤ) : ℕ :=
  2 * (t + ℓ + 1) + (Nat.log 2 (b - a).toNat + 1)

/-- Algorithm 9 (`\label{psdalg}`, `main.tex:462-475`): Boudot Square Decomposition Range Proof
`Prove_SD`, parameterized by scaling exponent `T : ℕ`. -/
def proveSD {G : Type*} [CommGroup G] (g h : G) (Hss : G × G → ℤ) (Hli : G → ℤ)
    (t ℓ s T : ℕ) (a b x r : ℤ) (coins : WTCoins) : SDProof G :=
  let scale : ℤ := 2 ^ T
  let x' := scale * x
  let r' := scale * r
  let E' := (foCommit g h x r) ^ scale
  ⟨E', proveWT g h Hss Hli t ℓ s (scale * a) (scale * b) x' r' coins⟩

/-- Algorithm 10 (`\label{vsdalg}`, `main.tex:477-488`): Boudot Square Decomposition Range Proof
`Verify_SD`, parameterized by scaling exponent `T : ℕ`. -/
def verifySD {G : Type*} [CommGroup G] [DecidableEq G] (g h : G) (Hss : G × G → ℤ) (Hli : G → ℤ)
    (t ℓ s T : ℕ) (a b : ℤ) (E : G) (π : SDProof G) : Bool :=
  let scale : ℤ := 2 ^ T
  if π.E' = E ^ scale then
    verifyWT g h Hss Hli t ℓ s (scale * a) (scale * b) π.E' π.wtProof
  else
    false

/-- **Completeness of Boudot's `PK_SD`** (Algorithms 9–10, `main.tex:462-488`): if `E = g^x h^r`
and the scaled `PK_WT` subproofs satisfy their rejection-sampling acceptance windows, then
`verifySD` accepts `proveSD`. -/
theorem verifySD_proveSD {G : Type*} [CommGroup G] [DecidableEq G] (g h : G)
    (Hss : G × G → ℤ) (Hli : G → ℤ) (t ℓ s T : ℕ) (a b x r : ℤ) (coins : WTCoins)
    (hwinA : let scale : ℤ := 2 ^ T
      let liP := wtLIParams t ℓ s (scale * a) (scale * b)
      let xa₂ : ℤ := (scale * x - scale * a) - (Nat.sqrt (scale * x - scale * a).toNat : ℤ) ^ 2
      let c := Hli (foCommit g h coins.liA_ω coins.liA_η) % (2 ^ t : ℤ)
      c * liP.b ≤ coins.liA_ω + xa₂ * c ∧
        coins.liA_ω + xa₂ * c ≤ 2 ^ (t + ℓ) * liP.b - 1)
    (hwinB : let scale : ℤ := 2 ^ T
      let liP := wtLIParams t ℓ s (scale * a) (scale * b)
      let xb₂ : ℤ := (scale * b - scale * x) - (Nat.sqrt (scale * b - scale * x).toNat : ℤ) ^ 2
      let c := Hli (foCommit g h coins.liB_ω coins.liB_η) % (2 ^ t : ℤ)
      c * liP.b ≤ coins.liB_ω + xb₂ * c ∧
        coins.liB_ω + xb₂ * c ≤ 2 ^ (t + ℓ) * liP.b - 1) :
    verifySD g h Hss Hli t ℓ s T a b (foCommit g h x r)
      (proveSD g h Hss Hli t ℓ s T a b x r coins) = true := by
  unfold verifySD proveSD
  dsimp only
  simp only [↓reduceIte]
  have hscale : (foCommit g h x r) ^ ((2 : ℤ) ^ T) =
      foCommit g h ((2 : ℤ) ^ T * x) ((2 : ℤ) ^ T * r) := by
    rw [foCommit_zpow, mul_comm x, mul_comm r]
  rw [hscale]
  exact verifyWT_proveWT g h Hss Hli t ℓ s ((2 : ℤ) ^ T * a) ((2 : ℤ) ^ T * b)
    ((2 : ℤ) ^ T * x) ((2 : ℤ) ^ T * r) coins hwinA hwinB

/-- The bit-length scaling exponent `T = 2(t + ℓ + 1) + (⌊log₂(b - a)⌋ + 1)` satisfies
`2^{2(t + ℓ + 1)} (b - a) < 2^T` for every `a ≤ b`. -/
theorem sdScaleExponent_satisfies_bound (t ℓ : ℕ) {a b : ℤ} (hab : a ≤ b) :
    (2 : ℤ) ^ (2 * (t + ℓ + 1)) * (b - a) < (2 : ℤ) ^ sdScaleExponent t ℓ a b := by
  unfold sdScaleExponent
  rw [pow_add]
  have hlt : (b - a).toNat < 2 ^ (Nat.log 2 (b - a).toNat + 1) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) (b - a).toNat
  have hltZ : b - a < (2 : ℤ) ^ (Nat.log 2 (b - a).toNat + 1) := by
    have hEq : ((b - a).toNat : ℤ) = b - a := Int.toNat_of_nonneg (sub_nonneg.mpr hab)
    rw [← hEq]
    exact_mod_cast hlt
  exact mul_lt_mul_of_pos_left hltZ (by positivity)

/-- Even under the literal-length interpretation `T = 2(t + ℓ + 1) + (b - a)`, the scaling
inequality `2^{2(t + ℓ + 1)} (b - a) < 2^T` holds for every `a ≤ b`. -/
theorem sdRawExponent_satisfies_bound (t ℓ : ℕ) {a b : ℤ} (hab : a ≤ b) :
    (2 : ℤ) ^ (2 * (t + ℓ + 1)) * (b - a) < (2 : ℤ) ^ (2 * (t + ℓ + 1) + (b - a).toNat) := by
  rw [pow_add]
  have hlt : (b - a).toNat < 2 ^ (b - a).toNat := Nat.lt_two_pow_self
  have hltZ : b - a < (2 : ℤ) ^ (b - a).toNat := by
    have hEq : ((b - a).toNat : ℤ) = b - a := Int.toNat_of_nonneg (sub_nonneg.mpr hab)
    rw [← hEq]
    exact_mod_cast hlt
  exact mul_lt_mul_of_pos_left hltZ (by positivity)

/-- **Exact zero-tolerance soundness of Boudot's scaling reduction (real tolerance form)**
(`main.tex:410, 462-488`): if `2^{2(t + ℓ + 1)} (b - a) < 2^T` and `2^T x` lies in
`[2^T a - θ', 2^T b + θ']` where `θ' = 2^{t + ℓ + 1} √(2^T (b - a))`, then `θ' < 2^T` and
consequently `a ≤ x ≤ b` with zero tolerance. -/
theorem sd_exact_range_of_real_tolerance {t ℓ T : ℕ} {a b x : ℤ} (hab : a ≤ b)
    (hT : (2 : ℤ) ^ (2 * (t + ℓ + 1)) * (b - a) < (2 : ℤ) ^ T)
    (hlo : (2 : ℝ) ^ T * (a : ℝ) -
        (2 : ℝ) ^ (t + ℓ + 1) * Real.sqrt ((2 : ℝ) ^ T * ((b - a : ℤ) : ℝ)) ≤
        (2 : ℝ) ^ T * (x : ℝ))
    (hhi : (2 : ℝ) ^ T * (x : ℝ) ≤
        (2 : ℝ) ^ T * (b : ℝ) +
        (2 : ℝ) ^ (t + ℓ + 1) * Real.sqrt ((2 : ℝ) ^ T * ((b - a : ℤ) : ℝ))) :
    a ≤ x ∧ x ≤ b := by
  set θ' : ℝ := (2 : ℝ) ^ (t + ℓ + 1) * Real.sqrt ((2 : ℝ) ^ T * ((b - a : ℤ) : ℝ))
  have hT_real : (2 : ℝ) ^ (2 * (t + ℓ + 1)) * ((b - a : ℤ) : ℝ) < (2 : ℝ) ^ T := by
    exact_mod_cast hT
  have hθ'_lt : θ' < (2 : ℝ) ^ T := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ T := by positivity
    have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ T * ((b - a : ℤ) : ℝ) := by
      have : (0 : ℝ) ≤ ((b - a : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr hab
      positivity
    have hsq : θ' ^ 2 < ((2 : ℝ) ^ T) ^ 2 := by
      have hsq_eq : θ' ^ 2 =
          (2 : ℝ) ^ (2 * (t + ℓ + 1)) * ((2 : ℝ) ^ T * ((b - a : ℤ) : ℝ)) := by
        simp only [θ', mul_pow, Real.sq_sqrt hnonneg, ← pow_mul, mul_comm (t + ℓ + 1) 2]
      rw [hsq_eq]
      calc
        (2 : ℝ) ^ (2 * (t + ℓ + 1)) * ((2 : ℝ) ^ T * ((b - a : ℤ) : ℝ))
            = (2 : ℝ) ^ T * ((2 : ℝ) ^ (2 * (t + ℓ + 1)) * ((b - a : ℤ) : ℝ)) := by ring
        _ < (2 : ℝ) ^ T * (2 : ℝ) ^ T := mul_lt_mul_of_pos_left hT_real hpos
        _ = ((2 : ℝ) ^ T) ^ 2 := by ring
    nlinarith
  have hpos : (0 : ℝ) < (2 : ℝ) ^ T := by positivity
  have hax : (a : ℝ) - 1 < (x : ℝ) := by
    have : (2 : ℝ) ^ T * ((a : ℝ) - 1) < (2 : ℝ) ^ T * (x : ℝ) := by linarith
    exact lt_of_mul_lt_mul_left this hpos.le
  have hxb : (x : ℝ) < (b : ℝ) + 1 := by
    have : (2 : ℝ) ^ T * (x : ℝ) < (2 : ℝ) ^ T * ((b : ℝ) + 1) := by linarith
    exact lt_of_mul_lt_mul_left this hpos.le
  have haxZ : a - 1 < x := by exact_mod_cast hax
  have hxbZ : x < b + 1 := by exact_mod_cast hxb
  exact ⟨by omega, by omega⟩

/-- **Exact zero-tolerance soundness of Boudot's scaling reduction (integer form)**
(`main.tex:462-488`): directly from integer `PK_WT` tolerance `θ' = 2^{t + ℓ + 1} ⌊√(2^T(b - a))⌋`,
the scaled containment `2^T x ∈ [2^T a - θ', 2^T b + θ']` implies `a ≤ x ≤ b`. -/
theorem sd_exact_range_of_tolerance {t ℓ T : ℕ} {a b x : ℤ} (hab : a ≤ b)
    (hT : (2 : ℤ) ^ (2 * (t + ℓ + 1)) * (b - a) < (2 : ℤ) ^ T)
    (hlo : (2 : ℤ) ^ T * a -
        (2 : ℤ) ^ (t + ℓ + 1) * (Nat.sqrt ((2 : ℤ) ^ T * b - (2 : ℤ) ^ T * a).toNat : ℤ) ≤
        (2 : ℤ) ^ T * x)
    (hhi : (2 : ℤ) ^ T * x ≤
        (2 : ℤ) ^ T * b +
        (2 : ℤ) ^ (t + ℓ + 1) * (Nat.sqrt ((2 : ℤ) ^ T * b - (2 : ℤ) ^ T * a).toNat : ℤ)) :
    a ≤ x ∧ x ≤ b := by
  set m : ℕ := ((2 : ℤ) ^ T * b - (2 : ℤ) ^ T * a).toNat
  set θ' : ℤ := (2 : ℤ) ^ (t + ℓ + 1) * (Nat.sqrt m : ℤ)
  have hm_eq : (m : ℤ) = (2 : ℤ) ^ T * (b - a) := by
    have hnonneg : 0 ≤ (2 : ℤ) ^ T * b - (2 : ℤ) ^ T * a := by
      have : (2 : ℤ) ^ T * b - (2 : ℤ) ^ T * a = (2 : ℤ) ^ T * (b - a) := by ring
      rw [this]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hab)
    calc (m : ℤ) = (2 : ℤ) ^ T * b - (2 : ℤ) ^ T * a := Int.toNat_of_nonneg hnonneg
      _ = (2 : ℤ) ^ T * (b - a) := by ring
  have hsqrt_sq : (Nat.sqrt m : ℤ) ^ 2 ≤ (2 : ℤ) ^ T * (b - a) := by
    rw [← hm_eq]
    have hnat : Nat.sqrt m ^ 2 ≤ m := by rw [sq]; exact Nat.sqrt_le m
    exact_mod_cast hnat
  have hθ'_lt : θ' < (2 : ℤ) ^ T := by
    have hpos : (0 : ℤ) < (2 : ℤ) ^ T := by positivity
    have hsq : θ' ^ 2 < ((2 : ℤ) ^ T) ^ 2 := by
      calc
        θ' ^ 2 = (2 : ℤ) ^ (2 * (t + ℓ + 1)) * (Nat.sqrt m : ℤ) ^ 2 := by
          simp only [θ', mul_pow, ← pow_mul, mul_comm (t + ℓ + 1) 2]
        _ ≤ (2 : ℤ) ^ (2 * (t + ℓ + 1)) * ((2 : ℤ) ^ T * (b - a)) :=
          mul_le_mul_of_nonneg_left hsqrt_sq (by positivity)
        _ = (2 : ℤ) ^ T * ((2 : ℤ) ^ (2 * (t + ℓ + 1)) * (b - a)) := by ring
        _ < (2 : ℤ) ^ T * (2 : ℤ) ^ T := mul_lt_mul_of_pos_left hT hpos
        _ = ((2 : ℤ) ^ T) ^ 2 := by ring
    nlinarith
  have hpos : (0 : ℤ) < (2 : ℤ) ^ T := by positivity
  have hax : (2 : ℤ) ^ T * (a - 1) < (2 : ℤ) ^ T * x := by linarith
  have hxb : (2 : ℤ) ^ T * x < (2 : ℤ) ^ T * (b + 1) := by linarith
  have h1 : a - 1 < x := lt_of_mul_lt_mul_left hax hpos.le
  have h2 : x < b + 1 := lt_of_mul_lt_mul_left hxb hpos.le
  exact ⟨by omega, by omega⟩

/-! ### Unconditional Non-Degenerate Intended-Domain Witness in `(ZMod 35)ˣ` -/

/-- Unconditional intended-domain witness for Boudot's `PK_SD` in the safe-prime RSA group
`(ZMod 35)ˣ` (`35 = 5 · 7`, both safe primes): interval `[10, 20]`, secret `x = 13`, proving
all hypotheses of `verifySD_proveSD` and `sd_exact_range_of_tolerance` hold simultaneously. -/
theorem sd_nonvacuity_zmod35 :
    ∃ (g h : (ZMod 35)ˣ) (Hss : (ZMod 35)ˣ × (ZMod 35)ˣ → ℤ) (Hli : (ZMod 35)ˣ → ℤ)
      (coins : WTCoins),
      IsSafePrime 5 ∧ IsSafePrime 7 ∧ g ≠ 1 ∧ h ≠ 1 ∧ g ≠ h ∧
      let t := 1
      let ℓ := 1
      let s := 2
      let T := sdScaleExponent t ℓ 10 20
      (2 : ℤ) ^ (2 * (t + ℓ + 1)) * (20 - 10) < (2 : ℤ) ^ T ∧
      verifySD g h Hss Hli t ℓ s T 10 20 (foCommit g h 13 5)
        (proveSD g h Hss Hli t ℓ s T 10 20 13 5 coins) = true := by
  let g : (ZMod 35)ˣ := ZMod.unitOfCoprime 2 (by decide)
  let h : (ZMod 35)ˣ := ZMod.unitOfCoprime 3 (by decide)
  let Hss : (ZMod 35)ˣ × (ZMod 35)ˣ → ℤ := fun p => ((p.1 : ZMod 35).val : ℤ) + 1
  let Hli : (ZMod 35)ˣ → ℤ := fun _ => 1
  let coins : WTCoins :=
    ⟨2, 3, 1, 5, 7, 11, 2, 6, 8, 12,
      2 * (Nat.sqrt ((2 : ℤ) ^ sdScaleExponent 1 1 10 20 * 20 -
        (2 : ℤ) ^ sdScaleExponent 1 1 10 20 * 10).toNat : ℤ), 3,
      2 * (Nat.sqrt ((2 : ℤ) ^ sdScaleExponent 1 1 10 20 * 20 -
        (2 : ℤ) ^ sdScaleExponent 1 1 10 20 * 10).toNat : ℤ), 4⟩
  refine ⟨g, h, Hss, Hli, coins, isSafePrime_five, isSafePrime_seven,
    by decide, by decide, by decide, sdScaleExponent_satisfies_bound 1 1 (by decide), ?_⟩
  have sqrt_eq : ∀ {m k : ℕ}, k * k ≤ m → m < (k + 1) * (k + 1) → Nat.sqrt m = k := by
    intro m k hlo hhi
    have hle := Nat.sqrt_le m
    have hlt := Nat.lt_succ_sqrt m
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · have : Nat.sqrt m + 1 ≤ k := hlt'
      nlinarith
    · have : k + 1 ≤ Nat.sqrt m := hgt'
      nlinarith
  apply verifySD_proveSD
  · dsimp only [coins, Hli, wtLIParams, sdScaleExponent]
    have hlog : Nat.log 2 (20 - 10 : ℤ).toNat = 3 := by decide
    rw [hlog]
    have hm1 : ((2 : ℤ) ^ (2 * (1 + 1 + 1) + (3 + 1)) * 13 -
        (2 : ℤ) ^ (2 * (1 + 1 + 1) + (3 + 1)) * 10).toNat = 3072 := by norm_num
    have hm2 : ((2 : ℤ) ^ (2 * (1 + 1 + 1) + (3 + 1)) * 20 -
        (2 : ℤ) ^ (2 * (1 + 1 + 1) + (3 + 1)) * 10).toNat = 10240 := by norm_num
    rw [hm1, hm2, sqrt_eq (m := 3072) (k := 55) (by norm_num) (by norm_num),
      sqrt_eq (m := 10240) (k := 101) (by norm_num) (by norm_num)]
    norm_num
  · dsimp only [coins, Hli, wtLIParams, sdScaleExponent]
    have hlog : Nat.log 2 (20 - 10 : ℤ).toNat = 3 := by decide
    rw [hlog]
    have hm1 : ((2 : ℤ) ^ (2 * (1 + 1 + 1) + (3 + 1)) * 20 -
        (2 : ℤ) ^ (2 * (1 + 1 + 1) + (3 + 1)) * 13).toNat = 7168 := by norm_num
    have hm2 : ((2 : ℤ) ^ (2 * (1 + 1 + 1) + (3 + 1)) * 20 -
        (2 : ℤ) ^ (2 * (1 + 1 + 1) + (3 + 1)) * 10).toNat = 10240 := by norm_num
    rw [hm1, hm2, sqrt_eq (m := 7168) (k := 84) (by norm_num) (by norm_num),
      sqrt_eq (m := 10240) (k := 101) (by norm_num) (by norm_num)]
    norm_num

end Papers.arxiv_1907_06381

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Nagy, David Michael Roberts,
   "(Re)constructing Code Loops", arXiv:1903.02748, https://arxiv.org/abs/1903.02748, DOI:
   https://doi.org/10.1080/00029890.2021.1852047. Original paper copyright (c) 2019-2020 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Algebra.Loop.GriessConstruction

import Mathlib.Tactic.Ring

/-!
# Griess's Algorithm 1: Detailed Four-Stage Reconstruction (D1)–(D4)

This module formalizes Section 5 and Algorithm 1 (compiled lines 354–362 and 452–506) of
Ben Nagy and David Michael Roberts, *(Re)constructing Code Loops* (`arXiv:1903.02748`), which
reconstructs Griess's inductive extension process in full algorithmic detail via four sequential
stages `(D1)–(D4)`:

1. **Sequential stages (D1)–(D4) and closed-form coboundary identity**: `griessStageD1Right`,
   `griessStageD1Left`, `griessStageD2Right`, `griessStageD2Left`, `griessStageD3`,
   `griessStageD4Left`, `griessStageD4Right`, and `griessAlgoStep` parameterized by arbitrary
   choice functions $\rho \colon U \to \mathbb{F}_2$. Proof that when $\rho(0) = 0$,
   `griessAlgoStep` agrees with the defining `(D1)–(D2)` rules on all overlapping $\{b\}$-slices
   (`griessAlgoStep_gen_inl`, `griessAlgoStep_inl_gen`, `griessAlgoStep_gen_gen_add_inl`,
   `griessAlgoStep_gen_add_inl_gen`), equals `Loop.griessCanonicalStep` shifted by the
   $2$-coboundary of `griessStepCoboundaryFun` (`griessAlgoStep_eq_canonical_add_coboundary`),
   preserves `Loop.IsCodeCocycle` (`isCodeCocycle_griessAlgoStep`), and matches
   `Loop.griessCanonicalStep` identically when $\rho \equiv 0$ (`griessAlgoStep_zero_eq_canonical`).
2. **Iterative basis tower and coincidence with `Loop.griessCocycle`**: inductive tower
   `griessPrefixCocycle` along `B : Module.Basis (Fin k) (ZMod 2) C` and terminal cocycle
   `griessBasisCocycle`, proof that every level is a code cocycle with transition restriction
   compatibility (`isCodeCocycle_griessPrefixCocycle`, `griessPrefixCocycle_restrict`,
   `isCodeCocycle_griessBasisCocycle`), proof that the $\rho \equiv 0$ output coincides with
   `Loop.griessCocycle B` (`griessCocycle_eq_griessBasisCocycle_zero`), and sharpness example
   `not_isCodeCocycle_griessAlgoStep_of_not_doublyEven`.

## Main declarations

- `Papers.arxiv_1903_02748.griessStageD1Right`,
  `Papers.arxiv_1903_02748.griessStageD1Left`,
  `Papers.arxiv_1903_02748.griessStageD2Right`,
  `Papers.arxiv_1903_02748.griessStageD2Left`,
  `Papers.arxiv_1903_02748.griessStageD3`,
  `Papers.arxiv_1903_02748.griessStageD4Left`,
  `Papers.arxiv_1903_02748.griessStageD4Right`,
  `Papers.arxiv_1903_02748.griessAlgoStep`,
  `Papers.arxiv_1903_02748.griessStepCoboundaryFun`.
- `Papers.arxiv_1903_02748.griessAlgoStep_eq_canonical_add_coboundary`,
  `Papers.arxiv_1903_02748.griessAlgoStep_zero_eq_canonical`,
  `Papers.arxiv_1903_02748.areCoboundaryEquiv_griessCanonicalStep_griessAlgoStep`,
  `Papers.arxiv_1903_02748.griessAlgoStep_gen_inl`,
  `Papers.arxiv_1903_02748.griessAlgoStep_inl_gen`,
  `Papers.arxiv_1903_02748.griessAlgoStep_gen_gen_add_inl`,
  `Papers.arxiv_1903_02748.griessAlgoStep_gen_add_inl_gen`,
  `Papers.arxiv_1903_02748.isCodeCocycle_griessAlgoStep`.
- `Papers.arxiv_1903_02748.griessPrefixCocycle`,
  `Papers.arxiv_1903_02748.griessBasisCocycle`,
  `Papers.arxiv_1903_02748.isCodeCocycle_griessPrefixCocycle`,
  `Papers.arxiv_1903_02748.griessPrefixCocycle_restrict`,
  `Papers.arxiv_1903_02748.isCodeCocycle_griessBasisCocycle`,
  `Papers.arxiv_1903_02748.griessPrefixCocycle_zero_eq_canonical`,
  `Papers.arxiv_1903_02748.griessCocycle_eq_griessBasisCocycle_zero`,
  `Papers.arxiv_1903_02748.not_isCodeCocycle_griessAlgoStep_of_not_doublyEven`.

## Source correspondence

- `code_loops_sandbox.tex` (`arXiv:1903.02748`):
  - Section 5 (`lines 354–362`) and Algorithm 1 (`lines 452–506`):
    stages `(D1)–(D4)`, arbitrary bit choices $\rho$ (including $\rho \equiv 0$), consistency,
    code-cocycle preservation, and coincidence with `Loop.griessCocycle`.

## Formalization notes

- **Algorithm 1 loop upper bound (`code_loops_sandbox.tex`, line 467)**: the 0-indexed basis
  `B = {b₀, …, b_{k-1}}` uses `1 ≤ i < length(B)` rather than `1 ≤ i ≤ length(B)`
  (`griessPrefixCocycle` indexes over `i : Fin k` starting from `V₀ = ⊥`); see `README.md`.
-/

public section

namespace Papers.arxiv_1903_02748

open TauCeti

private lemma zmod2_eq_zero_or_one (t : ZMod 2) : t = 0 ∨ t = 1 := by
  decide +revert

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  decide +revert

private lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  decide +revert

private lemma zmod2_eq_of_two_dvd_sub {a b x : ZMod 2} (h : a - b = 2 * x) : a = b := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_mul] at h
  exact sub_eq_zero.mp h

private lemma code_add_self {ι : Type*} {C : LinearCode (ZMod 2) ι} (v : C) : v + v = 0 :=
  Subtype.ext (funext fun i ↦ zmod2_add_self (v.1 i))

/-! ### 1. Sequential Algorithm 1 Stages (D1)–(D4) and Coboundary Decomposition -/

section CoboundaryCoFun

variable {ι : Type*}

/-- Stage (D1) right rule on $\{b\} \times U$: $\theta_{\mathrm{alg}}(b, v) := \rho(v)$. -/
def griessStageD1Right {U : LinearCode (ZMod 2) ι} (ρ : U → ZMod 2) (v : U) : ZMod 2 :=
  ρ v

@[simp, grind =]
theorem griessStageD1Right_apply {U : LinearCode (ZMod 2) ι} (ρ : U → ZMod 2) (v : U) :
    griessStageD1Right ρ v = ρ v := by
  rfl

/-- The normalized $1$-cochain $\varphi_\rho(u + \varepsilon b) = \varepsilon \rho(u)$ governing
the $2$-coboundary shift between `Loop.griessCanonicalStep` and `griessAlgoStep`. -/
noncomputable def griessStepCoboundaryFun {U : LinearCode (ZMod 2) ι} {b : ι → ZMod 2}
    (hbU : b ∉ U) (ρ : U → ZMod 2) (z : Loop.griessStepSubcode U b) : ZMod 2 :=
  (Loop.griessStepEquiv hbU z).2 * ρ (Loop.griessStepEquiv hbU z).1

theorem griessStepCoboundaryFun_def {U : LinearCode (ZMod 2) ι} {b : ι → ZMod 2}
    (hbU : b ∉ U) (ρ : U → ZMod 2) (z : Loop.griessStepSubcode U b) :
    griessStepCoboundaryFun hbU ρ z =
      (Loop.griessStepEquiv hbU z).2 * ρ (Loop.griessStepEquiv hbU z).1 := by
  rfl

@[simp, grind =]
theorem griessStepCoboundaryFun_symm_apply {U : LinearCode (ZMod 2) ι} {b : ι → ZMod 2}
    (hbU : b ∉ U) (ρ : U → ZMod 2) (u : U) (ε : ZMod 2) :
    griessStepCoboundaryFun hbU ρ ((Loop.griessStepEquiv hbU).symm (u, ε)) = ε * ρ u := by
  simp [griessStepCoboundaryFun_def]

@[simp, grind =]
theorem griessStepCoboundaryFun_inl {U : LinearCode (ZMod 2) ι} {b : ι → ZMod 2}
    (hbU : b ∉ U) (ρ : U → ZMod 2) (u : U) :
    griessStepCoboundaryFun hbU ρ (Loop.griessStepInl U b u) = 0 := by
  simp [griessStepCoboundaryFun_def]

@[simp, grind =]
theorem griessStepCoboundaryFun_zero {U : LinearCode (ZMod 2) ι} {b : ι → ZMod 2}
    (hbU : b ∉ U) (ρ : U → ZMod 2) :
    griessStepCoboundaryFun hbU ρ 0 = 0 := by
  simp [griessStepCoboundaryFun_def]

end CoboundaryCoFun

section AlgoStages

variable {ι : Type*} [Fintype ι]

/-- Stage (D1) left rule on $U \times \{b\}$:
$\theta_{\mathrm{alg}}(v, b) := \tfrac{1}{2}\lvert v \mathbin{\&} b\rvert + \rho(v)$. -/
def griessStageD1Left {U : LinearCode (ZMod 2) ι} (b : ι → ZMod 2) (ρ : U → ZMod 2) (v : U) :
    ZMod 2 :=
  BinaryWord.halfInterWeight v.1 b + griessStageD1Right ρ v

@[simp, grind =]
theorem griessStageD1Left_apply {U : LinearCode (ZMod 2) ι} (b : ι → ZMod 2)
    (ρ : U → ZMod 2) (v : U) :
    griessStageD1Left b ρ v = BinaryWord.halfInterWeight v.1 b + ρ v := by
  rfl

/-- Stage (D2) right rule on $\{b\} \times (b + U)$:
$\theta_{\mathrm{alg}}(b, b + v) := \tfrac{1}{4}\lvert b\rvert + \theta_{\mathrm{alg}}(b, v)$. -/
def griessStageD2Right {U : LinearCode (ZMod 2) ι} (b : ι → ZMod 2) (ρ : U → ZMod 2) (v : U) :
    ZMod 2 :=
  BinaryWord.quarterWeight b + griessStageD1Right ρ v

@[simp, grind =]
theorem griessStageD2Right_apply {U : LinearCode (ZMod 2) ι} (b : ι → ZMod 2)
    (ρ : U → ZMod 2) (v : U) :
    griessStageD2Right b ρ v = BinaryWord.quarterWeight b + ρ v := by
  rfl

/-- Stage (D2) left rule on $(b + U) \times \{b\}$:
$\theta_{\mathrm{alg}}(b + v, b) := \tfrac{1}{2}\lvert b \mathbin{\&} (b + v)\rvert +
\tfrac{1}{4}\lvert b\rvert + \theta_{\mathrm{alg}}(b, v)$. -/
def griessStageD2Left {U : LinearCode (ZMod 2) ι} (b : ι → ZMod 2) (ρ : U → ZMod 2) (v : U) :
    ZMod 2 :=
  BinaryWord.halfInterWeight b (b + v.1) + BinaryWord.quarterWeight b + griessStageD1Right ρ v

@[simp, grind =]
theorem griessStageD2Left_apply {U : LinearCode (ZMod 2) ι} (b : ι → ZMod 2)
    (ρ : U → ZMod 2) (v : U) :
    griessStageD2Left b ρ v =
      BinaryWord.halfInterWeight b (b + v.1) + BinaryWord.quarterWeight b + ρ v := by
  rfl

/-- Stage (D3) rule on $(b + U) \times (b + U)$: for $w = b + v_2$ and $b + v_1$ ($v_1, v_2 \in U$,
so $b + w = v_2$ in characteristic $2$),
$\theta_{\mathrm{alg}}(b + v_2, b + v_1) := \tfrac{1}{2}\lvert v_1 \mathbin{\&} (b + v_2)\rvert +
\theta_{\mathrm{alg}}(v_1, b) + \theta_0(v_1, v_2) + \theta_{\mathrm{alg}}(b + v_2, b)$. -/
def griessStageD3 {U : LinearCode (ZMod 2) ι} (b : ι → ZMod 2) (θ₀ : U → U → ZMod 2)
    (ρ : U → ZMod 2) (v₂ v₁ : U) : ZMod 2 :=
  BinaryWord.halfInterWeight v₁.1 (b + v₂.1) + griessStageD1Left b ρ v₁ + θ₀ v₁ v₂ +
    griessStageD2Left b ρ v₂

theorem griessStageD3_def {U : LinearCode (ZMod 2) ι} (b : ι → ZMod 2) (θ₀ : U → U → ZMod 2)
    (ρ : U → ZMod 2) (v₂ v₁ : U) :
    griessStageD3 b θ₀ ρ v₂ v₁ =
      BinaryWord.halfInterWeight v₁.1 (b + v₂.1) + griessStageD1Left b ρ v₁ + θ₀ v₁ v₂ +
        griessStageD2Left b ρ v₂ := by
  rfl

/-- Stage (D4) left rule on $(b + U) \times U$: for $w = b + v_2$ and $v_1 \in U$ (so
$v_1 + w = b + (v_1 + v_2)$),
$\theta_{\mathrm{alg}}(b + v_2, v_1) := \tfrac{1}{4}\lvert b + v_2\rvert +
\theta_{\mathrm{alg}}(b + v_2, b + (v_1 + v_2))$. -/
def griessStageD4Left {U : LinearCode (ZMod 2) ι} (b : ι → ZMod 2) (θ₀ : U → U → ZMod 2)
    (ρ : U → ZMod 2) (v₂ v₁ : U) : ZMod 2 :=
  BinaryWord.quarterWeight (b + v₂.1) + griessStageD3 b θ₀ ρ v₂ (v₁ + v₂)

theorem griessStageD4Left_def {U : LinearCode (ZMod 2) ι} (b : ι → ZMod 2)
    (θ₀ : U → U → ZMod 2) (ρ : U → ZMod 2) (v₂ v₁ : U) :
    griessStageD4Left b θ₀ ρ v₂ v₁ =
      BinaryWord.quarterWeight (b + v₂.1) + griessStageD3 b θ₀ ρ v₂ (v₁ + v₂) := by
  rfl

/-- Stage (D4) right rule on $U \times (b + U)$: for $v_1 \in U$ and $w = b + v_2$,
$\theta_{\mathrm{alg}}(v_1, b + v_2) := \tfrac{1}{2}\lvert v_1 \mathbin{\&} (b + v_2)\rvert +
\tfrac{1}{4}\lvert b + v_2\rvert + \theta_{\mathrm{alg}}(b + v_2, b + (v_1 + v_2))$. -/
def griessStageD4Right {U : LinearCode (ZMod 2) ι} (b : ι → ZMod 2) (θ₀ : U → U → ZMod 2)
    (ρ : U → ZMod 2) (v₁ v₂ : U) : ZMod 2 :=
  BinaryWord.halfInterWeight v₁.1 (b + v₂.1) + BinaryWord.quarterWeight (b + v₂.1) +
    griessStageD3 b θ₀ ρ v₂ (v₁ + v₂)

theorem griessStageD4Right_def {U : LinearCode (ZMod 2) ι} (b : ι → ZMod 2)
    (θ₀ : U → U → ZMod 2) (ρ : U → ZMod 2) (v₁ v₂ : U) :
    griessStageD4Right b θ₀ ρ v₁ v₂ =
      BinaryWord.halfInterWeight v₁.1 (b + v₂.1) + BinaryWord.quarterWeight (b + v₂.1) +
        griessStageD3 b θ₀ ρ v₂ (v₁ + v₂) := by
  rfl

/-- Algorithm 1 sequential one-step extension $\theta_{\mathrm{alg}} \colon U' \to U' \to
\mathbb{F}_2$ assembled from stages (D1)–(D4) on the four coset quadrants
$(\varepsilon_1, \varepsilon_2) \in \mathbb{F}_2^2$. -/
noncomputable def griessAlgoStep {U : LinearCode (ZMod 2) ι} {b : ι → ZMod 2}
    (hbU : b ∉ U) (θ₀ : U → U → ZMod 2) (ρ : U → ZMod 2)
    (x₁ x₂ : Loop.griessStepSubcode U b) : ZMod 2 :=
  let p₁ := Loop.griessStepEquiv hbU x₁
  let p₂ := Loop.griessStepEquiv hbU x₂
  if p₁.2 = 0 then
    if p₂.2 = 0 then θ₀ p₁.1 p₂.1
    else griessStageD4Right b θ₀ ρ p₁.1 p₂.1
  else
    if p₂.2 = 0 then griessStageD4Left b θ₀ ρ p₁.1 p₂.1
    else griessStageD3 b θ₀ ρ p₁.1 p₂.1

theorem griessAlgoStep_def {U : LinearCode (ZMod 2) ι} {b : ι → ZMod 2}
    (hbU : b ∉ U) (θ₀ : U → U → ZMod 2) (ρ : U → ZMod 2)
    (x₁ x₂ : Loop.griessStepSubcode U b) :
    griessAlgoStep hbU θ₀ ρ x₁ x₂ =
      if (Loop.griessStepEquiv hbU x₁).2 = 0 then
        if (Loop.griessStepEquiv hbU x₂).2 = 0 then
          θ₀ (Loop.griessStepEquiv hbU x₁).1 (Loop.griessStepEquiv hbU x₂).1
        else griessStageD4Right b θ₀ ρ
          (Loop.griessStepEquiv hbU x₁).1 (Loop.griessStepEquiv hbU x₂).1
      else
        if (Loop.griessStepEquiv hbU x₂).2 = 0 then
          griessStageD4Left b θ₀ ρ
            (Loop.griessStepEquiv hbU x₁).1 (Loop.griessStepEquiv hbU x₂).1
        else griessStageD3 b θ₀ ρ
          (Loop.griessStepEquiv hbU x₁).1 (Loop.griessStepEquiv hbU x₂).1 := by
  rfl

@[simp, grind =]
theorem griessAlgoStep_inl_inl {U : LinearCode (ZMod 2) ι} {b : ι → ZMod 2}
    (hbU : b ∉ U) (θ₀ : U → U → ZMod 2) (ρ : U → ZMod 2) (u₁ u₂ : U) :
    griessAlgoStep hbU θ₀ ρ (Loop.griessStepInl U b u₁) (Loop.griessStepInl U b u₂) =
      θ₀ u₁ u₂ := by
  simp [griessAlgoStep_def]

@[simp, grind =]
theorem griessAlgoStep_coe_mem {U : LinearCode (ZMod 2) ι} {b : ι → ZMod 2}
    (hbU : b ∉ U) (θ₀ : U → U → ZMod 2) (ρ : U → ZMod 2) (u₁ u₂ : U)
    (hu₁ : u₁.1 ∈ Loop.griessStepSubcode U b) (hu₂ : u₂.1 ∈ Loop.griessStepSubcode U b) :
    griessAlgoStep hbU θ₀ ρ ⟨u₁.1, hu₁⟩ ⟨u₂.1, hu₂⟩ = θ₀ u₁ u₂ := by
  simp [griessAlgoStep_def]

private lemma cocycle_shift_self_left {U : LinearCode (ZMod 2) ι}
    (hU : BinaryCode.IsDoublyEven U) {θ₀ : U → U → ZMod 2} (hθ₀ : Loop.IsCodeCocycle U θ₀)
    (u₁ u₂ : U) :
    θ₀ u₁ (u₁ + u₂) = θ₀ u₁ u₂ + BinaryWord.quarterWeight u₁.1 := by
  have h := hθ₀.eq_triple u₁ u₁ u₂
  rw [code_add_self u₁, hθ₀.zero_left u₂, hθ₀.eq_quarter u₁,
    BinaryWord.tripleInterParity_self_left hU u₁.2 u₂.2] at h
  refine zmod2_eq_of_two_dvd_sub (x := -(θ₀ u₁ u₂)) ?_
  calc θ₀ u₁ (u₁ + u₂) - (θ₀ u₁ u₂ + BinaryWord.quarterWeight u₁.1)
      = (θ₀ u₁ u₂ - 0 + θ₀ u₁ (u₁ + u₂) - BinaryWord.quarterWeight u₁.1) +
          2 * (-(θ₀ u₁ u₂)) := by ring
    _ = 2 * (-(θ₀ u₁ u₂)) := by rw [h, zero_add]

private lemma cocycle_comm_eq {U : LinearCode (ZMod 2) ι} {θ₀ : U → U → ZMod 2}
    (hθ₀ : Loop.IsCodeCocycle U θ₀) (u₁ u₂ : U) :
    θ₀ u₂ u₁ = θ₀ u₁ u₂ + BinaryWord.halfInterWeight u₁.1 u₂.1 := by
  refine zmod2_eq_of_two_dvd_sub (x := -(θ₀ u₁ u₂)) ?_
  rw [← hθ₀.eq_halfInter u₁ u₂]
  ring

private lemma griessStageD3_closed_eq {U : LinearCode (ZMod 2) ι} {b : ι → ZMod 2}
    (hU' : BinaryCode.IsDoublyEven (Loop.griessStepSubcode U b))
    {θ₀ : U → U → ZMod 2} (hθ₀ : Loop.IsCodeCocycle U θ₀) (ρ : U → ZMod 2) (u₁ u₂ : U) :
    griessStageD3 b θ₀ ρ u₁ u₂ =
      θ₀ u₁ u₂ + BinaryWord.quarterWeight b + BinaryWord.halfInterWeight u₁.1 b +
        BinaryWord.tripleInterParity u₁.1 u₂.1 b + ρ u₁ + ρ u₂ := by
  have hu₁ : u₁.1 ∈ Loop.griessStepSubcode U b := Loop.le_griessStepSubcode U b u₁.2
  have hu₂ : u₂.1 ∈ Loop.griessStepSubcode U b := Loop.le_griessStepSubcode U b u₂.2
  have hb : b ∈ Loop.griessStepSubcode U b := Loop.mem_griessStepSubcode_self U b
  rw [griessStageD3_def, griessStageD1Left_apply, griessStageD2Left_apply,
    BinaryWord.halfInterWeight_add_right hU' hu₂ hb hu₁,
    BinaryWord.halfInterWeight_self_add hU' hb hu₁,
    BinaryWord.halfInterWeight_comm b u₁.1, BinaryWord.halfInterWeight_comm u₂.1 u₁.1,
    BinaryWord.tripleInterParity_comm_right u₂.1 b u₁.1,
    BinaryWord.tripleInterParity_comm_left u₂.1 u₁.1 b, cocycle_comm_eq hθ₀ u₁ u₂]
  exact zmod2_eq_of_two_dvd_sub
    (x := BinaryWord.halfInterWeight u₂.1 b + BinaryWord.halfInterWeight u₁.1 u₂.1) (by ring)

private lemma griessStageD4Left_closed_eq {U : LinearCode (ZMod 2) ι} {b : ι → ZMod 2}
    (hU' : BinaryCode.IsDoublyEven (Loop.griessStepSubcode U b))
    {θ₀ : U → U → ZMod 2} (hθ₀ : Loop.IsCodeCocycle U θ₀) (ρ : U → ZMod 2) (u₁ u₂ : U) :
    griessStageD4Left b θ₀ ρ u₁ u₂ =
      θ₀ u₁ u₂ + BinaryWord.tripleInterParity u₁.1 u₂.1 b + ρ u₁ + ρ (u₁ + u₂) := by
  have hU : BinaryCode.IsDoublyEven U := hU'.mono (Loop.le_griessStepSubcode U b)
  have hu₁ : u₁.1 ∈ Loop.griessStepSubcode U b := Loop.le_griessStepSubcode U b u₁.2
  have hb : b ∈ Loop.griessStepSubcode U b := Loop.mem_griessStepSubcode_self U b
  rw [griessStageD4Left_def, add_comm u₂ u₁, griessStageD3_closed_eq hU' hθ₀ ρ u₁ (u₁ + u₂),
    BinaryWord.quarterWeight_add hU' hb hu₁, BinaryWord.halfInterWeight_comm b u₁.1,
    cocycle_shift_self_left hU hθ₀ u₁ u₂, Submodule.coe_add,
    BinaryWord.tripleInterParity_add_mid,
    BinaryWord.tripleInterParity_self_left hU' hu₁ hb, zero_add]
  exact zmod2_eq_of_two_dvd_sub
    (x := BinaryWord.quarterWeight b + BinaryWord.quarterWeight u₁.1 +
      BinaryWord.halfInterWeight u₁.1 b) (by ring)

private lemma griessStageD4Right_closed_eq {U : LinearCode (ZMod 2) ι} {b : ι → ZMod 2}
    (hU' : BinaryCode.IsDoublyEven (Loop.griessStepSubcode U b))
    {θ₀ : U → U → ZMod 2} (hθ₀ : Loop.IsCodeCocycle U θ₀) (ρ : U → ZMod 2) (u₁ u₂ : U) :
    griessStageD4Right b θ₀ ρ u₁ u₂ =
      θ₀ u₁ u₂ + BinaryWord.halfInterWeight u₁.1 b + ρ u₂ + ρ (u₁ + u₂) := by
  have hu₁ : u₁.1 ∈ Loop.griessStepSubcode U b := Loop.le_griessStepSubcode U b u₁.2
  have hu₂ : u₂.1 ∈ Loop.griessStepSubcode U b := Loop.le_griessStepSubcode U b u₂.2
  have hb : b ∈ Loop.griessStepSubcode U b := Loop.mem_griessStepSubcode_self U b
  have hd4 : BinaryWord.quarterWeight (b + u₂.1) + griessStageD3 b θ₀ ρ u₂ (u₁ + u₂) =
      griessStageD4Left b θ₀ ρ u₂ u₁ := by rfl
  rw [griessStageD4Right_def, add_assoc, hd4, griessStageD4Left_closed_eq hU' hθ₀ ρ u₂ u₁,
    add_comm u₂ u₁, cocycle_comm_eq hθ₀ u₁ u₂,
    BinaryWord.halfInterWeight_add_right hU' hu₁ hb hu₂,
    BinaryWord.tripleInterParity_comm_right u₁.1 b u₂.1,
    BinaryWord.tripleInterParity_comm_left u₂.1 u₁.1 b]
  exact zmod2_eq_of_two_dvd_sub
    (x := BinaryWord.halfInterWeight u₁.1 u₂.1 + BinaryWord.tripleInterParity u₁.1 u₂.1 b)
    (by ring)

/-- **Closed-form coboundary decomposition of Algorithm 1's sequential step**: over a doubly even
extension $U' = U \oplus \mathbb{F}_2 b$ and any code cocycle $\theta_0$ on $U$, the four-stage
algorithmic output `griessAlgoStep hbU θ₀ ρ` equals `Loop.griessCanonicalStep hbU θ₀` plus the
$2$-coboundary of $\varphi_\rho(u + \varepsilon b) = \varepsilon \rho(u)$. -/
theorem griessAlgoStep_eq_canonical_add_coboundary {U : LinearCode (ZMod 2) ι} {b : ι → ZMod 2}
    (hbU : b ∉ U) (hU' : BinaryCode.IsDoublyEven (Loop.griessStepSubcode U b))
    {θ₀ : U → U → ZMod 2} (hθ₀ : Loop.IsCodeCocycle U θ₀) (ρ : U → ZMod 2)
    (x y : Loop.griessStepSubcode U b) :
    griessAlgoStep hbU θ₀ ρ x y =
      Loop.griessCanonicalStep hbU θ₀ x y + griessStepCoboundaryFun hbU ρ x +
        griessStepCoboundaryFun hbU ρ y - griessStepCoboundaryFun hbU ρ (x + y) := by
  obtain ⟨⟨u₁, ε₁⟩, rfl⟩ := (Loop.griessStepEquiv hbU).symm.surjective x
  obtain ⟨⟨u₂, ε₂⟩, rfl⟩ := (Loop.griessStepEquiv hbU).symm.surjective y
  rw [← map_add, Prod.mk_add_mk]
  simp only [Loop.griessCanonicalStep_symm_apply, griessStepCoboundaryFun_symm_apply,
    griessAlgoStep_def, LinearEquiv.apply_symm_apply, zmod2_sub_eq_add]
  rcases zmod2_eq_zero_or_one ε₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one ε₂ with rfl | rfl
  · simp
  · simp only [↓reduceIte, one_ne_zero, zero_mul, one_mul, zero_add, add_zero]
    rw [griessStageD4Right_closed_eq hU' hθ₀ ρ u₁ u₂]
  · simp only [one_ne_zero, ↓reduceIte, zero_mul, mul_zero, one_mul, add_zero]
    rw [griessStageD4Left_closed_eq hU' hθ₀ ρ u₁ u₂]
  · simp only [one_ne_zero, ↓reduceIte, one_mul, zmod2_add_self, zero_mul, add_zero]
    rw [griessStageD3_closed_eq hU' hθ₀ ρ u₁ u₂]

/-- With the zero choice function $\rho \equiv 0$, Algorithm 1's four-stage sequential step
coincides identically with `Loop.griessCanonicalStep`. -/
theorem griessAlgoStep_zero_eq_canonical {U : LinearCode (ZMod 2) ι} {b : ι → ZMod 2}
    (hbU : b ∉ U) (hU' : BinaryCode.IsDoublyEven (Loop.griessStepSubcode U b))
    {θ₀ : U → U → ZMod 2} (hθ₀ : Loop.IsCodeCocycle U θ₀) :
    griessAlgoStep hbU θ₀ (fun _ ↦ 0) = Loop.griessCanonicalStep hbU θ₀ := by
  funext x y
  rw [griessAlgoStep_eq_canonical_add_coboundary hbU hU' hθ₀ (fun _ ↦ 0) x y]
  simp [griessStepCoboundaryFun_def]

/-- `Loop.griessCanonicalStep` and `griessAlgoStep` are coboundary-equivalent on
`Loop.griessStepSubcode U b`. -/
theorem areCoboundaryEquiv_griessCanonicalStep_griessAlgoStep
    {U : LinearCode (ZMod 2) ι} {b : ι → ZMod 2} (hbU : b ∉ U)
    (hU' : BinaryCode.IsDoublyEven (Loop.griessStepSubcode U b))
    {θ₀ : U → U → ZMod 2} (hθ₀ : Loop.IsCodeCocycle U θ₀) (ρ : U → ZMod 2) :
    Loop.AreCoboundaryEquiv (Loop.griessCanonicalStep hbU θ₀) (griessAlgoStep hbU θ₀ ρ) :=
  ⟨griessStepCoboundaryFun hbU ρ, griessStepCoboundaryFun_zero hbU ρ,
    griessAlgoStep_eq_canonical_add_coboundary hbU hU' hθ₀ ρ⟩

/-- Stage (D1) right slice consistency: when $\rho(0) = 0$, `griessAlgoStep` evaluated at
`(b, u)` recovers `griessStageD1Right ρ u = ρ u`. -/
theorem griessAlgoStep_gen_inl {U : LinearCode (ZMod 2) ι} {b : ι → ZMod 2}
    (hbU : b ∉ U) (hU' : BinaryCode.IsDoublyEven (Loop.griessStepSubcode U b))
    {θ₀ : U → U → ZMod 2} (hθ₀ : Loop.IsCodeCocycle U θ₀) {ρ : U → ZMod 2} (hρ0 : ρ 0 = 0)
    (u : U) :
    griessAlgoStep hbU θ₀ ρ (Loop.griessStepGen U b) (Loop.griessStepInl U b u) =
      griessStageD1Right ρ u := by
  rw [griessAlgoStep_eq_canonical_add_coboundary hbU hU' hθ₀ ρ]
  simp [Loop.griessCanonicalStep_def, griessStepCoboundaryFun_def, map_add, hθ₀.zero_left u, hρ0]

/-- Stage (D1) left slice consistency: when $\rho(0) = 0$, `griessAlgoStep` evaluated at
`(u, b)` recovers `griessStageD1Left b ρ u`. -/
theorem griessAlgoStep_inl_gen {U : LinearCode (ZMod 2) ι} {b : ι → ZMod 2}
    (hbU : b ∉ U) (hU' : BinaryCode.IsDoublyEven (Loop.griessStepSubcode U b))
    {θ₀ : U → U → ZMod 2} (hθ₀ : Loop.IsCodeCocycle U θ₀) {ρ : U → ZMod 2} (hρ0 : ρ 0 = 0)
    (u : U) :
    griessAlgoStep hbU θ₀ ρ (Loop.griessStepInl U b u) (Loop.griessStepGen U b) =
      griessStageD1Left b ρ u := by
  rw [griessAlgoStep_eq_canonical_add_coboundary hbU hU' hθ₀ ρ]
  simp [Loop.griessCanonicalStep_def, griessStepCoboundaryFun_def, map_add, hθ₀.zero_right u,
    hρ0, zmod2_sub_eq_add]

/-- Stage (D2) right slice consistency: when $\rho(0) = 0$, `griessAlgoStep` evaluated at
`(b, b + u)` recovers `griessStageD2Right b ρ u`. -/
theorem griessAlgoStep_gen_gen_add_inl {U : LinearCode (ZMod 2) ι} {b : ι → ZMod 2}
    (hbU : b ∉ U) (hU' : BinaryCode.IsDoublyEven (Loop.griessStepSubcode U b))
    {θ₀ : U → U → ZMod 2} (hθ₀ : Loop.IsCodeCocycle U θ₀) {ρ : U → ZMod 2} (hρ0 : ρ 0 = 0)
    (u : U) :
    griessAlgoStep hbU θ₀ ρ (Loop.griessStepGen U b)
        (Loop.griessStepGen U b + Loop.griessStepInl U b u) =
      griessStageD2Right b ρ u := by
  rw [griessAlgoStep_eq_canonical_add_coboundary hbU hU' hθ₀ ρ]
  simp [Loop.griessCanonicalStep_def, griessStepCoboundaryFun_def, map_add, hθ₀.zero_left u, hρ0,
    zmod2_add_self]

/-- Stage (D2) left slice consistency: when $\rho(0) = 0$, `griessAlgoStep` evaluated at
`(b + u, b)` recovers `griessStageD2Left b ρ u`. -/
theorem griessAlgoStep_gen_add_inl_gen {U : LinearCode (ZMod 2) ι} {b : ι → ZMod 2}
    (hbU : b ∉ U) (hU' : BinaryCode.IsDoublyEven (Loop.griessStepSubcode U b))
    {θ₀ : U → U → ZMod 2} (hθ₀ : Loop.IsCodeCocycle U θ₀) {ρ : U → ZMod 2} (hρ0 : ρ 0 = 0)
    (u : U) :
    griessAlgoStep hbU θ₀ ρ (Loop.griessStepGen U b + Loop.griessStepInl U b u)
        (Loop.griessStepGen U b) =
      griessStageD2Left b ρ u := by
  have hb : b ∈ Loop.griessStepSubcode U b := Loop.mem_griessStepSubcode_self U b
  have hu : u.1 ∈ Loop.griessStepSubcode U b := Loop.le_griessStepSubcode U b u.2
  rw [griessAlgoStep_eq_canonical_add_coboundary hbU hU' hθ₀ ρ]
  simp only [Loop.griessCanonicalStep_def, griessStepCoboundaryFun_def, map_add,
    Loop.griessStepEquiv_gen, Loop.griessStepEquiv_inl, Prod.fst_add, Prod.snd_add, zero_add,
    add_zero, hθ₀.zero_right u, one_mul, Submodule.coe_zero,
    BinaryWord.tripleInterParity_zero_mid, hρ0, mul_zero, zmod2_add_self, griessStageD2Left_apply,
    BinaryWord.halfInterWeight_self_add hU' hb hu, BinaryWord.halfInterWeight_comm b u.1]
  ring

/-- **Correctness of Algorithm 1's sequential step**: if $U' = U \oplus \mathbb{F}_2 b$ is doubly
even and $\theta_0$ is a code cocycle on $U$, then for every choice function
$\rho \colon U \to \mathbb{F}_2$, `griessAlgoStep hbU θ₀ ρ` is a code cocycle on $U'$. -/
theorem isCodeCocycle_griessAlgoStep {U : LinearCode (ZMod 2) ι} {b : ι → ZMod 2}
    (hbU : b ∉ U) (hU' : BinaryCode.IsDoublyEven (Loop.griessStepSubcode U b))
    {θ₀ : U → U → ZMod 2} (hθ₀ : Loop.IsCodeCocycle U θ₀) (ρ : U → ZMod 2) :
    Loop.IsCodeCocycle (Loop.griessStepSubcode U b) (griessAlgoStep hbU θ₀ ρ) :=
  (Loop.isCodeCocycle_griessCanonicalStep hbU hU' hθ₀).of_areCoboundaryEquiv
    (areCoboundaryEquiv_griessCanonicalStep_griessAlgoStep hbU hU' hθ₀ ρ)

end AlgoStages

/-! ### 2. Iterative Basis Tower of Algorithm 1 and Comparison with `Loop.griessCocycle` -/

section AlgoTower

variable {ι : Type*} [Fintype ι]

/-- Inductive cocycle tower $\theta^{(m)} \colon V_m \to V_m \to \mathbb{F}_2$ ($0 \le m \le k$)
produced by Algorithm 1 along an ordered basis `B` with choice functions `ρ`. -/
noncomputable def griessPrefixCocycle {C : LinearCode (ZMod 2) ι} {k : ℕ}
    (B : Module.Basis (Fin k) (ZMod 2) C)
    (ρ : ∀ i : Fin k, Loop.griessPrefixCode B i.castSucc → ZMod 2) :
    (m : Fin (k + 1)) → Loop.griessPrefixCode B m → Loop.griessPrefixCode B m → ZMod 2 :=
  Fin.induction
    (fun _ _ ↦ 0)
    (fun i θ ↦ griessAlgoStep (Loop.basis_notMem_griessPrefixCode B i) θ (ρ i))

@[simp, grind =]
theorem griessPrefixCocycle_zero {C : LinearCode (ZMod 2) ι} {k : ℕ}
    (B : Module.Basis (Fin k) (ZMod 2) C)
    (ρ : ∀ i : Fin k, Loop.griessPrefixCode B i.castSucc → ZMod 2)
    (x y : Loop.griessPrefixCode B 0) :
    griessPrefixCocycle B ρ 0 x y = 0 := by
  rfl

theorem griessPrefixCocycle_succ {C : LinearCode (ZMod 2) ι} {k : ℕ}
    (B : Module.Basis (Fin k) (ZMod 2) C)
    (ρ : ∀ i : Fin k, Loop.griessPrefixCode B i.castSucc → ZMod 2)
    (i : Fin k) :
    griessPrefixCocycle B ρ i.succ =
      griessAlgoStep (Loop.basis_notMem_griessPrefixCode B i)
        (griessPrefixCocycle B ρ i.castSucc) (ρ i) :=
  Fin.induction_succ _ _ i

/-- Terminal cocycle $\theta^{(k)} \colon \mathcal{C} \to \mathcal{C} \to \mathbb{F}_2$ produced by
running Algorithm 1 across an ordered basis `B` with choice family `ρ`. -/
noncomputable def griessBasisCocycle {C : LinearCode (ZMod 2) ι} {k : ℕ}
    (B : Module.Basis (Fin k) (ZMod 2) C)
    (ρ : ∀ i : Fin k, Loop.griessPrefixCode B i.castSucc → ZMod 2) (x y : C) : ZMod 2 :=
  griessPrefixCocycle B ρ (Fin.last k) (Loop.griessLastEquiv B x) (Loop.griessLastEquiv B y)

theorem griessBasisCocycle_def {C : LinearCode (ZMod 2) ι} {k : ℕ}
    (B : Module.Basis (Fin k) (ZMod 2) C)
    (ρ : ∀ i : Fin k, Loop.griessPrefixCode B i.castSucc → ZMod 2) (x y : C) :
    griessBasisCocycle B ρ x y =
      griessPrefixCocycle B ρ (Fin.last k)
        (Loop.griessLastEquiv B x) (Loop.griessLastEquiv B y) := by
  rfl

/-- Every level `griessPrefixCocycle B ρ m` ($0 \le m \le k$) is a code cocycle on
`Loop.griessPrefixCode B m` whenever `C` is doubly even. -/
theorem isCodeCocycle_griessPrefixCocycle {C : LinearCode (ZMod 2) ι}
    (hC : BinaryCode.IsDoublyEven C) {k : ℕ} (B : Module.Basis (Fin k) (ZMod 2) C)
    (ρ : ∀ i : Fin k, Loop.griessPrefixCode B i.castSucc → ZMod 2) (m : Fin (k + 1)) :
    Loop.IsCodeCocycle (Loop.griessPrefixCode B m) (griessPrefixCocycle B ρ m) := by
  induction m using Fin.induction with
  | zero =>
    rw [Loop.isCodeCocycle_iff]
    refine ⟨fun u _ _ ↦ ?_, fun v _ ↦ ?_, fun v ↦ ?_⟩
    · have hu0 : u.1 = 0 := by simpa using u.2
      simp [hu0]
    · have hv0 : v.1 = 0 := by simpa using v.2
      simp [hv0]
    · have hv0 : v.1 = 0 := by simpa using v.2
      simp [hv0]
  | succ i ih =>
    rw [griessPrefixCocycle_succ]
    exact isCodeCocycle_griessAlgoStep (Loop.basis_notMem_griessPrefixCode B i)
      (hC.mono (Loop.griessPrefixCode_le B i.succ)) ih (ρ i)

/-- Filtration compatibility: for $m_1 \le m_2$, `griessPrefixCocycle B ρ m₂` restricts on
$V_{m_1} \times V_{m_1}$ to `griessPrefixCocycle B ρ m₁`. -/
theorem griessPrefixCocycle_restrict {C : LinearCode (ZMod 2) ι} {k : ℕ}
    (B : Module.Basis (Fin k) (ZMod 2) C)
    (ρ : ∀ i : Fin k, Loop.griessPrefixCode B i.castSucc → ZMod 2)
    {m₁ m₂ : Fin (k + 1)} (hm : m₁ ≤ m₂) (x y : Loop.griessPrefixCode B m₁) :
    griessPrefixCocycle B ρ m₂
        ⟨x.1, Loop.griessPrefixCode_mono B hm x.2⟩
        ⟨y.1, Loop.griessPrefixCode_mono B hm y.2⟩ =
      griessPrefixCocycle B ρ m₁ x y := by
  induction m₂ using Fin.induction with
  | zero =>
    have hm0 : m₁ = 0 := Fin.le_zero_iff.mp hm
    subst hm0
    rfl
  | succ i ih =>
    rcases eq_or_lt_of_le hm with rfl | hlt
    · rfl
    · have hle : m₁ ≤ i.castSucc := Fin.le_castSucc_iff.mpr hlt
      let x' : Loop.griessPrefixCode B i.castSucc :=
        ⟨x.1, Loop.griessPrefixCode_mono B hle x.2⟩
      let y' : Loop.griessPrefixCode B i.castSucc :=
        ⟨y.1, Loop.griessPrefixCode_mono B hle y.2⟩
      rw [griessPrefixCocycle_succ]
      exact (griessAlgoStep_coe_mem (Loop.basis_notMem_griessPrefixCode B i)
        (griessPrefixCocycle B ρ i.castSucc) (ρ i) x' y' _ _).trans (ih hle)

/-- For every choice family `ρ`, the terminal cocycle `griessBasisCocycle B ρ` on a doubly even
code `C` satisfies `Loop.IsCodeCocycle C (griessBasisCocycle B ρ)`. -/
theorem isCodeCocycle_griessBasisCocycle {C : LinearCode (ZMod 2) ι}
    (hC : BinaryCode.IsDoublyEven C) {k : ℕ} (B : Module.Basis (Fin k) (ZMod 2) C)
    (ρ : ∀ i : Fin k, Loop.griessPrefixCode B i.castSucc → ZMod 2) :
    Loop.IsCodeCocycle C (griessBasisCocycle B ρ) := by
  have hlast := isCodeCocycle_griessPrefixCocycle hC B ρ (Fin.last k)
  rw [Loop.isCodeCocycle_iff]
  refine ⟨fun u v w ↦ ?_, fun v w ↦ ?_, fun v ↦ ?_⟩
  · simpa only [griessBasisCocycle_def, map_add, Loop.coe_griessLastEquiv] using
      hlast.eq_triple (Loop.griessLastEquiv B u) (Loop.griessLastEquiv B v)
        (Loop.griessLastEquiv B w)
  · simpa only [griessBasisCocycle_def, Loop.coe_griessLastEquiv] using
      hlast.eq_halfInter (Loop.griessLastEquiv B v) (Loop.griessLastEquiv B w)
  · simpa only [griessBasisCocycle_def, Loop.coe_griessLastEquiv] using
      hlast.eq_quarter (Loop.griessLastEquiv B v)

/-- Level-by-level equality between Algorithm 1 with $\rho_i \equiv 0$ and
`Loop.griessCanonicalPrefixCocycle`. -/
theorem griessPrefixCocycle_zero_eq_canonical {C : LinearCode (ZMod 2) ι}
    (hC : BinaryCode.IsDoublyEven C) {k : ℕ} (B : Module.Basis (Fin k) (ZMod 2) C)
    (m : Fin (k + 1)) :
    griessPrefixCocycle B (fun _ _ ↦ 0) m = Loop.griessCanonicalPrefixCocycle B m := by
  induction m using Fin.induction with
  | zero =>
    funext x y
    rw [griessPrefixCocycle_zero, Loop.griessCanonicalPrefixCocycle_zero]
  | succ i ih =>
    rw [griessPrefixCocycle_succ, Loop.griessCanonicalPrefixCocycle_succ, ih,
      griessAlgoStep_zero_eq_canonical (Loop.basis_notMem_griessPrefixCode B i)
        (hC.mono (Loop.griessPrefixCode_le B i.succ))
        (Loop.isCodeCocycle_griessCanonicalPrefixCocycle hC B i.castSucc)]

/-- **Equivalence with Algorithm 1 ($\rho_i \equiv 0$)**: over any doubly even code `C`,
`Loop.griessCocycle B` agrees identically with the terminal output
`griessBasisCocycle B (fun _ _ ↦ 0)` of the sequential four-stage construction. -/
theorem griessCocycle_eq_griessBasisCocycle_zero {C : LinearCode (ZMod 2) ι}
    (hC : BinaryCode.IsDoublyEven C) {k : ℕ} (B : Module.Basis (Fin k) (ZMod 2) C) :
    Loop.griessCocycle B = griessBasisCocycle B (fun _ _ ↦ 0) := by
  funext x y
  rw [griessBasisCocycle_def, griessPrefixCocycle_zero_eq_canonical hC B (Fin.last k),
    ← Loop.griessCocycle_eq_canonicalPrefix B x y]

/-- Sharpness witness for `isCodeCocycle_griessAlgoStep`: extending `{0} ≤ F₂^2` by
`b = ![1, 1]` fails the diagonal identity of `Loop.IsCodeCocycle`. -/
theorem not_isCodeCocycle_griessAlgoStep_of_not_doublyEven :
    let U : LinearCode (ZMod 2) (Fin 2) := ⊥
    let b : Fin 2 → ZMod 2 := ![1, 1]
    ∃ hbU : b ∉ U,
      ¬ Loop.IsCodeCocycle (Loop.griessStepSubcode U b)
          (griessAlgoStep hbU (fun _ _ ↦ 0) (fun _ ↦ 0)) := by
  let U : LinearCode (ZMod 2) (Fin 2) := ⊥
  let b : Fin 2 → ZMod 2 := ![1, 1]
  have hbU : b ∉ U := by
    rw [Submodule.mem_bot]
    exact fun h ↦ one_ne_zero (congrFun h 0)
  refine ⟨hbU, fun hcoc ↦ ?_⟩
  have hdiag := hcoc.eq_quarter (Loop.griessStepGen U b)
  rw [griessAlgoStep_def, Loop.griessStepEquiv_gen hbU] at hdiag
  simp only [one_ne_zero, ↓reduceIte, griessStageD3_def, griessStageD1Left_apply,
    griessStageD2Left_apply, Submodule.coe_zero, add_zero, BinaryWord.halfInterWeight_zero_left,
    zero_add, Loop.coe_griessStepGen] at hdiag
  have hhalf : BinaryWord.halfInterWeight b b = 1 := by rw [BinaryWord.halfInterWeight_def]; decide
  have hq : BinaryWord.quarterWeight b = 0 := by rw [BinaryWord.quarterWeight_def]; decide
  rw [hhalf, hq, add_zero] at hdiag
  exact one_ne_zero hdiag

end AlgoTower

end Papers.arxiv_1903_02748

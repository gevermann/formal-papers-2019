module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahsene Altinkaya, Samaneh G. Hamidi, Jay
   M. Jahangiri, Sibel Yalcin, "Inclusion properties for bi-univalent functions of complex order
   defined by combining of Faber polynomial expansions and Fibonacci numbers", arXiv:1901.07367
   (v1), https://arxiv.org/abs/1901.07367v1. Original paper copyright (c) 2019 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Init

/-!
# Computable Rational Box-Tree Verifier Definitions for Theorem 10

Defines the computable rational interval-subdivision types and boolean verifier (`ProofWitness`,
`BoxTree`, `checkLeaf`, `checkTree`) supporting Theorem 10 (`main.tex:581-767`) in
`main.tex` (`arXiv:1901.07367v1`) when $3 |w| |\tau| < 4$.

Keeping these pure-`ℚ` definitions in a standalone module lets `TheoremTwoCert` check
`theoremTwoTree` via kernel `decide` without importing `Mathlib.Analysis.Complex.Basic`.

## Main declarations

- `ProofWitness`, `BoxTree`: rational subdivision and interval-witness certificates.
- `tauLoQ`, `tauHiQ`, `tauSqLoQ`, `tauSqHiQ`, `tauCuHiQ`, `r32LoQ`, `r32HiQ`, `qLoQ`, `qHiQ`,
  `pLoQ`, `pHiQ`: rational interval enclosures for paper constants.
- `minSqDiffQ`, `d312SqLoQ`, `a3SqLoQ`, `c6SqLoQ`, `a5SqHiQ`, `rhsLoQ`, `aHiQ`, `usedQ`,
  `puAbsQ`, `dfQ`, `pAbsQ`: rational interval bounds for the fifth-order Parseval reduction.
- `checkLeaf`, `checkTree`: computable `Bool` verifier over `ℚ`.
- `checkTree_splitU_eq`, `checkTree_splitC_eq`, `checkTree_splitX_eq`,
  `checkTree_splitU_mp`, `checkTree_splitC_mp`, `checkTree_splitX_mp`: split characterization
  lemmas for `checkTree`.
- `checkLeaf_uExcl_mp`, `checkLeaf_xExcl_mp`, `checkLeaf_rNeg_mp`, `checkLeaf_deg5_mp`:
  leaf witness projection lemmas for `checkLeaf`.
- `minSqDiffQ_of_le_left`, `minSqDiffQ_of_ge_right`, `minSqDiffQ_of_mid`,
  `neg_puLo_le_puAbsQ`, `puHi_le_puAbsQ`: branch and bound lemmas.

## Source correspondence

Supports Theorem 10 (`main.tex:581-767`) in `main.tex`
(`arXiv:1901.07367v1`).
-/

public section

namespace Papers.arxiv_1901_07367

/-- Rational interval witness closing a leaf box in `(u, c, x)`. -/
inductive ProofWitness where
  | uExcl
  | xExcl (d312Lo : ℚ)
  | rNeg (d312Lo x1Cap : ℚ)
  | deg5 (d312Lo x1Cap c6Lo cwHi radHi : ℚ)
  deriving DecidableEq

/-- Binary adaptive spatial subdivision tree over `(u, c, x)`. -/
inductive BoxTree where
  | leaf (wit : ProofWitness)
  | splitU (lo hi : BoxTree)
  | splitC (lo hi : BoxTree)
  | splitX (lo hi : BoxTree)
  deriving DecidableEq

/-- Rational lower bound for `|Real.goldenConj|`. -/
@[expose] def tauLoQ : ℚ := 61803 / 100000
/-- Rational upper bound for `|Real.goldenConj|`. -/
@[expose] def tauHiQ : ℚ := 61804 / 100000
/-- Rational lower bound for `|Real.goldenConj| ^ 2`. -/
@[expose] def tauSqLoQ : ℚ := tauLoQ * tauLoQ
/-- Rational upper bound for `|Real.goldenConj| ^ 2`. -/
@[expose] def tauSqHiQ : ℚ := tauHiQ * tauHiQ
/-- Rational upper bound for `|Real.goldenConj| ^ 3`. -/
@[expose] def tauCuHiQ : ℚ := tauSqHiQ * tauHiQ
/-- Rational lower bound for the parameter ratio `r₃₂`. -/
@[expose] def r32LoQ : ℚ := 8 / 9
/-- Rational upper bound for the parameter ratio `r₃₂`. -/
@[expose] def r32HiQ : ℚ := 9 / 8
/-- Rational lower bound for the parameter ratio `q`. -/
@[expose] def qLoQ : ℚ := 25 / 24
/-- Rational upper bound for the parameter ratio `q`. -/
@[expose] def qHiQ : ℚ := 3 / 2
/-- Rational lower bound for the parameter ratio `p`. -/
@[expose] def pLoQ : ℚ := 100 / 81
/-- Rational upper bound for the parameter ratio `p`. -/
@[expose] def pHiQ : ℚ := 9 / 4

/-- Rational lower bound for `‖k * w - a‖ ^ 2` when `k * ‖w‖ ∈ [klo, khi]` and `c ≤ c1`. -/
@[expose] def minSqDiffQ (klo khi a c1 : ℚ) : ℚ :=
  let ac := a * c1
  let kstar := if ac ≤ klo then klo else if khi ≤ ac then khi else ac
  (kstar - ac) ^ 2 + a ^ 2 * (1 - c1 ^ 2)

/-- Rational lower bound for `‖3 * w - 12‖ ^ 2`. -/
@[expose] def d312SqLoQ (u0 u1 c1 : ℚ) : ℚ := minSqDiffQ (3 * u0) (3 * u1) 12 c1

/-- Rational lower bound for `‖(10 / 3 * r₃₂) * w - 12‖ ^ 2`. -/
@[expose] def a3SqLoQ (u0 u1 c1 : ℚ) : ℚ :=
  minSqDiffQ (10 / 3 * r32LoQ * u0) (10 / 3 * r32HiQ * u1) 12 c1

/-- Rational lower bound for `‖p * w - 6‖ ^ 2`. -/
@[expose] def c6SqLoQ (u0 u1 c1 : ℚ) : ℚ := minSqDiffQ (pLoQ * u0) (pHiQ * u1) 6 c1

/-- Rational upper bound for `‖(3 / 2 * q) * w - 6‖ ^ 2`. -/
@[expose] def a5SqHiQ (u0 u1 c0 : ℚ) : ℚ :=
  max ((3 / 2 * qLoQ * u0 - 6 * c0) ^ 2 + 36 * (1 - c0 ^ 2))
    ((3 / 2 * qHiQ * u1 - 6 * c0) ^ 2 + 36 * (1 - c0 ^ 2))

/-- Rational lower bound for the normalized right-hand side of the `a₃` inequality. -/
@[expose] def rhsLoQ (u0 d : ℚ) : ℚ := 1 + (3 * u0 * tauLoQ - 4) / (d * tauLoQ + 4)

/-- Rational upper bound for `(3 / 4) * |τ| * ‖w‖`. -/
@[expose] def aHiQ (u1 : ℚ) : ℚ := (3 / 4) * tauHiQ * u1

/-- Rational lower bound on the Parseval budget consumed on a box. -/
@[expose] def usedQ (u0 u1 c1 x0 x1 d x1Cap : ℚ) : ℚ :=
  let x1Eff := min x1 x1Cap
  let rhsLo := rhsLoQ u0 d
  let aHi := aHiQ u1
  let yt := rhsLo - aHi * x1Eff
  let lin := 2 - 4 * rhsLo * aHi
  let lb2 := 2 * rhsLo ^ 2 + (if 0 ≤ lin then lin * x0 else lin * x1Eff) + 2 * aHi ^ 2 * x0 ^ 2
  let lbxy2 := if 3 * aHi * x1Eff ≤ rhsLo then x0 * (rhsLo - aHi * x0) ^ 2 else x0 * yt ^ 2
  lb2 + 2 * (d312SqLoQ u0 u1 c1 / 16) * tauSqLoQ * x0 ^ 2 +
    (1 / 2) * a3SqLoQ u0 u1 c1 * tauSqLoQ * lbxy2

/-- Rational upper bound for `|P(‖w‖)|` on `[u0, u1]`. -/
@[expose] def puAbsQ (u0 u1 : ℚ) : ℚ :=
  let puLo := -(3 / 4) * pHiQ * u1 ^ 3 + (27 / 2 * qHiQ - 27 / 8) * u0 ^ 2 +
    (9 - 42 * qHiQ) * u1 + 4
  let puHi := -(3 / 4) * pLoQ * u0 ^ 3 + (27 / 2 * qLoQ - 27 / 8) * u1 ^ 2 +
    (9 - 42 * qLoQ) * u0 + 4
  max (max puLo (-puLo)) (max puHi (-puHi))

/-- Rational Lipschitz bound for `P(w) - P(‖w‖)` divided by `‖w - ‖w‖‖`. -/
@[expose] def dfQ (u1 : ℚ) : ℚ :=
  (3 / 4) * pHiQ * (3 * u1 ^ 2) + (27 / 2 * qHiQ - 27 / 8) * (2 * u1) + (42 * qHiQ - 9)

/-- Rational upper bound for `‖P(w)‖` on a box. -/
@[expose] def pAbsQ (u0 u1 cw : ℚ) : ℚ := puAbsQ u0 u1 + cw * u1 * dfQ u1

/-- Rational leaf verifier for a single `ProofWitness`. -/
@[expose] def checkLeaf (u0 u1 c0 c1 x0 x1 : ℚ) (wit : ProofWitness) : Bool :=
  match wit with
  | .uExcl => decide (4 ≤ 3 * u0 * tauLoQ)
  | .xExcl d =>
      decide (0 ≤ d) && decide (d ^ 2 ≤ d312SqLoQ u0 u1 c1) &&
        decide (4 < (d * tauLoQ + 4) * x0)
  | .rNeg d x1Cap =>
      let yt := rhsLoQ u0 d - aHiQ u1 * min x1 x1Cap
      decide (0 ≤ d) && decide (d ^ 2 ≤ d312SqLoQ u0 u1 c1) &&
        decide (4 ≤ (d * tauLoQ + 4) * x1Cap) && decide (0 ≤ yt) &&
        decide (2 ≤ usedQ u0 u1 c1 x0 x1 d x1Cap)
  | .deg5 d x1Cap c6 cw rad =>
      let x1Eff := min x1 x1Cap
      let yt := rhsLoQ u0 d - aHiQ u1 * x1Eff
      let used := usedQ u0 u1 c1 x0 x1 d x1Cap
      let sRad := 2 + 2 * a5SqHiQ u0 u1 c0 * tauSqHiQ * x1Eff
      decide (0 ≤ d) && decide (d ^ 2 ≤ d312SqLoQ u0 u1 c1) &&
        decide (4 ≤ (d * tauLoQ + 4) * x1Cap) && decide (0 ≤ yt) &&
        decide (used < 2) && decide (0 ≤ c6) && decide (c6 ^ 2 ≤ c6SqLoQ u0 u1 c1) &&
        decide (0 ≤ cw) && decide (2 * (1 - c0) ≤ cw ^ 2) && decide (0 ≤ rad) &&
        decide (sRad * (2 - used) ≤ rad ^ 2) &&
        decide (rad + pAbsQ u0 u1 cw * tauCuHiQ * x1Eff ^ 2 < c6 * tauLoQ * yt ^ 2)

/-- Recursive spatial box-tree verifier over `(u, c, x)`. -/
@[expose] def checkTree (u0 u1 c0 c1 x0 x1 : ℚ) (t : BoxTree) : Bool :=
  match t with
  | .leaf wit => checkLeaf u0 u1 c0 c1 x0 x1 wit
  | .splitU lo hi =>
      let um := (u0 + u1) / 2
      checkTree u0 um c0 c1 x0 x1 lo && checkTree um u1 c0 c1 x0 x1 hi
  | .splitC lo hi =>
      let cm := (c0 + c1) / 2
      checkTree u0 u1 c0 cm x0 x1 lo && checkTree u0 u1 cm c1 x0 x1 hi
  | .splitX lo hi =>
      let xm := (x0 + x1) / 2
      checkTree u0 u1 c0 c1 x0 xm lo && checkTree u0 u1 c0 c1 xm x1 hi

/-- Splitting soundness equivalence for `checkTree` along the `u`-coordinate. -/
theorem checkTree_splitU_eq {u0 u1 um c0 c1 x0 x1 : ℚ} {lo hi : BoxTree}
    (hum : (u0 + u1) / 2 = um)
    (h1 : checkTree u0 um c0 c1 x0 x1 lo = true)
    (h2 : checkTree um u1 c0 c1 x0 x1 hi = true) :
    checkTree u0 u1 c0 c1 x0 x1 (.splitU lo hi) = true := by
  simp only [checkTree, Bool.and_eq_true, hum]; exact ⟨h1, h2⟩

/-- Splitting soundness equivalence for `checkTree` along the `c`-coordinate. -/
theorem checkTree_splitC_eq {u0 u1 c0 c1 um x0 x1 : ℚ} {lo hi : BoxTree}
    (hum : (c0 + c1) / 2 = um)
    (h1 : checkTree u0 u1 c0 um x0 x1 lo = true)
    (h2 : checkTree u0 u1 um c1 x0 x1 hi = true) :
    checkTree u0 u1 c0 c1 x0 x1 (.splitC lo hi) = true := by
  simp only [checkTree, Bool.and_eq_true, hum]; exact ⟨h1, h2⟩

/-- Splitting soundness equivalence for `checkTree` along the `x`-coordinate. -/
theorem checkTree_splitX_eq {u0 u1 c0 c1 x0 x1 um : ℚ} {lo hi : BoxTree}
    (hum : (x0 + x1) / 2 = um)
    (h1 : checkTree u0 u1 c0 c1 x0 um lo = true)
    (h2 : checkTree u0 u1 c0 c1 um x1 hi = true) :
    checkTree u0 u1 c0 c1 x0 x1 (.splitX lo hi) = true := by
  simp only [checkTree, Bool.and_eq_true, hum]; exact ⟨h1, h2⟩

/-- Branch extraction for `checkTree` on `splitU`. -/
theorem checkTree_splitU_mp {u0 u1 c0 c1 x0 x1 : ℚ} {lo hi : BoxTree}
    (h : checkTree u0 u1 c0 c1 x0 x1 (.splitU lo hi) = true) :
    checkTree u0 ((u0 + u1) / 2) c0 c1 x0 x1 lo = true ∧
      checkTree ((u0 + u1) / 2) u1 c0 c1 x0 x1 hi = true := by
  simpa only [checkTree, Bool.and_eq_true] using h

/-- Branch extraction for `checkTree` on `splitC`. -/
theorem checkTree_splitC_mp {u0 u1 c0 c1 x0 x1 : ℚ} {lo hi : BoxTree}
    (h : checkTree u0 u1 c0 c1 x0 x1 (.splitC lo hi) = true) :
    checkTree u0 u1 c0 ((c0 + c1) / 2) x0 x1 lo = true ∧
      checkTree u0 u1 ((c0 + c1) / 2) c1 x0 x1 hi = true := by
  simpa only [checkTree, Bool.and_eq_true] using h

/-- Branch extraction for `checkTree` on `splitX`. -/
theorem checkTree_splitX_mp {u0 u1 c0 c1 x0 x1 : ℚ} {lo hi : BoxTree}
    (h : checkTree u0 u1 c0 c1 x0 x1 (.splitX lo hi) = true) :
    checkTree u0 u1 c0 c1 x0 ((x0 + x1) / 2) lo = true ∧
      checkTree u0 u1 c0 c1 ((x0 + x1) / 2) x1 hi = true := by
  simpa only [checkTree, Bool.and_eq_true] using h

/-- Witness condition extraction for `checkLeaf` on `.uExcl`. -/
theorem checkLeaf_uExcl_mp {u0 u1 c0 c1 x0 x1 : ℚ}
    (h : checkLeaf u0 u1 c0 c1 x0 x1 .uExcl = true) :
    4 ≤ 3 * u0 * tauLoQ := by
  simpa only [checkLeaf, decide_eq_true_eq] using h

/-- Witness condition extraction for `checkLeaf` on `.xExcl`. -/
theorem checkLeaf_xExcl_mp {u0 u1 c0 c1 x0 x1 d : ℚ}
    (h : checkLeaf u0 u1 c0 c1 x0 x1 (.xExcl d) = true) :
    0 ≤ d ∧ d ^ 2 ≤ d312SqLoQ u0 u1 c1 ∧ 4 < (d * tauLoQ + 4) * x0 := by
  simp only [checkLeaf, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Witness condition extraction for `checkLeaf` on `.rNeg`. -/
theorem checkLeaf_rNeg_mp {u0 u1 c0 c1 x0 x1 d x1Cap : ℚ}
    (h : checkLeaf u0 u1 c0 c1 x0 x1 (.rNeg d x1Cap) = true) :
    0 ≤ d ∧ d ^ 2 ≤ d312SqLoQ u0 u1 c1 ∧ 4 ≤ (d * tauLoQ + 4) * x1Cap ∧
      0 ≤ rhsLoQ u0 d - aHiQ u1 * min x1 x1Cap ∧ 2 ≤ usedQ u0 u1 c1 x0 x1 d x1Cap := by
  simp only [checkLeaf, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

/-- Witness condition extraction for `checkLeaf` on `.deg5`. -/
theorem checkLeaf_deg5_mp {u0 u1 c0 c1 x0 x1 d x1Cap c6 cw rad : ℚ}
    (h : checkLeaf u0 u1 c0 c1 x0 x1 (.deg5 d x1Cap c6 cw rad) = true) :
    0 ≤ d ∧ d ^ 2 ≤ d312SqLoQ u0 u1 c1 ∧ 4 ≤ (d * tauLoQ + 4) * x1Cap ∧
      0 ≤ rhsLoQ u0 d - aHiQ u1 * min x1 x1Cap ∧
      0 ≤ c6 ∧ c6 ^ 2 ≤ c6SqLoQ u0 u1 c1 ∧
      0 ≤ cw ∧ 2 * (1 - c0) ≤ cw ^ 2 ∧ 0 ≤ rad ∧
      (2 + 2 * a5SqHiQ u0 u1 c0 * tauSqHiQ * min x1 x1Cap) *
        (2 - usedQ u0 u1 c1 x0 x1 d x1Cap) ≤ rad ^ 2 ∧
      rad + pAbsQ u0 u1 cw * tauCuHiQ * (min x1 x1Cap) ^ 2 <
        c6 * tauLoQ * (rhsLoQ u0 d - aHiQ u1 * min x1 x1Cap) ^ 2 := by
  simp only [checkLeaf, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd_nn, hd_sq⟩, hcap⟩, hyt_nn⟩, _⟩, hc6_nn⟩, hc6_sq⟩,
    hcw_nn⟩, hcw_sq⟩, hrad_nn⟩, hrad_sq⟩, h5⟩
  exact ⟨hd_nn, hd_sq, hcap, hyt_nn, hc6_nn, hc6_sq, hcw_nn, hcw_sq, hrad_nn, hrad_sq, h5⟩

/-- Left-endpoint branch formula for `minSqDiffQ`. -/
theorem minSqDiffQ_of_le_left {klo khi a c1 : ℚ} (h : a * c1 ≤ klo) :
    minSqDiffQ klo khi a c1 = (klo - a * c1) ^ 2 + a ^ 2 * (1 - c1 ^ 2) := by
  simp only [minSqDiffQ, h, ↓reduceIte]

/-- Right-endpoint branch formula for `minSqDiffQ`. -/
theorem minSqDiffQ_of_ge_right {klo khi a c1 : ℚ} (h1 : ¬ a * c1 ≤ klo) (h2 : khi ≤ a * c1) :
    minSqDiffQ klo khi a c1 = (khi - a * c1) ^ 2 + a ^ 2 * (1 - c1 ^ 2) := by
  simp only [minSqDiffQ, h1, h2, ↓reduceIte]

/-- Interior branch formula for `minSqDiffQ`. -/
theorem minSqDiffQ_of_mid {klo khi a c1 : ℚ} (h1 : ¬ a * c1 ≤ klo) (h2 : ¬ khi ≤ a * c1) :
    minSqDiffQ klo khi a c1 = a ^ 2 * (1 - c1 ^ 2) := by
  simp only [minSqDiffQ, h1, h2, ↓reduceIte, Rat.sub_self]
  rw [show (0 : ℚ) ^ 2 = 0 from rfl, Rat.zero_add]

private lemma rat_le_max_left (x y : ℚ) : x ≤ max x y := by
  change x ≤ if x ≤ y then y else x
  split
  · assumption
  · exact Rat.le_refl

private lemma rat_le_max_right (x y : ℚ) : y ≤ max x y := by
  change y ≤ if x ≤ y then y else x
  split
  · exact Rat.le_refl
  · next h =>
    rcases Rat.le_total (a := x) (b := y) with hxy | hyx
    · exact False.elim (h hxy)
    · exact hyx

/-- Lower bound on `-puAbsQ` from the polynomial lower envelope `puLo`. -/
theorem neg_puLo_le_puAbsQ (u0 u1 : ℚ) :
    -(-(3 / 4) * pHiQ * u1 ^ 3 + (27 / 2 * qHiQ - 27 / 8) * u0 ^ 2 +
      (9 - 42 * qHiQ) * u1 + 4) ≤ puAbsQ u0 u1 :=
  Rat.le_trans (rat_le_max_right _ _) (rat_le_max_left _ _)

/-- Upper bound on `puAbsQ` from the polynomial upper envelope `puHi`. -/
theorem puHi_le_puAbsQ (u0 u1 : ℚ) :
    -(3 / 4) * pLoQ * u0 ^ 3 + (27 / 2 * qLoQ - 27 / 8) * u1 ^ 2 +
      (9 - 42 * qLoQ) * u0 + 4 ≤ puAbsQ u0 u1 :=
  Rat.le_trans (rat_le_max_left _ _) (rat_le_max_right _ _)

end Papers.arxiv_1901_07367

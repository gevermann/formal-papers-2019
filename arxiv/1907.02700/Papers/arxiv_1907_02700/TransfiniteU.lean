module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ran Gutin, "Constructive proof of
   Herschfeld's Convergence Theorem", arXiv:1907.02700 (submitted 2019-07-05, revised
   2020-05-22), https://arxiv.org/abs/1907.02700. Original paper copyright (c) 2019 Ran Gutin,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_1907_02700.KappaSufficiency

/-!
# The Transfinite Radical Function $U(r)$, Lemma 9, and Invertibility

Section 7 (and the defining example in Section 5) of Ran Gutin, *Constructive proof of
Herschfeld's Convergence Theorem* (`arXiv:1907.02700`, revised `2020-05-22`):

1. **Definition, approximants, and convergence of `transfiniteU`**: the sequence
   `transfiniteUSeq r i = [i < ω] + r [i = ω]`, its Iverson-power representation
   `r ^ (if i = ⊤ then (1 : ℝ) else 0)`, finite-depth approximants
   `continuedComp Real.sqrt (fun _ ↦ 1) m (r ^ (2 ^ m))`, convergence via tail suprema for all
   `r ≥ 0`, and constancy `transfiniteU r = Real.goldenRatio` on `[0, 1]`, showing that the
   domain restriction `r ≥ 1` in strict monotonicity is sharp.
2. **Cutoff bounds, strict growth, and Lemma 9**: tail least upper bound `r` for `r ≥ 1`, two-sided
   cutoff bounds (`kap_kapCutoff_one_le_transfiniteU`,
   `transfiniteU_le_kap_kapCutoff_one_mul_goldenRatio`), monotonicity of the approximant
   sequence yielding `√(1 + r ^ 2) ≤ transfiniteU r` and `r < transfiniteU r` for
   `r ≥ 0`, and strict monotonicity `transfiniteU_lt_transfiniteU` on `[1, ∞)` (plus
   monotonicity on `[0, ∞)`).
3. **Lipschitz continuity, range, and explicit inverse (Corollary 9.1)**: `1`-Lipschitz continuity
   on `[1, ∞)`, continuity, divergence to `+∞`, exact image `[transfiniteU 1, ∞)` via the
   Intermediate Value Theorem, bundled order isomorphism `transfiniteUOrderIso` and
   homeomorphism `transfiniteUHomeomorph`, and the explicit real inverse
   `transfiniteUInv` with order-equivalence and continuity APIs.

## Main declarations

* `transfiniteUSeq`, `transfiniteUSeq_def`, `transfiniteUSeq_top`,
  `transfiniteUSeq_coe`, `transfiniteUSeq_nonneg`, `transfiniteUSeq_eq_rpow_ite`
* `transfiniteU`, `transfiniteU_def`, `kapApprox_transfiniteUSeq`,
  `kapConverges_transfiniteUSeq`, `tendsto_kapApprox_transfiniteU`,
  `transfiniteU_one`, `transfiniteU_eq_goldenRatio_of_mem_Icc`,
  `not_strictMonoOn_transfiniteU_Ici_zero`
* `isLUB_kapTailSet_transfiniteUSeq`, `kap_kapCutoff_one_le_transfiniteU`,
  `transfiniteU_le_kap_kapCutoff_one_mul_goldenRatio`, `sqrt_one_add_sq_le_transfiniteU`,
  `lt_transfiniteU`, `transfiniteU_lt_transfiniteU`, `strictMonoOn_transfiniteU_Ici`,
  `monotoneOn_transfiniteU_Ici_zero`
* `transfiniteU_sub_le`, `abs_transfiniteU_sub_le`,
  `lipschitzOnWith_one_transfiniteU_Ici`, `continuousOn_transfiniteU_Ici`,
  `tendsto_transfiniteU_atTop`, `not_bddAbove_image_transfiniteU_Ici`,
  `image_transfiniteU_Ici`, `bijOn_transfiniteU_Ici`
* `transfiniteUOrderIso`, `coe_transfiniteUOrderIso`, `transfiniteUHomeomorph`,
  `coe_transfiniteUHomeomorph`, `transfiniteUInv`, `transfiniteUInv_def`,
  `one_le_transfiniteUInv`, `transfiniteUInv_transfiniteU`,
  `transfiniteU_transfiniteUInv`, `strictMonoOn_transfiniteUInv`,
  `continuousOn_transfiniteUInv`, `lt_transfiniteUInv_iff`,
  `le_transfiniteUInv_iff`

## Source correspondence

Read against `constructive-herschfeld.tex` (`arXiv:1907.02700`, revised `2020-05-22`):

* Section 5 (lines 299–308) and Section 7 (line 459): `transfiniteUSeq`,
  `transfiniteUSeq_def`, `transfiniteUSeq_top`, `transfiniteUSeq_coe`,
  `transfiniteUSeq_nonneg`, `transfiniteUSeq_eq_rpow_ite`, `transfiniteU`,
  `transfiniteU_def`, `kapApprox_transfiniteUSeq`, `kapConverges_transfiniteUSeq`,
  `tendsto_kapApprox_transfiniteU`, `transfiniteU_one`,
  `transfiniteU_eq_goldenRatio_of_mem_Icc`, `not_strictMonoOn_transfiniteU_Ici_zero`.
* Lemma 9 (lines 466–482): `isLUB_kapTailSet_transfiniteUSeq`,
  `kap_kapCutoff_one_le_transfiniteU`,
  `transfiniteU_le_kap_kapCutoff_one_mul_goldenRatio`, `transfiniteU_lt_transfiniteU`,
  `strictMonoOn_transfiniteU_Ici`, `monotoneOn_transfiniteU_Ici_zero`.
* Corollary 9.1 (lines 485–500): `sqrt_one_add_sq_le_transfiniteU`,
  `lt_transfiniteU`, `transfiniteU_sub_le`, `abs_transfiniteU_sub_le`,
  `lipschitzOnWith_one_transfiniteU_Ici`, `continuousOn_transfiniteU_Ici`,
  `tendsto_transfiniteU_atTop`, `not_bddAbove_image_transfiniteU_Ici`,
  `image_transfiniteU_Ici`, `bijOn_transfiniteU_Ici`, `transfiniteUOrderIso`,
  `coe_transfiniteUOrderIso`, `transfiniteUHomeomorph`,
  `coe_transfiniteUHomeomorph`, `transfiniteUInv`, `transfiniteUInv_def`,
  `one_le_transfiniteUInv`, `transfiniteUInv_transfiniteU`,
  `transfiniteU_transfiniteUInv`, `strictMonoOn_transfiniteUInv`,
  `continuousOn_transfiniteUInv`, `lt_transfiniteUInv_iff`,
  `le_transfiniteUInv_iff`.

## Formalization notes

* In `constructive-herschfeld.tex` (`arXiv:1907.02700`), Section 7: the proof of Lemma 9 (lines
  473–475) swaps the citations of Corollary 7.1 and Lemma 8 and carries over `2 ^ (-n)` instead
  of `2 ^ (-(n - 1))`; the proof of Corollary 9.1 carries over `2 ^ (-n)` in the Lipschitz
  estimate (lines 493–494) and attributes `U(r) > r` to Lemma 8 on line 497 (whereas Lemma 8 is
  an upper bound, Lemma 6(3) `le_kap` yields only `U(r) ≥ r`, and `sqrt_one_add_sq_le_transfiniteU`
  and `lt_transfiniteU` follow from strict monotonicity of the depth approximants
  `strictMono_kapApprox_transfiniteUSeq`). We use the exact shifted bounds
  `kap_kapCutoff_one_le_transfiniteU` and `transfiniteU_le_kap_kapCutoff_one_mul_goldenRatio`.
* In Section 5 (line 299), the Iverson power `x ^ [i = ω]` at `x = 0` implicitly evaluates `0 ^ 0`
  to `1` (`Real.rpow_zero` gives `0 ^ (0 : ℝ) = 1`, matching `[i < ω] + x [i = ω]` at `x = 0`).
-/

public section

namespace Papers.arxiv_1907_02700

open Filter Set Topology Real


/-! ### 1. Definition and convergence of `transfiniteU` -/

/-- The transfinite sequence `[i < ω] + r [i = ω]` taking `1` at all finite indices `k : ℕ+` and
`r` at `ω = ⊤`. -/
def transfiniteUSeq (r : ℝ) (i : OmegaIdx) : ℝ := if i = ⊤ then r else 1

theorem transfiniteUSeq_def (r : ℝ) (i : OmegaIdx) :
    transfiniteUSeq r i = if i = ⊤ then r else 1 := by rfl

@[simp, grind =]
theorem transfiniteUSeq_top (r : ℝ) : transfiniteUSeq r ⊤ = r := by
  simp only [transfiniteUSeq_def, ↓reduceIte]

@[simp, grind =]
theorem transfiniteUSeq_coe (r : ℝ) (k : ℕ+) : transfiniteUSeq r (k : OmegaIdx) = 1 := by
  simp only [transfiniteUSeq_def, WithTop.coe_ne_top, ↓reduceIte]

/-- Pointwise nonnegativity of `transfiniteUSeq r` whenever `0 ≤ r`. -/
theorem transfiniteUSeq_nonneg {r : ℝ} (hr : 0 ≤ r) (i : OmegaIdx) : 0 ≤ transfiniteUSeq r i := by
  cases i using WithTop.recTopCoe with
  | top => rw [transfiniteUSeq_top]; exact hr
  | coe k => rw [transfiniteUSeq_coe]; exact zero_le_one

/-- Iverson-power identity `transfiniteUSeq r i = r ^ [i = ω]` for all `r : ℝ` (in particular at
`r = 0`, where `Real.rpow_zero` gives `0 ^ (0 : ℝ) = 1`). -/
theorem transfiniteUSeq_eq_rpow_ite (r : ℝ) (i : OmegaIdx) :
    transfiniteUSeq r i = r ^ (if i = ⊤ then (1 : ℝ) else 0) := by
  cases i using WithTop.recTopCoe with
  | top => simp [Real.rpow_one]
  | coe k => simp [Real.rpow_zero]

/-- The transfinite radical function `U(r) = 𝒦_i ([i < ω] + r [i = ω])`. -/
noncomputable def transfiniteU (r : ℝ) : ℝ := kap (transfiniteUSeq r)

theorem transfiniteU_def (r : ℝ) : transfiniteU r = kap (transfiniteUSeq r) := by rfl

/-- Closed form of the depth-`m` approximant `kapApprox (transfiniteUSeq r) m`. -/
theorem kapApprox_transfiniteUSeq (r : ℝ) (m : ℕ) :
    kapApprox (transfiniteUSeq r) m = continuedComp Real.sqrt (fun _ ↦ 1) m (r ^ (2 ^ m)) := by
  rw [kapApprox_def, transfiniteUSeq_top]
  refine continuedComp_congr fun k _ ↦ ?_
  rw [transfiniteUSeq_coe r ⟨k + 1, Nat.succ_pos k⟩, one_pow]

/-- For every `r ≥ 0`, the transfinite radical `transfiniteUSeq r` converges. -/
theorem kapConverges_transfiniteUSeq {r : ℝ} (hr : 0 ≤ r) : KapConverges (transfiniteUSeq r) := by
  refine kapConverges_of_tail_isLUB (transfiniteUSeq_nonneg hr) (M := fun _ ↦ max 1 r) fun n ↦ ?_
  have htail : kapTailSet (transfiniteUSeq r) n = {1, r} := by
    ext x
    simp only [mem_kapTailSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨i, _, hx⟩ ↦ ?_, ?_⟩
    · cases i using WithTop.recTopCoe with
      | top => exact Or.inr (hx.trans (transfiniteUSeq_top r))
      | coe k => exact Or.inl (hx.trans (transfiniteUSeq_coe r k))
    · rintro (rfl | hx)
      · exact ⟨n, le_rfl, (transfiniteUSeq_coe r n).symm⟩
      · exact ⟨⊤, le_top, hx.trans (transfiniteUSeq_top r).symm⟩
  rw [htail]
  exact isLUB_singleton.union isLUB_singleton

/-- For every `r ≥ 0`, the approximants `continuedComp Real.sqrt (fun _ ↦ 1) m (r ^ (2 ^ m))`
converge to `transfiniteU r`. -/
theorem tendsto_kapApprox_transfiniteU {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun m ↦ continuedComp Real.sqrt (fun _ ↦ 1) m (r ^ (2 ^ m))) atTop
      (𝓝 (transfiniteU r)) := by
  rw [transfiniteU_def]
  exact (kapConverges_transfiniteUSeq hr).tendsto.congr fun m ↦ kapApprox_transfiniteUSeq r m

/-- On `[0, 1]`, `transfiniteU r` is constant and equals `Real.goldenRatio`. -/
theorem transfiniteU_eq_goldenRatio_of_mem_Icc {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    transfiniteU r = Real.goldenRatio := by
  have h1 : Tendsto (fun m ↦ continuedComp Real.sqrt (fun _ ↦ 1) m 0) atTop (𝓝 Real.goldenRatio) :=
    tendsto_continuedComp_sqrt_const_one le_rfl
  have h2 : Tendsto (fun m ↦ continuedComp Real.sqrt (fun _ ↦ 1) m 1) atTop (𝓝 Real.goldenRatio) :=
    tendsto_continuedComp_sqrt_const_one zero_le_one
  have hmaps : Set.MapsTo Real.sqrt (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)) :=
    fun _ _ ↦ Real.sqrt_nonneg _
  have hmono : MonotoneOn Real.sqrt (Set.Ici (0 : ℝ)) :=
    fun _ _ _ _ hxy ↦ Real.sqrt_le_sqrt hxy
  have hsand : ∀ m : ℕ,
      continuedComp Real.sqrt (fun _ ↦ 1) m 0 ≤
        continuedComp Real.sqrt (fun _ ↦ 1) m (r ^ (2 ^ m)) ∧
      continuedComp Real.sqrt (fun _ ↦ 1) m (r ^ (2 ^ m)) ≤
        continuedComp Real.sqrt (fun _ ↦ 1) m 1 := fun m ↦ by
    have hrpow0 : 0 ≤ r ^ (2 ^ m) := pow_nonneg hr.1 _
    have hrpow1 : r ^ (2 ^ m) ≤ 1 := pow_le_one₀ hr.1 hr.2
    exact ⟨continuedComp_mono_right hmono hmaps (fun _ _ ↦ zero_le_one) le_rfl hrpow0,
      continuedComp_mono_right hmono hmaps (fun _ _ ↦ zero_le_one) hrpow0 hrpow1⟩
  have htend := tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2
    (fun m ↦ (hsand m).1) (fun m ↦ (hsand m).2)
  exact tendsto_nhds_unique (tendsto_kapApprox_transfiniteU hr.1) htend

@[simp, grind =]
theorem transfiniteU_one : transfiniteU 1 = Real.goldenRatio :=
  transfiniteU_eq_goldenRatio_of_mem_Icc ⟨zero_le_one, le_rfl⟩

/-- The threshold `r ≥ 1` in strict monotonicity of `transfiniteU` is sharp:
`transfiniteU` is constant on `[0, 1]`, hence not strictly monotone on `[0, ∞)`. -/
theorem not_strictMonoOn_transfiniteU_Ici_zero : ¬ StrictMonoOn transfiniteU (Set.Ici 0) := by
  intro hsm
  have hlt := hsm (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)
    (show (1 : ℝ) ∈ Set.Ici 0 from zero_le_one) zero_lt_one
  rw [transfiniteU_eq_goldenRatio_of_mem_Icc ⟨le_rfl, zero_le_one⟩, transfiniteU_one] at hlt
  exact lt_irrefl _ hlt

/-! ### 2. Cutoff bounds, strict growth, and Lemma 9 -/

/-- For `r ≥ 1`, every tail set `kapTailSet (transfiniteUSeq r) n` has least upper bound `r`. -/
theorem isLUB_kapTailSet_transfiniteUSeq {r : ℝ} (hr : 1 ≤ r) (n : ℕ+) :
    IsLUB (kapTailSet (transfiniteUSeq r) n) r := by
  have htail : kapTailSet (transfiniteUSeq r) n = {1, r} := by
    ext x
    simp only [mem_kapTailSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨i, _, hx⟩ ↦ ?_, ?_⟩
    · cases i using WithTop.recTopCoe with
      | top => exact Or.inr (hx.trans (transfiniteUSeq_top r))
      | coe k => exact Or.inl (hx.trans (transfiniteUSeq_coe r k))
    · rintro (rfl | hx)
      · exact ⟨n, le_rfl, (transfiniteUSeq_coe r n).symm⟩
      · exact ⟨⊤, le_top, hx.trans (transfiniteUSeq_top r).symm⟩
  rw [htail]
  have hu : IsLUB ({1, r} : Set ℝ) (max 1 r) := isLUB_singleton.union isLUB_singleton
  rwa [max_eq_right hr] at hu

private lemma kapCutoff_transfiniteUSeq_eq (r : ℝ) (n : ℕ+) (x : ℝ) :
    kapCutoff (transfiniteUSeq r) n x = kapCutoff (fun _ ↦ 1) n x := by
  ext i
  rcases lt_trichotomy i (n : OmegaIdx) with hlt | rfl | hgt
  · rw [kapCutoff_of_lt _ _ _ hlt, kapCutoff_of_lt _ _ _ hlt]
    cases i using WithTop.recTopCoe with
    | top => exact absurd hlt (not_lt_of_gt (WithTop.coe_lt_top n))
    | coe k => exact transfiniteUSeq_coe r k
  · rw [kapCutoff_self, kapCutoff_self]
  · rw [kapCutoff_of_gt _ _ _ hgt, kapCutoff_of_gt _ _ _ hgt]

/-- Lower cutoff bound for `transfiniteU r` (`r ≥ 1`):
`kap (kapCutoff (fun _ ↦ 1) n r) ≤ transfiniteU r`. -/
theorem kap_kapCutoff_one_le_transfiniteU {r : ℝ} (hr : 1 ≤ r) (n : ℕ+) :
    kap (kapCutoff (fun _ ↦ 1) n r) ≤ transfiniteU r := by
  rw [transfiniteU_def, ← kapCutoff_transfiniteUSeq_eq r n r]
  exact kap_kapCutoff_le_kap (transfiniteUSeq_nonneg (zero_le_one.trans hr))
    (isLUB_kapTailSet_transfiniteUSeq hr) n

/-- Upper cutoff bound for `transfiniteU r` (`r ≥ 1`):
`transfiniteU r ≤ kap (kapCutoff (fun _ ↦ 1) n (r * φ ^ (2 ^ -(n - 1))))`. -/
theorem transfiniteU_le_kap_kapCutoff_one_mul_goldenRatio {r : ℝ} (hr : 1 ≤ r) (n : ℕ+) :
    transfiniteU r ≤
      kap (kapCutoff (fun _ ↦ 1) n
        (r * Real.goldenRatio ^ ((2 : ℝ) ^ (-((n.val - 1 : ℕ) : ℤ))))) := by
  rw [transfiniteU_def, ← kapCutoff_transfiniteUSeq_eq r n _]
  exact kap_le_kap_kapCutoff_mul_goldenRatio (transfiniteUSeq_nonneg (zero_le_one.trans hr))
    (isLUB_kapTailSet_transfiniteUSeq hr) n

private lemma strictMono_kapApprox_transfiniteUSeq {r : ℝ} (hr : 0 ≤ r) :
    StrictMono (kapApprox (transfiniteUSeq r)) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  rw [kapApprox_transfiniteUSeq, kapApprox_transfiniteUSeq, continuedComp_succ_right]
  have hmaps : Set.MapsTo Real.sqrt (Set.Ici (0 : ℝ)) (Set.Ici (0 : ℝ)) :=
    fun _ _ ↦ Real.sqrt_nonneg _
  have hsmono : StrictMonoOn Real.sqrt (Set.Ici (0 : ℝ)) :=
    fun _ hx _ _ hxy ↦ Real.sqrt_lt_sqrt hx hxy
  have hstep : r ^ (2 ^ m) < √(1 + r ^ (2 ^ (m + 1))) := by
    have hrpow : 0 ≤ r ^ (2 ^ m) := pow_nonneg hr _
    rw [← Real.sqrt_sq hrpow]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    rw [← pow_mul, ← pow_succ]
    linarith
  exact continuedComp_strictMono_right hsmono hmaps (fun _ _ ↦ zero_le_one)
    (pow_nonneg hr _) hstep

/-- For every `r ≥ 0`, `√(1 + r ^ 2) ≤ transfiniteU r`. -/
theorem sqrt_one_add_sq_le_transfiniteU {r : ℝ} (hr : 0 ≤ r) :
    √(1 + r ^ 2) ≤ transfiniteU r := by
  have hev : ∀ᶠ m in atTop, √(1 + r ^ 2) ≤ kapApprox (transfiniteUSeq r) m := by
    refine (eventually_ge_atTop 1).mono fun m hm ↦ ?_
    have h1 : kapApprox (transfiniteUSeq r) 1 = √(1 + r ^ 2) := by
      rw [kapApprox_one, transfiniteUSeq_coe, transfiniteUSeq_top, one_pow]
    rw [← h1]
    exact (strictMono_kapApprox_transfiniteUSeq hr).monotone hm
  rw [transfiniteU_def]
  exact ge_of_tendsto (kapConverges_transfiniteUSeq hr).tendsto hev

/-- For every `r ≥ 0`, `r < transfiniteU r`. -/
theorem lt_transfiniteU {r : ℝ} (hr : 0 ≤ r) : r < transfiniteU r := by
  have h01 : kapApprox (transfiniteUSeq r) 0 < kapApprox (transfiniteUSeq r) 1 :=
    strictMono_kapApprox_transfiniteUSeq hr zero_lt_one
  rw [kapApprox_zero, transfiniteUSeq_top, kapApprox_one, transfiniteUSeq_coe,
    transfiniteUSeq_top, one_pow] at h01
  exact h01.trans_le (sqrt_one_add_sq_le_transfiniteU hr)

private lemma tendsto_mul_goldenRatio_dyadic {r : ℝ} :
    Tendsto (fun k : ℕ ↦ r * Real.goldenRatio ^ ((2 : ℝ) ^ (-(k : ℤ)))) atTop (𝓝 r) := by
  have hexp : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ))) atTop (𝓝 0) := by
    rw [show (fun k : ℕ ↦ (2 : ℝ) ^ (-(k : ℤ))) = fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k by
      ext k; rw [inv_pow, zpow_neg, zpow_natCast]]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hcont : Continuous (fun t : ℝ ↦ Real.goldenRatio ^ t) := by
    rw [show (fun t : ℝ ↦ Real.goldenRatio ^ t) =
        fun t : ℝ ↦ Real.exp (Real.log Real.goldenRatio * t) by
      ext t; exact Real.rpow_def_of_pos Real.goldenRatio_pos t]
    exact Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hrpow := hcont.continuousAt.tendsto.comp hexp
  rw [Function.comp_def, Real.rpow_zero] at hrpow
  simpa only [mul_one] using hrpow.const_mul r

/-- `transfiniteU` is strictly increasing on `[1, ∞)`. -/
theorem transfiniteU_lt_transfiniteU {r s : ℝ} (hr : 1 ≤ r) (hrs : r < s) :
    transfiniteU r < transfiniteU s := by
  obtain ⟨k, hk⟩ := (tendsto_mul_goldenRatio_dyadic (r := r)).eventually (gt_mem_nhds hrs) |>.exists
  let n : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hs1 : 1 ≤ s := hr.trans hrs.le
  have hup := transfiniteU_le_kap_kapCutoff_one_mul_goldenRatio hr n
  have hlow := kap_kapCutoff_one_le_transfiniteU hs1 n
  have hmul_nn : 0 ≤ r * Real.goldenRatio ^ ((2 : ℝ) ^ (-((n.val - 1 : ℕ) : ℤ))) :=
    mul_nonneg hr0 (Real.rpow_nonneg Real.goldenRatio_pos.le _)
  have hmid :
      kap (kapCutoff (fun _ ↦ 1) n
          (r * Real.goldenRatio ^ ((2 : ℝ) ^ (-((n.val - 1 : ℕ) : ℤ))))) <
        kap (kapCutoff (fun _ ↦ 1) n s) :=
    kap_kapCutoff_strictMono (fun _ _ ↦ zero_le_one) hmul_nn hk
  exact hup.trans_lt (hmid.trans_le hlow)

/-- `transfiniteU` is strictly monotone on `Set.Ici 1`. -/
theorem strictMonoOn_transfiniteU_Ici : StrictMonoOn transfiniteU (Set.Ici 1) :=
  fun _ hr _ _ hrs ↦ transfiniteU_lt_transfiniteU hr hrs

/-- `transfiniteU` is nondecreasing on `[0, ∞)` (constant equal to `Real.goldenRatio` on
`[0, 1]` and strictly increasing on `[1, ∞)`). -/
theorem monotoneOn_transfiniteU_Ici_zero : MonotoneOn transfiniteU (Set.Ici 0) := by
  intro x hx y hy hxy
  rcases le_or_gt x 1 with hx1 | hx1
  · rcases le_or_gt y 1 with hy1 | hy1
    · rw [transfiniteU_eq_goldenRatio_of_mem_Icc ⟨hx, hx1⟩,
        transfiniteU_eq_goldenRatio_of_mem_Icc ⟨hy, hy1⟩]
    · rw [transfiniteU_eq_goldenRatio_of_mem_Icc ⟨hx, hx1⟩, ← transfiniteU_one]
      exact (transfiniteU_lt_transfiniteU le_rfl hy1).le
  · exact strictMonoOn_transfiniteU_Ici.monotoneOn hx1.le (hx1.le.trans hxy) hxy

/-! ### 3. Lipschitz continuity, range, and inverse of `transfiniteU` (Corollary 9.1) -/

/-- One-sided `1`-Lipschitz increment bound for `transfiniteU` on `[1, ∞)`: for `1 ≤ r ≤ s`,
`transfiniteU s - transfiniteU r ≤ s - r`. -/
theorem transfiniteU_sub_le {r s : ℝ} (hr : 1 ≤ r) (hrs : r ≤ s) :
    transfiniteU s - transfiniteU r ≤ s - r := by
  have hs : 1 ≤ s := hr.trans hrs
  have hr0 : 0 ≤ r := zero_le_one.trans hr
  have hbound : ∀ k : ℕ,
      transfiniteU s - transfiniteU r ≤ s * Real.goldenRatio ^ ((2 : ℝ) ^ (-(k : ℤ))) - r := by
    intro k
    let n : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
    have hn_sub : n.val - 1 = k := rfl
    have hφ_ge : 1 ≤ Real.goldenRatio ^ ((2 : ℝ) ^ (-(k : ℤ))) :=
      Real.one_le_rpow Real.one_lt_goldenRatio.le (by positivity)
    have hrs_mul : r ≤ s * Real.goldenRatio ^ ((2 : ℝ) ^ (-(k : ℤ))) :=
      hrs.trans (le_mul_of_one_le_right (zero_le_one.trans hs) hφ_ge)
    have hup := transfiniteU_le_kap_kapCutoff_one_mul_goldenRatio hs n
    have hlow := kap_kapCutoff_one_le_transfiniteU hr n
    have hdiff := kap_kapCutoff_sub_le (α := fun _ ↦ 1) (I := n)
      (fun _ _ ↦ zero_le_one) hr0 hrs_mul
    rw [hn_sub] at hup
    linarith
  have htend :
      Tendsto (fun k : ℕ ↦ s * Real.goldenRatio ^ ((2 : ℝ) ^ (-(k : ℤ))) - r) atTop (𝓝 (s - r)) :=
    (tendsto_mul_goldenRatio_dyadic (r := s)).sub_const r
  exact ge_of_tendsto' htend hbound

/-- Absolute `1`-Lipschitz inequality `|U(s) - U(r)| ≤ |s - r|` on `[1, ∞)`. -/
theorem abs_transfiniteU_sub_le {r s : ℝ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    |transfiniteU s - transfiniteU r| ≤ |s - r| := by
  rcases le_total r s with hrs | hsr
  · rw [abs_of_nonneg (sub_nonneg.mpr (strictMonoOn_transfiniteU_Ici.monotoneOn hr hs hrs)),
      abs_of_nonneg (sub_nonneg.mpr hrs)]
    exact transfiniteU_sub_le hr hrs
  · rw [abs_sub_comm, abs_sub_comm s r,
      abs_of_nonneg (sub_nonneg.mpr (strictMonoOn_transfiniteU_Ici.monotoneOn hs hr hsr)),
      abs_of_nonneg (sub_nonneg.mpr hsr)]
    exact transfiniteU_sub_le hs hsr

/-- `transfiniteU` is `1`-Lipschitz on `[1, ∞)`. -/
theorem lipschitzOnWith_one_transfiniteU_Ici : LipschitzOnWith 1 transfiniteU (Set.Ici 1) :=
  LipschitzOnWith.mk_one fun _ hs _ hr ↦ by
    simpa only [Real.dist_eq] using abs_transfiniteU_sub_le hr hs

/-- `transfiniteU` is continuous on `[1, ∞)`. -/
theorem continuousOn_transfiniteU_Ici : ContinuousOn transfiniteU (Set.Ici 1) :=
  lipschitzOnWith_one_transfiniteU_Ici.continuousOn

/-- `transfiniteU r` tends to `+∞` as `r → +∞`. -/
theorem tendsto_transfiniteU_atTop : Tendsto transfiniteU atTop atTop :=
  tendsto_atTop_mono' atTop
    (eventually_ge_atTop (0 : ℝ) |>.mono fun _ hr ↦ (lt_transfiniteU hr).le) tendsto_id

/-- The image `transfiniteU '' Set.Ici 1` is unbounded above. -/
theorem not_bddAbove_image_transfiniteU_Ici : ¬ BddAbove (transfiniteU '' Set.Ici 1) := by
  rintro ⟨B, hB⟩
  have h1B : 1 ≤ max 1 B := le_max_left 1 B
  have hlt : max 1 B < transfiniteU (max 1 B) := lt_transfiniteU (zero_le_one.trans h1B)
  have hle : transfiniteU (max 1 B) ≤ B := hB ⟨max 1 B, h1B, rfl⟩
  linarith [le_max_right (1 : ℝ) B]

/-- The image of `[1, ∞)` under `transfiniteU` equals `[transfiniteU 1, ∞)`. -/
theorem image_transfiniteU_Ici : transfiniteU '' Set.Ici 1 = Set.Ici (transfiniteU 1) := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨r, hr, rfl⟩
    exact strictMonoOn_transfiniteU_Ici.monotoneOn le_rfl hr hr
  · intro y hy
    have hy1 : 1 ≤ y :=
      le_trans (Real.one_lt_goldenRatio.le.trans (by rw [← transfiniteU_one])) hy
    have hsub : Set.Icc (1 : ℝ) y ⊆ Set.Ici (1 : ℝ) := fun _ hx ↦ hx.1
    have hivt := intermediate_value_Icc hy1 (continuousOn_transfiniteU_Ici.mono hsub)
    have hy_mem : y ∈ Set.Icc (transfiniteU 1) (transfiniteU y) :=
      ⟨hy, (lt_transfiniteU (zero_le_one.trans hy1)).le⟩
    obtain ⟨r, hr, rfl⟩ := hivt hy_mem
    exact ⟨r, hr.1, rfl⟩

/-- `transfiniteU` is a bijection from `[1, ∞)` onto `[transfiniteU 1, ∞)`. -/
theorem bijOn_transfiniteU_Ici :
    Set.BijOn transfiniteU (Set.Ici 1) (Set.Ici (transfiniteU 1)) :=
  ⟨fun _ hr ↦ strictMonoOn_transfiniteU_Ici.monotoneOn le_rfl hr hr,
    strictMonoOn_transfiniteU_Ici.injOn, image_transfiniteU_Ici.ge⟩

/-- Bundled order isomorphism `[1, ∞) ≃o [transfiniteU 1, ∞)` induced by
`transfiniteU`. -/
noncomputable def transfiniteUOrderIso : Set.Ici (1 : ℝ) ≃o Set.Ici (transfiniteU 1) :=
  (strictMonoOn_transfiniteU_Ici.orderIso transfiniteU (Set.Ici 1)).trans
    (Set.orderIsoOfEq _ _ image_transfiniteU_Ici)

@[simp]
theorem coe_transfiniteUOrderIso (x : Set.Ici (1 : ℝ)) :
    (transfiniteUOrderIso x : ℝ) = transfiniteU x := by
  change ((Set.orderIsoOfEq _ _ image_transfiniteU_Ici
    ((strictMonoOn_transfiniteU_Ici.orderIso transfiniteU (Set.Ici 1)) x) : ℝ)) = transfiniteU x
  rfl

/-- Bundled homeomorphism `[1, ∞) ≃ₜ [transfiniteU 1, ∞)` induced by
`transfiniteU`. -/
noncomputable def transfiniteUHomeomorph : Set.Ici (1 : ℝ) ≃ₜ Set.Ici (transfiniteU 1) :=
  transfiniteUOrderIso.toHomeomorph

@[simp]
theorem coe_transfiniteUHomeomorph (x : Set.Ici (1 : ℝ)) :
    (transfiniteUHomeomorph x : ℝ) = transfiniteU x :=
  coe_transfiniteUOrderIso x

/-- Explicit real-valued inverse `U⁻¹ : ℝ → ℝ` of `transfiniteU` on
`[transfiniteU 1, ∞)`, defaulting to `1` below `transfiniteU 1`. -/
noncomputable def transfiniteUInv (y : ℝ) : ℝ :=
  if hy : transfiniteU 1 ≤ y then (transfiniteUOrderIso.symm ⟨y, hy⟩ : ℝ) else 1

theorem transfiniteUInv_def (y : ℝ) :
    transfiniteUInv y =
      if hy : transfiniteU 1 ≤ y then (transfiniteUOrderIso.symm ⟨y, hy⟩ : ℝ) else 1 := by rfl

/-- `transfiniteUInv y` always lies in `[1, ∞)`. -/
theorem one_le_transfiniteUInv (y : ℝ) : 1 ≤ transfiniteUInv y := by
  by_cases hy : transfiniteU 1 ≤ y
  · rw [transfiniteUInv_def, dite_eq_left_of_eq_true (eq_true hy)]
    exact (transfiniteUOrderIso.symm ⟨y, hy⟩).2
  · rw [transfiniteUInv_def, dite_eq_right_of_eq_false (eq_false hy)]

@[simp, grind =]
theorem transfiniteUInv_transfiniteU {r : ℝ} (hr : 1 ≤ r) :
    transfiniteUInv (transfiniteU r) = r := by
  have hy : transfiniteU 1 ≤ transfiniteU r :=
    strictMonoOn_transfiniteU_Ici.monotoneOn le_rfl hr hr
  rw [transfiniteUInv_def, dite_eq_left_of_eq_true (eq_true hy)]
  exact congrArg Subtype.val (transfiniteUOrderIso.symm_apply_apply ⟨r, hr⟩)

@[simp, grind =]
theorem transfiniteU_transfiniteUInv {y : ℝ} (hy : Real.goldenRatio ≤ y) :
    transfiniteU (transfiniteUInv y) = y := by
  have hy' : transfiniteU 1 ≤ y := transfiniteU_one.symm ▸ hy
  rw [transfiniteUInv_def, dite_eq_left_of_eq_true (eq_true hy')]
  have heq := transfiniteUOrderIso.apply_symm_apply ⟨y, hy'⟩
  exact (coe_transfiniteUOrderIso _).symm.trans (congrArg Subtype.val heq)

/-- `transfiniteUInv` is strictly increasing on `[transfiniteU 1, ∞)`. -/
theorem strictMonoOn_transfiniteUInv : StrictMonoOn transfiniteUInv (Set.Ici (transfiniteU 1)) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  have hy₁' : transfiniteU 1 ≤ y₁ := hy₁
  have hy₂' : transfiniteU 1 ≤ y₂ := hy₂
  rw [transfiniteUInv_def, dite_eq_left_of_eq_true (eq_true hy₁'),
    transfiniteUInv_def, dite_eq_left_of_eq_true (eq_true hy₂')]
  exact transfiniteUOrderIso.symm.strictMono
    (show (⟨y₁, hy₁'⟩ : Set.Ici (transfiniteU 1)) < ⟨y₂, hy₂'⟩ from hlt)

/-- `transfiniteUInv` is continuous on `[transfiniteU 1, ∞)`. -/
theorem continuousOn_transfiniteUInv : ContinuousOn transfiniteUInv (Set.Ici (transfiniteU 1)) := by
  have hsub : Continuous (fun y : Set.Ici (transfiniteU 1) ↦ (transfiniteUHomeomorph.symm y : ℝ)) :=
    continuous_subtype_val.comp transfiniteUHomeomorph.symm.continuous
  have hrestr : (Set.Ici (transfiniteU 1)).domRestrict transfiniteUInv =
      fun y : Set.Ici (transfiniteU 1) ↦ (transfiniteUHomeomorph.symm y : ℝ) := by
    ext y
    have hy : transfiniteU 1 ≤ y.1 := y.2
    change transfiniteUInv y.1 = (transfiniteUHomeomorph.symm y : ℝ)
    rw [transfiniteUInv_def, dite_eq_left_of_eq_true (eq_true hy)]
    rfl
  rw [continuousOn_iff_continuous_domRestrict, hrestr]
  exact hsub

/-- Order equivalence `r < U⁻¹(y) ↔ U(r) < y` for `r ≥ 1` and `y ≥ U(1)`. -/
theorem lt_transfiniteUInv_iff {r y : ℝ} (hr : 1 ≤ r) (hy : transfiniteU 1 ≤ y) :
    r < transfiniteUInv y ↔ transfiniteU r < y := by
  constructor
  · intro hlt
    have h := strictMonoOn_transfiniteU_Ici hr (one_le_transfiniteUInv y) hlt
    rwa [transfiniteU_transfiniteUInv (transfiniteU_one ▸ hy)] at h
  · intro hlt
    have h := strictMonoOn_transfiniteUInv
      (strictMonoOn_transfiniteU_Ici.monotoneOn le_rfl hr hr) hy hlt
    rwa [transfiniteUInv_transfiniteU hr] at h

/-- Order equivalence `r ≤ U⁻¹(y) ↔ U(r) ≤ y` for `r ≥ 1` and `y ≥ U(1)`. -/
theorem le_transfiniteUInv_iff {r y : ℝ} (hr : 1 ≤ r) (hy : transfiniteU 1 ≤ y) :
    r ≤ transfiniteUInv y ↔ transfiniteU r ≤ y := by
  constructor
  · intro hle
    have h := strictMonoOn_transfiniteU_Ici.monotoneOn hr (one_le_transfiniteUInv y) hle
    rwa [transfiniteU_transfiniteUInv (transfiniteU_one ▸ hy)] at h
  · intro hle
    have h := strictMonoOn_transfiniteUInv.monotoneOn
      (strictMonoOn_transfiniteU_Ici.monotoneOn le_rfl hr hr) hy hle
    rwa [transfiniteUInv_transfiniteU hr] at h

end Papers.arxiv_1907_02700

end

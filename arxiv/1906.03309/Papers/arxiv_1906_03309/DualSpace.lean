module

public import Papers.arxiv_1906_03309.Defs
public import Mathlib.Topology.Semicontinuity.Basic

import Mathlib.Analysis.Convex.Basic
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Convex.EffectiveDomain

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kramkov, Yan Xu, "An optimal
   transport problem with backward martingale constraints motivated by insider trading",
   arXiv:1906.03309, https://arxiv.org/abs/1906.03309, DOI: https://doi.org/10.1214/21-aap1678.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Properties of the Dual Functions $\phi_G$ and $\psi_G$ (`arXiv:1906.03309`, Appendix B Part 1)

Formalizes Appendix B Part 1 (`\label{lem:16}`–`\label{lem:20}`) of Kramkov–Xu:
- Countable dense Minty parametrization, semicontinuity, measurability, and `c`-conjugate bounds
  for `phiG` and `psiG` (`lemma_16`).
- Effective domain structure `domPhi` / `domPsi`, projections `proj1` / `proj2`,
  vertical/horizontal line characterization, interior/closure product formulas, and boundary
  preservation (`lemma_17`).
- Relative continuity of `psiG` and `phiG` on their full domains (`lemma_18`).
- Countability of vertical/horizontal slice parameters `TVert` / `THoriz`, Minty above/below
  trichotomy (`IsAbove` / `IsBelow`), and boundary location of `EVert` / `EHoriz` (`lemma_19`).
- Line-segment containment for shared maximizers of above/below points (`lemma_20`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_1906_03309

/-! ### 0. Internal Monotonicity and Coordinate-Symmetry Helpers -/

private theorem maxMono_isMono {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    IsMonotoneSet G := ((isMaximalMonotoneSet_def G).1 hG).1

private theorem mono_cost {G : Set (ℝ × ℝ)} (hG : IsMonotoneSet G) {r s : ℝ × ℝ}
    (hr : r ∈ G) (hs : s ∈ G) : 0 ≤ cost r s := (isMonotoneSet_def G).1 hG r hr s hs

private def swapSet (G : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := Prod.swap '' G

private def negSet (G : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := (fun x : ℝ × ℝ ↦ (-x.1, -x.2)) '' G

private theorem mem_swapSet_iff {G : Set (ℝ × ℝ)} {x : ℝ × ℝ} : x ∈ swapSet G ↔ x.swap ∈ G :=
  ⟨fun ⟨_, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨x.swap, hx, Prod.swap_swap x⟩⟩

private theorem mem_negSet_iff {G : Set (ℝ × ℝ)} {x : ℝ × ℝ} :
    x ∈ negSet G ↔ (-x.1, -x.2) ∈ G :=
  ⟨fun ⟨_, hy, h⟩ ↦ by rw [← h]; simpa using hy, fun hx ↦ ⟨(-x.1, -x.2), hx, by ext <;> simp⟩⟩

private theorem cost_swap (x y : ℝ × ℝ) : cost x.swap y.swap = cost x y := by
  simp only [cost_apply, Prod.fst_swap, Prod.snd_swap]; ring

private theorem cost_neg (x y : ℝ × ℝ) : cost (-x.1, -x.2) (-y.1, -y.2) = cost x y := by
  simp only [cost_apply]; ring

private theorem isMaximalMonotoneSet_swapSet {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    IsMaximalMonotoneSet (swapSet G) := by
  rw [isMaximalMonotoneSet_iff_pointwise]
  refine ⟨(isMonotoneSet_def _).2 fun r hr s hs ↦ ?_, fun z hz ↦ mem_swapSet_iff.2 ?_⟩
  · rw [← cost_swap]
    exact mono_cost (maxMono_isMono hG) (mem_swapSet_iff.1 hr) (mem_swapSet_iff.1 hs)
  · refine ((isMaximalMonotoneSet_iff_pointwise G).1 hG).2 z.swap fun r hr ↦ ?_
    rw [← cost_swap, Prod.swap_swap]
    exact hz r.swap (mem_swapSet_iff.2 (by simpa using hr))

private theorem isMaximalMonotoneSet_negSet {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    IsMaximalMonotoneSet (negSet G) := by
  rw [isMaximalMonotoneSet_iff_pointwise]
  refine ⟨(isMonotoneSet_def _).2 fun r hr s hs ↦ ?_, fun z hz ↦ mem_negSet_iff.2 ?_⟩
  · rw [← cost_neg]
    exact mono_cost (maxMono_isMono hG) (mem_negSet_iff.1 hr) (mem_negSet_iff.1 hs)
  · refine ((isMaximalMonotoneSet_iff_pointwise G).1 hG).2 (-z.1, -z.2) fun r hr ↦ ?_
    rw [← cost_neg, show (-(-z.1), -(-z.2)) = z from by ext <;> simp]
    exact hz (-r.1, -r.2) (mem_negSet_iff.2 (by simpa using hr))

private theorem phiG_swapSet (G : Set (ℝ × ℝ)) (y : ℝ × ℝ) :
    phiG (swapSet G) y.swap = phiG G y := by
  refine le_antisymm (le_phiG_iff.2 fun x hx ↦ ?_) (le_phiG_iff.2 fun x hx ↦ ?_)
  · exact (phiG_le_cost (mem_swapSet_iff.2 (by simpa using hx))).trans_eq
      (congrArg (Coe.coe : ℝ → EReal) (cost_swap x y))
  · exact (phiG_le_cost (mem_swapSet_iff.1 hx)).trans_eq
      (congrArg (Coe.coe : ℝ → EReal) (by rw [← cost_swap, Prod.swap_swap]))

private theorem phiG_negSet (G : Set (ℝ × ℝ)) (y : ℝ × ℝ) :
    phiG (negSet G) (-y.1, -y.2) = phiG G y := by
  refine le_antisymm (le_phiG_iff.2 fun x hx ↦ ?_) (le_phiG_iff.2 fun x hx ↦ ?_)
  · exact (phiG_le_cost (mem_negSet_iff.2 (by simpa using hx))).trans_eq
      (congrArg (Coe.coe : ℝ → EReal) (cost_neg x y))
  · exact (phiG_le_cost (mem_negSet_iff.1 hx)).trans_eq
      (congrArg (Coe.coe : ℝ → EReal) (by rw [← cost_neg]; simp only [neg_neg]))

private theorem mem_domPhi_swapSet_iff {G : Set (ℝ × ℝ)} {y : ℝ × ℝ} :
    y.swap ∈ domPhi (swapSet G) ↔ y ∈ domPhi G := by
  rw [mem_domPhi_iff, mem_domPhi_iff, phiG_swapSet]

private theorem mem_domPhi_negSet_iff {G : Set (ℝ × ℝ)} {y : ℝ × ℝ} :
    (-y.1, -y.2) ∈ domPhi (negSet G) ↔ y ∈ domPhi G := by
  rw [mem_domPhi_iff, mem_domPhi_iff, phiG_negSet]

private theorem mem_ArgG_swapSet_iff {G : Set (ℝ × ℝ)} {x y : ℝ × ℝ} :
    x.swap ∈ ArgG (swapSet G) y.swap ↔ x ∈ ArgG G y := by
  simp only [mem_ArgG_iff, mem_swapSet_iff, Prod.swap_swap, phiG_swapSet, cost_swap]

private theorem mem_ArgG_negSet_iff {G : Set (ℝ × ℝ)} {x y : ℝ × ℝ} :
    (-x.1, -x.2) ∈ ArgG (negSet G) (-y.1, -y.2) ↔ x ∈ ArgG G y := by
  simp only [mem_ArgG_iff, mem_negSet_iff, neg_neg, phiG_negSet, cost_neg]

/-! ### 1. Countable Parametrization, Semicontinuity, and Lemma 16 -/

private theorem ereal_le_coe_of_forall_gt {a : EReal} {c : ℝ}
    (h : ∀ r : ℝ, c < r → a ≤ (r : EReal)) : a ≤ (c : EReal) := by
  by_contra hlt; rw [not_le] at hlt
  have hntop : a ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top (c + 1)) (h (c + 1) (by linarith))
  have hnbot : a ≠ ⊥ := fun hbot ↦ by rw [hbot] at hlt; exact not_lt_of_ge bot_le hlt
  set m : ℝ := a.toReal
  have hm : (m : EReal) = a := EReal.coe_toReal hntop hnbot
  have hr_lt : c < m := by rw [← EReal.coe_lt_coe_iff, hm]; exact hlt
  have hmid : (m : EReal) ≤ (((c + m) / 2 : ℝ) : EReal) := hm.symm ▸ h _ (by linarith)
  rw [EReal.coe_le_coe_iff] at hmid; linarith

private theorem phiG_eq_bot_of_forall_le {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y : ℝ × ℝ} (h : ∀ M : ℝ, ∃ x ∈ G, cost x y ≤ M) : phiG G y = ⊥ := by
  by_contra hnbot; obtain ⟨x, hx, hcost⟩ := h ((phiG G y).toReal - 1)
  have hc := phiG_le_cost (y := y) hx
  rw [← EReal.coe_toReal (phiG_ne_top hG.nonempty y) hnbot, EReal.coe_le_coe_iff] at hc; linarith

theorem phiG_eq_iInf_minty {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) (y : ℝ × ℝ) :
    phiG G y = ⨅ s : ℝ, (cost (mintyLeft G s, mintyRight G s) y : EReal) := by
  refine le_antisymm (le_iInf fun s ↦ phiG_le_cost (hG.minty_mem s)) (le_phiG_iff.2 fun x hx ↦ ?_)
  calc (⨅ s : ℝ, (cost (mintyLeft G s, mintyRight G s) y : EReal))
      ≤ (cost (mintyLeft G (x.1 + x.2), mintyRight G (x.1 + x.2)) y : EReal) :=
        iInf_le _ (x.1 + x.2)
    _ = (cost x y : EReal) := by rw [← hG.mem_iff_minty.1 hx]

theorem phiG_eq_iInf_rat {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) (y : ℝ × ℝ) :
    phiG G y = ⨅ q : ℚ, (cost (mintyLeft G (q : ℝ), mintyRight G (q : ℝ)) y : EReal) := by
  refine le_antisymm (le_iInf fun q ↦ phiG_le_cost (hG.minty_mem q)) ?_
  rw [phiG_eq_iInf_minty hG]
  refine le_iInf fun s ↦ ereal_le_coe_of_forall_gt fun r hr ↦ ?_
  let f : ℝ → ℝ := fun t ↦ cost (mintyLeft G t, mintyRight G t) y
  have hf : Continuous f := continuous_cost.comp
    ((hG.continuous_mintyLeft.prodMk hG.continuous_mintyRight).prodMk continuous_const)
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open (isOpen_lt hf continuous_const) ⟨s, hr⟩
  exact (iInf_le (fun q : ℚ ↦ (f q : EReal)) q).trans (EReal.coe_le_coe_iff.2 hq.le)

theorem psiG_eq_iSup_rat {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) (y : ℝ × ℝ) :
    psiG G y = ⨆ q : ℚ, ((mintyLeft G (q : ℝ) * y.2 + mintyRight G (q : ℝ) * y.1 -
      mintyLeft G (q : ℝ) * mintyRight G (q : ℝ) : ℝ) : EReal) := by
  let g : ℝ → ℝ := fun t ↦
    mintyLeft G t * y.2 + mintyRight G t * y.1 - mintyLeft G t * mintyRight G t
  refine le_antisymm ?_ (iSup_le fun q ↦ le_psiG (hG.minty_mem q))
  rw [psiG_def]; refine iSup₂_le fun x hx ↦ ?_
  have hg : Continuous g := by
    have _ := hG.continuous_mintyLeft; have _ := hG.continuous_mintyRight
    dsimp only [g]; fun_prop
  have hx_eq : x.1 * y.2 + x.2 * y.1 - x.1 * x.2 = g (x.1 + x.2) := by
    conv_lhs => rw [hG.mem_iff_minty.1 hx]
  rw [hx_eq]; by_contra hlt; rw [not_le] at hlt
  have hnbot : (⨆ q : ℚ, (g q : EReal)) ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_iSup (fun q : ℚ ↦ (g q : EReal)) 0)
  have hntop : (⨆ q : ℚ, (g q : EReal)) ≠ ⊤ := ne_top_of_lt hlt
  have hreal : (⨆ q : ℚ, (g q : EReal)).toReal < g (x.1 + x.2) := by
    rw [← EReal.coe_lt_coe_iff, EReal.coe_toReal hntop hnbot]; exact hlt
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open (isOpen_lt continuous_const hg)
    ⟨x.1 + x.2, hreal⟩
  have hq' : (⨆ q : ℚ, (g q : EReal)).toReal < g q := hq
  have hle := le_iSup (fun q : ℚ ↦ (g q : EReal)) q
  rw [← EReal.coe_toReal hntop hnbot, EReal.coe_le_coe_iff] at hle; linarith

theorem upperSemicontinuous_phiG (G : Set (ℝ × ℝ)) : UpperSemicontinuous (phiG G) := by
  rw [show phiG G = fun y ↦ ⨅ (x : ℝ × ℝ) (_ : x ∈ G), (cost x y : EReal) from
    funext (phiG_def G)]
  exact upperSemicontinuous_biInf fun x _ ↦ (continuous_coe_real_ereal.comp
    (continuous_cost.comp (Continuous.prodMk_right x))).upperSemicontinuous

theorem lowerSemicontinuous_psiG (G : Set (ℝ × ℝ)) : LowerSemicontinuous (psiG G) := by
  rw [show psiG G = fun y ↦ ⨆ (x : ℝ × ℝ) (_ : x ∈ G),
      ((x.1 * y.2 + x.2 * y.1 - x.1 * x.2 : ℝ) : EReal) from funext (psiG_def G)]
  exact lowerSemicontinuous_biSup fun x _ ↦
    (continuous_coe_real_ereal.comp (by fun_prop)).lowerSemicontinuous

theorem measurable_phiG (G : Set (ℝ × ℝ)) : Measurable (phiG G) :=
  (upperSemicontinuous_phiG G).measurable

theorem measurable_psiG (G : Set (ℝ × ℝ)) : Measurable (psiG G) :=
  (lowerSemicontinuous_psiG G).measurable

theorem phiG_nonpos {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) (y : ℝ × ℝ) :
    phiG G y ≤ 0 := by
  by_cases hy : y ∈ G
  · exact (phiG_le_cost hy).trans_eq (by rw [cost_self, EReal.coe_zero])
  · have hnot : ¬ ∀ r ∈ G, 0 ≤ cost y r := fun hall ↦
      hy (((isMaximalMonotoneSet_iff_pointwise G).1 hG).2 y hall)
    push Not at hnot; obtain ⟨z, hz, hcost⟩ := hnot; rw [cost_comm] at hcost
    exact (phiG_le_cost hz).trans (EReal.coe_le_coe_iff.2 hcost.le)

@[simp] theorem phiG_eq_zero_iff {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {y : ℝ × ℝ} :
    phiG G y = 0 ↔ y ∈ G := by
  constructor
  · intro hzero; refine ((isMaximalMonotoneSet_iff_pointwise G).1 hG).2 y fun r hr ↦ ?_
    rw [cost_comm, ← EReal.coe_le_coe_iff]; change (0 : EReal) ≤ (cost r y : EReal)
    rw [← hzero]; exact phiG_le_cost hr
  · intro hy; exact le_antisymm (phiG_nonpos hG y)
      (le_phiG_iff.2 fun x hx ↦ EReal.coe_le_coe_iff.2 (mono_cost (maxMono_isMono hG) hx hy))

theorem phiG_lt_zero_iff {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {y : ℝ × ℝ} :
    phiG G y < 0 ↔ y ∉ G :=
  ⟨fun hlt hy ↦ lt_irrefl (0 : EReal) ((phiG_eq_zero_iff hG).2 hy ▸ hlt),
   fun hnot ↦ lt_of_le_of_ne (phiG_nonpos hG y) (mt (phiG_eq_zero_iff hG).1 hnot)⟩

theorem cConj_phiG_le_phiG {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) (x : ℝ × ℝ) :
    cConj (phiG G) x ≤ phiG G x := by
  refine le_phiG_iff.2 fun y hy ↦ ?_
  calc cConj (phiG G) x ≤ (cost x y : EReal) - phiG G y := cConj_le_sub (phiG G) x y
    _ = (cost y x : EReal) := by rw [(phiG_eq_zero_iff hG).2 hy, sub_zero, cost_comm]

theorem cConj_phiG_nonpos {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) (x : ℝ × ℝ) :
    cConj (phiG G) x ≤ 0 := (cConj_phiG_le_phiG hG x).trans (phiG_nonpos hG x)

theorem cConj_phiG_eq_zero_iff {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {x : ℝ × ℝ} :
    cConj (phiG G) x = 0 ↔ x ∈ G := by
  constructor
  · intro hzero
    exact (phiG_eq_zero_iff hG).1 (le_antisymm (phiG_nonpos hG x)
      (hzero ▸ cConj_phiG_le_phiG hG x))
  · intro hx; refine le_antisymm (cConj_phiG_nonpos hG x) ?_
    rw [cConj_def]; refine le_iInf fun y ↦ ?_
    rcases eq_or_ne (phiG G y) ⊥ with hbot | hnbot
    · rw [hbot, EReal.sub_bot (EReal.coe_ne_bot _)]; exact le_top
    · have hc : phiG G y ≤ (cost x y : EReal) := phiG_le_cost hx
      rw [← EReal.coe_toReal (phiG_ne_top hG.nonempty y) hnbot] at hc ⊢
      rw [← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      rw [EReal.coe_le_coe_iff] at hc; linarith

theorem cConj_phiG_add_phiG_le_cost {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    (x y : ℝ × ℝ) :
    cConj (phiG G) x + phiG G y ≤ (cost x y : EReal) := by
  rcases eq_or_ne (phiG G y) ⊥ with hbot | hnbot
  · rw [hbot, EReal.add_bot]; exact bot_le
  · have hle := cConj_le_sub (phiG G) x y
    rcases eq_or_ne (cConj (phiG G) x) ⊥ with hbotc | hnbotc
    · rw [hbotc, EReal.bot_add]; exact bot_le
    · have hntopc : cConj (phiG G) x ≠ ⊤ :=
        ne_top_of_le_ne_top (EReal.coe_ne_top 0) (cConj_phiG_nonpos hG x)
      rw [← EReal.coe_toReal hntopc hnbotc,
        ← EReal.coe_toReal (phiG_ne_top hG.nonempty y) hnbot] at hle ⊢
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith

/-- **Lemma 16 (`\label{lem:16}`)**: properties of $\phi_G$ and its $c$-conjugate $\phi_G^c$. -/
theorem lemma_16 {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    phiG G ≤ 0 ∧ cConj (phiG G) ≤ 0 ∧ cConj (phiG G) ≤ phiG G ∧
      {y | phiG G y = 0} = G ∧ {x | cConj (phiG G) x = 0} = G :=
  ⟨phiG_nonpos hG, cConj_phiG_nonpos hG, cConj_phiG_le_phiG hG,
    Set.ext fun _ ↦ phiG_eq_zero_iff hG, Set.ext fun _ ↦ cConj_phiG_eq_zero_iff hG⟩

/-! ### 2. Effective Domain Structure and Lemma 17 -/

/-- First-coordinate projection $P_1 = \{x_1 \mid (x_1, x_2) \in G\}$. -/
def proj1 (G : Set (ℝ × ℝ)) : Set ℝ := Prod.fst '' G

/-- Second-coordinate projection $P_2 = \{x_2 \mid (x_1, x_2) \in G\}$. -/
def proj2 (G : Set (ℝ × ℝ)) : Set ℝ := Prod.snd '' G

theorem proj1_def (G : Set (ℝ × ℝ)) : proj1 G = Prod.fst '' G := (rfl)

theorem proj2_def (G : Set (ℝ × ℝ)) : proj2 G = Prod.snd '' G := (rfl)

@[simp] theorem mem_proj1_iff {G : Set (ℝ × ℝ)} {t : ℝ} :
    t ∈ proj1 G ↔ ∃ x₂ : ℝ, (t, x₂) ∈ G :=
  ⟨fun ⟨x, hx, h⟩ ↦ ⟨x.2, h ▸ hx⟩, fun ⟨x₂, hx⟩ ↦ ⟨(t, x₂), hx, rfl⟩⟩

@[simp] theorem mem_proj2_iff {G : Set (ℝ × ℝ)} {t : ℝ} :
    t ∈ proj2 G ↔ ∃ x₁ : ℝ, (x₁, t) ∈ G :=
  ⟨fun ⟨x, hx, h⟩ ↦ ⟨x.1, h ▸ hx⟩, fun ⟨x₁, hx⟩ ↦ ⟨(x₁, t), hx, rfl⟩⟩

theorem fst_mem_proj1 {G : Set (ℝ × ℝ)} {x : ℝ × ℝ} (hx : x ∈ G) : x.1 ∈ proj1 G :=
  mem_proj1_iff.2 ⟨x.2, hx⟩

theorem snd_mem_proj2 {G : Set (ℝ × ℝ)} {x : ℝ × ℝ} (hx : x ∈ G) : x.2 ∈ proj2 G :=
  mem_proj2_iff.2 ⟨x.1, hx⟩

theorem proj1_nonempty {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) : (proj1 G).Nonempty :=
  let ⟨x, hx⟩ := hG.nonempty; ⟨x.1, fst_mem_proj1 hx⟩

theorem proj2_nonempty {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) : (proj2 G).Nonempty :=
  let ⟨x, hx⟩ := hG.nonempty; ⟨x.2, snd_mem_proj2 hx⟩

private theorem proj1_swapSet (G : Set (ℝ × ℝ)) : proj1 (swapSet G) = proj2 G := by
  ext t; simp [mem_proj1_iff, mem_proj2_iff, mem_swapSet_iff]

private theorem proj2_swapSet (G : Set (ℝ × ℝ)) : proj2 (swapSet G) = proj1 G := by
  ext t; simp [mem_proj1_iff, mem_proj2_iff, mem_swapSet_iff]

private theorem proj1_negSet (G : Set (ℝ × ℝ)) : proj1 (negSet G) = Neg.neg '' proj1 G := by
  ext t; simp only [mem_proj1_iff, mem_image, mem_negSet_iff]
  exact ⟨fun ⟨x₂, hx⟩ ↦ ⟨-t, ⟨-x₂, hx⟩, neg_neg t⟩,
    fun ⟨u, ⟨x₂, hx⟩, h⟩ ↦ ⟨-x₂, by simp [← h, hx]⟩⟩

theorem proj1_eq_range_mintyLeft {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    proj1 G = Set.range (mintyLeft G) := by
  ext t; exact ⟨fun ht ↦ let ⟨x₂, hx⟩ := mem_proj1_iff.1 ht
      ⟨t + x₂, (congrArg Prod.fst (hG.mem_iff_minty.1 hx)).symm⟩,
    fun ⟨s, hs⟩ ↦ hs ▸ mem_proj1_iff.2 ⟨mintyRight G s, hG.minty_mem s⟩⟩

theorem proj2_eq_range_mintyRight {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    proj2 G = Set.range (mintyRight G) := by
  ext t; exact ⟨fun ht ↦ let ⟨x₁, hx⟩ := mem_proj2_iff.1 ht
      ⟨x₁ + t, (congrArg Prod.snd (hG.mem_iff_minty.1 hx)).symm⟩,
    fun ⟨s, hs⟩ ↦ hs ▸ mem_proj2_iff.2 ⟨mintyLeft G s, hG.minty_mem s⟩⟩

theorem ordConnected_proj1 {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    (proj1 G).OrdConnected := by
  rw [proj1_eq_range_mintyLeft hG, ← Set.image_univ]
  exact (isPreconnected_univ.image _ hG.continuous_mintyLeft.continuousOn).ordConnected

theorem ordConnected_proj2 {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    (proj2 G).OrdConnected := by
  rw [proj2_eq_range_mintyRight hG, ← Set.image_univ]
  exact (isPreconnected_univ.image _ hG.continuous_mintyRight.continuousOn).ordConnected

theorem convex_proj1 {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) : Convex ℝ (proj1 G) :=
  (ordConnected_proj1 hG).convex

theorem convex_proj2 {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) : Convex ℝ (proj2 G) :=
  (ordConnected_proj2 hG).convex

/-- Predicate stating that $G$ is a vertical line $\{a_1\} \times \mathbb{R}$. -/
def IsVerticalLine (G : Set (ℝ × ℝ)) : Prop := ∃ a₁ : ℝ, G = {x | x.1 = a₁}

/-- Predicate stating that $G$ is a horizontal line $\mathbb{R} \times \{a_2\}$. -/
def IsHorizontalLine (G : Set (ℝ × ℝ)) : Prop := ∃ a₂ : ℝ, G = {x | x.2 = a₂}

theorem isVerticalLine_def (G : Set (ℝ × ℝ)) :
    IsVerticalLine G ↔ ∃ a₁ : ℝ, G = {x | x.1 = a₁} := Iff.rfl

theorem isHorizontalLine_def (G : Set (ℝ × ℝ)) :
    IsHorizontalLine G ↔ ∃ a₂ : ℝ, G = {x | x.2 = a₂} := Iff.rfl

private theorem isHorizontalLine_iff_vertical_swap (G : Set (ℝ × ℝ)) :
    IsHorizontalLine G ↔ IsVerticalLine (swapSet G) := by
  rw [isHorizontalLine_def, isVerticalLine_def]
  constructor <;> rintro ⟨a, ha⟩ <;> refine ⟨a, ?_⟩ <;> ext x
  · simp [mem_swapSet_iff, ha]
  · simpa [mem_swapSet_iff] using Set.ext_iff.1 ha x.swap

theorem isVerticalLine_iff_subsingleton_proj1 {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    IsVerticalLine G ↔ (proj1 G).Subsingleton := by
  constructor
  · rintro ⟨a₁, rfl⟩ u hu v hv
    obtain ⟨_, hux⟩ := mem_proj1_iff.1 hu; obtain ⟨_, hvx⟩ := mem_proj1_iff.1 hv
    exact hux.trans hvx.symm
  · intro hsub; obtain ⟨a₁, ha₁⟩ := proj1_nonempty hG
    refine ⟨a₁, Subset.antisymm (fun x hx ↦ hsub (fst_mem_proj1 hx) ha₁) fun x hx ↦ ?_⟩
    refine ((isMaximalMonotoneSet_iff_pointwise G).1 hG).2 x fun r hr ↦ ?_
    have hr1 : r.1 = a₁ := hsub (fst_mem_proj1 hr) ha₁
    have hx1 : x.1 = a₁ := hx; simp [cost_apply, hr1, hx1]

theorem isHorizontalLine_iff_subsingleton_proj2 {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    IsHorizontalLine G ↔ (proj2 G).Subsingleton := by
  rw [isHorizontalLine_iff_vertical_swap, ← proj1_swapSet]
  exact isVerticalLine_iff_subsingleton_proj1 (isMaximalMonotoneSet_swapSet hG)

theorem convex_epigraph_psiG (G : Set (ℝ × ℝ)) :
    Convex ℝ {p : (ℝ × ℝ) × ℝ | psiG G p.1 ≤ (p.2 : EReal)} := by
  rintro ⟨y₁, r₁⟩ h₁ ⟨y₂, r₂⟩ h₂ a b ha hb hab
  change psiG G (a • y₁ + b • y₂) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal); rw [psiG_def]
  refine iSup₂_le fun x hx ↦ ?_
  have hy₁ : ((x.1 * y₁.2 + x.2 * y₁.1 - x.1 * x.2 : ℝ) : EReal) ≤ (r₁ : EReal) :=
    (le_psiG hx).trans h₁
  have hy₂ : ((x.1 * y₂.2 + x.2 * y₂.1 - x.1 * x.2 : ℝ) : EReal) ≤ (r₂ : EReal) :=
    (le_psiG hx).trans h₂
  rw [EReal.coe_le_coe_iff] at hy₁ hy₂ ⊢
  have hid : x.1 * (a • y₁ + b • y₂).2 + x.2 * (a • y₁ + b • y₂).1 - x.1 * x.2 =
      a * (x.1 * y₁.2 + x.2 * y₁.1 - x.1 * x.2) +
        b * (x.1 * y₂.2 + x.2 * y₂.1 - x.1 * x.2) := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    conv_lhs => rw [← one_mul (x.1 * x.2), ← hab]
    ring
  rw [hid]; nlinarith

theorem domPhi_eq_domPsi {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    domPhi G = domPsi G := by
  ext y; rw [mem_domPhi_iff, mem_domPsi_iff, bot_lt_iff_ne_bot, lt_top_iff_ne_top]
  have hrel := psiG_eq_sub_phiG hG.nonempty y
  refine ⟨fun hnbot ↦ ?_, fun hntop hbot ↦ hntop ?_⟩
  · rw [hrel, ← EReal.coe_toReal (phiG_ne_top hG.nonempty y) hnbot, ← EReal.coe_mul,
      ← EReal.coe_sub]
    exact EReal.coe_ne_top _
  · rwa [hbot, ← EReal.coe_mul, EReal.sub_bot (EReal.coe_ne_bot _)] at hrel

theorem convex_domPsi (G : Set (ℝ × ℝ)) : Convex ℝ (domPsi G) := by
  have hset : domPsi G = {y | psiG G y ≠ ⊤} := by
    ext y; simp only [mem_domPsi_iff, lt_top_iff_ne_top, Set.mem_ofPred_eq]
  rw [hset]; exact TauCeti.convex_setOf_ne_top (convex_epigraph_psiG G)

theorem convex_domPhi {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) : Convex ℝ (domPhi G) := by
  rw [domPhi_eq_domPsi hG]; exact convex_domPsi G

theorem convexOn_toReal_psiG {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    ConvexOn ℝ (domPsi G) (fun y ↦ (psiG G y).toReal) := by
  have hset : domPsi G = {y | psiG G y ≠ ⊤} := by
    ext y; simp only [mem_domPsi_iff, lt_top_iff_ne_top, Set.mem_ofPred_eq]
  rw [hset]; exact TauCeti.convexOn_toReal (convex_epigraph_psiG G) (psiG_ne_bot hG.nonempty)

theorem toReal_psiG_eq_sub_toReal_phiG {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y : ℝ × ℝ} (hy : y ∈ domPhi G) :
    (psiG G y).toReal = y.1 * y.2 - (phiG G y).toReal := by
  have hrel := psiG_eq_sub_phiG hG.nonempty y
  rw [← EReal.coe_toReal (phiG_ne_top hG.nonempty y) (ne_of_gt (mem_domPhi_iff.1 hy)),
    ← EReal.coe_mul, ← EReal.coe_sub] at hrel
  rw [hrel, EReal.toReal_coe]

theorem toReal_phiG_eq_sub_toReal_psiG {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y : ℝ × ℝ} (hy : y ∈ domPhi G) :
    (phiG G y).toReal = y.1 * y.2 - (psiG G y).toReal := by
  linarith [toReal_psiG_eq_sub_toReal_phiG hG hy]

theorem mem_domPhi_of_mem_domArg {G : Set (ℝ × ℝ)} {y : ℝ × ℝ} (hy : y ∈ domArg G) :
    y ∈ domPhi G := by
  obtain ⟨x, hx⟩ := mem_domArg_iff.1 hy
  rw [mem_domPhi_iff, bot_lt_iff_ne_bot, (mem_ArgG_iff.1 hx).2]; exact EReal.coe_ne_bot _

theorem isClosed_ArgG {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) (y : ℝ × ℝ) :
    IsClosed (ArgG G y) := by
  have heq : ArgG G y = G ∩ {x : ℝ × ℝ | (cost x y : EReal) = phiG G y} := by
    ext x; simp [mem_ArgG_iff, eq_comm]
  rw [heq]; exact hG.isClosed.inter (isClosed_eq
    (continuous_coe_real_ereal.comp (continuous_cost.comp (Continuous.prodMk_left y)))
    continuous_const)

theorem domPhi_eq_of_vertical {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    (hv : IsVerticalLine G) : domPhi G = G := by
  obtain ⟨a₁, rfl⟩ := hv; ext y; rw [mem_domPhi_iff, bot_lt_iff_ne_bot]
  refine ⟨fun hnbot ↦ ?_, fun hy ↦ (phiG_eq_zero_iff hG).2 hy ▸ EReal.zero_ne_bot⟩
  by_contra hy; have hne : a₁ - y.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hy)
  refine hnbot (phiG_eq_bot_of_forall_le hG fun M ↦ ⟨(a₁, y.2 + M / (a₁ - y.1)), rfl, ?_⟩)
  simp only [cost_apply, add_sub_cancel_left]; rw [mul_div_cancel₀ _ hne]

theorem domPhi_eq_of_horizontal {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    (hh : IsHorizontalLine G) : domPhi G = G := by
  have hdom := domPhi_eq_of_vertical (isMaximalMonotoneSet_swapSet hG)
    ((isHorizontalLine_iff_vertical_swap G).1 hh)
  ext y; have heq := Set.ext_iff.1 hdom y.swap
  rwa [mem_domPhi_swapSet_iff, mem_swapSet_iff, Prod.swap_swap] at heq

private theorem mem_interior_iff_of_ordConnected {P : Set ℝ} (hP : P.OrdConnected) {y : ℝ} :
    y ∈ interior P ↔ (∃ u ∈ P, u < y) ∧ (∃ v ∈ P, y < v) := by
  constructor
  · intro hy; rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy
    obtain ⟨ε, hε, hball⟩ := hy
    have hl : y - ε / 2 ∈ Metric.ball y ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith
    have hr : y + ε / 2 ∈ Metric.ball y ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith
    exact ⟨⟨y - ε / 2, hball hl, by linarith⟩, ⟨y + ε / 2, hball hr, by linarith⟩⟩
  · rintro ⟨⟨u, hu, huy⟩, ⟨v, hv, hyv⟩⟩
    exact mem_interior.2 ⟨Set.Ioo u v, Set.Ioo_subset_Icc_self.trans (hP.out hu hv),
      isOpen_Ioo, ⟨huy, hyv⟩⟩

private theorem mem_interior_closure_eq_of_ordConnected {P : Set ℝ} (hP : P.OrdConnected) :
    interior (closure P) = interior P := by
  refine Subset.antisymm ?_ (interior_mono subset_closure)
  intro y hy; rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy
  obtain ⟨ε, hε, hball⟩ := hy
  have hl : y - ε / 2 ∈ closure P := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]; linarith)
  have hr : y + ε / 2 ∈ closure P := hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  obtain ⟨u, hu, hdu⟩ := Metric.mem_closure_iff.1 hl (ε / 2) (half_pos hε)
  obtain ⟨v, hv, hdv⟩ := Metric.mem_closure_iff.1 hr (ε / 2) (half_pos hε)
  rw [Real.dist_eq, abs_sub_lt_iff] at hdu hdv
  exact (mem_interior_iff_of_ordConnected hP).2 ⟨⟨u, hu, by linarith⟩, ⟨v, hv, by linarith⟩⟩

private theorem interior_nonempty_of_ordConnected_nontrivial {P : Set ℝ} (hP : P.OrdConnected)
    (hnt : P.Nontrivial) : (interior P).Nonempty := by
  obtain ⟨a, ha, b, hb, hab⟩ := hnt
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨(a + b) / 2, (mem_interior_iff_of_ordConnected hP).2
      ⟨⟨a, ha, by linarith⟩, ⟨b, hb, by linarith⟩⟩⟩
  · exact ⟨(b + a) / 2, (mem_interior_iff_of_ordConnected hP).2
      ⟨⟨b, hb, by linarith⟩, ⟨a, ha, by linarith⟩⟩⟩

private theorem not_mem_closure_ordConnected {P : Set ℝ} (hP : P.OrdConnected)
    (hne : P.Nonempty) {y : ℝ} (hy : y ∉ closure P) :
    (∃ a : ℝ, y < a ∧ ∀ x ∈ P, a ≤ x) ∨ (∃ b : ℝ, b < y ∧ ∀ x ∈ P, x ≤ b) := by
  rw [Metric.mem_closure_iff] at hy; push Not at hy
  obtain ⟨ε, hε, hball⟩ := hy; obtain ⟨x₀, hx₀⟩ := hne
  rcases le_or_gt y x₀ with hyx₀ | hx₀y
  · refine Or.inl ⟨y + ε, by linarith, fun x hx ↦ ?_⟩
    by_contra hxlt; push Not at hxlt
    have hxd := hball x hx; rw [Real.dist_eq] at hxd
    have hxy : x ≤ y := by
      by_contra h; rw [not_le] at h; rw [abs_of_neg (sub_neg.2 h)] at hxd; linarith
    have := hball y (hP.out hx hx₀ ⟨hxy, hyx₀⟩); simp [dist_self] at this; linarith
  · refine Or.inr ⟨y - ε, by linarith, fun x hx ↦ ?_⟩
    by_contra hxgt; push Not at hxgt
    have hxd := hball x hx; rw [Real.dist_eq] at hxd
    have hyx : y ≤ x := by
      by_contra h; rw [not_le] at h; rw [abs_of_pos (sub_pos.2 h)] at hxd; linarith
    have := hball y (hP.out hx₀ hx ⟨hx₀y.le, hyx⟩); simp [dist_self] at this; linarith

private theorem monotone_pair_order {G : Set (ℝ × ℝ)} (hG : IsMonotoneSet G)
    {a b : ℝ × ℝ} (ha : a ∈ G) (hb : b ∈ G) :
    (a.1 ≤ b.1 ∧ a.2 ≤ b.2) ∨ (b.1 ≤ a.1 ∧ b.2 ≤ a.2) := by
  have hc := mono_cost hG ha hb; rw [cost_apply] at hc
  rcases le_or_gt a.1 b.1 with h1 | h1 <;> rcases le_or_gt a.2 b.2 with h2 | h2
  · exact Or.inl ⟨h1, h2⟩
  · rcases eq_or_lt_of_le h1 with heq | hlt
    · exact Or.inr ⟨heq.ge, h2.le⟩
    · exfalso; nlinarith
  · rcases eq_or_lt_of_le h2 with heq | hlt
    · exact Or.inr ⟨h1.le, heq.ge⟩
    · exfalso; nlinarith
  · exact Or.inr ⟨h1.le, h2.le⟩

theorem interior_proj1_nonempty {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    (hnv : ¬ IsVerticalLine G) : (interior (proj1 G)).Nonempty :=
  interior_nonempty_of_ordConnected_nontrivial (ordConnected_proj1 hG) <| by
    by_contra hsub
    exact hnv ((isVerticalLine_iff_subsingleton_proj1 hG).2 (Set.not_nontrivial_iff.1 hsub))

theorem interior_proj2_nonempty {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    (hnh : ¬ IsHorizontalLine G) : (interior (proj2 G)).Nonempty :=
  interior_nonempty_of_ordConnected_nontrivial (ordConnected_proj2 hG) <| by
    by_contra hsub
    exact hnh ((isHorizontalLine_iff_subsingleton_proj2 hG).2 (Set.not_nontrivial_iff.1 hsub))

theorem exists_box_of_mem_interior_proj_prod {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y : ℝ × ℝ} (hy1 : y.1 ∈ interior (proj1 G)) (hy2 : y.2 ∈ interior (proj2 G)) :
    ∃ x0 ∈ G, ∃ x1 ∈ G, x0.1 < y.1 ∧ y.1 < x1.1 ∧ x0.2 < y.2 ∧ y.2 < x1.2 := by
  obtain ⟨⟨u₁, hu₁, hu₁_lt⟩, ⟨v₁, hv₁, hv₁_gt⟩⟩ :=
    (mem_interior_iff_of_ordConnected (ordConnected_proj1 hG)).1 hy1
  obtain ⟨⟨u₂, hu₂, hu₂_lt⟩, ⟨v₂, hv₂, hv₂_gt⟩⟩ :=
    (mem_interior_iff_of_ordConnected (ordConnected_proj2 hG)).1 hy2
  obtain ⟨u₁', ha⟩ := mem_proj1_iff.1 hu₁; obtain ⟨v₁', hb⟩ := mem_proj1_iff.1 hv₁
  obtain ⟨u₂', hc⟩ := mem_proj2_iff.1 hu₂; obtain ⟨v₂', hd⟩ := mem_proj2_iff.1 hv₂
  obtain ⟨x0, hx0, hx01, hx02⟩ : ∃ x0 ∈ G, x0.1 < y.1 ∧ x0.2 < y.2 := by
    rcases monotone_pair_order (maxMono_isMono hG) ha hc with ⟨_, h⟩ | ⟨h, _⟩
    · exact ⟨(u₁, u₁'), ha, hu₁_lt, lt_of_le_of_lt h hu₂_lt⟩
    · exact ⟨(u₂', u₂), hc, lt_of_le_of_lt h hu₁_lt, hu₂_lt⟩
  obtain ⟨x1, hx1, hx11, hx12⟩ : ∃ x1 ∈ G, y.1 < x1.1 ∧ y.2 < x1.2 := by
    rcases monotone_pair_order (maxMono_isMono hG) hb hd with ⟨h, _⟩ | ⟨_, h⟩
    · exact ⟨(v₂', v₂), hd, lt_of_lt_of_le hv₁_gt h, hv₂_gt⟩
    · exact ⟨(v₁, v₁'), hb, hv₁_gt, lt_of_lt_of_le hv₂_gt h⟩
  exact ⟨x0, hx0, x1, hx1, hx01, hx11, hx02, hx12⟩

theorem mem_Icc_of_box_of_cost_nonpos {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {x0 x1 y : ℝ × ℝ} (hx0 : x0 ∈ G) (hx1 : x1 ∈ G)
    (h01 : x0.1 < y.1) (hy1 : y.1 < x1.1) (h02 : x0.2 < y.2) (hy2 : y.2 < x1.2)
    {x : ℝ × ℝ} (hx : x ∈ G) (hcost : cost x y ≤ 0) :
    x.1 ∈ Set.Icc x0.1 x1.1 ∧ x.2 ∈ Set.Icc x0.2 x1.2 := by
  rw [cost_apply] at hcost
  have hL : x0.1 ≤ x.1 ∧ x0.2 ≤ x.2 := by
    rcases monotone_pair_order (maxMono_isMono hG) hx hx0 with ⟨_, _⟩ | h
    · exfalso; nlinarith [mul_pos_of_neg_of_neg
        (by linarith : x.1 - y.1 < 0) (by linarith : x.2 - y.2 < 0)]
    · exact h
  have hR : x.1 ≤ x1.1 ∧ x.2 ≤ x1.2 := by
    rcases monotone_pair_order (maxMono_isMono hG) hx1 hx with ⟨_, _⟩ | h
    · exfalso; nlinarith [mul_pos (by linarith : 0 < x.1 - y.1) (by linarith : 0 < x.2 - y.2)]
    · exact h
  exact ⟨⟨hL.1, hR.1⟩, ⟨hL.2, hR.2⟩⟩

private theorem mem_domPhi_of_box {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {x0 x1 z : ℝ × ℝ} (hx0 : x0 ∈ G) (hx1 : x1 ∈ G)
    (h01 : x0.1 < z.1) (hz1 : z.1 < x1.1) (h02 : x0.2 < z.2) (hz2 : z.2 < x1.2) :
    z ∈ domPhi G := by
  rw [mem_domPhi_iff, bot_lt_iff_ne_bot]
  let M : ℝ := -((x1.1 - x0.1) * (x1.2 - x0.2))
  have hle : (M : EReal) ≤ phiG G z := by
    refine le_phiG_iff.2 fun x hx ↦ EReal.coe_le_coe_iff.2 ?_
    rcases le_or_gt (cost x z) 0 with hc | hc
    · obtain ⟨⟨_, _⟩, ⟨_, _⟩⟩ := mem_Icc_of_box_of_cost_nonpos hG hx0 hx1 h01 hz1 h02 hz2 hx hc
      have hmul : |cost x z| ≤ (x1.1 - x0.1) * (x1.2 - x0.2) := by
        rw [cost_apply, abs_mul]; exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩)
          (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (by linarith)
      linarith [neg_abs_le (cost x z)]
    · have hM0 : M ≤ 0 := by dsimp only [M]; nlinarith
      linarith
  exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe M) hle)

theorem interior_proj_prod_subset_interior_domPhi {G : Set (ℝ × ℝ)}
    (hG : IsMaximalMonotoneSet G) :
    interior (proj1 G) ×ˢ interior (proj2 G) ⊆ interior (domPhi G) := by
  have hsub : interior (proj1 G) ×ˢ interior (proj2 G) ⊆ domPhi G := by
    rintro y ⟨hy1, hy2⟩
    obtain ⟨x0, hx0, x1, hx1, h01, h11, h02, h12⟩ :=
      exists_box_of_mem_interior_proj_prod hG hy1 hy2
    exact mem_domPhi_of_box hG hx0 hx1 h01 h11 h02 h12
  exact interior_maximal hsub (isOpen_interior.prod isOpen_interior)

private theorem phiG_eq_bot_of_strict_left {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y : ℝ × ℝ} {a₁ : ℝ} (hya : y.1 < a₁) (hle : ∀ x ∈ proj1 G, a₁ ≤ x) : phiG G y = ⊥ := by
  have hle' : ∀ x ∈ G, a₁ ≤ x.1 := fun x hx ↦ hle x.1 (fst_mem_proj1 hx)
  refine phiG_eq_bot_of_forall_le hG fun M ↦ ?_
  let B : ℝ := y.2 - (|M| + 1) / (a₁ - y.1)
  have hunb : ∃ x ∈ G, x.2 < B := by
    by_contra hnot; push Not at hnot
    have hpt : (y.1, B - 1) ∈ G := ((isMaximalMonotoneSet_iff_pointwise G).1 hG).2 _ fun x hx ↦ by
      rw [cost_apply]; nlinarith [hle' x hx, hnot x hx]
    linarith [hle' _ hpt]
  obtain ⟨x, hx, hx2⟩ := hunb
  have hx1 : a₁ ≤ x.1 := hle' x hx; have hpos : 0 < a₁ - y.1 := sub_pos.2 hya
  have hBsub : B - y.2 = -((|M| + 1) / (a₁ - y.1)) := by dsimp only [B]; ring
  have hBy : B - y.2 < 0 := by rw [hBsub]; exact neg_neg_iff_pos.2 (div_pos (by positivity) hpos)
  have hcost : cost x y ≤ -(|M| + 1) := by
    rw [cost_apply]
    calc (x.1 - y.1) * (x.2 - y.2) ≤ (x.1 - y.1) * (B - y.2) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ ≤ (a₁ - y.1) * (B - y.2) := mul_le_mul_of_nonpos_right (by linarith) hBy.le
      _ = -(|M| + 1) := by rw [hBsub, mul_neg, mul_div_cancel₀ _ hpos.ne']
  exact ⟨x, hx, hcost.trans (by linarith [neg_abs_le M])⟩

theorem domPhi_subset_closure_proj_prod {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    domPhi G ⊆ closure (proj1 G) ×ˢ closure (proj2 G) := by
  intro y hy; by_contra hnot
  have hbot : phiG G y = ⊥ := by
    rw [mem_prod, not_and_or] at hnot
    rcases hnot with hy1 | hy2
    · rcases not_mem_closure_ordConnected (ordConnected_proj1 hG) (proj1_nonempty hG) hy1 with
        ⟨a₁, hya, hle⟩ | ⟨b₁, hby, hle⟩
      · exact phiG_eq_bot_of_strict_left hG hya hle
      · rw [← phiG_negSet]
        refine phiG_eq_bot_of_strict_left (isMaximalMonotoneSet_negSet hG) (a₁ := -b₁)
          (by dsimp; linarith) fun x hx ↦ ?_
        rw [proj1_negSet, mem_image] at hx; obtain ⟨u, hu, rfl⟩ := hx; exact neg_le_neg (hle u hu)
    · rcases not_mem_closure_ordConnected (ordConnected_proj2 hG) (proj2_nonempty hG) hy2 with
        ⟨a₂, hya, hle⟩ | ⟨b₂, hby, hle⟩
      · rw [← phiG_swapSet]
        refine phiG_eq_bot_of_strict_left (isMaximalMonotoneSet_swapSet hG) (a₁ := a₂) hya ?_
        rwa [proj1_swapSet]
      · rw [← phiG_swapSet, ← phiG_negSet]
        refine phiG_eq_bot_of_strict_left
          (isMaximalMonotoneSet_negSet (isMaximalMonotoneSet_swapSet hG)) (a₁ := -b₂)
          (by dsimp; linarith) fun x hx ↦ ?_
        rw [proj1_negSet, proj1_swapSet, mem_image] at hx
        obtain ⟨u, hu, rfl⟩ := hx; exact neg_le_neg (hle u hu)
  exact (ne_of_gt (mem_domPhi_iff.1 hy)) hbot

theorem interior_domPhi_eq_prod {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    interior (domPhi G) = interior (proj1 G) ×ˢ interior (proj2 G) := by
  refine Subset.antisymm ?_ (interior_proj_prod_subset_interior_domPhi hG)
  calc interior (domPhi G)
      ⊆ interior (closure (proj1 G) ×ˢ closure (proj2 G)) :=
        interior_mono (domPhi_subset_closure_proj_prod hG)
    _ = interior (closure (proj1 G)) ×ˢ interior (closure (proj2 G)) := interior_prod_eq _ _
    _ = interior (proj1 G) ×ˢ interior (proj2 G) := by
        rw [mem_interior_closure_eq_of_ordConnected (ordConnected_proj1 hG),
          mem_interior_closure_eq_of_ordConnected (ordConnected_proj2 hG)]

theorem interior_domPhi_nonempty {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    (hnv : ¬ IsVerticalLine G) (hnh : ¬ IsHorizontalLine G) :
    (interior (domPhi G)).Nonempty := by
  rw [interior_domPhi_eq_prod hG]
  exact (interior_proj1_nonempty hG hnv).prod (interior_proj2_nonempty hG hnh)

theorem closure_domPhi_eq_prod {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    closure (domPhi G) = closure (proj1 G) ×ˢ closure (proj2 G) := by
  by_cases hv : IsVerticalLine G
  · obtain ⟨a₁, rfl⟩ := hv
    rw [domPhi_eq_of_vertical hG ⟨a₁, rfl⟩,
      show proj1 {x : ℝ × ℝ | x.1 = a₁} = {a₁} from by ext; simp [mem_proj1_iff],
      show proj2 {x : ℝ × ℝ | x.1 = a₁} = Set.univ from by ext; simp [mem_proj2_iff],
      closure_singleton, closure_univ,
      (isClosed_eq continuous_fst continuous_const).closure_eq]
    ext ⟨u, v⟩; simp
  · by_cases hh : IsHorizontalLine G
    · obtain ⟨a₂, rfl⟩ := hh
      rw [domPhi_eq_of_horizontal hG ⟨a₂, rfl⟩,
        show proj1 {x : ℝ × ℝ | x.2 = a₂} = Set.univ from by ext; simp [mem_proj1_iff],
        show proj2 {x : ℝ × ℝ | x.2 = a₂} = {a₂} from by ext; simp [mem_proj2_iff],
        closure_singleton, closure_univ,
        (isClosed_eq continuous_snd continuous_const).closure_eq]
      ext ⟨u, v⟩; simp
    · refine Subset.antisymm ((closure_mono (domPhi_subset_closure_proj_prod hG)).trans_eq
        (isClosed_closure.prod isClosed_closure).closure_eq) ?_
      rw [← (convex_proj1 hG).closure_interior_eq_closure_of_nonempty_interior
          (interior_proj1_nonempty hG hv),
        ← (convex_proj2 hG).closure_interior_eq_closure_of_nonempty_interior
          (interior_proj2_nonempty hG hh),
        ← closure_prod_eq, ← interior_domPhi_eq_prod hG]
      exact closure_mono interior_subset

private theorem intrinsicInterior_eq_interior_of_interior_nonempty {α : Type*}
    [NormedAddCommGroup α] [NormedSpace ℝ α] {s : Set α} (hs : (interior s).Nonempty) :
    intrinsicInterior ℝ s = interior s := by
  refine Subset.antisymm ?_ interior_subset_intrinsicInterior
  have hspan : affineSpan ℝ s = ⊤ := by
    obtain ⟨x, hx⟩ := hs; rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    obtain ⟨ε, hε, hball⟩ := hx
    have hsub : Metric.ball x ε ⊆ affineSpan ℝ s := hball.trans (subset_affineSpan ℝ s)
    have hx_span : x ∈ affineSpan ℝ s := hsub (Metric.mem_ball_self hε)
    rw [eq_top_iff]; intro z _; let t : ℝ := ε / (2 * (‖z - x‖ + 1))
    have ht : 0 < t := div_pos hε (mul_pos two_pos (by positivity))
    have hxt : x + t • (z - x) ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.le]
      calc t * ‖z - x‖ = (ε / 2) * (‖z - x‖ / (‖z - x‖ + 1)) := by dsimp only [t]; field_simp
        _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by positivity)).2 (le_add_of_nonneg_right zero_le_one)) (by linarith)
        _ < ε := by linarith
    have hv : t • (z - x) ∈ (affineSpan ℝ s).direction := by
      simpa using AffineSubspace.vsub_mem_direction (hsub hxt) hx_span
    have hv' : z - x ∈ (affineSpan ℝ s).direction := by
      have := (affineSpan ℝ s).direction.smul_mem t⁻¹ hv
      rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this
    simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction hv' hx_span
  intro x hx; obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.1 hx; rw [mem_interior] at hy ⊢
  obtain ⟨U, hU_sub, hU_open, hyU⟩ := hy; obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.1 hU_open
  exact ⟨V, fun z hz ↦ hU_sub (show (⟨z, hspan ▸ trivial⟩ : affineSpan ℝ s) ∈ (↑) ⁻¹' V from hz),
    hV_open, hyU⟩

theorem intrinsicInterior_domPhi_eq_interior {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    (hnv : ¬ IsVerticalLine G) (hnh : ¬ IsHorizontalLine G) :
    intrinsicInterior ℝ (domPhi G) = interior (domPhi G) :=
  intrinsicInterior_eq_interior_of_interior_nonempty (interior_domPhi_nonempty hG hnv hnh)

theorem relBoundary_domPhi_eq_of_not_line {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    (hnv : ¬ IsVerticalLine G) (hnh : ¬ IsHorizontalLine G) :
    relBoundary (domPhi G) =
      (closure (proj1 G) ×ˢ closure (proj2 G)) \ (interior (proj1 G) ×ˢ interior (proj2 G)) := by
  ext y; rw [mem_relBoundary_iff, closure_domPhi_eq_prod hG,
    intrinsicInterior_domPhi_eq_interior hG hnv hnh, interior_domPhi_eq_prod hG, Set.mem_sdiff]

theorem relBoundary_domPhi_eq_empty_of_vertical {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    (hv : IsVerticalLine G) : relBoundary (domPhi G) = ∅ := by
  obtain ⟨a₁, rfl⟩ := hv
  have hint : intrinsicInterior ℝ {x : ℝ × ℝ | x.1 = a₁} = {x : ℝ × ℝ | x.1 = a₁} := by
    rw [show {x : ℝ × ℝ | x.1 = a₁} = ({a₁} : Set ℝ) ×ˢ (Set.univ : Set ℝ) from by ext; simp,
      intrinsicInterior_prod_eq, intrinsicInterior_singleton,
      intrinsicInterior_eq_interior_of_interior_nonempty (by simp), interior_univ]
  ext y; rw [mem_relBoundary_iff, domPhi_eq_of_vertical hG ⟨a₁, rfl⟩,
    (isClosed_eq continuous_fst continuous_const).closure_eq, hint]; simp

theorem relBoundary_domPhi_eq_empty_of_horizontal {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    (hh : IsHorizontalLine G) : relBoundary (domPhi G) = ∅ := by
  obtain ⟨a₂, rfl⟩ := hh
  have hint : intrinsicInterior ℝ {x : ℝ × ℝ | x.2 = a₂} = {x : ℝ × ℝ | x.2 = a₂} := by
    rw [show {x : ℝ × ℝ | x.2 = a₂} = (Set.univ : Set ℝ) ×ˢ ({a₂} : Set ℝ) from by ext; simp,
      intrinsicInterior_prod_eq, intrinsicInterior_singleton,
      intrinsicInterior_eq_interior_of_interior_nonempty (by simp), interior_univ]
  ext y; rw [mem_relBoundary_iff, domPhi_eq_of_horizontal hG ⟨a₂, rfl⟩,
    (isClosed_eq continuous_snd continuous_const).closure_eq, hint]; simp

private theorem mem_domPhi_left_face {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y : ℝ × ℝ} (hy : y ∈ domPhi G) (hle : ∀ x ∈ G, y.1 ≤ x.1)
    {z₂ : ℝ} (hz₂ : ∃ w ∈ G, z₂ < w.2) : (y.1, z₂) ∈ domPhi G := by
  obtain ⟨w, hwG, hw2⟩ := hz₂; let M : ℝ := (phiG G y).toReal
  have hMy : ∀ x ∈ G, M ≤ cost x y := fun x hx ↦ by
    have hc := phiG_le_cost (y := y) hx
    rwa [← EReal.coe_toReal (phiG_ne_top hG.nonempty y) (ne_of_gt (mem_domPhi_iff.1 hy)),
      EReal.coe_le_coe_iff] at hc
  let B : ℝ := min 0 (M - (w.1 - y.1) * |z₂ - y.2|)
  have hB : (B : EReal) ≤ phiG G (y.1, z₂) := by
    refine le_phiG_iff.2 fun x hx ↦ EReal.coe_le_coe_iff.2 ?_
    rcases le_or_gt 0 (cost x (y.1, z₂)) with h0 | hneg
    · exact (min_le_left _ _).trans h0
    · have hx1_ge : y.1 ≤ x.1 := hle x hx
      have hx2_lt : x.2 < z₂ := by
        rw [cost_apply] at hneg; by_contra hnot
        linarith [mul_nonneg (sub_nonneg.2 hx1_ge) (by linarith : 0 ≤ x.2 - z₂)]
      have hx1_le_w : x.1 ≤ w.1 := by
        rcases monotone_pair_order (maxMono_isMono hG) hx hwG with ⟨h1, _⟩ | ⟨_, _⟩
        · exact h1
        · exfalso; linarith
      have hdiff : cost x y = cost x (y.1, z₂) + (x.1 - y.1) * (z₂ - y.2) := by
        simp only [cost_apply]; ring
      have hterm : (x.1 - y.1) * (z₂ - y.2) ≤ (w.1 - y.1) * |z₂ - y.2| :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)).trans
          (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
      exact (min_le_right _ _).trans (by linarith [hMy x hx])
  rw [mem_domPhi_iff, bot_lt_iff_ne_bot]; exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe B) hB)

theorem vertical_boundary_mem_domPhi {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y : ℝ × ℝ} (hy_dom : y ∈ domPhi G) (hy1 : y.1 ∉ interior (proj1 G)) :
    {y.1} ×ˢ interior (proj2 G) ⊆ domPhi G := by
  rintro ⟨z₁, z₂⟩ ⟨hz₁, hz₂⟩; rw [mem_singleton_iff] at hz₁; subst hz₁
  obtain ⟨⟨u₂, hu₂, _⟩, ⟨v₂, hv₂, hv₂_gt⟩⟩ :=
    (mem_interior_iff_of_ordConnected (ordConnected_proj2 hG)).1 hz₂
  obtain ⟨u₂', huG⟩ := mem_proj2_iff.1 hu₂; obtain ⟨v₂', hvG⟩ := mem_proj2_iff.1 hv₂
  have hside : (∀ x ∈ G, y.1 ≤ x.1) ∨ (∀ x ∈ G, x.1 ≤ y.1) := by
    by_contra hnot; push Not at hnot; obtain ⟨⟨a, ha, ha_lt⟩, ⟨b, hb, hb_gt⟩⟩ := hnot
    exact hy1 ((mem_interior_iff_of_ordConnected (ordConnected_proj1 hG)).2
      ⟨⟨a.1, fst_mem_proj1 ha, ha_lt⟩, ⟨b.1, fst_mem_proj1 hb, hb_gt⟩⟩)
  rcases hside with hleft | hright
  · exact mem_domPhi_left_face hG hy_dom hleft ⟨(v₂', v₂), hvG, hv₂_gt⟩
  · rw [← mem_domPhi_negSet_iff]
    refine mem_domPhi_left_face (isMaximalMonotoneSet_negSet hG) (mem_domPhi_negSet_iff.2 hy_dom)
      (fun x hx ↦ ?_) ⟨(-u₂', -u₂), mem_negSet_iff.2 (by simpa using huG), by dsimp; linarith⟩
    have hx' := hright _ (mem_negSet_iff.1 hx); dsimp at hx' ⊢; linarith

theorem horizontal_boundary_mem_domPhi {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y : ℝ × ℝ} (hy_dom : y ∈ domPhi G) (hy2 : y.2 ∉ interior (proj2 G)) :
    interior (proj1 G) ×ˢ {y.2} ⊆ domPhi G := by
  rintro ⟨z₁, z₂⟩ ⟨hz₁, hz₂⟩; rw [mem_singleton_iff] at hz₂; subst hz₂
  rw [← mem_domPhi_swapSet_iff]
  refine vertical_boundary_mem_domPhi (isMaximalMonotoneSet_swapSet hG)
    (mem_domPhi_swapSet_iff.2 hy_dom) (by simpa [proj1_swapSet] using hy2)
    ⟨rfl, by simpa [proj2_swapSet] using hz₁⟩

/-- **Lemma 17 (`\label{lem:17}`)**: convexity, interior product formula, and boundary
preservation for $\mathrm{dom}\,\phi_G$. -/
theorem lemma_17 {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    Convex ℝ (domPhi G) ∧
      ((IsVerticalLine G ∨ IsHorizontalLine G) → domPhi G = G) ∧
      (¬ IsVerticalLine G → ¬ IsHorizontalLine G →
        (interior (domPhi G)).Nonempty ∧
        interior (domPhi G) = interior (proj1 G) ×ˢ interior (proj2 G)) ∧
      (∀ y ∈ relBoundary (domPhi G) ∩ domPhi G,
        (y.1 ∉ interior (proj1 G) → {y.1} ×ˢ interior (proj2 G) ⊆ domPhi G) ∧
        (y.2 ∉ interior (proj2 G) → interior (proj1 G) ×ˢ {y.2} ⊆ domPhi G)) := by
  refine ⟨convex_domPhi hG, fun h ↦ h.elim (domPhi_eq_of_vertical hG)
      (domPhi_eq_of_horizontal hG),
    fun hnv hnh ↦ ⟨interior_domPhi_nonempty hG hnv hnh, interior_domPhi_eq_prod hG⟩,
    fun _ ⟨_, hy_dom⟩ ↦ ⟨vertical_boundary_mem_domPhi hG hy_dom,
      horizontal_boundary_mem_domPhi hG hy_dom⟩⟩

/-! ### 3. Relative Continuity on Full Domain and Lemma 18 -/

private theorem exists_axis_left_mem_domPhi {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y z : ℝ × ℝ} (hy : y ∈ domPhi G) (hz : z ∈ domPhi G) (hlt : z.1 < y.1) :
    ∃ w₁ : ℝ, w₁ < y.1 ∧ (w₁, y.2) ∈ domPhi G := by
  by_cases hv : IsVerticalLine G
  · obtain ⟨a₁, rfl⟩ := hv; rw [domPhi_eq_of_vertical hG ⟨a₁, rfl⟩] at hy hz
    exfalso; linarith [show y.1 = a₁ from hy, show z.1 = a₁ from hz]
  · by_cases hh : IsHorizontalLine G
    · obtain ⟨a₂, rfl⟩ := hh; rw [domPhi_eq_of_horizontal hG ⟨a₂, rfl⟩] at hy hz
      refine ⟨z.1, hlt, ?_⟩; rw [domPhi_eq_of_horizontal hG ⟨a₂, rfl⟩]; exact hy
    · have hz1 : z.1 ∈ closure (proj1 G) := (domPhi_subset_closure_proj_prod hG hz).1
      obtain ⟨u, hu, _⟩ : ∃ u ∈ proj1 G, u < y.1 := by
        obtain ⟨u, hu, hdu⟩ := Metric.mem_closure_iff.1 hz1 (y.1 - z.1) (sub_pos.2 hlt)
        rw [Real.dist_eq, abs_sub_lt_iff] at hdu; exact ⟨u, hu, by linarith⟩
      obtain ⟨s, hs⟩ := interior_proj1_nonempty hG hv
      obtain ⟨w₁, hw₁, hw₁_lt⟩ : ∃ w₁ ∈ interior (proj1 G), w₁ < y.1 := by
        rcases lt_or_ge s y.1 with hsy | _
        · exact ⟨s, hs, hsy⟩
        · obtain ⟨_, ⟨v, hv_mem, _⟩⟩ :=
            (mem_interior_iff_of_ordConnected (ordConnected_proj1 hG)).1 hs
          exact ⟨(u + y.1) / 2, (mem_interior_iff_of_ordConnected (ordConnected_proj1 hG)).2
            ⟨⟨u, hu, by linarith⟩, ⟨v, hv_mem, by linarith⟩⟩, by linarith⟩
      refine ⟨w₁, hw₁_lt, ?_⟩
      by_cases hy2 : y.2 ∈ interior (proj2 G)
      · exact interior_subset (interior_proj_prod_subset_interior_domPhi hG ⟨hw₁, hy2⟩)
      · exact horizontal_boundary_mem_domPhi hG hy hy2 ⟨hw₁, rfl⟩

private theorem exists_axis_right_mem_domPhi {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y z : ℝ × ℝ} (hy : y ∈ domPhi G) (hz : z ∈ domPhi G) (hlt : y.1 < z.1) :
    ∃ w₁ : ℝ, y.1 < w₁ ∧ (w₁, y.2) ∈ domPhi G := by
  obtain ⟨w₁, hw₁, hw_mem⟩ := exists_axis_left_mem_domPhi (isMaximalMonotoneSet_negSet hG)
    (mem_domPhi_negSet_iff.2 hy) (mem_domPhi_negSet_iff.2 hz) (by dsimp; linarith)
  exact ⟨-w₁, by dsimp at hw₁; linarith, mem_domPhi_negSet_iff.1 (by simpa using hw_mem)⟩

private theorem exists_x_bracket {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y₀ : ℝ × ℝ} (hy₀ : y₀ ∈ domPhi G) :
    ∃ wL wR : ℝ, wL < y₀.1 ∧ y₀.1 < wR ∧
      ((∃ z ∈ domPhi G, z.1 < y₀.1) → (wL, y₀.2) ∈ domPhi G) ∧
      ((∃ z ∈ domPhi G, y₀.1 < z.1) → (wR, y₀.2) ∈ domPhi G) := by
  obtain ⟨wL, hwL, hL⟩ : ∃ w < y₀.1, (∃ z ∈ domPhi G, z.1 < y₀.1) → (w, y₀.2) ∈ domPhi G := by
    by_cases h : ∃ z ∈ domPhi G, z.1 < y₀.1
    · obtain ⟨z, hz, hlt⟩ := h; obtain ⟨w, hw, hm⟩ := exists_axis_left_mem_domPhi hG hy₀ hz hlt
      exact ⟨w, hw, fun _ ↦ hm⟩
    · exact ⟨y₀.1 - 1, by linarith, fun hex ↦ absurd hex h⟩
  obtain ⟨wR, hwR, hR⟩ :
      ∃ w, y₀.1 < w ∧ ((∃ z ∈ domPhi G, y₀.1 < z.1) → (w, y₀.2) ∈ domPhi G) := by
    by_cases h : ∃ z ∈ domPhi G, y₀.1 < z.1
    · obtain ⟨z, hz, hlt⟩ := h; obtain ⟨w, hw, hm⟩ := exists_axis_right_mem_domPhi hG hy₀ hz hlt
      exact ⟨w, hw, fun _ ↦ hm⟩
    · exact ⟨y₀.1 + 1, by linarith, fun hex ↦ absurd hex h⟩
  exact ⟨wL, wR, hwL, hwR, hL, hR⟩

private theorem convexOn_three_comb_le {s : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} (hu : ConvexOn ℝ s u)
    {y p₁ p₂ : ℝ × ℝ} (hy : y ∈ s) (hp₁ : p₁ ∈ s) (hp₂ : p₂ ∈ s)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht : t₁ + t₂ < 1) :
    u ((1 - t₁ - t₂) • y + t₁ • p₁ + t₂ • p₂) ≤
      (1 - t₁ - t₂) * u y + t₁ * u p₁ + t₂ * u p₂ := by
  set t := t₁ + t₂
  rcases eq_or_lt_of_le (add_nonneg ht₁ ht₂) with ht0 | htpos
  · have h1 : t₁ = 0 := by linarith
    have h2 : t₂ = 0 := by linarith
    simp [h1, h2]
  · set w := (t₁ / t) • p₁ + (t₂ / t) • p₂
    have hsum : t₁ / t + t₂ / t = 1 := by rw [← add_div, div_self htpos.ne']
    have hw_mem : w ∈ s := hu.1 hp₁ hp₂ (div_nonneg ht₁ htpos.le) (div_nonneg ht₂ htpos.le) hsum
    have hw_le : u w ≤ (t₁ / t) * u p₁ + (t₂ / t) * u p₂ :=
      hu.2 hp₁ hp₂ (div_nonneg ht₁ htpos.le) (div_nonneg ht₂ htpos.le) hsum
    have hcomb : (1 - t₁ - t₂) • y + t₁ • p₁ + t₂ • p₂ = (1 - t) • y + t • w := by
      dsimp only [w, t]
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> field_simp [htpos.ne'] <;> ring
    rw [hcomb]
    have hzw := hu.2 hy hw_mem (sub_nonneg.2 ht.le) htpos.le (by ring)
    have hmul : t * u w ≤ t * ((t₁ / t) * u p₁ + (t₂ / t) * u p₂) :=
      mul_le_mul_of_nonneg_left hw_le htpos.le
    have hsimp : t * ((t₁ / t) * u p₁ + (t₂ / t) * u p₂) = t₁ * u p₁ + t₂ * u p₂ := by
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ htpos.ne',
        ← mul_assoc, mul_div_cancel₀ _ htpos.ne']
    simp only [smul_eq_mul] at hzw; linarith

private theorem exists_axis_ratio {wL wR x₀ x δ r : ℝ} (hL : wL < x₀) (hR : x₀ < wR)
    (hδ : 0 < δ) (hδL : δ ≤ x₀ - wL) (hδR : δ ≤ wR - x₀) (hr : |x - x₀| ≤ r) :
    ∃ t p : ℝ, 0 ≤ t ∧ t ≤ r / δ ∧ x = (1 - t) * x₀ + t * p ∧
      (p = x₀ ∨ (p = wL ∧ x < x₀) ∨ (p = wR ∧ x₀ < x)) := by
  rcases lt_trichotomy x x₀ with h1 | heq | h2
  · refine ⟨(x₀ - x) / (x₀ - wL), wL, by positivity, ?_, ?_, Or.inr (Or.inl ⟨rfl, h1⟩)⟩
    · have hnum : x₀ - x ≤ r := by rwa [← abs_of_pos (sub_pos.2 h1), abs_sub_comm]
      exact (div_le_div_of_nonneg_right hnum (by linarith)).trans
        (div_le_div_of_nonneg_left (le_trans (abs_nonneg _) hr) hδ hδL)
    · field_simp [(sub_pos.2 hL).ne']; ring
  · subst heq
    exact ⟨0, x, le_rfl, div_nonneg (le_trans (abs_nonneg _) hr) hδ.le, by ring, Or.inl rfl⟩
  · refine ⟨(x - x₀) / (wR - x₀), wR, by positivity, ?_, ?_, Or.inr (Or.inr ⟨rfl, h2⟩)⟩
    · have hnum : x - x₀ ≤ r := by rwa [← abs_of_pos (sub_pos.2 h2)]
      exact (div_le_div_of_nonneg_right hnum (by linarith)).trans
        (div_le_div_of_nonneg_left (le_trans (abs_nonneg _) hr) hδ hδR)
    · field_simp [(sub_pos.2 hR).ne']; ring

private theorem tendsto_toReal_psiG_within_domPhi {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y : ℕ → ℝ × ℝ} {y₀ : ℝ × ℝ} (hmem : ∀ n, y n ∈ domPhi G) (hy₀ : y₀ ∈ domPhi G)
    (hlim : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun n ↦ (psiG G (y n)).toReal) atTop (𝓝 (psiG G y₀).toReal) := by
  obtain ⟨w₁L, w₁R, hw₁L_lt, hw₁R_gt, hw₁L_mem, hw₁R_mem⟩ := exists_x_bracket hG hy₀
  obtain ⟨w₂B, w₂T, hw₂B_lt, hw₂T_gt, hw₂B_mem', hw₂T_mem'⟩ :=
    exists_x_bracket (isMaximalMonotoneSet_swapSet hG) (mem_domPhi_swapSet_iff.2 hy₀)
  simp only [Prod.fst_swap] at hw₂B_lt hw₂T_gt
  have hw₂B_mem : (∃ z ∈ domPhi G, z.2 < y₀.2) → (y₀.1, w₂B) ∈ domPhi G := fun ⟨z, hz, hlt⟩ ↦
    mem_domPhi_swapSet_iff.1 (by
      simpa [Prod.swap] using hw₂B_mem' ⟨z.swap, mem_domPhi_swapSet_iff.2 hz, hlt⟩)
  have hw₂T_mem : (∃ z ∈ domPhi G, y₀.2 < z.2) → (y₀.1, w₂T) ∈ domPhi G := fun ⟨z, hz, hlt⟩ ↦
    mem_domPhi_swapSet_iff.1 (by
      simpa [Prod.swap] using hw₂T_mem' ⟨z.swap, mem_domPhi_swapSet_iff.2 hz, hlt⟩)
  let u : ℝ × ℝ → ℝ := fun z ↦ (psiG G z).toReal
  let M : ℝ := max (max (u y₀) (max (u (w₁L, y₀.2)) (u (w₁R, y₀.2))))
    (max (u (y₀.1, w₂B)) (u (y₀.1, w₂T)))
  let δ : ℝ := min (min (y₀.1 - w₁L) (w₁R - y₀.1)) (min (y₀.2 - w₂B) (w₂T - y₀.2))
  have hδ : 0 < δ := lt_min (lt_min (sub_pos.2 hw₁L_lt) (sub_pos.2 hw₁R_gt))
    (lt_min (sub_pos.2 hw₂B_lt) (sub_pos.2 hw₂T_gt))
  have huM : u y₀ ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have hconv : ConvexOn ℝ (domPhi G) u := (domPhi_eq_domPsi hG) ▸ convexOn_toReal_psiG hG
  let g : ℝ × ℝ → ℝ := fun z ↦ u y₀ + (2 / δ * ‖z - y₀‖) * (M - u y₀)
  have hupper : ∀ z ∈ domPhi G, ‖z - y₀‖ < δ / 3 → u z ≤ g z := by
    intro z hz hdist
    have hnorm : ‖z - y₀‖ = max |z.1 - y₀.1| |z.2 - y₀.2| := by
      rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, Real.norm_eq_abs]
    obtain ⟨t₁, p₁, ht₁_nn, ht₁_le, hz1_eq, hp₁⟩ := exists_axis_ratio hw₁L_lt hw₁R_gt hδ
      ((min_le_left _ _).trans (min_le_left _ _))
      ((min_le_left _ _).trans (min_le_right _ _)) (hnorm ▸ le_max_left _ _)
    obtain ⟨t₂, p₂, ht₂_nn, ht₂_le, hz2_eq, hp₂⟩ := exists_axis_ratio hw₂B_lt hw₂T_gt hδ
      ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _)) (hnorm ▸ le_max_right _ _)
    have hp₁_mem : (p₁, y₀.2) ∈ domPhi G ∧ u (p₁, y₀.2) ≤ M := by
      rcases hp₁ with rfl | ⟨rfl, h1⟩ | ⟨rfl, h2⟩
      · exact ⟨hy₀, huM⟩
      · exact ⟨hw₁L_mem ⟨z, hz, h1⟩,
          (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
      · exact ⟨hw₁R_mem ⟨z, hz, h2⟩,
          (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
    have hp₂_mem : (y₀.1, p₂) ∈ domPhi G ∧ u (y₀.1, p₂) ≤ M := by
      rcases hp₂ with rfl | ⟨rfl, h1⟩ | ⟨rfl, h2⟩
      · exact ⟨hy₀, huM⟩
      · exact ⟨hw₂B_mem ⟨z, hz, h1⟩, (le_max_left _ _).trans (le_max_right _ _)⟩
      · exact ⟨hw₂T_mem ⟨z, hz, h2⟩, (le_max_right _ _).trans (le_max_right _ _)⟩
    have ht_lt : t₁ + t₂ < 1 := by
      have : ‖z - y₀‖ / δ < 1 / 3 := by rw [div_lt_iff₀ hδ]; linarith
      linarith
    have hcomb : z = (1 - t₁ - t₂) • y₀ + t₁ • (p₁, y₀.2) + t₂ • (y₀.1, p₂) := by
      ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] <;> linarith
    have hcle := hcomb ▸ convexOn_three_comb_le hconv hy₀ hp₁_mem.1 hp₂_mem.1 ht₁_nn ht₂_nn ht_lt
    have hrhs : (1 - t₁ - t₂) * u y₀ + t₁ * u (p₁, y₀.2) + t₂ * u (y₀.1, p₂) ≤
        u y₀ + (t₁ + t₂) * (M - u y₀) := by nlinarith [hp₁_mem.2, hp₂_mem.2]
    have hbd : t₁ + t₂ ≤ 2 / δ * ‖z - y₀‖ := by
      calc t₁ + t₂ ≤ ‖z - y₀‖ / δ + ‖z - y₀‖ / δ := add_le_add ht₁_le ht₂_le
        _ = 2 / δ * ‖z - y₀‖ := by ring
    dsimp only [g]; linarith [mul_le_mul_of_nonneg_right hbd (sub_nonneg.2 huM)]
  rw [tendsto_order]; refine ⟨fun r hr ↦ ?_, fun b hb ↦ ?_⟩
  · have hy₀_psi : y₀ ∈ domPsi G := (domPhi_eq_domPsi hG) ▸ hy₀
    have hlt_e : (r : EReal) < psiG G y₀ := by
      rwa [← EReal.coe_toReal (lt_top_iff_ne_top.1 (mem_domPsi_iff.1 hy₀_psi))
        (psiG_ne_bot hG.nonempty y₀), EReal.coe_lt_coe_iff]
    filter_upwards [hlim.eventually
      (((lowerSemicontinuous_psiG G).isOpen_preimage _).mem_nhds hlt_e)] with n hn
    have hn' : (r : EReal) < psiG G (y n) := hn
    have hn_psi : y n ∈ domPsi G := (domPhi_eq_domPsi hG) ▸ hmem n
    rwa [← EReal.coe_toReal (lt_top_iff_ne_top.1 (mem_domPsi_iff.1 hn_psi))
      (psiG_ne_bot hG.nonempty _), EReal.coe_lt_coe_iff] at hn'
  · have hg_cont : Continuous g := by dsimp only [g]; fun_prop
    have hg0 : g y₀ < b := by dsimp only [g]; simpa using hb
    have hball : ∀ᶠ n in atTop, ‖y n - y₀‖ < δ / 3 := by
      filter_upwards [hlim.eventually (Metric.ball_mem_nhds y₀ (by positivity : 0 < δ / 3))]
        with n hn
      simpa [Metric.mem_ball, dist_eq_norm] using hn
    filter_upwards [hball,
      hlim.eventually ((isOpen_lt hg_cont continuous_const).mem_nhds hg0)] with n hn1 hn2
    exact lt_of_le_of_lt (hupper (y n) (hmem n) hn1) hn2

theorem tendsto_psiG_of_mem_domPsi {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y : ℕ → ℝ × ℝ} {y₀ : ℝ × ℝ} (hmem : ∀ n, y n ∈ domPsi G)
    (hlim : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun n ↦ psiG G (y n)) atTop (𝓝 (psiG G y₀)) := by
  by_cases hy₀ : y₀ ∈ domPsi G
  · have ht := tendsto_toReal_psiG_within_domPhi hG (fun n ↦ (domPhi_eq_domPsi hG) ▸ hmem n)
      ((domPhi_eq_domPsi hG) ▸ hy₀) hlim
    have hcoe : (fun n ↦ psiG G (y n)) = fun n ↦ ((psiG G (y n)).toReal : EReal) :=
      funext fun n ↦ (EReal.coe_toReal (lt_top_iff_ne_top.1 (mem_domPsi_iff.1 (hmem n)))
        (psiG_ne_bot hG.nonempty _)).symm
    rw [hcoe, ← EReal.coe_toReal (lt_top_iff_ne_top.1 (mem_domPsi_iff.1 hy₀))
      (psiG_ne_bot hG.nonempty y₀)]
    exact EReal.tendsto_coe.2 ht
  · have htop : psiG G y₀ = ⊤ := by
      by_contra hntop; exact hy₀ (mem_domPsi_iff.2 (lt_top_iff_ne_top.2 hntop))
    rw [htop, EReal.tendsto_nhds_top_iff_real]
    exact fun r ↦ hlim.eventually
      (((lowerSemicontinuous_psiG G).isOpen_preimage (r : EReal)).mem_nhds
        (by change (r : EReal) < psiG G y₀; rw [htop]; exact EReal.coe_lt_top r))

theorem tendsto_phiG_of_mem_domPhi {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y : ℕ → ℝ × ℝ} {y₀ : ℝ × ℝ} (hmem : ∀ n, y n ∈ domPhi G)
    (hlim : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun n ↦ phiG G (y n)) atTop (𝓝 (phiG G y₀)) := by
  have hmem_psi : ∀ n, y n ∈ domPsi G := fun n ↦ (domPhi_eq_domPsi hG) ▸ hmem n
  have hpsi := tendsto_psiG_of_mem_domPsi hG hmem_psi hlim
  have hprod : Tendsto (fun n ↦ (y n).1 * (y n).2) atTop (𝓝 (y₀.1 * y₀.2)) :=
    (continuous_fst.mul continuous_snd).continuousAt.tendsto.comp hlim
  by_cases hy₀ : y₀ ∈ domPhi G
  · have ht_phi : Tendsto (fun n ↦ (phiG G (y n)).toReal) atTop (𝓝 (phiG G y₀).toReal) := by
      rw [show (fun n ↦ (phiG G (y n)).toReal) = fun n ↦ (y n).1 * (y n).2 - (psiG G (y n)).toReal
          from funext fun n ↦ toReal_phiG_eq_sub_toReal_psiG hG (hmem n),
        toReal_phiG_eq_sub_toReal_psiG hG hy₀]
      exact hprod.sub (tendsto_toReal_psiG_within_domPhi hG hmem hy₀ hlim)
    rw [show (fun n ↦ phiG G (y n)) = fun n ↦ ((phiG G (y n)).toReal : EReal) from funext fun n ↦
        (EReal.coe_toReal (phiG_ne_top hG.nonempty _)
          (ne_of_gt (mem_domPhi_iff.1 (hmem n)))).symm,
      ← EReal.coe_toReal (phiG_ne_top hG.nonempty y₀) (ne_of_gt (mem_domPhi_iff.1 hy₀))]
    exact EReal.tendsto_coe.2 ht_phi
  · have hbot : phiG G y₀ = ⊥ := by
      by_contra hnbot; exact hy₀ (mem_domPhi_iff.2 (bot_lt_iff_ne_bot.2 hnbot))
    have htop : psiG G y₀ = ⊤ := by
      by_contra hntop
      exact hy₀ ((domPhi_eq_domPsi hG).symm ▸ (mem_domPsi_iff.2 (lt_top_iff_ne_top.2 hntop)))
    rw [htop, EReal.tendsto_nhds_top_iff_real] at hpsi
    rw [hbot, EReal.tendsto_nhds_bot_iff_real]; intro r
    filter_upwards [hprod.eventually (Iio_mem_nhds (by linarith : y₀.1 * y₀.2 < y₀.1 * y₀.2 + 1)),
      hpsi (y₀.1 * y₀.2 + 1 - r)] with n hn1 hn2
    have hcoe_phi : phiG G (y n) = ((phiG G (y n)).toReal : EReal) := (EReal.coe_toReal
      (phiG_ne_top hG.nonempty _) (ne_of_gt (mem_domPhi_iff.1 (hmem n)))).symm
    have hcoe_psi : psiG G (y n) = ((psiG G (y n)).toReal : EReal) := (EReal.coe_toReal
      (lt_top_iff_ne_top.1 (mem_domPsi_iff.1 (hmem_psi n))) (psiG_ne_bot hG.nonempty _)).symm
    rw [hcoe_psi, EReal.coe_lt_coe_iff] at hn2
    rw [hcoe_phi, EReal.coe_lt_coe_iff, toReal_phiG_eq_sub_toReal_psiG hG (hmem n)]; linarith

/-- **Lemma 18 (`\label{lem:18}`)**: relative continuity of $\psi_G$ and $\phi_G$ on their full
domains $\mathrm{dom}\,\psi_G = \mathrm{dom}\,\phi_G$. -/
theorem lemma_18 {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y : ℕ → ℝ × ℝ} {y₀ : ℝ × ℝ} (hmem : ∀ n, y n ∈ domPhi G)
    (hlim : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun n ↦ psiG G (y n)) atTop (𝓝 (psiG G y₀)) ∧
      Tendsto (fun n ↦ phiG G (y n)) atTop (𝓝 (phiG G y₀)) :=
  ⟨tendsto_psiG_of_mem_domPsi hG (fun n ↦ (domPhi_eq_domPsi hG) ▸ hmem n) hlim,
    tendsto_phiG_of_mem_domPhi hG hmem hlim⟩

private theorem continuousOn_of_seq {α β : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] [TopologicalSpace β] {f : α → β} {s : Set α}
    (hseq : ∀ {y : ℕ → α} {y₀ : α}, y₀ ∈ s → (∀ n, y n ∈ s) → Tendsto y atTop (𝓝 y₀) →
      Tendsto (fun n ↦ f (y n)) atTop (𝓝 (f y₀))) :
    ContinuousOn f s := by
  intro y₀ hy₀; rw [ContinuousWithinAt, Filter.tendsto_iff_seq_tendsto]; intro y hy
  have hy_lim : Tendsto y atTop (𝓝 y₀) := (tendsto_nhdsWithin_iff.1 hy).1
  have hy_mem : ∀ᶠ n in atTop, y n ∈ s := (tendsto_nhdsWithin_iff.1 hy).2
  classical
  let y' : ℕ → α := fun n ↦ if y n ∈ s then y n else y₀
  have hy'_mem : ∀ n, y' n ∈ s := fun n ↦ by dsimp [y']; split_ifs <;> [assumption; exact hy₀]
  have hy'_eq : y' =ᶠ[atTop] y := hy_mem.mono fun n hn ↦ by dsimp [y']; split_ifs; rfl
  exact (hseq hy₀ hy'_mem (hy_lim.congr' hy'_eq.symm)).congr'
    (hy'_eq.mono fun n hn ↦ congrArg f hn)

theorem continuousOn_phiG_domPhi {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    ContinuousOn (phiG G) (domPhi G) :=
  continuousOn_of_seq fun _ hm hl ↦ tendsto_phiG_of_mem_domPhi hG hm hl

theorem continuousOn_psiG_domPsi {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    ContinuousOn (psiG G) (domPsi G) :=
  continuousOn_of_seq fun _ hm hl ↦ tendsto_psiG_of_mem_domPsi hG hm hl

theorem continuousOn_toReal_psiG_domPhi {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    ContinuousOn (fun y ↦ (psiG G y).toReal) (domPhi G) :=
  continuousOn_of_seq fun hy₀ hm hl ↦ tendsto_toReal_psiG_within_domPhi hG hm hy₀ hl

theorem continuousOn_toReal_phiG_domPhi {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    ContinuousOn (fun y ↦ (phiG G y).toReal) (domPhi G) :=
  ((continuous_fst.mul continuous_snd).continuousOn.sub
    (continuousOn_toReal_psiG_domPhi hG)).congr fun _ hy ↦ toReal_phiG_eq_sub_toReal_psiG hG hy

/-! ### 4. Vertical/Horizontal Slices, Above/Below Trichotomy, and Lemma 19 -/

private theorem mem_EVert_swapSet_iff {G : Set (ℝ × ℝ)} {t : ℝ} {x : ℝ × ℝ} :
    x.swap ∈ EVert (swapSet G) t ↔ x ∈ EHoriz G t := by
  simp only [mem_EVert_iff, mem_EHoriz_iff, mem_swapSet_iff, Prod.swap_swap, Prod.fst_swap]

private theorem cost_lt_zero_of_mem_ArgG {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y x : ℝ × ℝ} (hy : y ∉ G) (hx : x ∈ ArgG G y) : cost x y < 0 := by
  have hlt := (phiG_lt_zero_iff hG).2 hy
  rwa [(mem_ArgG_iff.1 hx).2, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlt

theorem countable_TVert {G : Set (ℝ × ℝ)} (hG : IsMonotoneSet G) : (TVert G).Countable := by
  have hex : ∀ t ∈ TVert G, ∃ q : ℚ, ∃ a b : ℝ,
      (t, a) ∈ G ∧ (t, b) ∈ G ∧ a < (q : ℝ) ∧ (q : ℝ) < b := by
    intro t ht; obtain ⟨⟨x₁, x₂⟩, hx, ⟨y₁, y₂⟩, hy, hxy⟩ := mem_TVert_iff.1 ht
    rcases mem_EVert_iff.1 hx with ⟨hxG, h1⟩; subst h1
    rcases mem_EVert_iff.1 hy with ⟨hyG, h2⟩; subst h2
    rcases lt_or_gt_of_ne (fun (h : x₂ = y₂) ↦ hxy (by rw [h])) with hlt | hlt <;>
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    · exact ⟨q, x₂, y₂, hxG, hyG, hq1, hq2⟩
    · exact ⟨q, y₂, x₂, hyG, hxG, hq1, hq2⟩
  choose f hf using fun t : TVert G ↦ hex t.1 t.2
  have hinj : Function.Injective f := by
    intro ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ heq; by_contra hne
    have hne' : t₁ ≠ t₂ := fun h ↦ hne (Subtype.ext h)
    obtain ⟨a₁, b₁, ha₁, hb₁, ha₁q, hqb₁⟩ := hf ⟨t₁, ht₁⟩
    obtain ⟨a₂, b₂, ha₂, hb₂, ha₂q, hqb₂⟩ := hf ⟨t₂, ht₂⟩
    rw [heq] at ha₁q hqb₁
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · have hc := mono_cost hG hb₁ ha₂; rw [cost_apply] at hc; nlinarith
    · have hc := mono_cost hG hb₂ ha₁; rw [cost_apply] at hc; nlinarith
  exact (hinj.countable).to_set

theorem countable_THoriz {G : Set (ℝ × ℝ)} (hG : IsMonotoneSet G) : (THoriz G).Countable := by
  have hmono : IsMonotoneSet (swapSet G) := (isMonotoneSet_def _).2 fun r hr s hs ↦ by
    rw [← cost_swap]; exact mono_cost hG (mem_swapSet_iff.1 hr) (mem_swapSet_iff.1 hs)
  have heq : THoriz G = TVert (swapSet G) := by
    ext t; simp only [mem_THoriz_iff, mem_TVert_iff]
    refine ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨x.swap, mem_EVert_swapSet_iff.2 hx, y.swap,
        mem_EVert_swapSet_iff.2 hy, fun h ↦ hxy (Prod.swap_injective h)⟩,
      fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨x.swap, mem_EVert_swapSet_iff.1 (by simpa using hx), y.swap,
        mem_EVert_swapSet_iff.1 (by simpa using hy), fun h ↦ hxy (Prod.swap_injective h)⟩⟩
  rw [heq]; exact countable_TVert hmono

/-- Point $y \in \mathbb{R}^2$ lies strictly above the maximal monotone set $G$. -/
def IsAbove (G : Set (ℝ × ℝ)) (y : ℝ × ℝ) : Prop := y.1 < mintyLeft G (y.1 + y.2)

/-- Point $y \in \mathbb{R}^2$ lies strictly below the maximal monotone set $G$. -/
def IsBelow (G : Set (ℝ × ℝ)) (y : ℝ × ℝ) : Prop := mintyLeft G (y.1 + y.2) < y.1

theorem isAbove_def (G : Set (ℝ × ℝ)) (y : ℝ × ℝ) :
    IsAbove G y ↔ y.1 < mintyLeft G (y.1 + y.2) := Iff.rfl

theorem isBelow_def (G : Set (ℝ × ℝ)) (y : ℝ × ℝ) :
    IsBelow G y ↔ mintyLeft G (y.1 + y.2) < y.1 := Iff.rfl

theorem isAbove_or_isBelow_or_mem {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) (y : ℝ × ℝ) :
    IsAbove G y ∨ IsBelow G y ∨ y ∈ G := by
  rcases lt_trichotomy y.1 (mintyLeft G (y.1 + y.2)) with hlt | heq | hgt
  · exact Or.inl hlt
  · refine Or.inr (Or.inr (hG.mem_iff_minty.2 (Prod.ext heq ?_)))
    rw [mintyRight_def, ← heq]; ring
  · exact Or.inr (Or.inl hgt)

theorem isAbove_or_isBelow_of_not_mem {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y : ℝ × ℝ} (hy : y ∉ G) : IsAbove G y ∨ IsBelow G y :=
  (isAbove_or_isBelow_or_mem hG y).imp_right fun h ↦ h.resolve_right hy

theorem IsAbove.not_mem {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {y : ℝ × ℝ}
    (hy : IsAbove G y) : y ∉ G := fun hm ↦ by
  have heq := congrArg Prod.fst (hG.mem_iff_minty.1 hm); rw [isAbove_def] at hy; linarith

theorem IsBelow.not_mem {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {y : ℝ × ℝ}
    (hy : IsBelow G y) : y ∉ G := fun hm ↦ by
  have heq := congrArg Prod.fst (hG.mem_iff_minty.1 hm); rw [isBelow_def] at hy; linarith

theorem IsAbove.not_isBelow {G : Set (ℝ × ℝ)} {y : ℝ × ℝ} (hy : IsAbove G y) : ¬ IsBelow G y := by
  rw [isAbove_def] at hy; rw [isBelow_def]; linarith

theorem IsAbove.lt_of_cost_neg {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {y z : ℝ × ℝ}
    (hy : IsAbove G y) (hz : z ∈ G) (hcost : cost z y < 0) : y.1 < z.1 ∧ z.2 < y.2 := by
  rw [cost_apply] at hcost; rw [isAbove_def] at hy
  let m := (mintyLeft G (y.1 + y.2), mintyRight G (y.1 + y.2))
  have hm2 : m.2 < y.2 := by change mintyRight G (y.1 + y.2) < y.2; rw [mintyRight_def]; linarith
  have hmono := mono_cost (maxMono_isMono hG) hz (hG.minty_mem (y.1 + y.2))
  rw [cost_apply] at hmono
  rcases mul_neg_iff.1 hcost with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨by linarith, by linarith⟩
  · exfalso
    linarith [mul_neg_of_neg_of_pos (by linarith : z.1 - m.1 < 0) (by linarith : 0 < z.2 - m.2)]

theorem IsBelow.lt_of_cost_neg {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {y z : ℝ × ℝ}
    (hy : IsBelow G y) (hz : z ∈ G) (hcost : cost z y < 0) : z.1 < y.1 ∧ y.2 < z.2 := by
  rw [cost_apply] at hcost; rw [isBelow_def] at hy
  let m := (mintyLeft G (y.1 + y.2), mintyRight G (y.1 + y.2))
  have hm2 : y.2 < m.2 := by change y.2 < mintyRight G (y.1 + y.2); rw [mintyRight_def]; linarith
  have hmono := mono_cost (maxMono_isMono hG) hz (hG.minty_mem (y.1 + y.2))
  rw [cost_apply] at hmono
  rcases mul_neg_iff.1 hcost with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exfalso
    linarith [mul_neg_of_pos_of_neg (by linarith : 0 < z.1 - m.1) (by linarith : z.2 - m.2 < 0)]
  · exact ⟨by linarith, by linarith⟩

theorem isAbove_iff_exists {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {y : ℝ × ℝ} :
    IsAbove G y ↔ ∃ z ∈ G, y.1 < z.1 ∧ z.2 < y.2 := by
  refine ⟨fun hy ↦ ⟨(mintyLeft G (y.1 + y.2), mintyRight G (y.1 + y.2)), hG.minty_mem _, hy, by
      rw [mintyRight_def]; linarith [show y.1 < mintyLeft G (y.1 + y.2) from hy]⟩, ?_⟩
  rintro ⟨z, hz, h1, h2⟩
  have hcost : cost z y < 0 := by
    rw [cost_apply]; exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  rcases isAbove_or_isBelow_or_mem hG y with ha | hb | hm
  · exact ha
  · exfalso; linarith [(hb.lt_of_cost_neg hG hz hcost).1]
  · exfalso; linarith [mono_cost (maxMono_isMono hG) hz hm]

theorem isBelow_iff_exists {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {y : ℝ × ℝ} :
    IsBelow G y ↔ ∃ z ∈ G, z.1 < y.1 ∧ y.2 < z.2 := by
  refine ⟨fun hy ↦ ⟨(mintyLeft G (y.1 + y.2), mintyRight G (y.1 + y.2)), hG.minty_mem _, hy, by
      rw [mintyRight_def]; linarith [show mintyLeft G (y.1 + y.2) < y.1 from hy]⟩, ?_⟩
  rintro ⟨z, hz, h1, h2⟩
  have hcost : cost z y < 0 := by
    rw [cost_apply]; exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  rcases isAbove_or_isBelow_or_mem hG y with ha | hb | hm
  · exfalso; linarith [(ha.lt_of_cost_neg hG hz hcost).1]
  · exact hb
  · exfalso; linarith [mono_cost (maxMono_isMono hG) hz hm]

/-- Euclidean inner product $u_1 v_1 + u_2 v_2$ on $\mathbb{R}^2$. -/
def euclidInner (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

theorem euclidInner_def (u v : ℝ × ℝ) : euclidInner u v = u.1 * v.1 + u.2 * v.2 := (rfl)

@[simp] theorem euclidInner_apply (u v : ℝ × ℝ) :
    euclidInner u v = u.1 * v.1 + u.2 * v.2 := (rfl)

theorem isClosed_EVert {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) (t : ℝ) :
    IsClosed (EVert G t) := by
  rw [show EVert G t = G ∩ {x : ℝ × ℝ | x.1 = t} from by ext x; simp [mem_EVert_iff]]
  exact hG.isClosed.inter (isClosed_eq continuous_fst continuous_const)

theorem isClosed_EHoriz {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) (t : ℝ) :
    IsClosed (EHoriz G t) := by
  rw [show EHoriz G t = G ∩ {x : ℝ × ℝ | x.2 = t} from by ext x; simp [mem_EHoriz_iff]]
  exact hG.isClosed.inter (isClosed_eq continuous_snd continuous_const)

private theorem ordConnected_EVert_snd {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) (t : ℝ) :
    ({x₂ : ℝ | (t, x₂) ∈ G}).OrdConnected := by
  refine ⟨fun a ha b hb c hc ↦ ?_⟩
  refine ((isMaximalMonotoneSet_iff_pointwise G).1 hG).2 (t, c) fun r hr ↦ ?_
  rw [cost_apply]
  rcases lt_trichotomy r.1 t with hrt | rfl | htr
  · have har := mono_cost (maxMono_isMono hG) ha hr; rw [cost_apply] at har; dsimp only at har
    have hra : r.2 ≤ a := by nlinarith
    nlinarith [hc.1]
  · simp
  · have hbr := mono_cost (maxMono_isMono hG) hb hr; rw [cost_apply] at hbr; dsimp only at hbr
    have hbr' : b ≤ r.2 := by nlinarith
    nlinarith [hc.2]

private theorem ordConnected_EHoriz_fst {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) (t : ℝ) :
    ({x₁ : ℝ | (x₁, t) ∈ G}).OrdConnected := by
  have heq : {x₁ : ℝ | (x₁, t) ∈ G} = {x₁ : ℝ | (t, x₁) ∈ swapSet G} := by
    ext x₁; simp [mem_swapSet_iff]
  rw [heq]; exact ordConnected_EVert_snd (isMaximalMonotoneSet_swapSet hG) t

theorem intrinsicInterior_EVert {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {t : ℝ}
    (ht : t ∈ TVert G) :
    intrinsicInterior ℝ (EVert G t) = ({t} : Set ℝ) ×ˢ interior {x₂ : ℝ | (t, x₂) ∈ G} := by
  have heq : EVert G t = ({t} : Set ℝ) ×ˢ {x₂ : ℝ | (t, x₂) ∈ G} := by
    ext ⟨u, v⟩; simp only [mem_EVert_iff, mem_prod, mem_singleton_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hg, hu⟩ ↦ ⟨hu, hu ▸ hg⟩, fun ⟨hu, hg⟩ ↦ ⟨hu.symm ▸ hg, hu⟩⟩
  have hnt : ({x₂ : ℝ | (t, x₂) ∈ G}).Nontrivial := by
    obtain ⟨⟨x₁, x₂⟩, hx, ⟨y₁, y₂⟩, hy, hxy⟩ := mem_TVert_iff.1 ht
    rcases mem_EVert_iff.1 hx with ⟨hxG, h1⟩; subst h1
    rcases mem_EVert_iff.1 hy with ⟨hyG, h2⟩; subst h2
    exact ⟨x₂, hxG, y₂, hyG, fun h ↦ hxy (by rw [h])⟩
  rw [heq, intrinsicInterior_prod_eq, intrinsicInterior_singleton,
    intrinsicInterior_eq_interior_of_interior_nonempty
      (interior_nonempty_of_ordConnected_nontrivial (ordConnected_EVert_snd hG t) hnt)]

theorem intrinsicInterior_EHoriz {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {t : ℝ}
    (ht : t ∈ THoriz G) :
    intrinsicInterior ℝ (EHoriz G t) = interior {x₁ : ℝ | (x₁, t) ∈ G} ×ˢ ({t} : Set ℝ) := by
  have heq : EHoriz G t = {x₁ : ℝ | (x₁, t) ∈ G} ×ˢ ({t} : Set ℝ) := by
    ext ⟨u, v⟩; simp only [mem_EHoriz_iff, mem_prod, mem_singleton_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hg, hv⟩ ↦ ⟨hv ▸ hg, hv⟩, fun ⟨hg, hv⟩ ↦ ⟨hv.symm ▸ hg, hv⟩⟩
  have hnt : ({x₁ : ℝ | (x₁, t) ∈ G}).Nontrivial := by
    obtain ⟨⟨x₁, x₂⟩, hx, ⟨y₁, y₂⟩, hy, hxy⟩ := mem_THoriz_iff.1 ht
    rcases mem_EHoriz_iff.1 hx with ⟨hxG, h1⟩; subst h1
    rcases mem_EHoriz_iff.1 hy with ⟨hyG, h2⟩; subst h2
    exact ⟨x₁, hxG, y₁, hyG, fun h ↦ hxy (by rw [h])⟩
  rw [heq, intrinsicInterior_prod_eq, intrinsicInterior_singleton,
    intrinsicInterior_eq_interior_of_interior_nonempty
      (interior_nonempty_of_ordConnected_nontrivial (ordConnected_EHoriz_fst hG t) hnt)]

theorem lemma_19_vert {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {t : ℝ} (ht : t ∈ TVert G)
    {y x : ℝ × ℝ} (hy : y ∈ domArg G \ G) (hx : x ∈ EVert G t ∩ ArgG G y) :
    x ∈ relBoundary (EVert G t) ∧
      ∀ z ∈ intrinsicInterior ℝ (EVert G t), 0 < euclidInner (z - x) (y - x) := by
  rcases hx with ⟨hxE, hxA⟩; rcases mem_EVert_iff.1 hxE with ⟨hxG, hx1⟩
  rcases mem_ArgG_iff.1 hxA with ⟨_, hphi⟩
  have hcost_neg : cost x y < 0 := cost_lt_zero_of_mem_ArgG hG hy.2 hxA
  have hcost_min : ∀ z ∈ EVert G t, cost x y ≤ cost z y := fun z hz ↦ by
    have hc := phiG_le_cost (y := y) (mem_EVert_iff.1 hz).1
    rwa [hphi, EReal.coe_le_coe_iff] at hc
  have hdiff : ∀ z ∈ EVert G t, cost z y - cost x y = (t - y.1) * (z.2 - x.2) := fun z hz ↦ by
    simp only [cost_apply, (mem_EVert_iff.1 hz).2, hx1]; ring
  have hx_bound : (∀ z ∈ EVert G t, x.2 ≤ z.2) ∧ x.2 < y.2 ∨
      (∀ z ∈ EVert G t, z.2 ≤ x.2) ∧ y.2 < x.2 := by
    rcases isAbove_or_isBelow_or_mem hG y with ha | hb | hm
    · obtain ⟨h1, h2⟩ := ha.lt_of_cost_neg hG hxG hcost_neg
      refine Or.inl ⟨fun z hz ↦ ?_, h2⟩
      have := hcost_min z hz; have := hdiff z hz; have hty : 0 < t - y.1 := by linarith
      nlinarith
    · obtain ⟨h1, h2⟩ := hb.lt_of_cost_neg hG hxG hcost_neg
      refine Or.inr ⟨fun z hz ↦ ?_, h2⟩
      have := hcost_min z hz; have := hdiff z hz; have hty : t - y.1 < 0 := by linarith
      nlinarith
    · exact absurd hm hy.2
  have hint_eq := intrinsicInterior_EVert hG ht
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [mem_relBoundary_iff, (isClosed_EVert hG t).closure_eq, hint_eq]
    refine ⟨hxE, ?_⟩; rintro ⟨_, hx2⟩
    obtain ⟨⟨u, hu, hux⟩, ⟨v, hv, hxv⟩⟩ :=
      (mem_interior_iff_of_ordConnected (ordConnected_EVert_snd hG t)).1 hx2
    rcases hx_bound with ⟨hle, _⟩ | ⟨hle, _⟩
    · exact absurd (hle (t, u) (mem_EVert_iff.2 ⟨hu, rfl⟩)) (not_le_of_gt hux)
    · exact absurd (hle (t, v) (mem_EVert_iff.2 ⟨hv, rfl⟩)) (not_le_of_gt hxv)
  · rw [hint_eq] at hz; rcases hz with ⟨hz1, hz2⟩; rw [mem_singleton_iff] at hz1
    obtain ⟨⟨u, hu, huz⟩, ⟨v, hv, hzv⟩⟩ :=
      (mem_interior_iff_of_ordConnected (ordConnected_EVert_snd hG t)).1 hz2
    simp only [euclidInner_apply, Prod.fst_sub, Prod.snd_sub, hz1, hx1, sub_self, zero_mul,
      zero_add]
    rcases hx_bound with ⟨hle, hxy⟩ | ⟨hle, hyx⟩
    · exact mul_pos (sub_pos.2 (lt_of_le_of_lt
        (hle (t, u) (mem_EVert_iff.2 ⟨hu, rfl⟩)) huz)) (sub_pos.2 hxy)
    · exact mul_pos_of_neg_of_neg (sub_neg.2 (lt_of_lt_of_le hzv
        (hle (t, v) (mem_EVert_iff.2 ⟨hv, rfl⟩)))) (sub_neg.2 hyx)

theorem lemma_19_horiz {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) {t : ℝ} (ht : t ∈ THoriz G)
    {y x : ℝ × ℝ} (hy : y ∈ domArg G \ G) (hx : x ∈ EHoriz G t ∩ ArgG G y) :
    x ∈ relBoundary (EHoriz G t) ∧
      ∀ z ∈ intrinsicInterior ℝ (EHoriz G t), 0 < euclidInner (z - x) (y - x) := by
  have ht' : t ∈ TVert (swapSet G) := by
    obtain ⟨a, ha, b, hb, hab⟩ := mem_THoriz_iff.1 ht
    exact mem_TVert_iff.2 ⟨a.swap, mem_EVert_swapSet_iff.2 ha, b.swap, mem_EVert_swapSet_iff.2 hb,
      fun h ↦ hab (Prod.swap_injective h)⟩
  have hy' : y.swap ∈ domArg (swapSet G) \ swapSet G :=
    ⟨mem_domArg_iff.2 (let ⟨w, hw⟩ := mem_domArg_iff.1 hy.1; ⟨w.swap, mem_ArgG_swapSet_iff.2 hw⟩),
      fun hm ↦ hy.2 (by simpa using mem_swapSet_iff.1 hm)⟩
  obtain ⟨hbd, hpos⟩ := lemma_19_vert (isMaximalMonotoneSet_swapSet hG) ht' hy'
    ⟨mem_EVert_swapSet_iff.2 hx.1, mem_ArgG_swapSet_iff.2 hx.2⟩
  have hint_vert := intrinsicInterior_EVert (isMaximalMonotoneSet_swapSet hG) ht'
  have hint_horiz := intrinsicInterior_EHoriz hG ht
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [mem_relBoundary_iff, (isClosed_EHoriz hG t).closure_eq, hint_horiz]
    rw [mem_relBoundary_iff, (isClosed_EVert (isMaximalMonotoneSet_swapSet hG) t).closure_eq,
      hint_vert] at hbd
    exact ⟨hx.1, fun hz_int ↦ hbd.2 ⟨mem_singleton_iff.2 (mem_singleton_iff.1 hz_int.2),
      by simpa [mem_swapSet_iff] using hz_int.1⟩⟩
  · have hz' : z.swap ∈ intrinsicInterior ℝ (EVert (swapSet G) t) := by
      rw [hint_horiz] at hz; rw [hint_vert]
      exact ⟨mem_singleton_iff.2 (mem_singleton_iff.1 hz.2),
        by simpa [mem_swapSet_iff] using hz.1⟩
    simpa [euclidInner_apply, Prod.fst_sub, Prod.snd_sub, add_comm] using hpos z.swap hz'

/-- **Lemma 19 (`\label{lem:19}`)**: for $y \in \mathrm{dom}\,\mathrm{Arg}_G \setminus G$,
$\mathrm{Arg}_G(y)$ intersects any nontrivial vertical or horizontal slice of $G$ only on its
relative boundary, and points strictly toward $y$ relative to its relative interior. -/
theorem lemma_19 {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G) :
    (∀ t ∈ TVert G, ∀ y ∈ domArg G \ G, ∀ x ∈ EVert G t ∩ ArgG G y,
      x ∈ relBoundary (EVert G t) ∧
        ∀ z ∈ intrinsicInterior ℝ (EVert G t), 0 < euclidInner (z - x) (y - x)) ∧
    (∀ t ∈ THoriz G, ∀ y ∈ domArg G \ G, ∀ x ∈ EHoriz G t ∩ ArgG G y,
      x ∈ relBoundary (EHoriz G t) ∧
        ∀ z ∈ intrinsicInterior ℝ (EHoriz G t), 0 < euclidInner (z - x) (y - x)) :=
  ⟨fun _ ht _ hy _ hx ↦ lemma_19_vert hG ht hy hx,
    fun _ ht _ hy _ hx ↦ lemma_19_horiz hG ht hy hx⟩

/-! ### 5. Line-Segment Containment and Lemma 20 -/

private theorem lemma_20_cross_le {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y0 y1 x : ℝ × ℝ} (hy0 : y0 ∈ domArg G \ G) (hy1 : y1 ∈ domArg G \ G)
    (ha : IsAbove G y0) (hb : IsBelow G y1) (hx : x ∈ ArgG G y0 ∩ ArgG G y1) :
    (y0.2 - x.2) * (y1.1 - x.1) ≤ (x.2 - y1.2) * (x.1 - y0.1) := by
  rcases hx with ⟨hx0, hx1⟩; rcases mem_ArgG_iff.1 hx0 with ⟨hxG, hphi0⟩
  rcases mem_ArgG_iff.1 hx1 with ⟨_, hphi1⟩
  obtain ⟨h01, h02⟩ := ha.lt_of_cost_neg hG hxG (cost_lt_zero_of_mem_ArgG hG hy0.2 hx0)
  obtain ⟨h11, h12⟩ := hb.lt_of_cost_neg hG hxG (cost_lt_zero_of_mem_ArgG hG hy1.2 hx1)
  have hmin0 : ∀ z ∈ G, cost x y0 ≤ cost z y0 := fun z hz ↦ by
    have := phiG_le_cost (y := y0) hz; rwa [hphi0, EReal.coe_le_coe_iff] at this
  have hmin1 : ∀ z ∈ G, cost x y1 ≤ cost z y1 := fun z hz ↦ by
    have := phiG_le_cost (y := y1) hz; rwa [hphi1, EReal.coe_le_coe_iff] at this
  have hmx := hG.mem_iff_minty.1 hxG
  have hm1 : mintyLeft G (x.1 + x.2) = x.1 := (congrArg Prod.fst hmx).symm
  have hm2 : mintyRight G (x.1 + x.2) = x.2 := (congrArg Prod.snd hmx).symm
  set s₀ := x.1 + x.2; by_contra hgt; push Not at hgt
  set d := (y0.2 - x.2) * (y1.1 - x.1) - (x.2 - y1.2) * (x.1 - y0.1)
  set h := d / (2 * (y1.1 - y0.1))
  have hh : 0 < h := div_pos (sub_pos.2 hgt) (mul_pos two_pos (by linarith))
  have hmono := hG.minty_mono (s₁ := s₀) (s₂ := s₀ + h) (by linarith)
  set a := mintyLeft G (s₀ + h) - x.1; set b := mintyRight G (s₀ + h) - x.2
  have ha_nn : 0 ≤ a := by linarith [hmono.1, hm1]
  have hb_nn : 0 ≤ b := by linarith [hmono.2, hm2]
  have hab : a + b = h := by dsimp only [a, b]; linarith [mintyLeft_add_mintyRight G (s₀ + h)]
  have hzG : (x.1 + a, x.2 + b) ∈ G := by
    have : (x.1 + a, x.2 + b) = (mintyLeft G (s₀ + h), mintyRight G (s₀ + h)) := by
      ext <;> dsimp only [a, b] <;> ring
    exact this ▸ hG.minty_mem (s₀ + h)
  have h0z := hmin0 _ hzG; have h1z := hmin1 _ hzG; simp only [cost_apply] at h0z h1z
  have hin0 : a * (y0.2 - x.2) ≤ b * (x.1 - y0.1) + a * b := by nlinarith
  have hin1 : b * (y1.1 - x.1) ≤ a * (x.2 - y1.2) + a * b := by nlinarith
  have ha_pos : 0 < a := lt_of_le_of_ne ha_nn fun ha0 ↦ by
    simp [← ha0] at hin1; nlinarith
  have hcomb : a * ((y0.2 - x.2) * (y1.1 - x.1)) ≤
      a * ((x.2 - y1.2) * (x.1 - y0.1)) + a * (b * (y1.1 - y0.1)) := by
    have h1 := mul_le_mul_of_nonneg_right hin0 (by linarith : 0 ≤ y1.1 - x.1)
    have h2 := mul_le_mul_of_nonneg_right hin1 (by linarith : 0 ≤ x.1 - y0.1)
    ring_nf at h1 h2 ⊢; linarith
  have hdiv : (y0.2 - x.2) * (y1.1 - x.1) ≤
      (x.2 - y1.2) * (x.1 - y0.1) + b * (y1.1 - y0.1) := by nlinarith
  have hhy : b * (y1.1 - y0.1) ≤ d / 2 :=
    (mul_le_mul_of_nonneg_right (show b ≤ h by linarith) (by linarith)).trans_eq
      (by dsimp only [h]; field_simp [(by linarith : y1.1 - y0.1 ≠ 0)])
  linarith

private theorem negSet_mem_domArg_sdiff {G : Set (ℝ × ℝ)} {y : ℝ × ℝ}
    (hy : y ∈ domArg G \ G) : (-y.1, -y.2) ∈ domArg (negSet G) \ negSet G :=
  ⟨mem_domArg_iff.2
      (let ⟨w, hw⟩ := mem_domArg_iff.1 hy.1; ⟨(-w.1, -w.2), mem_ArgG_negSet_iff.2 hw⟩),
    fun hm ↦ hy.2 (by simpa using mem_negSet_iff.1 hm)⟩

/-- **Lemma 20 (`\label{lem:20}`)**: if $y^0$ lies strictly above $G$, $y^1$ lies strictly below
$G$, and $x \in \mathrm{Arg}_G(y^0) \cap \mathrm{Arg}_G(y^1)$, then $x$ lies on the line segment
connecting $y^0$ and $y^1$. -/
theorem lemma_20 {G : Set (ℝ × ℝ)} (hG : IsMaximalMonotoneSet G)
    {y0 y1 x : ℝ × ℝ} (hy0 : y0 ∈ domArg G \ G) (hy1 : y1 ∈ domArg G \ G)
    (ha : IsAbove G y0) (hb : IsBelow G y1) (hx : x ∈ ArgG G y0 ∩ ArgG G y1) :
    x ∈ segment ℝ y0 y1 := by
  have hGneg := isMaximalMonotoneSet_negSet hG
  have hle_cross := lemma_20_cross_le hG hy0 hy1 ha hb hx
  have hge_cross : (x.2 - y1.2) * (x.1 - y0.1) ≤ (y0.2 - x.2) * (y1.1 - x.1) := by
    have hna : IsAbove (negSet G) (-y1.1, -y1.2) := by
      obtain ⟨z, hz, _, _⟩ := (isBelow_iff_exists hG).1 hb
      exact (isAbove_iff_exists hGneg).2 ⟨(-z.1, -z.2), mem_negSet_iff.2 (by simpa using hz),
        by dsimp; linarith, by dsimp; linarith⟩
    have hnb : IsBelow (negSet G) (-y0.1, -y0.2) := by
      obtain ⟨z, hz, _, _⟩ := (isAbove_iff_exists hG).1 ha
      exact (isBelow_iff_exists hGneg).2 ⟨(-z.1, -z.2), mem_negSet_iff.2 (by simpa using hz),
        by dsimp; linarith, by dsimp; linarith⟩
    have hneg := lemma_20_cross_le hGneg (negSet_mem_domArg_sdiff hy1)
      (negSet_mem_domArg_sdiff hy0) hna hnb
      ⟨mem_ArgG_negSet_iff.2 hx.2, mem_ArgG_negSet_iff.2 hx.1⟩
    dsimp only at hneg; ring_nf at hneg ⊢; linarith
  have heq_cross : (y0.2 - x.2) * (y1.1 - x.1) = (x.2 - y1.2) * (x.1 - y0.1) :=
    le_antisymm hle_cross hge_cross
  obtain ⟨h01, _⟩ := ha.lt_of_cost_neg hG (mem_ArgG_iff.1 hx.1).1
    (cost_lt_zero_of_mem_ArgG hG hy0.2 hx.1)
  obtain ⟨h11, _⟩ := hb.lt_of_cost_neg hG (mem_ArgG_iff.1 hx.2).1
    (cost_lt_zero_of_mem_ArgG hG hy1.2 hx.2)
  have hden : 0 < y1.1 - y0.1 := by linarith
  refine ⟨(y1.1 - x.1) / (y1.1 - y0.1), (x.1 - y0.1) / (y1.1 - y0.1),
    div_nonneg (by linarith) hden.le, div_nonneg (by linarith) hden.le,
    by field_simp [hden.ne']; ring, ?_⟩
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; field_simp [hden.ne']; ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; field_simp [hden.ne']
    ring_nf at heq_cross ⊢; linarith

end Papers.arxiv_1906_03309

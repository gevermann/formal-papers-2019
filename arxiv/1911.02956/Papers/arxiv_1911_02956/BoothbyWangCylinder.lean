module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Ssekajja, "On contact screen
   conformal null submanifolds", arXiv:1911.02956v1, https://arxiv.org/abs/1911.02956. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1911_02956.BoothbyWangPullback

import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Boothby–Wang Vertical Cylinders Over Horizontal Coisotropic Null Immersions

Constructs a reusable `ContactCoisotropicRigging` (`cylRigging B`) on a vertical contact cylinder
`B : BoothbyWangCylinder d n r` over a smooth horizontal coisotropic `r`-null immersion
`f₀ : Euc d → Euc (2 * n)` into `heisenbergIndefiniteSasakian n B.ε`, together with closed-form
base-metric formulas for `h^l_i`, `h^*_i`, `τ_{ij}`, `θ_i ∘ A_{N_k}`, and a general criterion
`isContactScreenConformalWith_cylRigging` for `IsContactScreenConformalWith φ`, formalized in Lean
with standard axioms.

## Main declarations

- `Papers.arxiv_1911_02956.BoothbyWangCylinder`: bundled horizontal coisotropic cylinder data.
- `Papers.arxiv_1911_02956.cylMap`, `isImmersion_cylMap`, `cylDomXi`, `cylDomV`, `cylDomU`,
  `cylDomZeta`, `cylAmbN`, `cylDomScreen`, `cylRigging`: cylinder immersion, quasi-orthonormal
  frames, and bundled `ContactCoisotropicRigging`.
- `Papers.arxiv_1911_02956.cylRigging_nullSecondFundForm_of_horiz`,
  `cylRigging_screenSecondFundForm_of_horiz`, `cylRigging_transversalForm_of_horiz`,
  `cylRigging_oneFormTheta_nullShapeOp_of_horiz`, `isContactScreenConformalWith_cylRigging`:
  base-metric second-fundamental-form, transversal-form, shape-operator, and contact screen
  conformality criteria.

## Source correspondence

- `main.tex` (`arXiv:1911.02956v1`), Section 3: vertical-cylinder framework for explicit contact
  screen conformal examples in `ℝ⁵₂(-3)` and `ℝ⁹₄(-3)`.
-/

public section

noncomputable section

namespace Papers.arxiv_1911_02956

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Filter Function Manifold Module Set
open TauCeti TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

/-- Data for a Boothby–Wang vertical cylinder `U ⊆ Euc d` (`d = 3r + 1`) over a horizontal
coisotropic `r`-null immersion `f₀ : Euc d → Euc (2n)` (`2n + 1 = d + r`) with `D₀ = {0}`. -/
structure BoothbyWangCylinder (d n r : ℕ) where
  /-- Positivity `1 ≤ r` of the radical rank. -/
  hr : 1 ≤ r
  /-- Submanifold dimension identity `d = 3r + 1`. -/
  hd : d = 3 * r + 1
  /-- Coisotropicity ambient dimension identity `2n + 1 = d + r`. -/
  hn : 2 * n + 1 = d + r
  /-- Index of the vertical cylinder coordinate in `Euc d`. -/
  iz : Fin d
  /-- Causal signature signs `ε : Fin n → ℝ` with `ε a ^ 2 = 1`. -/
  ε : Fin n → ℝ
  /-- Unit-square condition `ε a ^ 2 = 1`. -/
  hε : ∀ a, ε a ^ 2 = 1
  /-- Existence of at least one timelike pair `ε a = -1`. -/
  hneg : ∃ a, ε a = -1
  /-- Open parameter domain `U ⊆ Euc d`. -/
  U : Opens (Euc d)
  /-- Horizontal base map `f₀ : Euc d → Euc (2n)`. -/
  f₀ : Euc d → Euc (2 * n)
  /-- Smoothness of `f₀` on `U`. -/
  hf₀_smooth : ContDiffOn ℝ ∞ f₀ U
  /-- Pointwise Fréchet derivative of `f₀` on `U`. -/
  df₀ : Π _q : U, Euc d →L[ℝ] Euc (2 * n)
  /-- `HasFDerivAt` certificate matching `df₀` at every `q : U`. -/
  hdf₀ : ∀ q : U, HasFDerivAt f₀ (df₀ q) q.1
  /-- Independence of `f₀` on the vertical coordinate `iz`. -/
  hdf₀_iz : ∀ q : U, df₀ q (basisEuc d iz) = 0
  /-- Injectivity of `df₀ q` on horizontal vectors `v iz = 0`. -/
  hdf₀_inj : ∀ (q : U) (v : Euc d), v iz = 0 → df₀ q v = 0 → v = 0
  /-- Horizontal domain representatives `wXi i` of the radical frame `ξ_i`. -/
  wXi : Fin r → Euc d → Euc d
  /-- Base radical vectors `xi0 i = df₀(wXi i)`. -/
  xi0 : Fin r → Euc d → Euc (2 * n)
  /-- Horizontal domain representatives `wV i` of `V_i = -φ̄ ξ_i`. -/
  wV : Fin r → Euc d → Euc d
  /-- Horizontal domain representatives `wU i` of `U_i = -φ̄ N_i`. -/
  wU : Fin r → Euc d → Euc d
  /-- Base screen vectors `u0 i = df₀(wU i)`. -/
  u0 : Fin r → Euc d → Euc (2 * n)
  /-- Smoothness of `wXi i` on `U`. -/
  hwXi_smooth : ∀ i, ContDiffOn ℝ ∞ (wXi i) U
  /-- Smoothness of `xi0 i` on `U`. -/
  hxi0_smooth : ∀ i, ContDiffOn ℝ ∞ (xi0 i) U
  /-- Smoothness of `wV i` on `U`. -/
  hwV_smooth : ∀ i, ContDiffOn ℝ ∞ (wV i) U
  /-- Smoothness of `wU i` on `U`. -/
  hwU_smooth : ∀ i, ContDiffOn ℝ ∞ (wU i) U
  /-- Smoothness of `u0 i` on `U`. -/
  hu0_smooth : ∀ i, ContDiffOn ℝ ∞ (u0 i) U
  /-- Zero `iz`-component of `wXi i`. -/
  hwXi_iz : ∀ i (q : U), wXi i q.1 iz = 0
  /-- Zero `iz`-component of `wV i`. -/
  hwV_iz : ∀ i (q : U), wV i q.1 iz = 0
  /-- Zero `iz`-component of `wU i`. -/
  hwU_iz : ∀ i (q : U), wU i q.1 iz = 0
  /-- Pushforward identity `df₀(wXi i) = xi0 i`. -/
  hdf₀_wXi : ∀ i (q : U), df₀ q (wXi i q.1) = xi0 i q.1
  /-- Pushforward identity `df₀(wV i) = -J₀(xi0 i)`. -/
  hdf₀_wV : ∀ i (q : U), df₀ q (wV i q.1) = -heisBaseJ n (xi0 i q.1)
  /-- Pushforward identity `df₀(wU i) = u0 i`. -/
  hdf₀_wU : ∀ i (q : U), df₀ q (wU i q.1) = u0 i q.1
  /-- Radicality of `xi0 i` with respect to `df₀ q` on `v iz = 0`. -/
  hxi0_rad : ∀ i (q : U) (v : Euc d), v iz = 0 → heisBaseMetric n ε (xi0 i q.1) (df₀ q v) = 0
  /-- Duality `g₀(xi0 i, J₀(u0 j)) = δ_{ij}`. -/
  hxi0_n0 : ∀ i j (q : U),
    heisBaseMetric n ε (xi0 i q.1) (heisBaseJ n (u0 j q.1)) = if i = j then 1 else 0
  /-- Mutual nullity `g₀(u0 i, u0 j) = 0`. -/
  hu0_u0 : ∀ i j (q : U), heisBaseMetric n ε (u0 i q.1) (u0 j q.1) = 0
  /-- Transversal nullity `g₀(u0 i, J₀(u0 j)) = 0`. -/
  hu0_n0 : ∀ i j (q : U), heisBaseMetric n ε (u0 i q.1) (heisBaseJ n (u0 j q.1)) = 0
  /-- Independence of `xi0 i` on the vertical coordinate `iz`. -/
  hxi0_iz : ∀ i (q : U), fderiv ℝ (xi0 i) q.1 (basisEuc d iz) = 0
  /-- Independence of `u0 i` on the vertical coordinate `iz`. -/
  hu0_iz : ∀ i (q : U), fderiv ℝ (u0 i) q.1 (basisEuc d iz) = 0

section CylinderAPI

variable {d n r : ℕ} (B : BoothbyWangCylinder d n r)

/-- Raw coordinate map `x ↦ heisEmbedBase n (B.f₀ x) + x B.iz • basisZ n` of the cylinder. -/
@[expose] def cylRawMap (x : Euc d) : Euc (2 * n + 1) :=
  heisEmbedBase n (B.f₀ x) + coordEuc d B.iz x • basisZ n

theorem cylRawMap_def (x : Euc d) :
    cylRawMap B x = heisEmbedBase n (B.f₀ x) + coordEuc d B.iz x • basisZ n := rfl

/-- Smoothness of `cylRawMap B` on `B.U`. -/
theorem contDiffOn_cylRawMap : ContDiffOn ℝ ∞ (cylRawMap B) B.U :=
  ((heisEmbedBase n).contDiff.comp_contDiffOn B.hf₀_smooth).add
    ((coordEuc d B.iz).contDiff.contDiffOn.smul contDiffOn_const)

/-- Smooth immersion `B.U → Euc (2 * n + 1)` associated with `B`. -/
@[expose] def cylMap : C^∞⟮𝓡 d, B.U; 𝓡 (2 * n + 1), Euc (2 * n + 1)⟯ :=
  ⟨fun q ↦ cylRawMap B q.1,
    (contMDiffOn_iff_contDiffOn.mpr (contDiffOn_cylRawMap B)).comp_contMDiff
      contMDiff_subtype_val fun q ↦ q.2⟩

theorem cylMap_apply (q : B.U) :
    cylMap B q = heisEmbedBase n (B.f₀ q.1) + coordEuc d B.iz q.1 • basisZ n := rfl

private lemma hasFDerivAt_cylRawMap (q : B.U) :
    HasFDerivAt (cylRawMap B)
      ((heisEmbedBase n).comp (B.df₀ q) + (coordEuc d B.iz).smulRight (basisZ n)) q.1 :=
  ((heisEmbedBase n).hasFDerivAt.comp q.1 (B.hdf₀ q)).add
    ((coordEuc d B.iz).hasFDerivAt.smul_const (basisZ n))

/-- Pushforward formula for `cylMap B` at `q : B.U`. -/
theorem mfderiv_cylMap_eq (q : B.U) (v : TangentSpace (𝓡 d) q) :
    ofTangAmb (mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylMap B) q v) =
      heisEmbedBase n (B.df₀ q (ofTangOpen v)) + ofTangOpen v B.iz • basisZ n := by
  have hcomp : (cylMap B : B.U → Euc (2 * n + 1)) = cylRawMap B ∘ (Subtype.val : B.U → Euc d) := rfl
  change ofTangAmb (mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylMap B : B.U → Euc (2 * n + 1)) q v) = _
  rw [hcomp, TauCeti.Manifold.mfderiv_comp_subtype_val_apply]
  change ofTangAmb (mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylRawMap B) q.1 (ofTangOpen v)) = _
  rw [mfderiv_eq_fderiv, (hasFDerivAt_cylRawMap B q).fderiv]
  rfl

/-- `cylMap B` is a `C^∞` immersion on `B.U`. -/
theorem isImmersion_cylMap : Manifold.IsImmersion (𝓡 d) (𝓡 (2 * n + 1)) ∞ (cylMap B) := by
  refine ContMDiff.isImmersion_of_injective_mfderiv (cylMap B).contMDiff (by simp)
    fun q u v huv ↦ ?_
  have hsub : ofTangAmb (mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylMap B) q (u - v)) = 0 := by
    rw [map_sub, huv, sub_self]; rfl
  rw [mfderiv_cylMap_eq B] at hsub
  have hz := congrArg (coordZ n) hsub
  simp only [map_add, map_smul, coordZ_heisEmbedBase, coordZ_basisZ, smul_eq_mul, mul_one,
    zero_add, map_zero, ofTangOpen_sub, PiLp.sub_apply] at hz
  have hbase := congrArg (heisProjBase n) hsub
  simp only [map_add, map_smul, heisProjBase_heisEmbedBase, heisProjBase_basisZ, smul_zero,
    add_zero, map_zero] at hbase
  have hw := B.hdf₀_inj q (ofTangOpen (u - v)) (by simpa using hz) hbase
  exact sub_eq_zero.mp hw

/-- Horizontal domain lift adding the contact `iz`-correction so `cylMap B` sends `cylLiftDom`
to `heisHorizLiftVec`. -/
@[expose] def cylLiftDom (w : Euc d → Euc d) (w₀ : Euc d → Euc (2 * n)) (x : Euc d) : Euc d :=
  w x + (∑ a : Fin n, B.ε a * coordY0 n a (B.f₀ x) * coordX0 n a (w₀ x)) • basisEuc d B.iz

theorem cylLiftDom_def (w : Euc d → Euc d) (w₀ : Euc d → Euc (2 * n)) (x : Euc d) :
    cylLiftDom B w w₀ x =
      w x + (∑ a : Fin n, B.ε a * coordY0 n a (B.f₀ x) * coordX0 n a (w₀ x)) •
        basisEuc d B.iz := rfl

private lemma contDiffOn_cylLiftDom {w : Euc d → Euc d} {w₀ : Euc d → Euc (2 * n)}
    (hw : ContDiffOn ℝ ∞ w B.U) (hw₀ : ContDiffOn ℝ ∞ w₀ B.U) :
    ContDiffOn ℝ ∞ (cylLiftDom B w w₀) B.U := by
  have hsum : ContDiffOn ℝ ∞
      (fun x ↦ ∑ a : Fin n, B.ε a * coordY0 n a (B.f₀ x) * coordX0 n a (w₀ x)) B.U :=
    ContDiffOn.sum fun a _ ↦
      (contDiffOn_const.mul ((coordY0 n a).contDiff.comp_contDiffOn B.hf₀_smooth)).mul
        ((coordX0 n a).contDiff.comp_contDiffOn hw₀)
  exact hw.add (hsum.smul contDiffOn_const)

private lemma mfderiv_cylMap_cylLiftDom {w : Euc d → Euc d} {w₀ : Euc d → Euc (2 * n)} {q : B.U}
    (hw_iz : w q.1 B.iz = 0) (hdf : B.df₀ q (w q.1) = w₀ q.1) :
    ofTangAmb (mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylMap B) q (toTangOpen (cylLiftDom B w w₀ q.1))) =
      heisHorizLiftVec n B.ε (cylMap B q) (w₀ q.1) := by
  rw [mfderiv_cylMap_eq B]
  have hdf_lift : B.df₀ q (cylLiftDom B w w₀ q.1) = w₀ q.1 := by
    simp [cylLiftDom, map_add, map_smul, hdf, B.hdf₀_iz q]
  have hiz_lift : cylLiftDom B w w₀ q.1 B.iz =
      ∑ a : Fin n, B.ε a * coordY n a (cylMap B q) * coordX0 n a (w₀ q.1) := by
    simp only [cylLiftDom, PiLp.add_apply, PiLp.smul_apply, basisEuc_apply, ↓reduceIte,
      smul_eq_mul, mul_one, hw_iz, zero_add]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hy : coordY n a (cylMap B q) = coordY0 n a (B.f₀ q.1) := by
      rw [cylMap_apply, map_add, map_smul, coordY_heisEmbedBase, coordY_basisZ,
        smul_eq_mul, mul_zero, add_zero]
    rw [hy]
  simp only [ofTangOpen_toTangOpen, hdf_lift, hiz_lift]
  exact heisEmbedBase_add_coordZ_eq_heisHorizLiftVec n B.ε (cylMap B q) (w₀ q.1)

/-- Base vector `cylV0 B i x = -J₀(B.xi0 i x)` representing `V_i`. -/
@[expose] def cylV0 (i : Fin r) (x : Euc d) : Euc (2 * n) := -heisBaseJ n (B.xi0 i x)

/-- Base vector `cylN0 B i x = J₀(B.u0 i x)` representing `N_i`. -/
@[expose] def cylN0 (i : Fin r) (x : Euc d) : Euc (2 * n) := heisBaseJ n (B.u0 i x)

@[simp] theorem cylV0_apply (i : Fin r) (x : Euc d) :
    cylV0 B i x = -heisBaseJ n (B.xi0 i x) := rfl

@[simp] theorem cylN0_apply (i : Fin r) (x : Euc d) :
    cylN0 B i x = heisBaseJ n (B.u0 i x) := rfl

/-- Domain radical vector field `ξ_i` on `B.U`. -/
@[expose] def cylDomXi (i : Fin r) (q : B.U) : TangentSpace (𝓡 d) q :=
  toTangOpen (cylLiftDom B (B.wXi i) (B.xi0 i) q.1)

/-- Domain screen null vector field `V_i` on `B.U`. -/
@[expose] def cylDomV (i : Fin r) (q : B.U) : TangentSpace (𝓡 d) q :=
  toTangOpen (cylLiftDom B (B.wV i) (cylV0 B i) q.1)

/-- Domain screen null vector field `U_i` on `B.U`. -/
@[expose] def cylDomU (i : Fin r) (q : B.U) : TangentSpace (𝓡 d) q :=
  toTangOpen (cylLiftDom B (B.wU i) (B.u0 i) q.1)

/-- Domain characteristic vector field `ζ = 2 ∂_{iz}` on `B.U`. -/
@[expose] def cylDomZeta (q : B.U) : TangentSpace (𝓡 d) q :=
  toTangOpen ((2 : ℝ) • basisEuc d B.iz)

/-- Ambient null transversal section `N_i` along `cylMap B`. -/
@[expose] def cylAmbN (i : Fin r) (q : B.U) : TangentSpace (𝓡 (2 * n + 1)) (cylMap B q) :=
  toTangAmb (heisHorizLiftVec n B.ε (cylMap B q) (cylN0 B i q.1))

/-- Screen distribution `S(TM) = Span{V_i, U_i, ζ}` on `B.U`. -/
def cylDomScreen (q : B.U) : Submodule ℝ (TangentSpace (𝓡 d) q) :=
  Submodule.span ℝ (Set.range (cylDomV B · q) ∪ Set.range (cylDomU B · q) ∪ {cylDomZeta B q})

theorem ofTangOpen_cylDomXi (i : Fin r) (q : B.U) :
    ofTangOpen (cylDomXi B i q) = cylLiftDom B (B.wXi i) (B.xi0 i) q.1 := rfl

theorem ofTangOpen_cylDomV (i : Fin r) (q : B.U) :
    ofTangOpen (cylDomV B i q) = cylLiftDom B (B.wV i) (cylV0 B i) q.1 := rfl

theorem ofTangOpen_cylDomU (i : Fin r) (q : B.U) :
    ofTangOpen (cylDomU B i q) = cylLiftDom B (B.wU i) (B.u0 i) q.1 := rfl

/-- Pushforward of `cylDomXi B i q` under `cylMap B`. -/
theorem mfderiv_cylDomXi (i : Fin r) (q : B.U) :
    ofTangAmb (mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylMap B) q (cylDomXi B i q)) =
      heisHorizLiftVec n B.ε (cylMap B q) (B.xi0 i q.1) :=
  mfderiv_cylMap_cylLiftDom B (B.hwXi_iz i q) (B.hdf₀_wXi i q)

/-- Pushforward of `cylDomV B i q` under `cylMap B`. -/
theorem mfderiv_cylDomV (i : Fin r) (q : B.U) :
    ofTangAmb (mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylMap B) q (cylDomV B i q)) =
      heisHorizLiftVec n B.ε (cylMap B q) (cylV0 B i q.1) :=
  mfderiv_cylMap_cylLiftDom B (B.hwV_iz i q) (B.hdf₀_wV i q)

/-- Pushforward of `cylDomU B i q` under `cylMap B`. -/
theorem mfderiv_cylDomU (i : Fin r) (q : B.U) :
    ofTangAmb (mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylMap B) q (cylDomU B i q)) =
      heisHorizLiftVec n B.ε (cylMap B q) (B.u0 i q.1) :=
  mfderiv_cylMap_cylLiftDom B (B.hwU_iz i q) (B.hdf₀_wU i q)

/-- Pushforward of `cylDomZeta B q` under `cylMap B`. -/
theorem mfderiv_cylDomZeta (q : B.U) :
    ofTangAmb (mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylMap B) q (cylDomZeta B q)) =
      heisZeta n (cylMap B q) := by
  rw [mfderiv_cylMap_eq B, cylDomZeta, ofTangOpen_toTangOpen, map_smul, B.hdf₀_iz q, smul_zero,
    map_zero, zero_add]
  simp only [PiLp.smul_apply, basisEuc_apply, ↓reduceIte, smul_eq_mul, mul_one]
  rfl

private lemma contMDiff_cylDomXi (i : Fin r) :
    ContMDiff (𝓡 d) (𝓡 d).tangent ∞ (T% (cylDomXi B i)) :=
  contMDiff_open_section ((contMDiffOn_iff_contDiffOn.mpr
    (contDiffOn_cylLiftDom B (B.hwXi_smooth i) (B.hxi0_smooth i))).comp_contMDiff
    contMDiff_subtype_val fun q ↦ q.2)

private lemma contMDiff_cylAmbN (i : Fin r) :
    ContMDiff (𝓡 d) ((𝓡 d).prod (𝓡 (2 * n + 1))) ∞
      (fun q ↦ TotalSpace.mk' (Euc (2 * n + 1))
        (E := PullbackAmbientTangent (I := 𝓡 d) (J := 𝓡 (2 * n + 1)) (cylMap B)) q
        (cylAmbN B i q)) := by
  refine contMDiff_pullback_euc (cylMap B) (s := cylAmbN B i) ?_
  have hn0 : ContDiffOn ℝ ∞ (cylN0 B i) B.U :=
    (heisBaseJ n).contDiff.comp_contDiffOn (B.hu0_smooth i)
  have hraw : ContDiffOn ℝ ∞
      (fun x : Euc d ↦ heisHorizLiftVec n B.ε (cylRawMap B x) (cylN0 B i x)) B.U := by
    have heq : (fun x : Euc d ↦ heisHorizLiftVec n B.ε (cylRawMap B x) (cylN0 B i x)) =
        fun x : Euc d ↦ ∑ a : Fin n, (((1 / 2 : ℝ) * coordX0 n a (cylN0 B i x)) •
            heisE n B.ε a (cylRawMap B x) +
          ((1 / 2 : ℝ) * coordY0 n a (cylN0 B i x)) • heisF n a (cylRawMap B x)) :=
      funext fun x ↦ heisHorizLiftVec_def n B.ε (cylRawMap B x) (cylN0 B i x)
    rw [heq]
    refine ContDiffOn.sum fun a _ ↦ ?_
    have hcx : ContDiffOn ℝ ∞ (fun x ↦ (1 / 2 : ℝ) * coordX0 n a (cylN0 B i x)) B.U :=
      contDiffOn_const.mul ((coordX0 n a).contDiff.comp_contDiffOn hn0)
    have hcy : ContDiffOn ℝ ∞ (fun x ↦ (1 / 2 : ℝ) * coordY0 n a (cylN0 B i x)) B.U :=
      contDiffOn_const.mul ((coordY0 n a).contDiff.comp_contDiffOn hn0)
    have hE : ContDiffOn ℝ ∞ (fun x ↦ heisE n B.ε a (cylRawMap B x)) B.U := by
      have hE_amb : ContDiff ℝ ∞ (heisE n B.ε a) := by
        change ContDiff ℝ ∞ (fun p : Euc (2 * n + 1) ↦
          (2 : ℝ) • (basisX n a + (B.ε a * coordY n a p) • basisZ n))
        fun_prop
      exact hE_amb.comp_contDiffOn (contDiffOn_cylRawMap B)
    exact (hcx.smul hE).add (hcy.smul contDiffOn_const)
  exact (contMDiffOn_iff_contDiffOn.mpr hraw).comp_contMDiff contMDiff_subtype_val fun q ↦ q.2

private lemma cylBaseMetric_xi0_u0 (i j : Fin r) (q : B.U) :
    heisBaseMetric n B.ε (B.xi0 i q.1) (B.u0 j q.1) = 0 := by
  rw [← B.hdf₀_wU j q]
  exact B.hxi0_rad i q (B.wU j q.1) (B.hwU_iz j q)

private lemma cylBaseMetric_xi0_xi0 (i j : Fin r) (q : B.U) :
    heisBaseMetric n B.ε (B.xi0 i q.1) (B.xi0 j q.1) = 0 := by
  rw [← B.hdf₀_wXi j q]
  exact B.hxi0_rad i q (B.wXi j q.1) (B.hwXi_iz j q)

private lemma cylBaseMetric_v0_u0 (i j : Fin r) (q : B.U) :
    heisBaseMetric n B.ε (cylV0 B i q.1) (B.u0 j q.1) = if i = j then 1 else 0 := by
  dsimp only [cylV0]
  rw [heisBaseMetric_neg_left, heisBaseMetric_heisBaseJ_left, neg_neg]
  exact B.hxi0_n0 i j q

private lemma cylBaseMetric_v0_v0 (i j : Fin r) (q : B.U) :
    heisBaseMetric n B.ε (cylV0 B i q.1) (cylV0 B j q.1) = 0 := by
  dsimp only [cylV0]
  rw [heisBaseMetric_neg_left, heisBaseMetric_neg_right, neg_neg,
    heisBaseMetric_heisBaseJ_heisBaseJ]
  exact cylBaseMetric_xi0_xi0 B i j q

private lemma cylBaseMetric_v0_n0 (i j : Fin r) (q : B.U) :
    heisBaseMetric n B.ε (cylV0 B i q.1) (cylN0 B j q.1) = 0 := by
  dsimp only [cylV0, cylN0]
  rw [heisBaseMetric_neg_left, heisBaseMetric_heisBaseJ_heisBaseJ, cylBaseMetric_xi0_u0 B, neg_zero]

private lemma ortho_cylDomScreen_ambN (i : Fin r) (q : B.U) :
    ∀ u ∈ cylDomScreen B q,
      (heisenbergIndefiniteSasakian n B.ε B.hε B.hneg).metric (cylMap B q)
        (mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylMap B) q u) (cylAmbN B i q) = 0 := by
  let L : TangentSpace (𝓡 d) q →ₗ[ℝ] ℝ :=
    (((heisenbergIndefiniteSasakian n B.ε B.hε B.hneg).metric (cylMap B q)).flip
      (cylAmbN B i q)).toLinearMap.comp (mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylMap B) q).toLinearMap
  suffices hle : cylDomScreen B q ≤ LinearMap.ker L from fun u hu ↦ hle hu
  refine Submodule.span_le.mpr ?_
  rintro u ((⟨j, rfl⟩ | ⟨j, rfl⟩) | rfl)
  · change (heisenbergIndefiniteSasakian n B.ε B.hε B.hneg).metric (cylMap B q)
      (mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylMap B) q (cylDomV B j q)) (cylAmbN B i q) = 0
    rw [heisSasMetric_apply, mfderiv_cylDomV B]
    exact (heisMetricCLM_heisHorizLiftVec n B.ε (cylMap B q) _ _).trans
      (cylBaseMetric_v0_n0 B j i q)
  · change (heisenbergIndefiniteSasakian n B.ε B.hε B.hneg).metric (cylMap B q)
      (mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylMap B) q (cylDomU B j q)) (cylAmbN B i q) = 0
    rw [heisSasMetric_apply, mfderiv_cylDomU B]
    exact (heisMetricCLM_heisHorizLiftVec n B.ε (cylMap B q) _ _).trans (B.hu0_n0 j i q)
  · change (heisenbergIndefiniteSasakian n B.ε B.hε B.hneg).metric (cylMap B q)
      (mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylMap B) q (cylDomZeta B q)) (cylAmbN B i q) = 0
    rw [heisSasMetric_apply, mfderiv_cylDomZeta B]
    exact heisMetricCLM_heisZeta_heisHorizLiftVec n B.ε (cylMap B q) (cylN0 B i q.1)

private lemma cylDomXi_mem_radicalSubspace (i : Fin r) (q : B.U) :
    cylDomXi B i q ∈
      radicalSubspace (heisenbergIndefiniteSasakian n B.ε B.hε B.hneg).metric (cylMap B) q := by
  rw [mem_radicalSubspace_iff]
  intro v
  rw [inducedMetricCLM_apply, heisSasMetric_apply]
  let v' : Euc d := ofTangOpen v - ofTangOpen v B.iz • basisEuc d B.iz
  have hv'_iz : v' B.iz = 0 := by simp [v']
  have hdf_v : B.df₀ q (ofTangOpen v) = B.df₀ q v' := by
    simp [v', map_sub, map_smul, B.hdf₀_iz q]
  rw [mfderiv_cylDomXi B, mfderiv_cylMap_eq B, hdf_v, heisMetricCLM_apply]
  simp only [heisEta_heisHorizLiftVec, zero_mul, zero_add, coordX_heisHorizLiftVec,
    coordY_heisHorizLiftVec, map_add, map_smul, coordX_heisEmbedBase, coordY_heisEmbedBase,
    coordX_basisZ, coordY_basisZ, smul_eq_mul, mul_zero, add_zero]
  simpa [heisBaseMetric_def, coordX0_apply, coordY0_apply] using B.hxi0_rad i q v' hv'_iz

private lemma cylInduced_V_U (i j : Fin r) (q : B.U) :
    inducedMetricCLM (heisenbergIndefiniteSasakian n B.ε B.hε B.hneg).metric (cylMap B) q
      (cylDomV B i q) (cylDomU B j q) = if i = j then 1 else 0 := by
  rw [inducedMetricCLM_apply, heisSasMetric_apply, mfderiv_cylDomV B, mfderiv_cylDomU B,
    heisMetricCLM_heisHorizLiftVec]
  exact cylBaseMetric_v0_u0 B i j q

private lemma cylInduced_U_V (i j : Fin r) (q : B.U) :
    inducedMetricCLM (heisenbergIndefiniteSasakian n B.ε B.hε B.hneg).metric (cylMap B) q
      (cylDomU B i q) (cylDomV B j q) = if i = j then 1 else 0 := by
  rw [inducedMetricCLM_apply, heisSasMetric_apply, mfderiv_cylDomU B, mfderiv_cylDomV B,
    heisMetricCLM_heisHorizLiftVec, heisBaseMetric_comm]
  simpa [eq_comm] using cylBaseMetric_v0_u0 B j i q

private lemma cylInduced_V_V (i j : Fin r) (q : B.U) :
    inducedMetricCLM (heisenbergIndefiniteSasakian n B.ε B.hε B.hneg).metric (cylMap B) q
      (cylDomV B i q) (cylDomV B j q) = 0 := by
  rw [inducedMetricCLM_apply, heisSasMetric_apply, mfderiv_cylDomV B, mfderiv_cylDomV B,
    heisMetricCLM_heisHorizLiftVec]
  exact cylBaseMetric_v0_v0 B i j q

private lemma cylInduced_U_U (i j : Fin r) (q : B.U) :
    inducedMetricCLM (heisenbergIndefiniteSasakian n B.ε B.hε B.hneg).metric (cylMap B) q
      (cylDomU B i q) (cylDomU B j q) = 0 := by
  rw [inducedMetricCLM_apply, heisSasMetric_apply, mfderiv_cylDomU B, mfderiv_cylDomU B,
    heisMetricCLM_heisHorizLiftVec]
  exact B.hu0_u0 i j q

private lemma cylInduced_Z_V (j : Fin r) (q : B.U) :
    inducedMetricCLM (heisenbergIndefiniteSasakian n B.ε B.hε B.hneg).metric (cylMap B) q
      (cylDomZeta B q) (cylDomV B j q) = 0 := by
  rw [inducedMetricCLM_apply, heisSasMetric_apply, mfderiv_cylDomZeta B, mfderiv_cylDomV B]
  exact heisMetricCLM_heisZeta_heisHorizLiftVec n B.ε (cylMap B q) _

private lemma cylInduced_Z_U (j : Fin r) (q : B.U) :
    inducedMetricCLM (heisenbergIndefiniteSasakian n B.ε B.hε B.hneg).metric (cylMap B) q
      (cylDomZeta B q) (cylDomU B j q) = 0 := by
  rw [inducedMetricCLM_apply, heisSasMetric_apply, mfderiv_cylDomZeta B, mfderiv_cylDomU B]
  exact heisMetricCLM_heisZeta_heisHorizLiftVec n B.ε (cylMap B q) _

private lemma cylInduced_Z_Z (q : B.U) :
    inducedMetricCLM (heisenbergIndefiniteSasakian n B.ε B.hε B.hneg).metric (cylMap B) q
      (cylDomZeta B q) (cylDomZeta B q) = 1 := by
  rw [inducedMetricCLM_apply, heisSasMetric_apply, mfderiv_cylDomZeta B]
  exact heisMetricCLM_heisZeta_heisZeta n B.ε (cylMap B q)

private def cylDomFrame (q : B.U) :
    (Fin r ⊕ Fin r ⊕ Fin r ⊕ Unit) → TangentSpace (𝓡 d) q
  | Sum.inl i => cylDomXi B i q
  | Sum.inr (Sum.inl i) => cylDomV B i q
  | Sum.inr (Sum.inr (Sum.inl i)) => cylDomU B i q
  | Sum.inr (Sum.inr (Sum.inr ())) => cylDomZeta B q

/-- `cylDomV B i q` lies in the cylinder screen distribution `cylDomScreen B q`. -/
theorem cylDomV_mem_domScreen (i : Fin r) (q : B.U) : cylDomV B i q ∈ cylDomScreen B q :=
  Submodule.subset_span (Or.inl (Or.inl ⟨i, rfl⟩))

/-- `cylDomU B i q` lies in the cylinder screen distribution `cylDomScreen B q`. -/
theorem cylDomU_mem_domScreen (i : Fin r) (q : B.U) : cylDomU B i q ∈ cylDomScreen B q :=
  Submodule.subset_span (Or.inl (Or.inr ⟨i, rfl⟩))

/-- `cylDomZeta B q` lies in the cylinder screen distribution `cylDomScreen B q`. -/
theorem cylDomZeta_mem_domScreen (q : B.U) : cylDomZeta B q ∈ cylDomScreen B q :=
  Submodule.subset_span (Or.inr rfl)

private lemma linearIndependent_cylDomFrame (q : B.U) :
    LinearIndependent ℝ (cylDomFrame B q) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, cylDomFrame] at hc
  have hcXi (j : Fin r) : c (Sum.inl j) = 0 := by
    have h := congrArg (fun u ↦
      (((heisenbergIndefiniteSasakian n B.ε B.hε B.hneg).metric (cylMap B q)).flip
        (cylAmbN B j q)) (mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylMap B) q u)) hc
    have hXi (i : Fin r) :
        (heisenbergIndefiniteSasakian n B.ε B.hε B.hneg).metric (cylMap B q)
            (mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylMap B) q (cylDomXi B i q))
            (cylAmbN B j q) = if i = j then 1 else 0 := by
      rw [heisSasMetric_apply, mfderiv_cylDomXi B]
      exact (heisMetricCLM_heisHorizLiftVec n B.ε (cylMap B q) _ _).trans (B.hxi0_n0 i j q)
    simp only [map_add, map_sum, map_smul, map_zero, ContinuousLinearMap.flip_apply, smul_eq_mul,
      hXi, ortho_cylDomScreen_ambN B j q _ (cylDomV_mem_domScreen B _ q),
      ortho_cylDomScreen_ambN B j q _ (cylDomU_mem_domScreen B _ q),
      ortho_cylDomScreen_ambN B j q _ (cylDomZeta_mem_domScreen B q),
      mul_zero, Finset.sum_const_zero, add_zero, mul_ite, mul_one, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at h
    exact h
  simp only [hcXi, zero_smul, Finset.sum_const_zero, zero_add] at hc
  have hcV (j : Fin r) : c (Sum.inr (Sum.inl j)) = 0 := by
    have h := congrArg (fun u ↦
      inducedMetricCLM (heisenbergIndefiniteSasakian n B.ε B.hε B.hneg).metric (cylMap B) q
        u (cylDomU B j q)) hc
    simp only [map_add, map_sum, map_smul, map_zero, add_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, zero_apply, smul_eq_mul, cylInduced_V_U B, cylInduced_U_U B, cylInduced_Z_U B,
      mul_zero, Finset.sum_const_zero, add_zero, mul_ite, mul_one, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at h
    exact h
  simp only [hcV, zero_smul, Finset.sum_const_zero, zero_add] at hc
  have hcU (j : Fin r) : c (Sum.inr (Sum.inr (Sum.inl j))) = 0 := by
    have h := congrArg (fun u ↦
      inducedMetricCLM (heisenbergIndefiniteSasakian n B.ε B.hε B.hneg).metric (cylMap B) q
        u (cylDomV B j q)) hc
    simp only [map_add, map_sum, map_smul, map_zero, add_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, zero_apply, smul_eq_mul, cylInduced_U_V B, cylInduced_Z_V B, mul_zero,
      add_zero, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    exact h
  simp only [hcU, zero_smul, Finset.sum_const_zero, zero_add] at hc
  have hcZ : c (Sum.inr (Sum.inr (Sum.inr ()))) = 0 := by
    have h := congrArg (fun u ↦
      inducedMetricCLM (heisenbergIndefiniteSasakian n B.ε B.hε B.hneg).metric (cylMap B) q
        u (cylDomZeta B q)) hc
    rw [map_smul, map_zero, smul_apply, zero_apply, smul_eq_mul, cylInduced_Z_Z B, mul_one] at h
    exact h
  rintro (i | i | i | ⟨⟩) <;> [exact hcXi i; exact hcV i; exact hcU i; exact hcZ]

private lemma cylDomBasis_exists_coords (q : B.U) (u : TangentSpace (𝓡 d) q) :
    ∃ (cXi cV cU : Fin r → ℝ) (cZ : ℝ),
      u = ∑ i, cXi i • cylDomXi B i q +
        (∑ i, cV i • cylDomV B i q + ∑ i, cU i • cylDomU B i q + cZ • cylDomZeta B q) := by
  let b : Module.Basis (Fin r ⊕ Fin r ⊕ Fin r ⊕ Unit) ℝ (TangentSpace (𝓡 d) q) :=
    basisOfLinearIndependentOfCardEqFinrank (linearIndependent_cylDomFrame B q) (by
      change Fintype.card (Fin r ⊕ Fin r ⊕ Fin r ⊕ Unit) = Module.finrank ℝ (Euc d)
      simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unique, finrank_euclideanSpace]
      have := B.hd; omega)
  let repr := b.repr u
  refine ⟨fun i ↦ repr (Sum.inl i), fun i ↦ repr (Sum.inr (Sum.inl i)),
    fun i ↦ repr (Sum.inr (Sum.inr (Sum.inl i))), repr (Sum.inr (Sum.inr (Sum.inr ()))), ?_⟩
  conv_lhs => rw [← b.sum_repr u]
  simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank, Fintype.sum_sum_type,
    Fintype.sum_unique, cylDomFrame]
  abel

private lemma disjoint_rad_cylDomScreen (q : B.U) :
    Disjoint (radicalSubspace (heisenbergIndefiniteSasakian n B.ε B.hε B.hneg).metric (cylMap B) q)
      (cylDomScreen B q) := by
  rw [Submodule.disjoint_def]
  intro u hu_rad hu_scr
  have htop : cylDomScreen B q ≤
      Submodule.span ℝ (Set.range fun m : Fin r ⊕ Fin r ⊕ Unit ↦
        match m with
        | Sum.inl i => cylDomV B i q
        | Sum.inr (Sum.inl i) => cylDomU B i q
        | Sum.inr (Sum.inr ()) => cylDomZeta B q) := by
    refine Submodule.span_le.mpr ?_
    rintro x ((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl)
    · exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
    · exact Submodule.subset_span ⟨Sum.inr (Sum.inl i), rfl⟩
    · exact Submodule.subset_span ⟨Sum.inr (Sum.inr ()), rfl⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (htop hu_scr)
  simp only [Fintype.sum_sum_type, Fintype.sum_unique] at hu_rad ⊢
  let v := ∑ i, c (Sum.inl i) • cylDomV B i q +
    (∑ i, c (Sum.inr (Sum.inl i)) • cylDomU B i q + c (Sum.inr (Sum.inr ())) • cylDomZeta B q)
  change v = 0
  have hc0 : ∀ w : TangentSpace (𝓡 d) q,
      inducedMetricCLM (heisenbergIndefiniteSasakian n B.ε B.hε B.hneg).metric (cylMap B) q
        v w = 0 :=
    (mem_radicalSubspace_iff
      (heisenbergIndefiniteSasakian n B.ε B.hε B.hneg).metric (cylMap B) q v).mp hu_rad
  have hcV (j : Fin r) : c (Sum.inl j) = 0 := by
    have h := hc0 (cylDomU B j q)
    dsimp only [v] at h
    simp only [map_add, map_sum, map_smul, add_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul, cylInduced_V_U B, cylInduced_U_U B, cylInduced_Z_U B,
      mul_zero, Finset.sum_const_zero, add_zero, mul_ite, mul_one, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at h
    exact h
  have hcU (j : Fin r) : c (Sum.inr (Sum.inl j)) = 0 := by
    have h := hc0 (cylDomV B j q)
    dsimp only [v] at h
    simp only [map_add, map_sum, map_smul, add_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, smul_eq_mul, cylInduced_V_V B, cylInduced_U_V B, cylInduced_Z_V B,
      mul_zero, Finset.sum_const_zero, add_zero, zero_add, mul_ite, mul_one, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at h
    exact h
  have hcZ : c (Sum.inr (Sum.inr ())) = 0 := by
    have h := hc0 (cylDomZeta B q)
    dsimp only [v] at h
    simp only [hcV, hcU, zero_smul, Finset.sum_const_zero, zero_add, map_smul, smul_apply,
      smul_eq_mul, cylInduced_Z_Z B, mul_one] at h
    exact h
  dsimp only [v]
  simp [hcV, hcU, hcZ]

private lemma span_cylDomXi_eq_radical (q : B.U) :
    Submodule.span ℝ (Set.range (cylDomXi B · q)) =
      radicalSubspace (heisenbergIndefiniteSasakian n B.ε B.hε B.hneg).metric (cylMap B) q := by
  have hle : Submodule.span ℝ (Set.range (cylDomXi B · q)) ≤
      radicalSubspace (heisenbergIndefiniteSasakian n B.ε B.hε B.hneg).metric (cylMap B) q :=
    Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ cylDomXi_mem_radicalSubspace B i q
  refine le_antisymm hle fun u hu ↦ ?_
  obtain ⟨cXi, cV, cU, cZ, rfl⟩ := cylDomBasis_exists_coords B q u
  have hxi_rad : ∑ i, cXi i • cylDomXi B i q ∈
      radicalSubspace (heisenbergIndefiniteSasakian n B.ε B.hε B.hneg).metric (cylMap B) q :=
    hle (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  have hscr_mem : ∑ i, cV i • cylDomV B i q + ∑ i, cU i • cylDomU B i q + cZ • cylDomZeta B q ∈
      cylDomScreen B q :=
    Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (cylDomV_mem_domScreen B i q))
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (cylDomU_mem_domScreen B i q)))
      (Submodule.smul_mem _ _ (cylDomZeta_mem_domScreen B q))
  have hscr_rad : ∑ i, cV i • cylDomV B i q + ∑ i, cU i • cylDomU B i q + cZ • cylDomZeta B q ∈
      radicalSubspace (heisenbergIndefiniteSasakian n B.ε B.hε B.hneg).metric (cylMap B) q := by
    simpa using Submodule.sub_mem _ hu hxi_rad
  have hzero := Submodule.disjoint_def.mp (disjoint_rad_cylDomScreen B q) _ hscr_rad hscr_mem
  rw [hzero, add_zero]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma isCompl_cylDomScreen (q : B.U) :
    IsCompl (radicalSubspace (heisenbergIndefiniteSasakian n B.ε B.hε B.hneg).metric (cylMap B) q)
      (cylDomScreen B q) := by
  refine IsCompl.of_eq (disjoint_rad_cylDomScreen B q).eq_bot (eq_top_iff.mpr fun u _ ↦ ?_)
  obtain ⟨cXi, cV, cU, cZ, rfl⟩ := cylDomBasis_exists_coords B q u
  exact Submodule.add_mem_sup
    (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (cylDomXi_mem_radicalSubspace B i q))
    (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (cylDomV_mem_domScreen B i q))
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (cylDomU_mem_domScreen B i q)))
      (Submodule.smul_mem _ _ (cylDomZeta_mem_domScreen B q)))

/-- Bundled `ContactCoisotropicRigging` on `B.U` into `heisenbergIndefiniteSasakian n B.ε`. -/
def cylRigging :
    ContactCoisotropicRigging (I := 𝓡 d) (M := B.U)
      (heisenbergIndefiniteSasakian n B.ε B.hε B.hneg) r where
  hr := B.hr
  hr_lt := by
    change r < Module.finrank ℝ (Euc d)
    rw [finrank_euclideanSpace, Fintype.card_fin]
    have := B.hr; have := B.hd; omega
  hdim := by
    change Module.finrank ℝ (Euc (2 * n + 1)) = Module.finrank ℝ (Euc d) + r
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    exact B.hn
  f := cylMap B
  isImmersion := isImmersion_cylMap B
  screen := cylDomScreen B
  ξ := cylDomXi B
  contMDiff_ξ := contMDiff_cylDomXi B
  N := cylAmbN B
  contMDiff_N := contMDiff_cylAmbN B
  span_ξ := span_cylDomXi_eq_radical B
  isCompl_screen := isCompl_cylDomScreen B
  metric_ξ_N i j q := by
    rw [heisSasMetric_apply, mfderiv_cylDomXi B]
    exact (heisMetricCLM_heisHorizLiftVec n B.ε (cylMap B q) _ _).trans (B.hxi0_n0 i j q)
  metric_N_N i j q := by
    rw [heisSasMetric_apply]
    refine (heisMetricCLM_heisHorizLiftVec n B.ε (cylMap B q) _ _).trans ?_
    dsimp only [cylN0]
    rw [heisBaseMetric_heisBaseJ_heisBaseJ]
    exact B.hu0_u0 i j q
  ortho_screen_N := ortho_cylDomScreen_ambN B
  ζ_mem_screenImage q := ⟨cylDomZeta B q, cylDomZeta_mem_domScreen B q,
    ofTangAmb_injective ((mfderiv_cylDomZeta B q).trans
      (by rw [heisenbergIndefiniteSasakian_ζ]; rfl))⟩
  φ_ξ_mem_screenImage i q := by
    refine ⟨-cylDomV B i q, Submodule.neg_mem _ (cylDomV_mem_domScreen B i q), ?_⟩
    refine ofTangAmb_injective ?_
    rw [map_neg, ofTangAmb_neg]
    change -ofTangAmb (mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylMap B) q (cylDomV B i q)) =
      ofTangAmb ((heisenbergIndefiniteSasakian n B.ε B.hε B.hneg).φ (cylMap B q)
        (mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylMap B) q (cylDomXi B i q)))
    rw [mfderiv_cylDomV B, ofTangAmb_heisSasPhi, mfderiv_cylDomXi B, heisPhi_heisHorizLiftVec]
    dsimp only [cylV0]
    rw [heisHorizLiftVec_neg, neg_neg]
  φ_N_mem_screenImage i q := by
    refine ⟨-cylDomU B i q, Submodule.neg_mem _ (cylDomU_mem_domScreen B i q), ?_⟩
    refine ofTangAmb_injective ?_
    rw [map_neg, ofTangAmb_neg]
    change -ofTangAmb (mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylMap B) q (cylDomU B i q)) =
      ofTangAmb ((heisenbergIndefiniteSasakian n B.ε B.hε B.hneg).φ (cylMap B q) (cylAmbN B i q))
    rw [mfderiv_cylDomU B, ofTangAmb_heisSasPhi]
    change _ = heisPhi n B.ε (cylMap B q) (heisHorizLiftVec n B.ε (cylMap B q) (cylN0 B i q.1))
    rw [heisPhi_heisHorizLiftVec]
    dsimp only [cylN0]
    rw [heisBaseJ_apply_heisBaseJ, heisHorizLiftVec_neg]

@[simp] theorem cylRigging_f : (cylRigging B).f = cylMap B := by rfl
@[simp] theorem cylRigging_screen : (cylRigging B).screen = cylDomScreen B := by rfl
@[simp] theorem cylRigging_ξ : (cylRigging B).ξ = cylDomXi B := by rfl
@[simp] theorem cylRigging_N : (cylRigging B).N = cylAmbN B := by rfl

/-- Identification of `(cylRigging B).ζ q` with `cylDomZeta B q`. -/
@[simp] theorem cylRigging_ζ (q : B.U) : (cylRigging B).ζ q = cylDomZeta B q := by
  apply (isImmersion_cylMap B).mfderiv_injective (by simp) q
  have h := (cylRigging B).mfderiv_ζ q
  rw [cylRigging_f, heisenbergIndefiniteSasakian_ζ] at h
  rw [h]
  exact ofTangAmb_injective (mfderiv_cylDomZeta B q).symm

/-- Identification of `(cylRigging B).V i q` with `cylDomV B i q`. -/
@[simp] theorem cylRigging_V (i : Fin r) (q : B.U) : (cylRigging B).V i q = cylDomV B i q := by
  apply (isImmersion_cylMap B).mfderiv_injective (by simp) q
  have h := congrArg ofTangAmb ((cylRigging B).mfderiv_V i q)
  rw [ofTangAmb_neg, ofTangAmb_heisSasPhi] at h
  refine ofTangAmb_injective (h.trans ?_)
  change -heisPhi n B.ε (cylMap B q)
      (ofTangAmb (mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylMap B) q (cylDomXi B i q))) =
    ofTangAmb (mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylMap B) q (cylDomV B i q))
  rw [mfderiv_cylDomXi B, mfderiv_cylDomV B, heisPhi_heisHorizLiftVec]
  dsimp only [cylV0]
  rw [heisHorizLiftVec_neg]

/-- Identification of `(cylRigging B).U i q` with `cylDomU B i q`. -/
@[simp] theorem cylRigging_U (i : Fin r) (q : B.U) : (cylRigging B).U i q = cylDomU B i q := by
  apply (isImmersion_cylMap B).mfderiv_injective (by simp) q
  have h := congrArg ofTangAmb ((cylRigging B).mfderiv_U i q)
  rw [ofTangAmb_neg, ofTangAmb_heisSasPhi] at h
  refine ofTangAmb_injective (h.trans ?_)
  change -heisPhi n B.ε (cylMap B q) (heisHorizLiftVec n B.ε (cylMap B q) (cylN0 B i q.1)) =
    ofTangAmb (mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylMap B) q (cylDomU B i q))
  rw [mfderiv_cylDomU B, heisPhi_heisHorizLiftVec]
  dsimp only [cylN0]
  rw [heisBaseJ_apply_heisBaseJ, heisHorizLiftVec_neg, neg_neg]

private lemma diffAt_cylXi0 (i : Fin r) (q : B.U) : DifferentiableAt ℝ (B.xi0 i) q.1 :=
  ((B.hxi0_smooth i).contDiffAt (B.U.isOpen.mem_nhds q.2)).differentiableAt (by simp)

private lemma diffAt_cylU0 (i : Fin r) (q : B.U) : DifferentiableAt ℝ (B.u0 i) q.1 :=
  ((B.hu0_smooth i).contDiffAt (B.U.isOpen.mem_nhds q.2)).differentiableAt (by simp)

private lemma diffAt_cylN0 (i : Fin r) (q : B.U) : DifferentiableAt ℝ (cylN0 B i) q.1 :=
  (heisBaseJ n).differentiableAt.comp q.1 (diffAt_cylU0 B i q)

private lemma fderiv_cylN0_eq (i : Fin r) (q : B.U) (w : Euc d) :
    fderiv ℝ (cylN0 B i) q.1 w = heisBaseJ n (fderiv ℝ (B.u0 i) q.1 w) := by
  change fderiv ℝ (heisBaseJ n ∘ B.u0 i) q.1 w = _
  rw [fderiv_comp q.1 (heisBaseJ n).differentiableAt (diffAt_cylU0 B i q),
    ContinuousLinearMap.fderiv]
  rfl

/-- Derivative of `B.xi0 i` along `cylLiftDom B w w₀` reduces to the derivative along `w`. -/
theorem fderiv_xi0_cylLiftDom (i : Fin r) (q : B.U) (w : Euc d → Euc d)
    (w₀ : Euc d → Euc (2 * n)) :
    fderiv ℝ (B.xi0 i) q.1 (cylLiftDom B w w₀ q.1) = fderiv ℝ (B.xi0 i) q.1 (w q.1) := by
  rw [cylLiftDom_def, map_add, map_smul, B.hxi0_iz i q, smul_zero, add_zero]

/-- Derivative of `B.u0 i` along `cylLiftDom B w w₀` reduces to the derivative along `w`. -/
theorem fderiv_u0_cylLiftDom (i : Fin r) (q : B.U) (w : Euc d → Euc d)
    (w₀ : Euc d → Euc (2 * n)) :
    fderiv ℝ (B.u0 i) q.1 (cylLiftDom B w w₀ q.1) = fderiv ℝ (B.u0 i) q.1 (w q.1) := by
  rw [cylLiftDom_def, map_add, map_smul, B.hu0_iz i q, smul_zero, add_zero]

/-- Horizontal formula for `nullSecondFundForm` on `cylRigging B`. -/
theorem cylRigging_nullSecondFundForm_of_horiz (i : Fin r) (q : B.U)
    {u v : TangentSpace (𝓡 d) q} {u₀ v₀ : Euc (2 * n)}
    (hu : ofTangAmb (mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylMap B) q u) =
      heisHorizLiftVec n B.ε (cylMap B q) u₀)
    (hv : ofTangAmb (mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylMap B) q v) =
      heisHorizLiftVec n B.ε (cylMap B q) v₀) :
    (cylRigging B).nullSecondFundForm i q u v =
      -heisBaseMetric n B.ε (fderiv ℝ (B.xi0 i) q.1 (ofTangOpen u)) v₀ := by
  rw [CoisotropicNullRigging.nullSecondFundForm_def]
  refine (congrArg Neg.neg (heisSasMetric_apply B.ε B.hε B.hneg ((cylRigging B).f q) _ _)).trans ?_
  have hcov := (congrArg (fun D : CovariantDerivative (𝓡 d) (Euc (2 * n + 1))
        (PullbackAmbientTangent (I := 𝓡 d) (J := 𝓡 (2 * n + 1)) (cylRigging B).f) ↦
      ofPullback (D (fun y ↦ mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylRigging B).f y
        ((cylRigging B).ξ i y)) q u)) (cylRigging B).covBar_def).trans
    (covBar_heisHorizLift_of_mfderiv B.ε B.hε B.hneg (cylMap B) (diffAt_cylXi0 B i q)
      (s := fun y ↦ mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylMap B) y (cylDomXi B i y))
      (fun y ↦ mfderiv_cylDomXi B i y) hu)
  change -(heisMetricCLM n B.ε (cylMap B q)
    (ofTangAmb (mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylMap B) q v))
    (ofPullback ((cylRigging B).covBar
      (fun y ↦ mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylRigging B).f y ((cylRigging B).ξ i y)) q u))) = _
  rw [hv, hcov, map_sub, map_smul, heisMetricCLM_heisHorizLiftVec,
    heisMetricCLM_heisHorizLiftVec_heisZeta, smul_zero, sub_zero, heisBaseMetric_comm]

/-- Horizontal formula for `screenSecondFundForm` on `cylRigging B`. -/
theorem cylRigging_screenSecondFundForm_of_horiz (i : Fin r) (q : B.U)
    {u v : TangentSpace (𝓡 d) q} {u₀ v₀ : Euc (2 * n)}
    (hu : ofTangAmb (mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylMap B) q u) =
      heisHorizLiftVec n B.ε (cylMap B q) u₀)
    (hv : ofTangAmb (mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylMap B) q v) =
      heisHorizLiftVec n B.ε (cylMap B q) v₀)
    (hv_scr : v ∈ cylDomScreen B q) :
    (cylRigging B).screenSecondFundForm i q u v =
      -heisBaseMetric n B.ε (heisBaseJ n (fderiv ℝ (B.u0 i) q.1 (ofTangOpen u))) v₀ := by
  have hw := (cylRigging B).weingarten_eq i q u
  let fv : TangentSpace (𝓡 (2 * n + 1)) ((cylRigging B).f q) :=
    mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylRigging B).f q v
  have hpair := congrArg (fun w ↦
    (((heisenbergIndefiniteSasakian n B.ε B.hε B.hneg).metric ((cylRigging B).f q)).flip fv) w) hw
  have hN_v (j : Fin r) :
      (heisenbergIndefiniteSasakian n B.ε B.hε B.hneg).metric ((cylRigging B).f q)
        ((cylRigging B).N j q) fv = 0 := by
    rw [(heisenbergIndefiniteSasakian n B.ε B.hε B.hneg).metric.apply_comm]
    exact ortho_cylDomScreen_ambN B j q v hv_scr
  simp only [map_add, map_neg, map_sum, map_smul, ContinuousLinearMap.flip_apply, hN_v, smul_zero,
    Finset.sum_const_zero, add_zero] at hpair
  change (heisenbergIndefiniteSasakian n B.ε B.hε B.hneg).metric ((cylRigging B).f q)
      ((cylRigging B).covBar ((cylRigging B).N i) q u) fv =
    -(heisenbergIndefiniteSasakian n B.ε B.hε B.hneg).metric ((cylRigging B).f q)
      (mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylRigging B).f q ((cylRigging B).nullShapeOp i q u)) fv
    at hpair
  have hscr_eq : (cylRigging B).screenSecondFundForm i q u v =
      -(heisenbergIndefiniteSasakian n B.ε B.hε B.hneg).metric ((cylRigging B).f q)
        ((cylRigging B).covBar ((cylRigging B).N i) q u) fv := by
    rw [CoisotropicNullRigging.screenSecondFundForm_def, inducedMetricCLM_apply]
    dsimp only [fv] at hpair ⊢
    linarith
  rw [hscr_eq]
  refine (congrArg Neg.neg (heisSasMetric_apply B.ε B.hε B.hneg ((cylRigging B).f q) _ _)).trans ?_
  have hcov := (congrArg (fun D : CovariantDerivative (𝓡 d) (Euc (2 * n + 1))
        (PullbackAmbientTangent (I := 𝓡 d) (J := 𝓡 (2 * n + 1)) (cylRigging B).f) ↦
      ofPullback (D ((cylRigging B).N i) q u)) (cylRigging B).covBar_def).trans
    (covBar_heisHorizLift_of_mfderiv B.ε B.hε B.hneg (cylMap B) (diffAt_cylN0 B i q)
      (s := cylAmbN B i) (fun _ ↦ rfl) hu)
  change -(heisMetricCLM n B.ε (cylMap B q)
    (ofPullback ((cylRigging B).covBar ((cylRigging B).N i) q u))
    (ofTangAmb (mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylMap B) q v))) = _
  rw [hcov, hv, map_sub, sub_apply, map_smul, smul_apply, heisMetricCLM_heisHorizLiftVec,
    heisMetricCLM_heisZeta_heisHorizLiftVec, smul_zero, sub_zero, fderiv_cylN0_eq B]

/-- Horizontal formula for `transversalForm` on `cylRigging B`. -/
theorem cylRigging_transversalForm_of_horiz (i j : Fin r) (q : B.U)
    {u : TangentSpace (𝓡 d) q} {u₀ : Euc (2 * n)}
    (hu : ofTangAmb (mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylMap B) q u) =
      heisHorizLiftVec n B.ε (cylMap B q) u₀) :
    (cylRigging B).transversalForm i j q u =
      heisBaseMetric n B.ε (heisBaseJ n (fderiv ℝ (B.u0 i) q.1 (ofTangOpen u))) (B.xi0 j q.1) := by
  rw [CoisotropicNullRigging.transversalForm_def]
  refine (heisSasMetric_apply B.ε B.hε B.hneg ((cylRigging B).f q) _ _).trans ?_
  have hcov := (congrArg (fun D : CovariantDerivative (𝓡 d) (Euc (2 * n + 1))
        (PullbackAmbientTangent (I := 𝓡 d) (J := 𝓡 (2 * n + 1)) (cylRigging B).f) ↦
      ofPullback (D ((cylRigging B).N i) q u)) (cylRigging B).covBar_def).trans
    (covBar_heisHorizLift_of_mfderiv B.ε B.hε B.hneg (cylMap B) (diffAt_cylN0 B i q)
      (s := cylAmbN B i) (fun _ ↦ rfl) hu)
  change heisMetricCLM n B.ε (cylMap B q)
    (ofPullback ((cylRigging B).covBar ((cylRigging B).N i) q u))
    (ofTangAmb (mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylMap B) q (cylDomXi B j q))) = _
  rw [hcov, mfderiv_cylDomXi B, map_sub, sub_apply, map_smul, smul_apply,
    heisMetricCLM_heisHorizLiftVec, heisMetricCLM_heisZeta_heisHorizLiftVec, smul_zero, sub_zero,
    fderiv_cylN0_eq B]

/-- Horizontal formula for the radical shape-operator pairing `θ_i(A_{N_k} u)` on
`cylRigging B`. -/
theorem cylRigging_oneFormTheta_nullShapeOp_of_horiz (i k : Fin r) (q : B.U)
    {u : TangentSpace (𝓡 d) q} {u₀ : Euc (2 * n)}
    (hu : ofTangAmb (mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylMap B) q u) =
      heisHorizLiftVec n B.ε (cylMap B q) u₀) :
    (cylRigging B).oneFormTheta i q ((cylRigging B).nullShapeOp k q u) =
      -heisBaseMetric n B.ε (fderiv ℝ (B.u0 k) q.1 (ofTangOpen u)) (B.u0 i q.1) := by
  let S := heisenbergIndefiniteSasakian n B.ε B.hε B.hneg
  have hw := (cylRigging B).weingarten_eq k q u
  have hpair := congrArg (fun w ↦
    S.metric ((cylRigging B).f q) w ((cylRigging B).N i q)) hw
  simp only [map_add, add_apply, map_neg, neg_apply, map_sum, FunLike.coe_sum, Finset.sum_apply,
    map_smul, smul_apply, smul_eq_mul] at hpair
  have hNN (j : Fin r) :
      S.metric ((cylRigging B).f q) ((cylRigging B).N j q) ((cylRigging B).N i q) = 0 :=
    (cylRigging B).metric_N_N j i q
  simp only [hNN, mul_zero, Finset.sum_const_zero, add_zero] at hpair
  have hθ : S.metric ((cylRigging B).f q)
      (mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylRigging B).f q ((cylRigging B).nullShapeOp k q u))
      ((cylRigging B).N i q) =
      (cylRigging B).oneFormTheta i q ((cylRigging B).nullShapeOp k q u) := rfl
  have hcov := (congrArg (fun D : CovariantDerivative (𝓡 d) (Euc (2 * n + 1))
        (PullbackAmbientTangent (I := 𝓡 d) (J := 𝓡 (2 * n + 1)) (cylRigging B).f) ↦
      ofPullback (D ((cylRigging B).N k) q u)) (cylRigging B).covBar_def).trans
    (covBar_heisHorizLift_of_mfderiv B.ε B.hε B.hneg (cylMap B) (diffAt_cylN0 B k q)
      (s := cylAmbN B k) (fun _ ↦ rfl) hu)
  have hmetric :
      S.metric ((cylRigging B).f q) ((cylRigging B).covBar ((cylRigging B).N k) q u)
        ((cylRigging B).N i q) =
        heisBaseMetric n B.ε (fderiv ℝ (B.u0 k) q.1 (ofTangOpen u)) (B.u0 i q.1) := by
    refine (heisSasMetric_apply B.ε B.hε B.hneg ((cylRigging B).f q) _ _).trans ?_
    change heisMetricCLM n B.ε (cylMap B q)
      (ofPullback ((cylRigging B).covBar ((cylRigging B).N k) q u))
      (ofTangAmb (cylAmbN B i q)) = _
    rw [hcov]
    change heisMetricCLM n B.ε (cylMap B q)
      (heisHorizLiftVec n B.ε (cylMap B q) (fderiv ℝ (cylN0 B k) q.1 (ofTangOpen u)) -
        heisBaseMetric n B.ε u₀ (heisBaseJ n (cylN0 B k q.1)) • heisZeta n (cylMap B q))
      (heisHorizLiftVec n B.ε (cylMap B q) (cylN0 B i q.1)) = _
    rw [map_sub, sub_apply, map_smul, smul_apply, heisMetricCLM_heisHorizLiftVec,
      heisMetricCLM_heisZeta_heisHorizLiftVec, smul_zero, sub_zero, fderiv_cylN0_eq B]
    dsimp only [cylN0]
    exact heisBaseMetric_heisBaseJ_heisBaseJ n B.ε _ _
  rw [← hmetric]
  linarith

private def cylHorizDom (q : B.U) : (Fin r ⊕ Fin r ⊕ Fin r) → TangentSpace (𝓡 d) q
  | Sum.inl a => (cylRigging B).ξ a q
  | Sum.inr (Sum.inl a) => (cylRigging B).V a q
  | Sum.inr (Sum.inr a) => (cylRigging B).U a q

/-- Domain horizontal representative indexed by `Fin r ⊕ Fin r ⊕ Fin r` (`wXi`, `wV`, `wU`). -/
@[expose] def cylHorizRaw (q : B.U) : (Fin r ⊕ Fin r ⊕ Fin r) → Euc d
  | Sum.inl a => B.wXi a q.1
  | Sum.inr (Sum.inl a) => B.wV a q.1
  | Sum.inr (Sum.inr a) => B.wU a q.1

@[simp] theorem cylHorizRaw_inl (q : B.U) (a : Fin r) :
    cylHorizRaw B q (Sum.inl a) = B.wXi a q.1 := rfl

@[simp] theorem cylHorizRaw_inr_inl (q : B.U) (a : Fin r) :
    cylHorizRaw B q (Sum.inr (Sum.inl a)) = B.wV a q.1 := rfl

@[simp] theorem cylHorizRaw_inr_inr (q : B.U) (a : Fin r) :
    cylHorizRaw B q (Sum.inr (Sum.inr a)) = B.wU a q.1 := rfl

private def cylHorizBase (q : B.U) : (Fin r ⊕ Fin r ⊕ Fin r) → Euc (2 * n)
  | Sum.inl a => B.xi0 a q.1
  | Sum.inr (Sum.inl a) => cylV0 B a q.1
  | Sum.inr (Sum.inr a) => B.u0 a q.1

private lemma mfderiv_cylHorizDom (q : B.U) (A : Fin r ⊕ Fin r ⊕ Fin r) :
    ofTangAmb (mfderiv (𝓡 d) (𝓡 (2 * n + 1)) (cylMap B) q (cylHorizDom B q A)) =
      heisHorizLiftVec n B.ε (cylMap B q) (cylHorizBase B q A) := by
  rcases A with a | a | a
  · exact mfderiv_cylDomXi B a q
  · dsimp only [cylHorizDom, cylHorizBase]; rw [cylRigging_V B]; exact mfderiv_cylDomV B a q
  · dsimp only [cylHorizDom, cylHorizBase]; rw [cylRigging_U B]; exact mfderiv_cylDomU B a q

private lemma fderiv_xi0_cylHorizDom (i : Fin r) (q : B.U) (A : Fin r ⊕ Fin r ⊕ Fin r) :
    fderiv ℝ (B.xi0 i) q.1 (ofTangOpen (cylHorizDom B q A)) =
      fderiv ℝ (B.xi0 i) q.1 (cylHorizRaw B q A) := by
  rcases A with a | a | a
  · exact fderiv_xi0_cylLiftDom B i q (B.wXi a) (B.xi0 a)
  · dsimp only [cylHorizDom, cylHorizRaw]; rw [cylRigging_V B]
    exact fderiv_xi0_cylLiftDom B i q (B.wV a) (cylV0 B a)
  · dsimp only [cylHorizDom, cylHorizRaw]; rw [cylRigging_U B]
    exact fderiv_xi0_cylLiftDom B i q (B.wU a) (B.u0 a)

private lemma fderiv_u0_cylHorizDom (i : Fin r) (q : B.U) (A : Fin r ⊕ Fin r ⊕ Fin r) :
    fderiv ℝ (B.u0 i) q.1 (ofTangOpen (cylHorizDom B q A)) =
      fderiv ℝ (B.u0 i) q.1 (cylHorizRaw B q A) := by
  rcases A with a | a | a
  · exact fderiv_u0_cylLiftDom B i q (B.wXi a) (B.xi0 a)
  · dsimp only [cylHorizDom, cylHorizRaw]; rw [cylRigging_V B]
    exact fderiv_u0_cylLiftDom B i q (B.wV a) (cylV0 B a)
  · dsimp only [cylHorizDom, cylHorizRaw]; rw [cylRigging_U B]
    exact fderiv_u0_cylLiftDom B i q (B.wU a) (B.u0 a)

/-- General criterion for `IsContactScreenConformalWith φ` on a Boothby–Wang cylinder `B`. -/
theorem isContactScreenConformalWith_cylRigging {φ : Fin r → B.U → ℝ}
    (hφ_smooth : ∀ i, ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (φ i))
    (h_rad_right : ∀ (i b : Fin r) (q : B.U) (A : Fin r ⊕ Fin r ⊕ Fin r),
      heisBaseMetric n B.ε (fderiv ℝ (B.xi0 i) q.1 (cylHorizRaw B q A)) (B.xi0 b q.1) = 0)
    (h_rad_left_V : ∀ (i a b : Fin r) (q : B.U),
      heisBaseMetric n B.ε (heisBaseJ n (fderiv ℝ (B.u0 i) q.1 (B.wXi a q.1))) (cylV0 B b q.1) =
        φ i q * heisBaseMetric n B.ε (fderiv ℝ (B.xi0 i) q.1 (B.wXi a q.1)) (cylV0 B b q.1))
    (h_rad_left_U : ∀ (i a b : Fin r) (q : B.U),
      heisBaseMetric n B.ε (heisBaseJ n (fderiv ℝ (B.u0 i) q.1 (B.wXi a q.1))) (B.u0 b q.1) =
        φ i q * heisBaseMetric n B.ε (fderiv ℝ (B.xi0 i) q.1 (B.wXi a q.1)) (B.u0 b q.1))
    (h_scr_V : ∀ (i a : Fin r) (q : B.U),
      heisBaseJ n (fderiv ℝ (B.u0 i) q.1 (B.wV a q.1)) =
        φ i q • fderiv ℝ (B.xi0 i) q.1 (B.wV a q.1))
    (h_scr_U : ∀ (i a : Fin r) (q : B.U),
      heisBaseJ n (fderiv ℝ (B.u0 i) q.1 (B.wU a q.1)) =
        φ i q • fderiv ℝ (B.xi0 i) q.1 (B.wU a q.1)) :
    (cylRigging B).IsContactScreenConformalWith φ := by
  rw [ContactCoisotropicRigging.isContactScreenConformalWith_iff]
  refine ⟨hφ_smooth, fun i q u v ↦ ?_⟩
  rw [← (cylRigging B).screenProj_projPBar, (cylRigging B).screenSecondFundForm_screenProj_right]
  have hproj (w : TangentSpace (𝓡 d) q) :
      ∃ c : (Fin r ⊕ Fin r ⊕ Fin r) → ℝ,
        (cylRigging B).projPBar q w = ∑ A, c A • cylHorizDom B q A := by
    obtain ⟨cXi, cV, cU, cZ, hw⟩ := cylDomBasis_exists_coords B q w
    refine ⟨fun | Sum.inl a => cXi a | Sum.inr (Sum.inl a) => cV a | Sum.inr (Sum.inr a) => cU a,
      ?_⟩
    have hXi (a : Fin r) : cylDomXi B a q = (cylRigging B).ξ a q := rfl
    simp_rw [hXi, ← cylRigging_V B, ← cylRigging_U B, ← cylRigging_ζ B] at hw
    rw [hw]
    simp only [map_add, map_sum, map_smul, (cylRigging B).projPBar_ξ, (cylRigging B).projPBar_V,
      (cylRigging B).projPBar_U, (cylRigging B).projPBar_ζ, smul_zero, add_zero,
      Fintype.sum_sum_type, cylHorizDom]
  obtain ⟨cu, hcu⟩ := hproj u
  obtain ⟨cv, hcv⟩ := hproj v
  rw [hcu]
  simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  simp_rw [hcv, map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun C _ ↦ ?_
  suffices hpair : (cylRigging B).screenSecondFundForm i q (cylHorizDom B q A) (cylHorizDom B q C) =
      φ i q * (cylRigging B).nullSecondFundForm i q (cylHorizDom B q A) (cylHorizDom B q C) by
    rw [hpair]; ring
  rcases C with b | b | b
  · change (cylRigging B).screenSecondFundForm i q (cylHorizDom B q A) ((cylRigging B).ξ b q) =
      φ i q * (cylRigging B).nullSecondFundForm i q (cylHorizDom B q A) ((cylRigging B).ξ b q)
    rw [(cylRigging B).screenSecondFundForm_ξ_right,
      show (cylRigging B).ξ b q = cylDomXi B b q from rfl,
      cylRigging_nullSecondFundForm_of_horiz B i q (mfderiv_cylHorizDom B q A)
        (mfderiv_cylDomXi B b q),
      fderiv_xi0_cylHorizDom B i q A, h_rad_right i b q A, neg_zero, mul_zero]
  · have hC_scr : cylHorizDom B q (Sum.inr (Sum.inl b)) ∈ cylDomScreen B q := by
      change (cylRigging B).V b q ∈ cylDomScreen B q
      rw [cylRigging_V B]; exact cylDomV_mem_domScreen B b q
    rw [cylRigging_screenSecondFundForm_of_horiz B i q (mfderiv_cylHorizDom B q A)
        (mfderiv_cylHorizDom B q (Sum.inr (Sum.inl b))) hC_scr,
      cylRigging_nullSecondFundForm_of_horiz B i q (mfderiv_cylHorizDom B q A)
        (mfderiv_cylHorizDom B q (Sum.inr (Sum.inl b))),
      fderiv_u0_cylHorizDom B, fderiv_xi0_cylHorizDom B]
    change -heisBaseMetric n B.ε (heisBaseJ n (fderiv ℝ (B.u0 i) q.1 (cylHorizRaw B q A)))
        (cylV0 B b q.1) =
      φ i q * -heisBaseMetric n B.ε (fderiv ℝ (B.xi0 i) q.1 (cylHorizRaw B q A)) (cylV0 B b q.1)
    rcases A with a | a | a
    · rw [cylHorizRaw_inl, h_rad_left_V i a b q]; ring
    · rw [cylHorizRaw_inr_inl, h_scr_V i a q, heisBaseMetric_smul_left]; ring
    · rw [cylHorizRaw_inr_inr, h_scr_U i a q, heisBaseMetric_smul_left]; ring
  · have hC_scr : cylHorizDom B q (Sum.inr (Sum.inr b)) ∈ cylDomScreen B q := by
      change (cylRigging B).U b q ∈ cylDomScreen B q
      rw [cylRigging_U B]; exact cylDomU_mem_domScreen B b q
    rw [cylRigging_screenSecondFundForm_of_horiz B i q (mfderiv_cylHorizDom B q A)
        (mfderiv_cylHorizDom B q (Sum.inr (Sum.inr b))) hC_scr,
      cylRigging_nullSecondFundForm_of_horiz B i q (mfderiv_cylHorizDom B q A)
        (mfderiv_cylHorizDom B q (Sum.inr (Sum.inr b))),
      fderiv_u0_cylHorizDom B, fderiv_xi0_cylHorizDom B]
    change -heisBaseMetric n B.ε (heisBaseJ n (fderiv ℝ (B.u0 i) q.1 (cylHorizRaw B q A)))
        (B.u0 b q.1) =
      φ i q * -heisBaseMetric n B.ε (fderiv ℝ (B.xi0 i) q.1 (cylHorizRaw B q A)) (B.u0 b q.1)
    rcases A with a | a | a
    · rw [cylHorizRaw_inl, h_rad_left_U i a b q]; ring
    · rw [cylHorizRaw_inr_inl, h_scr_V i a q, heisBaseMetric_smul_left]; ring
    · rw [cylHorizRaw_inr_inr, h_scr_U i a q, heisBaseMetric_smul_left]; ring

end CylinderAPI

end Papers.arxiv_1911_02956

end

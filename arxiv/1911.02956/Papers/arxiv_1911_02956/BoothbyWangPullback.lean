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

public import Papers.arxiv_1911_02956.ContactSubmanifold
public import Papers.arxiv_1911_02956.HeisenbergSpaceForm

import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Boothby–Wang Pullback Connections and Horizontal Lift Covariant Derivatives

Reusable Euclidean open-subset tangent-bundle bridges, horizontal-base embeddings, and pullback
Levi-Civita covariant derivative formulas for immersions into the indefinite Heisenberg Sasakian
space forms `ℝ^{2n+1}_{2q}(-3)` (`heisenbergIndefiniteSasakian`), formalized in Lean with standard
axioms.

## Main declarations

- `Papers.arxiv_1911_02956.Euc`, `coordEuc`, `basisEuc`, `toTangOpen`, `ofTangOpen`, `toTangAmb`,
  `ofTangAmb`, `ofPullback`: Euclidean coordinate projections and tangent/pullback adapters on open
  domains `U : Opens (Euc d)`.
- `Papers.arxiv_1911_02956.contMDiff_open_section`, `contMDiff_pullback_euc`: smooth section
  constructors on open Euclidean domains and ambient tangent pullback bundles.
- `Papers.arxiv_1911_02956.heisEmbedBase`, `heisEmbedBase_add_coordZ_eq_heisHorizLiftVec`:
  horizontal inclusion `ℝ^{2n} → ℝ^{2n+1}` and horizontal-lift splitting.
- `Papers.arxiv_1911_02956.covBar_heisHorizLift_of_mfderiv`: pullback Levi-Civita covariant
  derivative of a horizontal-lift ambient section along a horizontal pushforward.

## Source correspondence

- `main.tex` (`arXiv:1911.02956v1`), Section 3: computational pullback infrastructure supporting
  explicit contact screen conformal examples in `ℝ⁵₂(-3)` and `ℝ⁹₄(-3)`.
-/

public section

noncomputable section

namespace Papers.arxiv_1911_02956

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Filter Function Manifold Module Set
open TauCeti TauCeti.Manifold TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

/-- Ambient Euclidean space `EuclideanSpace ℝ (Fin d)`. -/
abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- `i`-th coordinate projection `Euc d →L[ℝ] ℝ`. -/
@[expose] def coordEuc (d : ℕ) (i : Fin d) : Euc d →L[ℝ] ℝ := EuclideanSpace.proj i

/-- `i`-th standard basis vector of `Euc d`. -/
@[expose] def basisEuc (d : ℕ) (i : Fin d) : Euc d := EuclideanSpace.basisFun (Fin d) ℝ i

@[simp] theorem coordEuc_apply (d : ℕ) (i : Fin d) (v : Euc d) : coordEuc d i v = v i := rfl

@[simp] theorem basisEuc_apply (d : ℕ) (i j : Fin d) :
    basisEuc d i j = if j = i then 1 else 0 := by
  simp [basisEuc, EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]

/-- Identifies a vector in `Euc d` with a tangent vector at `q : U`. -/
@[expose] def toTangOpen {d : ℕ} {U : Opens (Euc d)} {q : U} (v : Euc d) :
    TangentSpace (𝓡 d) q := v

/-- Extracts the underlying `Euc d` vector from a tangent vector at `q : U`. -/
@[expose] def ofTangOpen {d : ℕ} {U : Opens (Euc d)} {q : U} (v : TangentSpace (𝓡 d) q) :
    Euc d := v

theorem ofTangOpen_injective {d : ℕ} {U : Opens (Euc d)} {q : U} :
    Function.Injective (ofTangOpen (d := d) (U := U) (q := q)) := fun _ _ h ↦ h

@[simp] theorem ofTangOpen_toTangOpen {d : ℕ} {U : Opens (Euc d)} {q : U} (v : Euc d) :
    ofTangOpen (toTangOpen (q := q) v) = v := rfl

@[simp] theorem ofTangOpen_zero {d : ℕ} {U : Opens (Euc d)} {q : U} :
    ofTangOpen (0 : TangentSpace (𝓡 d) q) = 0 := rfl

@[simp] theorem ofTangOpen_add {d : ℕ} {U : Opens (Euc d)} {q : U}
    (u v : TangentSpace (𝓡 d) q) : ofTangOpen (u + v) = ofTangOpen u + ofTangOpen v := rfl

@[simp] theorem ofTangOpen_sub {d : ℕ} {U : Opens (Euc d)} {q : U}
    (u v : TangentSpace (𝓡 d) q) : ofTangOpen (u - v) = ofTangOpen u - ofTangOpen v := rfl

@[simp] theorem ofTangOpen_neg {d : ℕ} {U : Opens (Euc d)} {q : U}
    (u : TangentSpace (𝓡 d) q) : ofTangOpen (-u) = -ofTangOpen u := rfl

@[simp] theorem ofTangOpen_smul {d : ℕ} {U : Opens (Euc d)} {q : U} (c : ℝ)
    (u : TangentSpace (𝓡 d) q) : ofTangOpen (c • u) = c • ofTangOpen u := rfl

/-- Identifies a vector in `Euc m` with an ambient tangent vector at `p : Euc m`. -/
@[expose] def toTangAmb {m : ℕ} {p : Euc m} (v : Euc m) : TangentSpace (𝓡 m) p := v

/-- Extracts the underlying `Euc m` vector from an ambient tangent vector at `p : Euc m`. -/
@[expose] def ofTangAmb {m : ℕ} {p : Euc m} (v : TangentSpace (𝓡 m) p) : Euc m := v

theorem ofTangAmb_injective {m : ℕ} {p : Euc m} :
    Function.Injective (ofTangAmb (m := m) (p := p)) := fun _ _ h ↦ h

@[simp] theorem ofTangAmb_toTangAmb {m : ℕ} {p : Euc m} (v : Euc m) :
    ofTangAmb (toTangAmb (p := p) v) = v := rfl

@[simp] theorem ofTangAmb_add {m : ℕ} {p : Euc m} (u v : TangentSpace (𝓡 m) p) :
    ofTangAmb (u + v) = ofTangAmb u + ofTangAmb v := rfl

@[simp] theorem ofTangAmb_sub {m : ℕ} {p : Euc m} (u v : TangentSpace (𝓡 m) p) :
    ofTangAmb (u - v) = ofTangAmb u - ofTangAmb v := rfl

@[simp] theorem ofTangAmb_neg {m : ℕ} {p : Euc m} (u : TangentSpace (𝓡 m) p) :
    ofTangAmb (-u) = -ofTangAmb u := rfl

@[simp] theorem ofTangAmb_smul {m : ℕ} {p : Euc m} (c : ℝ) (u : TangentSpace (𝓡 m) p) :
    ofTangAmb (c • u) = c • ofTangAmb u := rfl

/-- Extracts the underlying `Euc m` vector from a fiber element of `PullbackAmbientTangent f q`. -/
@[expose] def ofPullback {d m : ℕ} {U : Opens (Euc d)} {f : C^∞⟮𝓡 d, U; 𝓡 m, Euc m⟯} {q : U}
    (v : PullbackAmbientTangent (I := 𝓡 d) (J := 𝓡 m) f q) : Euc m := v

@[simp] theorem ofPullback_add {d m : ℕ} {U : Opens (Euc d)} {f : C^∞⟮𝓡 d, U; 𝓡 m, Euc m⟯}
    {q : U} (u v : PullbackAmbientTangent (I := 𝓡 d) (J := 𝓡 m) f q) :
    ofPullback (u + v) = ofPullback u + ofPullback v := rfl

@[simp] theorem ofPullback_smul {d m : ℕ} {U : Opens (Euc d)} {f : C^∞⟮𝓡 d, U; 𝓡 m, Euc m⟯}
    {q : U} (c : ℝ) (u : PullbackAmbientTangent (I := 𝓡 d) (J := 𝓡 m) f q) :
    ofPullback (c • u) = c • ofPullback u := rfl

@[simp] theorem ofPullback_sum {ι : Type*} {d m : ℕ} {U : Opens (Euc d)}
    {f : C^∞⟮𝓡 d, U; 𝓡 m, Euc m⟯} {q : U} (s : Finset ι)
    (g : ι → PullbackAmbientTangent (I := 𝓡 d) (J := 𝓡 m) f q) :
    ofPullback (∑ i ∈ s, g i) = ∑ i ∈ s, ofPullback (g i) := rfl

/-- Smoothness of a tangent section on an open Euclidean subset `U` from smoothness of its
`Euc d`-valued coordinate map. -/
theorem contMDiff_open_section {d : ℕ} {U : Opens (Euc d)}
    {V : Π q : U, TangentSpace (𝓡 d) q}
    (hV : ContMDiff (𝓡 d) (𝓡 d) ∞ (fun q : U ↦ ofTangOpen (V q))) :
    ContMDiff (𝓡 d) (𝓡 d).tangent ∞ (T% V) := by
  intro p
  let e := trivializationAt (Euc d) (TangentSpace (𝓡 d) : U → Type _) p
  have hp : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  rw [e.contMDiffAt_iff (IB := 𝓡 d) (e.mem_source.mpr hp)]
  refine ⟨contMDiffAt_id, (hV p).congr_of_eventuallyEq ?_⟩
  filter_upwards [e.open_baseSet.mem_nhds hp,
    TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
      (I := 𝓡 d) p] with q hq_mem hq
  have h1 := hq (e.continuousLinearMapAt ℝ q (V q))
  rw [e.symmL_continuousLinearMapAt hq_mem (V q)] at h1
  have hsymm_amb (z : Euc d) :
      ((trivializationAt (Euc d) (TangentSpace (𝓡 d)) p.1).symmL ℝ q.1 z : Euc d) = z := by
    rw [TangentBundle.symmL_model_space]; rfl
  have hclm := e.continuousLinearMapAt_apply_of_mem ℝ hq_mem (V q)
  change e.continuousLinearMapAt ℝ q (V q) = (e ⟨q, V q⟩).2 at hclm
  rw [← hclm]
  exact (hsymm_amb _).symm.trans
    (by simpa [TauCeti.Manifold.tangentSpaceOpenEquiv_apply, ofTangOpen] using h1.symm)

/-- Smoothness of a section of `PullbackAmbientTangent f` into `Euc m` from smoothness of its
`Euc m`-valued map. -/
theorem contMDiff_pullback_euc {d m : ℕ} {U : Opens (Euc d)}
    (f : C^∞⟮𝓡 d, U; 𝓡 m, Euc m⟯)
    {s : Π q : U, PullbackAmbientTangent (I := 𝓡 d) (J := 𝓡 m) f q}
    (hs : ContMDiff (𝓡 d) (𝓡 m) ∞ (fun q : U ↦ ofPullback (s q))) :
    ContMDiff (𝓡 d) ((𝓡 d).prod (𝓡 m)) ∞
      (fun q ↦ TotalSpace.mk' (Euc m)
        (E := PullbackAmbientTangent (I := 𝓡 d) (J := 𝓡 m) f) q (s q)) := by
  intro p
  let eN := trivializationAt (Euc m) (TangentSpace (𝓡 m)) (f p)
  have hp : p ∈ (eN.pullback f).baseSet :=
    show f p ∈ eN.baseSet from
      FiberBundle.mem_baseSet_trivializationAt (Euc m) (TangentSpace (𝓡 m)) (f p)
  rw [(eN.pullback f).contMDiffAt_iff (IB := 𝓡 d) ((eN.pullback f).mem_source.mpr hp)]
  refine ⟨contMDiffAt_id, (hs p).congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)⟩
  let v : TangentSpace (𝓡 m) (f q) := s q
  change (eN ⟨f q, v⟩).2 = ofPullback (s q)
  simp [eN]; rfl

/-- Zero-`z` embedding `(x, y) ↦ (x, y, 0)` from `Euc (2 * n)` into `Euc (2 * n + 1)`. -/
def heisEmbedBase (n : ℕ) : Euc (2 * n) →L[ℝ] Euc (2 * n + 1) :=
  ∑ a : Fin n, ((coordX0 n a).smulRight (basisX n a) + (coordY0 n a).smulRight (basisY n a))

theorem heisEmbedBase_apply (n : ℕ) (u₀ : Euc (2 * n)) :
    heisEmbedBase n u₀ =
      ∑ a : Fin n, (coordX0 n a u₀ • basisX n a + coordY0 n a u₀ • basisY n a) := by
  simp [heisEmbedBase]

@[simp] theorem coordX_heisEmbedBase (n : ℕ) (a : Fin n) (u₀ : Euc (2 * n)) :
    coordX n a (heisEmbedBase n u₀) = coordX0 n a u₀ := by
  rw [heisEmbedBase_apply, map_sum]; simp

@[simp] theorem coordY_heisEmbedBase (n : ℕ) (a : Fin n) (u₀ : Euc (2 * n)) :
    coordY n a (heisEmbedBase n u₀) = coordY0 n a u₀ := by
  rw [heisEmbedBase_apply, map_sum]; simp

@[simp] theorem coordZ_heisEmbedBase (n : ℕ) (u₀ : Euc (2 * n)) :
    coordZ n (heisEmbedBase n u₀) = 0 := by
  rw [heisEmbedBase_apply, map_sum]; simp

@[simp] theorem heisProjBase_heisEmbedBase (n : ℕ) (u₀ : Euc (2 * n)) :
    heisProjBase n (heisEmbedBase n u₀) = u₀ :=
  heisBaseVec_ext (fun a ↦ by simp) (fun a ↦ by simp)

@[simp] theorem heisProjBase_basisZ (n : ℕ) : heisProjBase n (basisZ n) = 0 :=
  heisBaseVec_ext (fun a ↦ by simp) (fun a ↦ by simp)

/-- Adding the contact correction `(∑_a ε_a y_a u_{0,x_a}) ∂_z` to `heisEmbedBase n u₀` yields
the Heisenberg horizontal lift `heisHorizLiftVec n ε p u₀`. -/
theorem heisEmbedBase_add_coordZ_eq_heisHorizLiftVec (n : ℕ) (ε : Fin n → ℝ)
    (p : Euc (2 * n + 1)) (u₀ : Euc (2 * n)) :
    heisEmbedBase n u₀ + (∑ a : Fin n, ε a * coordY n a p * coordX0 n a u₀) • basisZ n =
      heisHorizLiftVec n ε p u₀ :=
  heisVec_ext (fun a ↦ by simp) (fun a ↦ by simp) (by simp)

/-- Left additivity of the Heisenberg base metric `heisBaseMetric`. -/
theorem heisBaseMetric_add_left (n : ℕ) (ε : Fin n → ℝ) (u₁ u₂ v : Euc (2 * n)) :
    heisBaseMetric n ε (u₁ + u₂) v = heisBaseMetric n ε u₁ v + heisBaseMetric n ε u₂ v := by
  rw [heisBaseMetric_def, heisBaseMetric_def, heisBaseMetric_def, ← mul_add,
    ← Finset.sum_add_distrib]
  congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [PiLp.add_apply]; ring

/-- Right additivity of the Heisenberg base metric `heisBaseMetric`. -/
theorem heisBaseMetric_add_right (n : ℕ) (ε : Fin n → ℝ) (u v₁ v₂ : Euc (2 * n)) :
    heisBaseMetric n ε u (v₁ + v₂) = heisBaseMetric n ε u v₁ + heisBaseMetric n ε u v₂ := by
  rw [heisBaseMetric_comm, heisBaseMetric_add_left, heisBaseMetric_comm n ε v₁,
    heisBaseMetric_comm n ε v₂]

/-- Left homogeneity of the Heisenberg base metric `heisBaseMetric`. -/
theorem heisBaseMetric_smul_left (n : ℕ) (ε : Fin n → ℝ) (c : ℝ) (u v : Euc (2 * n)) :
    heisBaseMetric n ε (c • u) v = c * heisBaseMetric n ε u v := by
  rw [heisBaseMetric_def, heisBaseMetric_def, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul]; ring

/-- Right homogeneity of the Heisenberg base metric `heisBaseMetric`. -/
theorem heisBaseMetric_smul_right (n : ℕ) (ε : Fin n → ℝ) (c : ℝ) (u v : Euc (2 * n)) :
    heisBaseMetric n ε u (c • v) = c * heisBaseMetric n ε u v := by
  rw [heisBaseMetric_comm, heisBaseMetric_smul_left, heisBaseMetric_comm]

@[simp] theorem heisBaseMetric_neg_left (n : ℕ) (ε : Fin n → ℝ) (u v : Euc (2 * n)) :
    heisBaseMetric n ε (-u) v = -heisBaseMetric n ε u v := by
  simpa using heisBaseMetric_smul_left n ε (-1) u v

@[simp] theorem heisBaseMetric_neg_right (n : ℕ) (ε : Fin n → ℝ) (u v : Euc (2 * n)) :
    heisBaseMetric n ε u (-v) = -heisBaseMetric n ε u v := by
  simpa using heisBaseMetric_smul_right n ε (-1) u v

@[simp] theorem heisBaseMetric_zero_left (n : ℕ) (ε : Fin n → ℝ) (v : Euc (2 * n)) :
    heisBaseMetric n ε 0 v = 0 := by simpa using heisBaseMetric_smul_left n ε 0 0 v

@[simp] theorem heisBaseMetric_zero_right (n : ℕ) (ε : Fin n → ℝ) (u : Euc (2 * n)) :
    heisBaseMetric n ε u 0 = 0 := by simpa using heisBaseMetric_smul_right n ε 0 u 0

/-- Evaluates the metric of `heisenbergIndefiniteSasakian` via `heisMetricCLM`. -/
theorem heisSasMetric_apply {n : ℕ} (ε : Fin n → ℝ) (hε : ∀ a, ε a ^ 2 = 1)
    (hneg : ∃ a, ε a = -1) (p : Euc (2 * n + 1)) (u v : TangentSpace (𝓡 (2 * n + 1)) p) :
    (heisenbergIndefiniteSasakian n ε hε hneg).metric p u v =
      heisMetricCLM n ε p (ofTangAmb u) (ofTangAmb v) := by
  rw [heisenbergIndefiniteSasakian_metric, heisMetric_apply]; rfl

/-- Evaluates the `(1, 1)`-tensor `φ` of `heisenbergIndefiniteSasakian` via `heisPhi`. -/
theorem ofTangAmb_heisSasPhi {n : ℕ} (ε : Fin n → ℝ) (hε : ∀ a, ε a ^ 2 = 1)
    (hneg : ∃ a, ε a = -1) (p : Euc (2 * n + 1)) (u : TangentSpace (𝓡 (2 * n + 1)) p) :
    ofTangAmb ((heisenbergIndefiniteSasakian n ε hε hneg).φ p u) =
      heisPhi n ε p (ofTangAmb u) := by
  rw [heisenbergIndefiniteSasakian_φ]; rfl

/-- Pullback Levi-Civita covariant derivative of a horizontal-lift ambient section along a
horizontal pushforward into `heisenbergIndefiniteSasakian`. -/
theorem covBar_heisHorizLift_of_mfderiv {d n : ℕ} (ε : Fin n → ℝ)
    (hε : ∀ a, ε a ^ 2 = 1) (hneg : ∃ a, ε a = -1) {U : Opens (Euc d)}
    (f : C^∞⟮𝓡 d, U; 𝓡 (2 * n + 1), Euc (2 * n + 1)⟯)
    {Y : Euc d → Euc (2 * n)} {q : U} (hY : DifferentiableAt ℝ Y q.1)
    {s : Π y : U, PullbackAmbientTangent (I := 𝓡 d) (J := 𝓡 (2 * n + 1)) f y}
    (hs : ∀ y : U, ofPullback (s y) = heisHorizLiftVec n ε (f y) (Y y.1))
    {u : TangentSpace (𝓡 d) q} {u₀ : Euc (2 * n)}
    (hu : ofTangAmb (mfderiv (𝓡 d) (𝓡 (2 * n + 1)) f q u) = heisHorizLiftVec n ε (f q) u₀) :
    ofPullback (((heisenbergIndefiniteSasakian n ε hε hneg).metric.leviCivitaConnection
        |>.pullback (𝓡 d) f) s q u) =
      heisHorizLiftVec n ε (f q) (fderiv ℝ Y q.1 (ofTangOpen u)) -
        heisBaseMetric n ε u₀ (heisBaseJ n (Y q.1)) • heisZeta n (f q) := by
  let S := heisenbergIndefiniteSasakian n ε hε hneg
  change ofPullback ((S.metric.leviCivitaConnection.pullback (𝓡 d) f) s q u) = _
  rw [← S.cov_def]
  let covP := S.cov.pullback (𝓡 d) f
  let cx (a : Fin n) : U → ℝ := fun y ↦ (1 / 2 : ℝ) * coordX0 n a (Y y.1)
  let cy (a : Fin n) : U → ℝ := fun y ↦ (1 / 2 : ℝ) * coordY0 n a (Y y.1)
  let sE (a : Fin n) : Π y : U, PullbackAmbientTangent (I := 𝓡 d) (J := 𝓡 (2 * n + 1)) f y :=
    fun y ↦ heisESec n ε a (f y)
  let sF (a : Fin n) : Π y : U, PullbackAmbientTangent (I := 𝓡 d) (J := 𝓡 (2 * n + 1)) f y :=
    fun y ↦ heisFSec n a (f y)
  have hfq : MDifferentiableAt (𝓡 d) (𝓡 (2 * n + 1)) f q :=
    f.contMDiff.mdifferentiable (by simp) q
  have hsub_mdiff : MDifferentiableAt (𝓡 d) (𝓡 d) (Subtype.val : U → Euc d) q :=
    (contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero q
  have hcx_diff (a : Fin n) : MDifferentiableAt (𝓡 d) 𝓘(ℝ) (cx a) q :=
    ((((1 / 2 : ℝ) • coordX0 n a).differentiableAt.comp q.1 hY).mdifferentiableAt).comp q hsub_mdiff
  have hcy_diff (a : Fin n) : MDifferentiableAt (𝓡 d) 𝓘(ℝ) (cy a) q :=
    ((((1 / 2 : ℝ) • coordY0 n a).differentiableAt.comp q.1 hY).mdifferentiableAt).comp q hsub_mdiff
  have hdcx (a : Fin n) :
      mvfderiv (𝓡 d) (cx a) q u = (1 / 2 : ℝ) * coordX0 n a (fderiv ℝ Y q.1 (ofTangOpen u)) := by
    have hcomp : cx a = (((1 / 2 : ℝ) • coordX0 n a) ∘ Y) ∘ (Subtype.val : U → Euc d) := rfl
    rw [hcomp, TauCeti.mvfderiv_comp_apply_of_differentiableAt
      (((1 / 2 : ℝ) • coordX0 n a).differentiableAt.comp q.1 hY) hsub_mdiff u,
      TauCeti.Manifold.mvfderiv_subtype_val_apply,
      fderiv_comp q.1 ((1 / 2 : ℝ) • coordX0 n a).differentiableAt hY,
      ContinuousLinearMap.fderiv]
    rfl
  have hdcy (a : Fin n) :
      mvfderiv (𝓡 d) (cy a) q u = (1 / 2 : ℝ) * coordY0 n a (fderiv ℝ Y q.1 (ofTangOpen u)) := by
    have hcomp : cy a = (((1 / 2 : ℝ) • coordY0 n a) ∘ Y) ∘ (Subtype.val : U → Euc d) := rfl
    rw [hcomp, TauCeti.mvfderiv_comp_apply_of_differentiableAt
      (((1 / 2 : ℝ) • coordY0 n a).differentiableAt.comp q.1 hY) hsub_mdiff u,
      TauCeti.Manifold.mvfderiv_subtype_val_apply,
      fderiv_comp q.1 ((1 / 2 : ℝ) • coordY0 n a).differentiableAt hY,
      ContinuousLinearMap.fderiv]
    rfl
  have hsE_diff (a : Fin n) : MDifferentiableAt (𝓡 d) ((𝓡 d).prod (𝓡 (2 * n + 1)))
      (fun y ↦ TotalSpace.mk' (Euc (2 * n + 1))
        (E := PullbackAmbientTangent (I := 𝓡 d) (J := 𝓡 (2 * n + 1)) f) y (sE a y)) q := by
    refine ((contMDiff_pullback_euc f (s := sE a) ?_) q).mdifferentiableAt (by simp)
    have hE : ContDiff ℝ ∞ (heisE n ε a) := by
      change ContDiff ℝ ∞ (fun p : Euc (2 * n + 1) ↦
        (2 : ℝ) • (basisX n a + (ε a * coordY n a p) • basisZ n))
      fun_prop
    exact (contMDiff_iff_contDiff.mpr hE).comp f.contMDiff
  have hsF_diff (a : Fin n) : MDifferentiableAt (𝓡 d) ((𝓡 d).prod (𝓡 (2 * n + 1)))
      (fun y ↦ TotalSpace.mk' (Euc (2 * n + 1))
        (E := PullbackAmbientTangent (I := 𝓡 d) (J := 𝓡 (2 * n + 1)) f) y (sF a y)) q :=
    ((contMDiff_pullback_euc f (s := sF a) contMDiff_const) q).mdifferentiableAt (by simp)
  let term (a : Fin n) : Π y : U, PullbackAmbientTangent (I := 𝓡 d) (J := 𝓡 (2 * n + 1)) f y :=
    (cx a • sE a) + (cy a • sF a)
  have hterm_diff (a : Fin n) : MDifferentiableAt (𝓡 d) ((𝓡 d).prod (𝓡 (2 * n + 1)))
      (fun y ↦ TotalSpace.mk' (Euc (2 * n + 1))
        (E := PullbackAmbientTangent (I := 𝓡 d) (J := 𝓡 (2 * n + 1)) f) y (term a y)) q :=
    mdifferentiableAt_add_section ((hcx_diff a).smul_section (hsE_diff a))
      ((hcy_diff a).smul_section (hsF_diff a))
  have hs_eq : s = ∑ a : Fin n, term a := by
    funext y
    change ofPullback (s y) = ofPullback ((∑ a : Fin n, term a) y)
    rw [hs y, heisHorizLiftVec_def]
    simp only [term, cx, cy, sE, sF, Finset.sum_apply]
    rfl
  have hsum_eval : covP s q u =
      ∑ a : Fin n, ((cx a q • covP (sE a) q u + mvfderiv (𝓡 d) (cx a) q u • sE a q) +
        (cy a q • covP (sF a) q u + mvfderiv (𝓡 d) (cy a) q u • sF a q)) := by
    rw [hs_eq,
      TauCeti.Manifold.covariantDerivative_sum covP.isCovariantDerivativeOnUniv
        (Set.mem_univ q) (fun a _ ↦ hterm_diff a)]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [term]
    rw [covP.isCovariantDerivativeOnUniv.add ((hcx_diff a).smul_section (hsE_diff a))
        ((hcy_diff a).smul_section (hsF_diff a)) trivial,
      covP.isCovariantDerivativeOnUniv.leibniz (hsE_diff a) (hcx_diff a) trivial,
      covP.isCovariantDerivativeOnUniv.leibniz (hsF_diff a) (hcy_diff a) trivial]
    rfl
  let w : TangentSpace (𝓡 (2 * n + 1)) (f q) := mfderiv (𝓡 d) (𝓡 (2 * n + 1)) f q u
  have hw_frame : w = ∑ b : Fin n, (((1 / 2 : ℝ) * coordX0 n b u₀) • heisESec n ε b (f q) +
      ((1 / 2 : ℝ) * coordY0 n b u₀) • heisFSec n b (f q)) :=
    ofTangAmb_injective (hu.trans (heisHorizLiftVec_def n ε (f q) u₀))
  have hcovE (a : Fin n) :
      ofPullback (covP (sE a) q u) =
        ((1 / 2 : ℝ) * coordY0 n a u₀ * ε a) • heisZeta n (f q) := by
    have hp : (covP (sE a) q u : TangentSpace (𝓡 (2 * n + 1)) (f q)) =
        S.cov (heisESec n ε a) (f q) w :=
      CovariantDerivative.pullback_comp_apply S.cov f hfq
        ((contMDiff_heisE n ε a (f q)).mdifferentiableAt (by simp)) u
    change ofTangAmb (p := f q) (covP (sE a) q u : TangentSpace (𝓡 (2 * n + 1)) (f q)) = _
    rw [hp, hw_frame, map_sum]
    simp only [S, map_add, map_smul, cov_heisE_heisE, cov_heisF_heisE, smul_zero, zero_add,
      smul_ite, smul_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ofTangAmb_smul]
    rfl
  have hcovF (a : Fin n) :
      ofPullback (covP (sF a) q u) =
        (-(1 / 2 : ℝ) * coordX0 n a u₀ * ε a) • heisZeta n (f q) := by
    have hp : (covP (sF a) q u : TangentSpace (𝓡 (2 * n + 1)) (f q)) =
        S.cov (heisFSec n a) (f q) w :=
      CovariantDerivative.pullback_comp_apply S.cov f hfq
        ((contMDiff_heisF n a (f q)).mdifferentiableAt (by simp)) u
    change ofTangAmb (p := f q) (covP (sF a) q u : TangentSpace (𝓡 (2 * n + 1)) (f q)) = _
    rw [hp, hw_frame, map_sum]
    simp only [S, map_add, map_smul, cov_heisE_heisF, cov_heisF_heisF, smul_zero, add_zero,
      smul_ite, smul_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ofTangAmb_smul]
    change (((1 / 2 : ℝ) * coordX0 n a u₀ * -ε a) • heisZeta n (f q)) = _
    congr 1; ring
  have hmain := congrArg ofPullback hsum_eval
  have hsE_of (a : Fin n) : ofPullback (sE a q) = heisE n ε a (f q) := rfl
  have hsF_of (a : Fin n) : ofPullback (sF a q) = heisF n a (f q) := rfl
  simp only [ofPullback_sum, ofPullback_add, ofPullback_smul, hcovE, hcovF, hdcx, hdcy,
    hsE_of, hsF_of] at hmain
  change ofPullback (covP s q u) = _
  rw [hmain]
  have hsplit : ∀ a : Fin n,
      (cx a q • (((1 / 2 : ℝ) * coordY0 n a u₀ * ε a) • heisZeta n (f q)) +
          ((1 / 2 : ℝ) * coordX0 n a (fderiv ℝ Y q.1 (ofTangOpen u))) • heisE n ε a (f q)) +
        (cy a q • ((-(1 / 2 : ℝ) * coordX0 n a u₀ * ε a) • heisZeta n (f q)) +
          ((1 / 2 : ℝ) * coordY0 n a (fderiv ℝ Y q.1 (ofTangOpen u))) • heisF n a (f q)) =
      (((1 / 2 : ℝ) * coordX0 n a (fderiv ℝ Y q.1 (ofTangOpen u))) • heisE n ε a (f q) +
          ((1 / 2 : ℝ) * coordY0 n a (fderiv ℝ Y q.1 (ofTangOpen u))) • heisF n a (f q)) +
        ((cx a q * ((1 / 2 : ℝ) * coordY0 n a u₀ * ε a) +
            cy a q * (-(1 / 2 : ℝ) * coordX0 n a u₀ * ε a)) • heisZeta n (f q)) := fun a ↦ by
    simp only [smul_smul, add_smul]; abel
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, ← heisHorizLiftVec_def, ← Finset.sum_smul, sub_eq_add_neg,
    ← neg_smul]
  congr 2
  rw [heisBaseMetric_def, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only [cx, cy]
  simp only [← coordX0_apply, ← coordY0_apply, coordX0_heisBaseJ, coordY0_heisBaseJ]
  ring

end Papers.arxiv_1911_02956

end

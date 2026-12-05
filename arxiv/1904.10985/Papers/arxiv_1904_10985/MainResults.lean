module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debbie Leung, Andreas Winter, Nengkun Yu,
   "LOCC protocols with bounded width per round optimize convex functions", arXiv:1904.10985,
   https://arxiv.org/abs/1904.10985, DOI: https://doi.org/10.1142/S0129055X21500136. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1904_10985.LOCC
public import Papers.arxiv_1904_10985.Instrument
public import Papers.arxiv_1904_10985.FirstMethod
public import Papers.arxiv_1904_10985.ConvSlim
import Papers.arxiv_1904_10985.Convexity
import Papers.arxiv_1904_10985.DimensionCompress
import Papers.arxiv_1904_10985.TreeSurgery
import Papers.arxiv_1904_10985.POVMExtremal
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Matrix.Normed

/-!
# Main results of Leung, Winter, and Yu (`arXiv:1904.10985`)

This module assembles the headline theorems of Section 3 of Leung, Winter, and Yu
(`arXiv:1904.10985`) together with the Case-1 counterexample for unconditioned Theorem 7 and
non-degenerate 2-party 2-qubit joint non-vacuity witnesses:

- **Theorem 8 (`thm:shared-randomness`)** (`thm_shared_randomness`): exact implementation of any
  terminating `n`-outcome LOCC instrument (total input dim `D₀`, output dims `D_i`) as a finite
  convex combination of `R ≤ ∑ i, D₀^2 * D_i^2 - D₀^2 + 1` terminating slim protocols.
- **Theorem 7 (`thm:mainb`) & convex function optimization**:
  - `thm_mainb_convex`: maximizing any convex function `F` over LOCC instruments is achieved by a
    terminating slim protocol (`≤ d_loc^2` outcomes per measurement).
  - `thm_mainb_ge`, `thm_mainb_ge_finite_depth`: state discrimination by a terminating slim
    protocol with success probability `≥ P.successProb S` (and total width `≤ d^{2ℓ}` for depth
    `ℓ`).
  - `thm_mainb_optimal`, `thm_mainb_optimal_finite_depth`: exact equality `= P.successProb S`
    when `P` is optimal.
  - `thm_mainb_exact_without_optimality_counterexample`: disproof showing that literal exact
    `= t` without optimality fails (`m = 1, d₀ = ![1], n = 2, p = ![1/3, 2/3], t = 1/2`).
- **Theorem 1 (`thm:main`, full finite- and infinite-depth)** (`thm_main`): any terminating
  (possibly infinite-depth) LOCC protocol discriminating a normalized ensemble `S` with success
  probability `t` has an equivalent terminating protocol achieving exact success probability `t`
  with at most `2 * d_loc^2` outcomes per measurement (and `≤ 2^ℓ d^{2ℓ}` total width when `P`
  has depth `≤ ℓ`, via `thm_main_finite_depth`).
- **Joint non-vacuity witnesses**: `twoQubitEnsemble`, `twoQubitProtocol`, and
  `twoQubit_joint_witness`.
-/

public section

namespace Papers.arxiv_1904_10985

open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator ENNReal
open Matrix Finset MeasureTheory

section MainResults

/-! ### 1. Probability averaging witnesses -/

/-- On a probability space, an integrable function `f` takes a value `≥ ∫ f` on any a.e. event. -/
private theorem exists_ae_ge_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {T : Ω → Prop}
    (hf : Integrable f μ) (hT : ∀ᵐ ω ∂μ, T ω) :
    ∃ ω, T ω ∧ ∫ x, f x ∂μ ≤ f ω := by
  by_contra hall
  push Not at hall
  let c : ℝ := ∫ x, f x ∂μ
  let g : Ω → ℝ := fun ω => c - f ω
  have hg_pos : ∀ᵐ ω ∂μ, 0 < g ω := by
    filter_upwards [hT] with ω hω
    exact sub_pos.mpr (hall ω hω)
  have hg_nn : ∀ᵐ ω ∂μ, 0 ≤ g ω := hg_pos.mono fun _ h => h.le
  have hg_int : Integrable g μ := (integrable_const c).sub hf
  have hg_zero : ∫ ω, g ω ∂μ = 0 := by
    dsimp only [g]
    rw [integral_sub (integrable_const c) hf, integral_const, probReal_univ, one_smul, sub_self]
  have hg_ae0 : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hg_nn hg_int).mp hg_zero
  have hbot : ∀ᵐ ω ∂μ, False := by
    filter_upwards [hg_pos, hg_ae0] with ω hpos h0
    have h0' : g ω = 0 := h0
    linarith
  exact hbot.exists.choose_spec

/-- On a probability space, an integrable function `f` takes a value `≤ ∫ f` on any a.e. event. -/
private theorem exists_ae_le_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} {T : Ω → Prop}
    (hf : Integrable f μ) (hT : ∀ᵐ ω ∂μ, T ω) :
    ∃ ω, T ω ∧ f ω ≤ ∫ x, f x ∂μ := by
  obtain ⟨ω, hωT, hle⟩ := exists_ae_ge_integral (f := fun x => -f x) hf.neg hT
  rw [integral_neg] at hle
  exact ⟨ω, hωT, by linarith⟩

/-! ### 2. Theorem 8 (`thm:shared-randomness`): finite shared-randomness implementation -/

/-- **Theorem 8 (`thm:shared-randomness`)**:
every terminating fine-grained LOCC protocol `P` implementing an `n`-outcome instrument with
global input dimension `D₀ = |MultiIdx d₀|` and output dimensions `D : Fin n → ℕ` can be written
as a finite convex combination `ℐ = ∑ j : Fin R, μ j • ℐ^{(j)}` of
`R ≤ ∑ i : Fin n, D₀^2 * (D i)^2 - D₀^2 + 1` instruments implemented by terminating slim protocols
`Q j = P.scaleKraus (c j) (hc0 j) (hcomp j)` satisfying all conditions of Theorem 4. -/
theorem thm_shared_randomness {m n : ℕ} {d₀ : Fin m → ℕ} {D : Fin n → ℕ}
    (P : FineGrainedLOCC m d₀ (Fin n)) (hterm : P.Terminates) (hD : P.HasOutputDims D) :
    ∃ (R : ℕ) (μ : Fin R → ℝ)
      (c : Fin R → List ℕ → ℕ → ℝ) (hc0 : ∀ j v k, 0 ≤ c j v k)
      (hcomp : ∀ j v, P.isLeaf v = false →
        HasSum (fun k => c j v k • ((P.kraus v k)ᴴ * P.kraus v k)) 1),
      let Q : Fin R → FineGrainedLOCC m d₀ (Fin n) := fun j => P.scaleKraus (c j) (hc0 j) (hcomp j)
      let hQD : ∀ j, (Q j).HasOutputDims D := fun j =>
        P.scaleKraus_hasOutputDims hD (c j) (hc0 j) (hcomp j)
      R ≤ (∑ i : Fin n, (Fintype.card (MultiIdx d₀)) ^ 2 * (D i) ^ 2) -
          (Fintype.card (MultiIdx d₀)) ^ 2 + 1 ∧
      (∀ j, 0 < μ j) ∧
      (∑ j : Fin R, μ j = 1) ∧
      (∀ j, (Q j).Terminates) ∧
      (∀ j, (Q j).HasSameTreeStructure P) ∧
      (∀ j v k, (Q j).edgeCP v k = c j v k • P.edgeCP v k) ∧
      (∀ j, (Q j).IsSlim) ∧
      P.instrumentChoi hD = ∑ j : Fin R, μ j • (Q j).instrumentChoi (hQD j) ∧
      (∀ i ρ, P.instrumentMap hD i ρ =
        ∑ j : Fin R, μ j • (Q j).instrumentMap (hQD j) i ρ) := by
  classical
  obtain ⟨Ω, mΩ, ν, hν, cω, hc0ω, hcompω, hae_term, _, _, hslimω, hint_choi, hint_eq, _⟩ :=
    thm_conv_slim_instrument P hterm hD
  let Qω : Ω → FineGrainedLOCC m d₀ (Fin n) := fun ω => P.scaleKraus (cω ω) (hc0ω ω) (hcompω ω)
  let hQDω : ∀ ω, (Qω ω).HasOutputDims D := fun ω =>
    P.scaleKraus_hasOutputDims hD (cω ω) (hc0ω ω) (hcompω ω)
  have hmap_of_choi : ∀ {R : ℕ} (μ : Fin R → ℝ) (idx : Fin R → Ω),
      P.instrumentChoi hD = ∑ j : Fin R, μ j • (Qω (idx j)).instrumentChoi (hQDω (idx j)) →
      ∀ i ρ, P.instrumentMap hD i ρ =
        ∑ j : Fin R, μ j • (Qω (idx j)).instrumentMap (hQDω (idx j)) i ρ := by
    intro R μ idx heq i ρ
    have hi : P.instrumentChoi hD i =
        ∑ j : Fin R, μ j • (Qω (idx j)).instrumentChoi (hQDω (idx j)) i := by
      have h1 := congrFun heq i
      simpa only [Finset.sum_apply, Pi.smul_apply] using h1
    let ev : Matrix (MultiIdx d₀ × Fin (D i)) (MultiIdx d₀ × Fin (D i)) ℂ →ₗ[ℝ]
        Matrix (Fin (D i)) (Fin (D i)) ℂ :=
      { toFun := fun J => ofChoiMatrix J ρ
        map_add' := fun J₁ J₂ => by rw [ofChoiMatrix_add, LinearMap.add_apply]
        map_smul' := fun r J => by
          rw [ofChoiMatrix_real_smul, LinearMap.smul_apply, RingHom.id_apply] }
    simp_rw [FineGrainedLOCC.instrumentMap_eq_ofChoiMatrix]
    change ev (P.instrumentChoi hD i) = ∑ j : Fin R, μ j • ev ((Qω (idx j)).instrumentChoi _ i)
    rw [hi, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.map_smul]
  by_cases hD0 : Fintype.card (MultiIdx d₀) = 0
  · -- Degenerate zero-dimensional input space: `InstrumentChoiSpace` is a subsingleton; `R = 1`.
    have hempty : IsEmpty (MultiIdx d₀) := Fintype.card_eq_zero_iff.mp hD0
    obtain ⟨ω0, hω0⟩ := hae_term.exists
    have hchoi_eq : P.instrumentChoi hD =
        ∑ _ : Fin 1, (1 : ℝ) • (Qω ω0).instrumentChoi (hQDω ω0) := by
      simp only [Fin.sum_univ_one, one_smul]
      funext i; ext ⟨a, _⟩ _; exact hempty.elim a
    refine ⟨1, fun _ => 1, fun _ => cω ω0, fun _ => hc0ω ω0, fun _ => hcompω ω0,
      by omega, fun _ => zero_lt_one, by simp, fun _ => hω0,
      fun _ => P.scaleKraus_hasSameTreeStructure _ _ _,
      fun _ v k => P.scaleKraus_edgeCP _ _ _ v k,
      fun _ => hslimω ω0, hchoi_eq, hmap_of_choi (fun _ => 1) (fun _ => ω0) hchoi_eq⟩
  · -- Non-degenerate input space `D₀ > 0`.
    have : Nonempty (MultiIdx d₀) := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hD0)
    have hDpos : ∃ i : Fin n, 0 < D i := by
      by_contra hall
      push Not at hall
      have hDz : ∀ i : Fin n, D i = 0 := fun i => Nat.eq_zero_of_le_zero (hall i)
      have hzero : ∀ v : {v : List ℕ // P.IsLeafNode v},
          (P.cumKraus v.1)ᴴ * P.cumKraus v.1 = 0 := fun v => by
        have hc0 : Fintype.card (MultiIdx (P.dims v.1)) = 0 := by rw [hD v.1 v.2, hDz]
        have hemp : IsEmpty (MultiIdx (P.dims v.1)) := Fintype.card_eq_zero_iff.mp hc0
        have hK0 : P.cumKraus v.1 = 0 := by ext a b; exact hemp.elim a
        rw [hK0, Matrix.mul_zero]
      have hterm0 : HasSum (fun _ : {v : List ℕ // P.IsLeafNode v} =>
          (0 : Matrix (MultiIdx d₀) (MultiIdx d₀) ℂ)) 1 :=
        ((FineGrainedLOCC.terminates_iff _).mp hterm).congr_fun fun v => (hzero v).symm
      have h01 : (0 : Matrix (MultiIdx d₀) (MultiIdx d₀) ℂ) = 1 := hasSum_zero.unique hterm0
      let a0 : MultiIdx d₀ := Classical.arbitrary _
      have h1 := congrFun (congrFun h01 a0) a0
      simp at h1
    let S_slim : Set (InstrumentChoiSpace (MultiIdx d₀) D) :=
      {J | ∃ ω : Ω, (Qω ω).Terminates ∧ (Qω ω).instrumentChoi (hQDω ω) = J}
    have hmem_ae : ∀ᵐ ω ∂ν, (Qω ω).instrumentChoi (hQDω ω) ∈ S_slim :=
      hae_term.mono fun ω hω => ⟨ω, hω, rfl⟩
    have hmem_hull : P.instrumentChoi hD ∈ convexHull ℝ S_slim := by
      rw [← hint_eq]
      exact mem_convexHull_of_integral hint_choi hmem_ae
    have hsub_aff : S_slim ⊆
        (tpChoiAffine (MultiIdx d₀) D : Set (InstrumentChoiSpace (MultiIdx d₀) D)) := by
      rintro J ⟨ω, hωterm, rfl⟩
      exact (Qω ω).instrumentChoi_mem_tpChoiAffine (hQDω ω) hωterm
    obtain ⟨s, w, hs_sub, hs_card, hw_pos, hw_sum, hw_eq⟩ :=
      caratheodory_affineSubspace hsub_aff hmem_hull
    rw [finrank_direction_tpChoiAffine (MultiIdx d₀) D hDpos] at hs_card
    let emb := s.equivFin.symm
    have hpick : ∀ j : Fin s.card,
        ∃ ω : Ω, (Qω ω).Terminates ∧ (Qω ω).instrumentChoi (hQDω ω) = (emb j).1 :=
      fun j => hs_sub (emb j).2
    let idx : Fin s.card → Ω := fun j => (hpick j).choose
    have hidx_term : ∀ j, (Qω (idx j)).Terminates := fun j => (hpick j).choose_spec.1
    have hidx_choi : ∀ j, (Qω (idx j)).instrumentChoi (hQDω (idx j)) = (emb j).1 :=
      fun j => (hpick j).choose_spec.2
    let μ : Fin s.card → ℝ := fun j => w (emb j).1
    have hchoi_eq : P.instrumentChoi hD =
        ∑ j : Fin s.card, μ j • (Qω (idx j)).instrumentChoi (hQDω (idx j)) := by
      rw [← hw_eq, ← Finset.sum_coe_sort s (fun J => w J • J),
        ← Equiv.sum_comp emb (fun J : {J // J ∈ s} => w J.1 • J.1)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hidx_choi j]
    have hμ_sum : ∑ j : Fin s.card, μ j = 1 := by
      rw [← hw_sum, ← Finset.sum_coe_sort s w]
      exact Equiv.sum_comp emb (fun J : {J // J ∈ s} => w J.1)
    refine ⟨s.card, μ, fun j => cω (idx j), fun j => hc0ω (idx j), fun j => hcompω (idx j),
      hs_card, fun j => hw_pos (emb j).1 (emb j).2, hμ_sum, hidx_term,
      fun j => P.scaleKraus_hasSameTreeStructure _ _ _,
      fun j v k => P.scaleKraus_edgeCP _ _ _ v k,
      fun j => hslimω (idx j), hchoi_eq, hmap_of_choi μ idx hchoi_eq⟩

/-! ### 3. Theorem 7 (`thm:mainb`): convex optimization, state discrimination, and counterexample -/

/-- **Theorem 7 (`thm:mainb`, convex function maximization remark, `main.tex:869-871`)**:
for any terminating `n`-outcome fine-grained LOCC protocol `P` with output dimensions `D` and
any convex function `F` on the affine space `tpChoiAffine (MultiIdx d₀) D` of trace-preserving
instruments, there exists a terminating slim protocol `P'` (with the same tree structure and
proportional edge CP maps) achieving `F (P.instrumentChoi hD) ≤ F (P'.instrumentChoi hD')`. -/
theorem thm_mainb_convex {m n : ℕ} {d₀ : Fin m → ℕ} {D : Fin n → ℕ}
    (P : FineGrainedLOCC m d₀ (Fin n)) (hterm : P.Terminates) (hD : P.HasOutputDims D)
    (F : InstrumentChoiSpace (MultiIdx d₀) D → ℝ)
    (hF : ConvexOn ℝ (tpChoiAffine (MultiIdx d₀) D : Set (InstrumentChoiSpace (MultiIdx d₀) D)) F) :
    ∃ (c : List ℕ → ℕ → ℝ) (hc0 : ∀ v k, 0 ≤ c v k)
      (hcomp : ∀ v, P.isLeaf v = false →
        HasSum (fun k => c v k • ((P.kraus v k)ᴴ * P.kraus v k)) 1),
      let P' := P.scaleKraus c hc0 hcomp
      let hD' := P.scaleKraus_hasOutputDims hD c hc0 hcomp
      P'.Terminates ∧
      P'.HasSameTreeStructure P ∧
      (∀ v k, P'.edgeCP v k = c v k • P.edgeCP v k) ∧
      P'.IsSlim ∧
      F (P.instrumentChoi hD) ≤ F (P'.instrumentChoi hD') := by
  obtain ⟨R, μ, c, hc0, hcomp, _, hμ_pos, hμ_sum, htermQ, _, _, hslimQ, hchoi_eq, _⟩ :=
    thm_shared_randomness P hterm hD
  let Q : Fin R → FineGrainedLOCC m d₀ (Fin n) := fun j => P.scaleKraus (c j) (hc0 j) (hcomp j)
  let hQD : ∀ j, (Q j).HasOutputDims D := fun j =>
    P.scaleKraus_hasOutputDims hD (c j) (hc0 j) (hcomp j)
  have hne : (Finset.univ : Finset (Fin R)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hμ_sum
    exact zero_ne_one hμ_sum
  obtain ⟨jmax, _, hjmax⟩ :=
    Finset.exists_max_image Finset.univ (fun j : Fin R => F ((Q j).instrumentChoi (hQD j))) hne
  have hle : F (P.instrumentChoi hD) ≤ F ((Q jmax).instrumentChoi (hQD jmax)) := by
    calc F (P.instrumentChoi hD)
        = F (∑ j : Fin R, μ j • (Q j).instrumentChoi (hQD j)) := by rw [hchoi_eq]
      _ ≤ ∑ j : Fin R, μ j * F ((Q j).instrumentChoi (hQD j)) := by
          simpa only [smul_eq_mul] using
            hF.map_sum_le (t := Finset.univ) (w := μ) (p := fun j => (Q j).instrumentChoi (hQD j))
              (fun j _ => (hμ_pos j).le) hμ_sum
              (fun j _ => (Q j).instrumentChoi_mem_tpChoiAffine (hQD j) (htermQ j))
      _ ≤ ∑ j : Fin R, μ j * F ((Q jmax).instrumentChoi (hQD jmax)) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hjmax j (Finset.mem_univ j)) (hμ_pos j).le
      _ = F ((Q jmax).instrumentChoi (hQD jmax)) := by
          rw [← Finset.sum_mul, hμ_sum, one_mul]
  exact ⟨c jmax, hc0 jmax, hcomp jmax, htermQ jmax, P.scaleKraus_hasSameTreeStructure _ _ _,
    fun v k => P.scaleKraus_edgeCP _ _ _ v k, hslimQ jmax, hle⟩

/-- **Theorem 7 (`thm:mainb`, sharp unconditional `≥ t` form, arbitrary depth)**:
for any terminating fine-grained LOCC protocol `P` discriminating an ensemble `S`, there exists a
terminating slim protocol `P'` (same tree structure, proportional edge CP maps, `≤ d_loc^2`
outcomes per measurement) achieving `P.successProb S ≤ P'.successProb S`. -/
theorem thm_mainb_ge {m n : ℕ} {d₀ : Fin m → ℕ}
    (S : StateEnsemble m d₀ n) (P : FineGrainedLOCC m d₀ (Fin n)) (hterm : P.Terminates) :
    ∃ (c : List ℕ → ℕ → ℝ) (hc0 : ∀ v k, 0 ≤ c v k)
      (hcomp : ∀ v, P.isLeaf v = false →
        HasSum (fun k => c v k • ((P.kraus v k)ᴴ * P.kraus v k)) 1),
      let P' := P.scaleKraus c hc0 hcomp
      P'.Terminates ∧
      P'.HasSameTreeStructure P ∧
      (∀ v k, P'.edgeCP v k = c v k • P.edgeCP v k) ∧
      P'.IsSlim ∧
      P.successProb S ≤ P'.successProb S := by
  obtain ⟨Ω, mΩ, μ, hμ, cω, hc0ω, hcompω, hae_term, _, _, hslimω, hsucc⟩ :=
    thm_conv_slim_successProb P hterm
  obtain ⟨hint, hint_eq⟩ := hsucc S
  obtain ⟨ω, hωterm, hle⟩ := exists_ae_ge_integral hint hae_term
  rw [hint_eq] at hle
  exact ⟨cω ω, hc0ω ω, hcompω ω, hωterm, P.scaleKraus_hasSameTreeStructure _ _ _,
    fun v k => P.scaleKraus_edgeCP _ _ _ v k, hslimω ω, hle⟩

/-- **Theorem 7 (`thm:mainb`, finite-depth `≥ t` form with `d^{2ℓ}` total width bound)**:
for any normalized ensemble `S` and any `ℓ`-round LOCC protocol `P`, there exists a terminating
`ℓ`-round slim protocol `P'` with local dimensions `≤ d₀ j`, success probability
`P.successProb S ≤ P'.successProb S`, and at most `d^(2*ℓ)` nonzero leaves
(`d = max_j d₀ j`). -/
theorem thm_mainb_ge_finite_depth {m n : ℕ} {d₀ : Fin m → ℕ}
    (S : StateEnsemble m d₀ n) (hS : S.IsNormalized)
    (P : FineGrainedLOCC m d₀ (Fin n)) (ℓ : ℕ) (hℓ : P.HasDepthAtMost ℓ) :
    ∃ P' : FineGrainedLOCC m d₀ (Fin n),
      P'.Terminates ∧
      P'.HasDepthAtMost ℓ ∧
      P'.IsSlim ∧
      (∀ v j, P'.dims v j ≤ d₀ j) ∧
      P.successProb S ≤ P'.successProb S ∧
      {v : List ℕ | P'.IsLeafNode v ∧ P'.cumKraus v ≠ 0}.Finite ∧
      {v : List ℕ | P'.IsLeafNode v ∧ P'.cumKraus v ≠ 0}.ncard ≤
        (Finset.univ.sup d₀) ^ (2 * ℓ) := by
  obtain ⟨P0, hisLeaf, hout, _, hdims_le, _, hgram⟩ := P.exists_dimensionCompressed
  have hact_iff : ∀ v, P0.IsActive v ↔ P.IsActive v := fun v => by
    induction v with
    | nil => exact Iff.rfl
    | cons k rest ih => exact and_congr ih (by rw [hisLeaf])
  have hleaf_iff : ∀ v, P0.IsLeafNode v ↔ P.IsLeafNode v := fun v =>
    and_congr (hact_iff v) (by rw [hisLeaf])
  have hP0_depth : P0.HasDepthAtMost ℓ :=
    (FineGrainedLOCC.hasDepthAtMost_iff _ _).mpr fun v hlen hv => by
      rw [hisLeaf]
      exact (FineGrainedLOCC.hasDepthAtMost_iff _ _).mp hℓ v hlen ((hact_iff v).mp hv)
  have hP0_succ : P0.successProb S = P.successProb S := by
    let e : {v : List ℕ // P0.IsLeafNode v} ≃ {v : List ℕ // P.IsLeafNode v} :=
      Equiv.subtypeEquivRight hleaf_iff
    rw [P0.successProb_eq_tsum S, P.successProb_eq_tsum S, ← e.tsum_eq]
    refine tsum_congr fun v => ?_
    have ho : P0.outcome v.1 = P.outcome v.1 := congrFun hout v.1
    rw [ho]
    congr 2
    simp only [FineGrainedLOCC.cumCP_apply, e]
    change (P0.cumKraus v.1 * S.state (P.outcome v.1) * (P0.cumKraus v.1)ᴴ).trace =
      (P.cumKraus v.1 * S.state (P.outcome v.1) * (P.cumKraus v.1)ᴴ).trace
    rw [Matrix.trace_mul_comm (P0.cumKraus v.1 * S.state (P.outcome v.1)),
      Matrix.trace_mul_comm (P.cumKraus v.1 * S.state (P.outcome v.1)),
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hgram v.1]
  obtain ⟨c, hc0, hcomp, hterm', _, _, hslim', hle'⟩ :=
    thm_mainb_ge S P0 (P0.terminates_of_hasDepthAtMost hP0_depth)
  let P' := P0.scaleKraus c hc0 hcomp
  have hP'_depth : P'.HasDepthAtMost ℓ :=
    (FineGrainedLOCC.hasDepthAtMost_iff _ _).mpr fun v hlen hv =>
      (FineGrainedLOCC.hasDepthAtMost_iff _ _).mp hP0_depth v hlen
        ((P0.scaleKraus_isActive c hc0 hcomp v).mp hv)
  have hd_pos : 1 ≤ Finset.univ.sup d₀ := by
    have h1 : 0 < d₀ (P.party []) := S.pos_dim_of_isNormalized hS (P.party [])
    have h2 : d₀ (P.party []) ≤ Finset.univ.sup d₀ :=
      Finset.le_sup (f := d₀) (Finset.mem_univ (P.party []))
    omega
  have hP'_width : P'.HasWidthAtMost (fun dloc => 1 * dloc ^ 2) := by
    simpa only [one_mul] using (FineGrainedLOCC.isSlim_iff _).mp hslim'
  obtain ⟨hfin, hcard⟩ := P'.totalWidth_le_of_hasDepthAtMost (c := 1) (d := Finset.univ.sup d₀)
    le_rfl hd_pos hP'_depth hP'_width fun v j _ =>
      (hdims_le v j).trans (Finset.le_sup (f := d₀) (Finset.mem_univ j))
  rw [one_pow, one_mul] at hcard
  exact ⟨P', hterm', hP'_depth, hslim', hdims_le, hP0_succ ▸ hle', hfin, hcard⟩

/-- **Theorem 7 (`thm:mainb`, exact `= t` form under optimality of `P`)**:
when `P` is optimal among all terminating LOCC protocols discriminating `S`, there exists a
terminating slim protocol `P'` achieving the exact same success probability `P.successProb S`. -/
theorem thm_mainb_optimal {m n : ℕ} {d₀ : Fin m → ℕ}
    (S : StateEnsemble m d₀ n) (P : FineGrainedLOCC m d₀ (Fin n)) (hterm : P.Terminates)
    (hopt : ∀ Q : FineGrainedLOCC m d₀ (Fin n), Q.Terminates → Q.successProb S ≤ P.successProb S) :
    ∃ (c : List ℕ → ℕ → ℝ) (hc0 : ∀ v k, 0 ≤ c v k)
      (hcomp : ∀ v, P.isLeaf v = false →
        HasSum (fun k => c v k • ((P.kraus v k)ᴴ * P.kraus v k)) 1),
      let P' := P.scaleKraus c hc0 hcomp
      P'.Terminates ∧
      P'.HasSameTreeStructure P ∧
      (∀ v k, P'.edgeCP v k = c v k • P.edgeCP v k) ∧
      P'.IsSlim ∧
      P'.successProb S = P.successProb S := by
  obtain ⟨c, hc0, hcomp, hterm', hsame', hedge', hslim', hle'⟩ := thm_mainb_ge S P hterm
  exact ⟨c, hc0, hcomp, hterm', hsame', hedge', hslim',
    le_antisymm (hopt _ hterm') hle'⟩

/-- **Theorem 7 (`thm:mainb`, finite-depth exact `= t` form under `ℓ`-round optimality of `P`)**:
when `P` is optimal among `ℓ`-round LOCC protocols, there exists a terminating `ℓ`-round slim
protocol `P'` achieving exact `P.successProb S` with total width `≤ d^(2*ℓ)`. -/
theorem thm_mainb_optimal_finite_depth {m n : ℕ} {d₀ : Fin m → ℕ}
    (S : StateEnsemble m d₀ n) (hS : S.IsNormalized)
    (P : FineGrainedLOCC m d₀ (Fin n)) (ℓ : ℕ) (hℓ : P.HasDepthAtMost ℓ)
    (hopt : ∀ Q : FineGrainedLOCC m d₀ (Fin n),
      Q.HasDepthAtMost ℓ → Q.successProb S ≤ P.successProb S) :
    ∃ P' : FineGrainedLOCC m d₀ (Fin n),
      P'.Terminates ∧
      P'.HasDepthAtMost ℓ ∧
      P'.IsSlim ∧
      (∀ v j, P'.dims v j ≤ d₀ j) ∧
      P'.successProb S = P.successProb S ∧
      {v : List ℕ | P'.IsLeafNode v ∧ P'.cumKraus v ≠ 0}.Finite ∧
      {v : List ℕ | P'.IsLeafNode v ∧ P'.cumKraus v ≠ 0}.ncard ≤
        (Finset.univ.sup d₀) ^ (2 * ℓ) := by
  obtain ⟨P', hterm', hdepth', hslim', hdims', hle', hfin', hcard'⟩ :=
    thm_mainb_ge_finite_depth S hS P ℓ hℓ
  exact ⟨P', hterm', hdepth', hslim', hdims', le_antisymm (hopt P' hdepth') hle', hfin', hcard'⟩

/-- **Counterexample to unconditioned exact `= t` in Theorem 7 (`thm:mainb`, `main.tex:846-867`)**:
on a 1-party, 1-dimensional system (`m = 1, d₀ = ![1]`) with normalized 2-state ensemble
`p = ![1/3, 2/3]` and `ρ₀ = ρ₁ = I₁`, there exists a terminating 1-round LOCC protocol `P` with
`P.successProb S = 1/2`, whereas:
1. no 1-round slim protocol `P'` achieves `P'.successProb S = 1/2`, and
2. no terminating slim protocol `P'` with non-increasing local dimensions
   (`∀ v j, P'.dims v j ≤ d₀ j`, matching `main.tex:841-843`) of any depth achieves
   `P'.successProb S = 1/2`. -/
theorem thm_mainb_exact_without_optimality_counterexample :
    ∃ (S : StateEnsemble 1 ![1] 2) (P : FineGrainedLOCC 1 ![1] (Fin 2)),
      S.IsNormalized ∧
      P.Terminates ∧
      P.HasDepthAtMost 1 ∧
      P.successProb S = 1 / 2 ∧
      (∀ P' : FineGrainedLOCC 1 ![1] (Fin 2),
        P'.HasDepthAtMost 1 → P'.IsSlim → P'.successProb S ≠ 1 / 2) ∧
      (∀ P' : FineGrainedLOCC 1 ![1] (Fin 2),
        P'.Terminates → P'.IsSlim → (∀ v j, P'.dims v j ≤ ![1] j) →
          P'.successProb S ≠ 1 / 2) := by
  classical
  have hcard1 : Fintype.card (MultiIdx ![1]) = 1 := by rw [card_multiIdx]; simp
  let S : StateEnsemble 1 ![1] 2 :=
    { prob := ![1 / 3, 2 / 3]
      state := fun _ => 1
      prob_nonneg := fun i => by fin_cases i <;> norm_num
      sum_prob_le_one := by simp [Fin.sum_univ_two]; norm_num
      isDensity := fun _ => ⟨Matrix.PosSemidef.one, by
        rw [Matrix.trace_one, hcard1]; norm_num⟩ }
  have hS_norm : S.IsNormalized := by
    rw [StateEnsemble.isNormalized_iff]; simp [S, Fin.sum_univ_two]; norm_num
  -- 1-round 2-outcome coin-flip protocol: `A_0 = (1/√2) I_1`, `A_1 = (1/√2) I_1`, `A_{k+2} = 0`.
  let P : FineGrainedLOCC 1 ![1] (Fin 2) :=
    { isLeaf := fun v => decide (v ≠ [])
      outcome := fun v => match v with | 0 :: _ => 0 | _ => 1
      party := fun _ => 0
      nextDim := fun _ _ => 1
      kraus := fun v k =>
        if k < 2 then
          ((Real.sqrt 2)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ)).submatrix
            (Fin.cast rfl) (Fin.cast (by
              induction v with
              | nil => rfl
              | cons _ _ _ => rw [dimsOf_cons]; simp))
        else 0
      completeness := fun v hv => by
        have hdims1 : dimsOf ![1] (fun _ => (0 : Fin 1)) (fun _ _ => 1) v 0 = 1 := by
          cases v with
          | nil => rfl
          | cons _ _ => rw [dimsOf_cons]; simp
        have hsum2 : ∑ k ∈ Finset.range 2,
            ((if k < 2 then ((Real.sqrt 2)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ)).submatrix
                (Fin.cast rfl) (Fin.cast hdims1) else 0)ᴴ *
              (if k < 2 then ((Real.sqrt 2)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ)).submatrix
                (Fin.cast rfl) (Fin.cast hdims1) else 0)) = 1 := by
          rw [Finset.sum_range_succ, Finset.sum_range_one]
          ext a b
          simp only [Nat.lt_add_one, Nat.zero_lt_succ, ↓reduceIte, Matrix.add_apply,
            Matrix.mul_apply, conjTranspose_apply, submatrix_apply, Matrix.smul_apply,
            Matrix.one_apply, Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal,
            Fin.sum_univ_one]
          have ha : Fin.cast hdims1 a = 0 := Subsingleton.elim _ _
          have hb : Fin.cast hdims1 b = 0 := Subsingleton.elim _ _
          have hab : a = b := Fin.ext (by
            have h1 := Fin.isLt (Fin.cast hdims1 a)
            have h2 := Fin.isLt (Fin.cast hdims1 b)
            simp only [Fin.val_cast] at h1 h2; omega)
          rw [ha, hb, hab]
          simp only [Fin.cast_eq_self, ↓reduceIte, mul_one, map_one]
          have hsq : ((Real.sqrt 2)⁻¹ : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) = (2 : ℝ)⁻¹ := by
            rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          rw [← Complex.ofReal_mul, hsq]
          norm_num
        rw [← hsum2]
        exact hasSum_sum_of_ne_finset_zero (s := Finset.range 2) fun k hk => by
          rw [Finset.mem_range, not_lt] at hk
          simp [not_lt.mpr hk] }
  have hP_depth : P.HasDepthAtMost 1 :=
    (FineGrainedLOCC.hasDepthAtMost_iff _ _).mpr fun v hlen _ => by
      cases v with
      | nil => simp at hlen
      | cons _ _ => rfl
  have hP_succ : P.successProb S = 1 / 2 := by
    rw [P.successProb_eq_tsum S]
    have hleaf_iff : ∀ v : List ℕ, P.IsLeafNode v ↔ ∃ k : ℕ, v = [k] := fun v => by
      cases v with
      | nil => rw [FineGrainedLOCC.isLeafNode_iff]; simp [P]
      | cons k rest =>
        cases rest with
        | nil => exact ⟨fun _ => ⟨k, rfl⟩, fun _ => ⟨⟨P.isActive_nil, rfl⟩, rfl⟩⟩
        | cons b tail =>
          rw [FineGrainedLOCC.isLeafNode_iff, FineGrainedLOCC.isActive_cons]; simp [P]
    let e : ℕ ≃ {v : List ℕ // P.IsLeafNode v} :=
      { toFun := fun k => ⟨[k], (hleaf_iff [k]).mpr ⟨k, rfl⟩⟩
        invFun := fun v => ((hleaf_iff v.1).mp v.2).choose
        left_inv := fun k => by
          have h := ((hleaf_iff [k]).mp ((hleaf_iff [k]).mpr ⟨k, rfl⟩)).choose_spec
          exact (List.cons.inj h).1.symm
        right_inv := fun v => Subtype.ext ((hleaf_iff v.1).mp v.2).choose_spec.symm }
    rw [← e.tsum_eq]
    have hterm : ∀ k : ℕ,
        S.prob (P.outcome (e k).1) * (P.cumCP (e k).1 (S.state (P.outcome (e k).1))).trace.re =
          if k = 0 then (1 / 3) * (1 / 2) else if k = 1 then (2 / 3) * (1 / 2) else 0 := fun k => by
      have htr_k : (P.cumCP [k] 1).trace.re = if k < 2 then 1 / 2 else 0 := by
        rw [FineGrainedLOCC.cumCP_apply, Matrix.mul_one, FineGrainedLOCC.cumKraus_cons,
          FineGrainedLOCC.cumKraus_nil, Matrix.mul_one, Matrix.trace_mul_comm,
          localOp_conjTranspose_mul]
        rw [← Matrix.mul_one (localOpSame _ _), trace_localOpSame_mul]
        have hred : reducedState (d := ![1]) 0 1 = 1 := by
          ext a b
          have hab : a = b := Fin.ext (by
            have h1 : a.1 < 1 := a.2; have h2 : b.1 < 1 := b.2; omega)
          subst hab
          have h1 := trace_reducedState (d := ![1]) 0 (1 : Matrix (MultiIdx ![1]) (MultiIdx ![1]) ℂ)
          rw [Matrix.trace_one, hcard1, Matrix.trace] at h1
          rw [Finset.sum_eq_single a (fun j _ hj => absurd (Fin.ext (by
            have ha1 : a.1 < 1 := a.2; have hj1 : j.1 < 1 := j.2; omega)) hj)
            (fun h => absurd (Finset.mem_univ a) h)] at h1
          rw [Matrix.diag_apply, Nat.cast_one] at h1
          rw [Matrix.one_apply_eq]
          exact h1
        rw [hred, Matrix.mul_one]
        change ((P.kraus [] k)ᴴ * P.kraus [] k).trace.re = _
        by_cases hk : k < 2
        · simp only [hk, ↓reduceIte]
          have hgram_k : (P.kraus [] k)ᴴ * P.kraus [] k =
              (1 / 2 : ℝ) • (1 : Matrix (Fin (P.dims [] 0)) (Fin (P.dims [] 0)) ℂ) := by
            ext a b
            have hab : a = b := Fin.ext (by
              have h1 : a.1 < 1 := a.2; have h2 : b.1 < 1 := b.2; omega)
            subst hab
            have hdims1 : dimsOf ![1] (fun _ => (0 : Fin 1)) (fun _ _ => 1) [] 0 = 1 := rfl
            have ha0 : Fin.cast hdims1 a = 0 := Subsingleton.elim _ _
            change ∑ i : Fin 1, star (P.kraus [] k i a) * P.kraus [] k i a =
              ((1 / 2 : ℝ) : ℂ) * (1 : Matrix (Fin (P.dims [] 0)) (Fin (P.dims [] 0)) ℂ) a a
            simp only [P, hk, ↓reduceIte, submatrix_apply, Matrix.smul_apply, Matrix.one_apply,
              Complex.real_smul, Fin.sum_univ_one, Fin.cast_eq_self, ha0, mul_one,
              star_mul', Complex.star_def, Complex.conj_ofReal, map_one]
            have hsq : ((Real.sqrt 2)⁻¹ : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) = 1 / 2 := by
              rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
            rw [← Complex.ofReal_mul, hsq]
          rw [hgram_k, Matrix.trace_smul, Matrix.trace_one, Complex.smul_re, Complex.natCast_re,
            smul_eq_mul]
          have hcard_d : Fintype.card (Fin (P.dims [] 0)) = 1 := by simp [P]
          rw [hcard_d]; norm_num
        · simp only [hk, ↓reduceIte]
          have hk0 : P.kraus [] k = 0 := by dsimp only [P]; simp only [hk, ↓reduceIte]
          rw [hk0, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
      change S.prob (P.outcome [k]) * (P.cumCP [k] 1).trace.re = _
      rw [htr_k]
      rcases k with _ | _ | k
      · simp [S, P]
      · simp [S, P]
      · simp [S, P]
    simp_rw [hterm]
    rw [tsum_eq_sum (s := Finset.range 2) (fun k hk => by
      rw [Finset.mem_range, not_lt] at hk
      have h0 : k ≠ 0 := by omega
      have h1 : k ≠ 1 := by omega
      simp [h0, h1])]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  -- Common lemma: any `P'` whose active leaves all have `(cumKraus v)ᴴ * cumKraus v ∈ {0, 1}`
  -- and `Terminates` has `successProb S ∈ {1/3, 2/3}`, never `1/2`.
  have hne_half_of_zero_one : ∀ (P' : FineGrainedLOCC 1 ![1] (Fin 2)),
      P'.Terminates →
      (∀ v : List ℕ, P'.IsActive v →
        (P'.cumKraus v)ᴴ * P'.cumKraus v = 0 ∨ (P'.cumKraus v)ᴴ * P'.cumKraus v = 1) →
      P'.successProb S ≠ 1 / 2 := by
    intro P' hterm' h01
    have htr_sum : HasSum (fun v : {v : List ℕ // P'.IsLeafNode v} =>
        ((P'.cumKraus v.1)ᴴ * P'.cumKraus v.1).trace.re) 1 := by
      let trL : Matrix (MultiIdx ![1]) (MultiIdx ![1]) ℂ →ₗ[ℝ] ℝ :=
        { toFun := fun M => M.trace.re
          map_add' := fun X Y => by simp [Matrix.trace_add]
          map_smul' := fun c X => by simp [Matrix.trace_smul] }
      have h1 := ((FineGrainedLOCC.terminates_iff _).mp hterm').map trL
        trL.continuous_of_finiteDimensional
      have hL1 : trL 1 = 1 := by
        simp only [trL, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_one, hcard1,
          Nat.cast_one, Complex.one_re]
      rw [hL1] at h1
      exact h1.congr_fun fun _ => rfl
    have htr_01 : ∀ v : {v : List ℕ // P'.IsLeafNode v},
        ((P'.cumKraus v.1)ᴴ * P'.cumKraus v.1).trace.re = 0 ∨
        ((P'.cumKraus v.1)ᴴ * P'.cumKraus v.1).trace.re = 1 := fun v => by
      rcases h01 v.1 v.2.1 with h0 | h1
      · left; rw [h0, Matrix.trace_zero, Complex.zero_re]
      · right; rw [h1, Matrix.trace_one, hcard1, Complex.natCast_re, Nat.cast_one]
    have hex1 : ∃ v0 : {v : List ℕ // P'.IsLeafNode v},
        ((P'.cumKraus v0.1)ᴴ * P'.cumKraus v0.1).trace.re = 1 := by
      by_contra hno
      push Not at hno
      have hall0 : ∀ v : {v : List ℕ // P'.IsLeafNode v},
          ((P'.cumKraus v.1)ᴴ * P'.cumKraus v.1).trace.re = 0 := fun v =>
        (htr_01 v).resolve_right (hno v)
      have h01' : (0 : ℝ) = 1 := hasSum_zero.unique (htr_sum.congr_fun fun v => (hall0 v).symm)
      norm_num at h01'
    obtain ⟨v0, hv0⟩ := hex1
    have huniq : ∀ v : {v : List ℕ // P'.IsLeafNode v}, v ≠ v0 →
        ((P'.cumKraus v.1)ᴴ * P'.cumKraus v.1).trace.re = 0 := fun v hne => by
      rcases htr_01 v with h0 | h1
      · exact h0
      · exfalso
        have hpair : ∑ w ∈ ({v0, v} : Finset {v : List ℕ // P'.IsLeafNode v}),
            ((P'.cumKraus w.1)ᴴ * P'.cumKraus w.1).trace.re ≤ 1 := by
          rw [← htr_sum.tsum_eq]
          exact htr_sum.summable.sum_le_tsum {v0, v} fun w _ =>
            (Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self _).trace_nonneg).1
        rw [Finset.sum_pair hne.symm, hv0, h1] at hpair
        norm_num at hpair
    have hsucc_eq : P'.successProb S = S.prob (P'.outcome v0.1) := by
      rw [P'.successProb_eq_tsum S, tsum_eq_single v0]
      · rw [FineGrainedLOCC.cumCP_apply]
        change S.prob (P'.outcome v0.1) *
          (P'.cumKraus v0.1 * (1 : Matrix (MultiIdx ![1]) (MultiIdx ![1]) ℂ) *
            (P'.cumKraus v0.1)ᴴ).trace.re = _
        rw [Matrix.mul_one, Matrix.trace_mul_comm, hv0, mul_one]
      · intro v hne
        rw [FineGrainedLOCC.cumCP_apply]
        change S.prob (P'.outcome v.1) *
          (P'.cumKraus v.1 * (1 : Matrix (MultiIdx ![1]) (MultiIdx ![1]) ℂ) *
            (P'.cumKraus v.1)ᴴ).trace.re = 0
        rw [Matrix.mul_one, Matrix.trace_mul_comm, huniq v hne, mul_zero]
    rw [hsucc_eq]
    generalize P'.outcome v0.1 = i
    fin_cases i <;> simp [S]
    norm_num
  -- Helper: on a 1D local space (`d_loc ≤ 1`), a slim measurement has all `A_kᴴ A_k ∈ {0, 1}`.
  have hslim_1d : ∀ (P' : FineGrainedLOCC 1 ![1] (Fin 2)) (v : List ℕ),
      P'.IsActive v → P'.isLeaf v = false → P'.IsSlim → P'.dims v 0 ≤ 1 →
      ∀ k, (P'.kraus v k)ᴴ * P'.kraus v k = 0 ∨ (P'.kraus v k)ᴴ * P'.kraus v k = 1 := by
    intro P' v hv hnl hslim hdim k
    have hp0 : P'.party v = 0 := Subsingleton.elim _ _
    obtain ⟨hfin, hcard⟩ := (FineGrainedLOCC.hasWidthAtMost_iff _ _).mp
      ((FineGrainedLOCC.isSlim_iff _).mp hslim) v hv hnl
    have hd0 : P'.dims v (P'.party v) = P'.dims v 0 := congrArg (P'.dims v) hp0
    rw [hd0] at hcard
    have hcard_le1 : {j : ℕ | P'.kraus v j ≠ 0}.ncard ≤ 1 := by
      calc {j : ℕ | P'.kraus v j ≠ 0}.ncard ≤ (P'.dims v 0) ^ 2 := hcard
        _ ≤ 1 ^ 2 := Nat.pow_le_pow_left hdim 2
        _ = 1 := one_pow 2
    by_cases hk0 : P'.kraus v k = 0
    · left; rw [hk0, Matrix.mul_zero]
    · right
      have hall_other : ∀ j, j ≠ k → (P'.kraus v j)ᴴ * P'.kraus v j = 0 := fun j hjk => by
        by_contra hne
        have hj_ne : P'.kraus v j ≠ 0 := fun h0 => hne (by rw [h0, Matrix.mul_zero])
        have hsub : ({k, j} : Set ℕ) ⊆ {i : ℕ | P'.kraus v i ≠ 0} := by
          rintro i (rfl | rfl) <;> assumption
        have h2 : 2 ≤ {i : ℕ | P'.kraus v i ≠ 0}.ncard :=
          (Set.ncard_pair hjk.symm).ge.trans (Set.ncard_le_ncard hsub hfin)
        omega
      exact (hasSum_single k hall_other).unique (P'.completeness v hnl)
  refine ⟨S, P, hS_norm, P.terminates_of_hasDepthAtMost hP_depth, hP_depth, hP_succ, ?_, ?_⟩
  · -- Part 1: no 1-round slim protocol achieves `1/2`.
    intro P' hdepth' hslim'
    refine hne_half_of_zero_one P' (P'.terminates_of_hasDepthAtMost hdepth') fun v hv => ?_
    cases v with
    | nil => right; rw [FineGrainedLOCC.cumKraus_nil, conjTranspose_one, Matrix.one_mul]
    | cons k rest =>
      cases rest with
      | nil =>
        have hnl : P'.isLeaf [] = false := hv.2
        rcases hslim_1d P' [] trivial hnl hslim' le_rfl k with h0 | h1
        · left
          rw [FineGrainedLOCC.cumKraus_cons, FineGrainedLOCC.cumKraus_nil, Matrix.mul_one,
            localOp_conjTranspose_mul, h0, localOpSame_zero]
        · right
          rw [FineGrainedLOCC.cumKraus_cons, FineGrainedLOCC.cumKraus_nil, Matrix.mul_one,
            localOp_conjTranspose_mul, h1, localOpSame_one]
      | cons a tail =>
        have hact_and_nl : ∀ (u : List ℕ) (x : ℕ), u ≠ [] → P'.IsActive (u ++ [x]) →
            P'.IsActive [x] ∧ P'.isLeaf [x] = false := fun u x hu hact => by
          induction u with
          | nil => exact absurd rfl hu
          | cons b t iht =>
            cases t with
            | nil =>
              rw [List.cons_append, List.nil_append, FineGrainedLOCC.isActive_cons] at hact
              exact hact
            | cons c t' =>
              rw [List.cons_append, FineGrainedLOCC.isActive_cons] at hact
              exact iht (List.cons_ne_nil _ _) hact.1
        have hne_ka : (k :: a :: tail) ≠ [] := List.cons_ne_nil _ _
        have hne_drop : (k :: a :: tail).dropLast ≠ [] := by
          cases tail <;> simp
        have hact' : P'.IsActive ((k :: a :: tail).dropLast ++ [(k :: a :: tail).getLast hne_ka]) :=
          (List.dropLast_append_getLast hne_ka).symm ▸ hv
        obtain ⟨hact1, hnl1⟩ := hact_and_nl _ _ hne_drop hact'
        have hleaf1 : P'.isLeaf [(k :: a :: tail).getLast hne_ka] = true :=
          (FineGrainedLOCC.hasDepthAtMost_iff _ _).mp hdepth' _ rfl hact1
        rw [hleaf1] at hnl1; exact Bool.noConfusion hnl1
  · -- Part 2: no terminating slim protocol with `∀ v j, P'.dims v j ≤ 1` achieves `1/2`.
    intro P' hterm' hslim' hdims'
    refine hne_half_of_zero_one P' hterm' fun v hv => ?_
    induction v with
    | nil => right; rw [FineGrainedLOCC.cumKraus_nil, conjTranspose_one, Matrix.one_mul]
    | cons k rest ih =>
      rw [FineGrainedLOCC.isActive_cons] at hv
      rw [FineGrainedLOCC.cumKraus_cons, conjTranspose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (localOp _ _)ᴴ, localOp_conjTranspose_mul]
      rcases hslim_1d P' rest hv.1 hv.2 hslim' (hdims' rest 0) k with h0 | h1
      · left
        rw [h0, localOpSame_zero, Matrix.zero_mul, Matrix.mul_zero]
      · rw [h1, localOpSame_one, Matrix.one_mul]
        exact ih hv.1

/-! ### 4. Full Theorem 1 (`thm:main`, finite and infinite depth) -/

/-- Root-level convex mixing of two terminating slim protocols with the same tree structure:
interleaves even root outcomes (`2k`, scaled by `√α`) from `P₁` and odd root outcomes
(`2k + 1`, scaled by `√(1 - α)`) from `P₂`. -/
private theorem mix_two_slim_protocols {m n : ℕ} {d₀ : Fin m → ℕ}
    (P₁ P₂ : FineGrainedLOCC m d₀ (Fin n))
    (hterm₁ : P₁.Terminates) (hterm₂ : P₂.Terminates)
    (hsame : P₂.HasSameTreeStructure P₁)
    (hroot : P₁.isLeaf [] = false)
    (hslim₁ : P₁.IsSlim) (hslim₂ : P₂.IsSlim)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (S : StateEnsemble m d₀ n) :
    ∃ P' : FineGrainedLOCC m d₀ (Fin n),
      P'.Terminates ∧
      P'.HasWidthAtMost (fun d => 2 * d ^ 2) ∧
      P'.successProb S = α * P₁.successProb S + (1 - α) * P₂.successProb S := by
  classical
  obtain ⟨hisLeaf, hout, hparty, hnextDim⟩ :=
    (FineGrainedLOCC.hasSameTreeStructure_iff _ _).mp hsame
  let p₀ := P₁.party []
  let dloc := d₀ p₀
  have hp2 : P₂.party [] = p₀ := congrFun hparty []
  have hroot2 : P₂.isLeaf [] = false := by rw [congrFun hisLeaf [], hroot]
  let nextD : ℕ → ℕ := fun k' => P₁.nextDim [] (k' / 2)
  have hnd2 : ∀ k, P₂.nextDim [] k = P₁.nextDim [] k := fun k => congrFun (congrFun hnextDim []) k
  let A : ∀ k', Matrix (Fin (nextD k')) (Fin dloc) ℂ := fun k' =>
    if k' % 2 = 0 then
      Real.sqrt α • P₁.kraus [] (k' / 2)
    else
      (Real.sqrt (1 - α) • P₂.kraus [] (k' / 2)).submatrix
        (Fin.cast (hnd2 (k' / 2)).symm) (Fin.cast (congrArg d₀ hp2.symm))
  have hA_gram : ∀ k', (A k')ᴴ * A k' =
      if k' % 2 = 0 then α • ((P₁.kraus [] (k' / 2))ᴴ * P₁.kraus [] (k' / 2))
      else (1 - α) • (((P₂.kraus [] (k' / 2))ᴴ * P₂.kraus [] (k' / 2)).submatrix
        (Fin.cast (congrArg d₀ hp2.symm)) (Fin.cast (congrArg d₀ hp2.symm))) := fun k' => by
    dsimp only [A]
    split_ifs with hpar
    · rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Real.mul_self_sqrt hα0]
    · ext a b
      simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, Matrix.smul_apply,
        Complex.real_smul, star_mul', Complex.star_def, Complex.conj_ofReal]
      let ef : Fin (P₁.nextDim [] (k' / 2)) ≃ Fin (P₂.nextDim [] (k' / 2)) :=
        finCongr (hnd2 (k' / 2)).symm
      rw [← ef.symm.sum_comp]
      have hsq : (Real.sqrt (1 - α) : ℂ) * (Real.sqrt (1 - α) : ℂ) = ((1 - α : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr hα1)]
      have hcast_ef : ∀ z : Fin (P₂.nextDim [] (k' / 2)),
          Fin.cast (hnd2 (k' / 2)).symm (ef.symm z) = z := fun z => Fin.ext (by simp [ef])
      have htm : ∀ z : Fin (P₂.nextDim [] (k' / 2)),
          (Real.sqrt (1 - α) : ℂ) *
              starRingEnd ℂ (P₂.kraus [] (k' / 2) z (Fin.cast (congrArg d₀ hp2.symm) a)) *
            ((Real.sqrt (1 - α) : ℂ) *
              P₂.kraus [] (k' / 2) z (Fin.cast (congrArg d₀ hp2.symm) b)) =
          ((1 - α : ℝ) : ℂ) *
            (starRingEnd ℂ (P₂.kraus [] (k' / 2) z (Fin.cast (congrArg d₀ hp2.symm) a)) *
              P₂.kraus [] (k' / 2) z (Fin.cast (congrArg d₀ hp2.symm) b)) := fun z => by
        calc _ = ((Real.sqrt (1 - α) : ℂ) * (Real.sqrt (1 - α) : ℂ)) *
              (starRingEnd ℂ (P₂.kraus [] (k' / 2) z (Fin.cast (congrArg d₀ hp2.symm) a)) *
                P₂.kraus [] (k' / 2) z (Fin.cast (congrArg d₀ hp2.symm) b)) := by ring
          _ = _ := by rw [hsq]
      simp_rw [hcast_ef, htm, ← Finset.mul_sum]
  -- Partition `ℕ ≃ ℕ ⊕ ℕ` into even `2k` and odd `2k + 1`.
  let parityEquiv : ℕ ⊕ ℕ ≃ ℕ :=
    { toFun := Sum.elim (fun k => 2 * k) (fun k => 2 * k + 1)
      invFun := fun k' => if k' % 2 = 0 then Sum.inl (k' / 2) else Sum.inr (k' / 2)
      left_inv := by
        rintro (k | k) <;> dsimp only <;> simp [Nat.mul_mod_right]
        omega
      right_inv := fun k' => by
        dsimp only
        split_ifs with h <;> simp <;> omega }
  have hsum_even :
      HasSum (fun k => (A (2 * k))ᴴ * A (2 * k)) (α • (1 : Matrix (Fin dloc) (Fin dloc) ℂ)) := by
    have h1 := (P₁.completeness [] hroot).const_smul α
    have hgram_eq : ∀ {a b : ℕ}, a = b →
        (P₁.kraus [] a)ᴴ * P₁.kraus [] a = (P₁.kraus [] b)ᴴ * P₁.kraus [] b :=
      fun h => by subst h; rfl
    refine h1.congr_fun fun k => ?_
    rw [hA_gram]
    have hm : (2 * k) % 2 = 0 := by omega
    have hd : (2 * k) / 2 = k := by omega
    simp only [hm, ↓reduceIte, hgram_eq hd]
  have hsum_odd : HasSum (fun k => (A (2 * k + 1))ᴴ * A (2 * k + 1))
      ((1 - α) • (1 : Matrix (Fin dloc) (Fin dloc) ℂ)) := by
    let e := Fin.cast (congrArg d₀ hp2.symm)
    let L : Matrix (Fin (d₀ (P₂.party []))) (Fin (d₀ (P₂.party []))) ℂ →ₗ[ℝ]
        Matrix (Fin dloc) (Fin dloc) ℂ :=
      { toFun := fun M => (1 - α) • M.submatrix e e
        map_add' := fun X Y => by ext a b; simp [smul_add]
        map_smul' := fun r X => by ext a b; simp [Complex.real_smul]; ring }
    have h1 := (P₂.completeness [] hroot2).map L L.continuous_of_finiteDimensional
    have hL1 : L 1 = (1 - α) • (1 : Matrix (Fin dloc) (Fin dloc) ℂ) := by
      ext a b
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply, submatrix_apply,
        Matrix.one_apply, e, Fin.cast_inj]
    rw [hL1] at h1
    have hgram_eq : ∀ {a b : ℕ}, a = b →
        (P₂.kraus [] a)ᴴ * P₂.kraus [] a = (P₂.kraus [] b)ᴴ * P₂.kraus [] b :=
      fun h => by subst h; rfl
    refine h1.congr_fun fun k => ?_
    rw [hA_gram]
    have hm : (2 * k + 1) % 2 ≠ 0 := by omega
    have hd : (2 * k + 1) / 2 = k := by omega
    simp only [hm, ↓reduceIte, L, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, e,
      hgram_eq hd]
  have hA_sum : HasSum (fun k' => (A k')ᴴ * A k') 1 := by
    rw [← parityEquiv.hasSum_iff]
    have h1 : HasSum (fun x : ℕ ⊕ ℕ => (A (parityEquiv x))ᴴ * A (parityEquiv x))
        (α • (1 : Matrix (Fin dloc) (Fin dloc) ℂ) + (1 - α) • 1) := by
      have h1' : HasSum (fun x : ℕ ⊕ ℕ =>
          Sum.elim (fun k => (A (2 * k))ᴴ * A (2 * k)) (fun _ => 0) x) (α • 1) := by
        refine (hasSum_subtype_iff_of_support_subset (s := Set.range Sum.inl) ?_).mp ?_
        · rintro (x | y) hy
          · exact ⟨x, rfl⟩
          · simp at hy
        · let e : ℕ ≃ Set.range (Sum.inl : ℕ → ℕ ⊕ ℕ) := Equiv.ofInjective Sum.inl Sum.inl_injective
          exact e.hasSum_iff.mp (hsum_even.congr_fun fun _ => rfl)
      have h2' : HasSum (fun x : ℕ ⊕ ℕ =>
          Sum.elim (fun _ => 0) (fun k => (A (2 * k + 1))ᴴ * A (2 * k + 1)) x) ((1 - α) • 1) := by
        refine (hasSum_subtype_iff_of_support_subset (s := Set.range Sum.inr) ?_).mp ?_
        · rintro (x | y) hy
          · simp at hy
          · exact ⟨y, rfl⟩
        · let e : ℕ ≃ Set.range (Sum.inr : ℕ → ℕ ⊕ ℕ) := Equiv.ofInjective Sum.inr Sum.inr_injective
          exact e.hasSum_iff.mp (hsum_odd.congr_fun fun _ => rfl)
      refine (h1'.add h2').congr_fun fun x => ?_
      cases x <;>
        (simp only [parityEquiv, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
          add_zero, zero_add]; rfl)
    rwa [← add_smul, add_sub_cancel, one_smul] at h1
  let Q : ∀ k', FineGrainedLOCC m (Function.update d₀ p₀ (nextD k')) (Fin n) := fun k' =>
    if k' % 2 = 0 then
      subtree P₁ (k' / 2)
    else
      (show Function.update d₀ (P₂.party []) (P₂.nextDim [] (k' / 2)) =
          Function.update d₀ p₀ (nextD k') by rw [hp2, hnd2]) ▸ subtree P₂ (k' / 2)
  let G := glueRoot p₀ (P₁.outcome []) nextD A hA_sum Q
  -- Helper: width bound at root `[]` is `≤ 2 * dloc^2`.
  have hA_width : {k' : ℕ | A k' ≠ 0}.Finite ∧ {k' : ℕ | A k' ≠ 0}.ncard ≤ 2 * dloc ^ 2 := by
    obtain ⟨hf1, hc1⟩ := (FineGrainedLOCC.hasWidthAtMost_iff _ _).mp
      ((FineGrainedLOCC.isSlim_iff _).mp hslim₁) [] trivial hroot
    obtain ⟨hf2, hc2⟩ := (FineGrainedLOCC.hasWidthAtMost_iff _ _).mp
      ((FineGrainedLOCC.isSlim_iff _).mp hslim₂) [] trivial hroot2
    have hd2 : P₂.dims [] (P₂.party []) = dloc := by
      change d₀ (P₂.party []) = d₀ p₀; rw [hp2]
    rw [hd2] at hc2
    have hsub : {k' : ℕ | A k' ≠ 0} ⊆
        (fun k => 2 * k) '' {k : ℕ | P₁.kraus [] k ≠ 0} ∪
        (fun k => 2 * k + 1) '' {k : ℕ | P₂.kraus [] k ≠ 0} := by
      intro k' hk'
      simp only [Set.mem_ofPred_eq, ne_eq] at hk'
      by_cases hpar : k' % 2 = 0
      · left
        refine ⟨k' / 2, ?_, by dsimp only; omega⟩
        simp only [Set.mem_ofPred_eq, ne_eq]
        intro h0; apply hk'
        dsimp only [A]; simp only [hpar, ↓reduceIte, h0, smul_zero]
      · right
        refine ⟨k' / 2, ?_, by dsimp only; omega⟩
        simp only [Set.mem_ofPred_eq, ne_eq]
        intro h0; apply hk'
        dsimp only [A]; simp only [hpar, ↓reduceIte, h0, smul_zero]
        ext a b; simp
    have hfin1 : ((fun k => 2 * k) '' {k : ℕ | P₁.kraus [] k ≠ 0}).Finite := hf1.image _
    have hfin2 : ((fun k => 2 * k + 1) '' {k : ℕ | P₂.kraus [] k ≠ 0}).Finite := hf2.image _
    refine ⟨(hfin1.union hfin2).subset hsub, ?_⟩
    calc {k' : ℕ | A k' ≠ 0}.ncard
        ≤ (((fun k => 2 * k) '' {k : ℕ | P₁.kraus [] k ≠ 0}) ∪
            ((fun k => 2 * k + 1) '' {k : ℕ | P₂.kraus [] k ≠ 0})).ncard :=
          Set.ncard_le_ncard hsub (hfin1.union hfin2)
      _ ≤ ((fun k => 2 * k) '' {k : ℕ | P₁.kraus [] k ≠ 0}).ncard +
            ((fun k => 2 * k + 1) '' {k : ℕ | P₂.kraus [] k ≠ 0}).ncard :=
          Set.ncard_union_le _ _
      _ ≤ {k : ℕ | P₁.kraus [] k ≠ 0}.ncard + {k : ℕ | P₂.kraus [] k ≠ 0}.ncard :=
          Nat.add_le_add (Set.ncard_image_le hf1) (Set.ncard_image_le hf2)
      _ ≤ dloc ^ 2 + dloc ^ 2 := Nat.add_le_add hc1 hc2
      _ = 2 * dloc ^ 2 := by ring
  have hQ_width : ∀ k', (Q k').HasWidthAtMost (fun d => 2 * d ^ 2) := fun k' => by
    have hw_mono : ∀ {d' : Fin m → ℕ} (R : FineGrainedLOCC m d' (Fin n)),
        R.HasWidthAtMost (fun d => d ^ 2) → R.HasWidthAtMost (fun d => 2 * d ^ 2) := fun R hR =>
      (FineGrainedLOCC.hasWidthAtMost_iff _ _).mpr fun v hv hnl => by
        obtain ⟨hf, hc⟩ := (FineGrainedLOCC.hasWidthAtMost_iff _ _).mp hR v hv hnl
        exact ⟨hf, hc.trans (by omega)⟩
    have hcast_w : ∀ {d₁ d₂ : Fin m → ℕ} (h : d₁ = d₂) (R : FineGrainedLOCC m d₁ (Fin n)),
        R.HasWidthAtMost (fun d => 2 * d ^ 2) →
        (h ▸ R : FineGrainedLOCC m d₂ (Fin n)).HasWidthAtMost (fun d => 2 * d ^ 2) :=
      fun h _ hR => by subst h; exact hR
    dsimp only [Q]
    split_ifs
    · exact hw_mono _ (subtree_hasWidthAtMost P₁ hroot ((FineGrainedLOCC.isSlim_iff _).mp hslim₁) _)
    · exact hcast_w _ _ (hw_mono _
        (subtree_hasWidthAtMost P₂ hroot2 ((FineGrainedLOCC.isSlim_iff _).mp hslim₂) _))
  -- Partition `Leaves(G) ≃ Leaves(P₁) ⊕ Leaves(P₂)` by parity of the first edge!
  have hne1 : ∀ v : {v : List ℕ // P₁.IsLeafNode v}, v.1 ≠ [] := fun v h0 => by
    have ht := v.2.2; rw [h0, hroot] at ht; exact Bool.noConfusion ht
  have hne2 : ∀ v : {v : List ℕ // P₂.IsLeafNode v}, v.1 ≠ [] := fun v h0 => by
    have ht := v.2.2; rw [h0, hroot2] at ht; exact Bool.noConfusion ht
  have hneG : ∀ v : {v : List ℕ // G.IsLeafNode v}, v.1 ≠ [] := fun v h0 => by
    have ht := v.2.2; rw [h0, glueRoot_isLeaf_nil] at ht; exact Bool.noConfusion ht
  have hQ_odd_leaf : ∀ k u,
      (Q (2 * k + 1)).IsLeafNode u ↔ (subtree P₂ k).IsLeafNode u := fun k u => by
    have hm : (2 * k + 1) % 2 ≠ 0 := by omega
    have hd : (2 * k + 1) / 2 = k := by omega
    dsimp only [Q]
    simp only [hm, ↓reduceIte]
    have hcast : ∀ {d₁ d₂ : Fin m → ℕ} (h : d₁ = d₂) (R : FineGrainedLOCC m d₁ (Fin n)),
        (h ▸ R : FineGrainedLOCC m d₂ (Fin n)).IsLeafNode u ↔ R.IsLeafNode u :=
      fun h _ => by subst h; rfl
    have hsub_eq : ∀ (a b : ℕ), a = b →
        ((subtree P₂ a).IsLeafNode u ↔ (subtree P₂ b).IsLeafNode u) := by
      intro a b h; subst h; rfl
    exact (hcast _ _).trans (hsub_eq _ _ hd)
  have hQ_even_leaf : ∀ k u,
      (Q (2 * k)).IsLeafNode u ↔ (subtree P₁ k).IsLeafNode u := fun k u => by
    have hm : (2 * k) % 2 = 0 := by omega
    have hd : (2 * k) / 2 = k := by omega
    dsimp only [Q]
    simp only [hm, ↓reduceIte]
    have hsub_eq : ∀ (a b : ℕ), a = b →
        ((subtree P₁ a).IsLeafNode u ↔ (subtree P₁ b).IsLeafNode u) := by
      intro a b h; subst h; rfl
    exact hsub_eq _ _ hd
  let hG_leaf_equiv : {v : List ℕ // P₁.IsLeafNode v} ⊕ {v : List ℕ // P₂.IsLeafNode v} ≃
      {v : List ℕ // G.IsLeafNode v} :=
    { toFun := Sum.elim
        (fun v => ⟨v.1.dropLast ++ [2 * v.1.getLast (hne1 v)],
          (glueRoot_isLeafNode_append p₀ (P₁.outcome []) nextD A hA_sum Q _ _).mpr
            ((hQ_even_leaf _ _).mpr ((subtree_isLeafNode P₁ hroot _ _).mpr
              (by simpa only [List.dropLast_append_getLast (hne1 v)] using v.2)))⟩)
        (fun v => ⟨v.1.dropLast ++ [2 * v.1.getLast (hne2 v) + 1],
          (glueRoot_isLeafNode_append p₀ (P₁.outcome []) nextD A hA_sum Q _ _).mpr
            ((hQ_odd_leaf _ _).mpr ((subtree_isLeafNode P₂ hroot2 _ _).mpr
              (by simpa only [List.dropLast_append_getLast (hne2 v)] using v.2)))⟩)
      invFun := fun v =>
        let k' := v.1.getLast (hneG v)
        let u := v.1.dropLast
        have hvG : (Q k').IsLeafNode u :=
          (glueRoot_isLeafNode_append p₀ (P₁.outcome []) nextD A hA_sum Q k' u).mp
            (by
              change G.IsLeafNode (v.1.dropLast ++ [v.1.getLast (hneG v)])
              rw [List.dropLast_append_getLast (hneG v)]
              exact v.2)
        if hpar : k' % 2 = 0 then
          Sum.inl ⟨u ++ [k' / 2], (subtree_isLeafNode P₁ hroot _ _).mp (by
            have h1 : k' = 2 * (k' / 2) := by omega
            rw [h1] at hvG
            exact (hQ_even_leaf (k' / 2) u).mp hvG)⟩
        else
          Sum.inr ⟨u ++ [k' / 2], (subtree_isLeafNode P₂ hroot2 _ _).mp (by
            have h1 : k' = 2 * (k' / 2) + 1 := by omega
            rw [h1] at hvG
            exact (hQ_odd_leaf (k' / 2) u).mp hvG)⟩
      left_inv := by
        rintro (v | v)
        · simp only [Sum.elim_inl]
          have hgl : (v.1.dropLast ++ [2 * v.1.getLast (hne1 v)]).getLast _ =
              2 * v.1.getLast (hne1 v) := List.getLast_append_singleton _
          have hdl : (v.1.dropLast ++ [2 * v.1.getLast (hne1 v)]).dropLast = v.1.dropLast := by
            simp [List.dropLast_append_of_ne_nil]
          have hpar : (2 * v.1.getLast (hne1 v)) % 2 = 0 := by omega
          simp only [hgl, hdl, hpar, ↓reduceDIte]
          congr 1; apply Subtype.ext; dsimp only
          have hd : (2 * v.1.getLast (hne1 v)) / 2 = v.1.getLast (hne1 v) := by omega
          rw [hd, List.dropLast_append_getLast (hne1 v)]
        · simp only [Sum.elim_inr]
          have hgl : (v.1.dropLast ++ [2 * v.1.getLast (hne2 v) + 1]).getLast _ =
              2 * v.1.getLast (hne2 v) + 1 := List.getLast_append_singleton _
          have hdl : (v.1.dropLast ++ [2 * v.1.getLast (hne2 v) + 1]).dropLast =
              v.1.dropLast := by simp [List.dropLast_append_of_ne_nil]
          have hpar : ¬ (2 * v.1.getLast (hne2 v) + 1) % 2 = 0 := by omega
          simp only [hgl, hdl, hpar, ↓reduceDIte]
          congr 1; apply Subtype.ext; dsimp only
          have hd : (2 * v.1.getLast (hne2 v) + 1) / 2 = v.1.getLast (hne2 v) := by omega
          rw [hd, List.dropLast_append_getLast (hne2 v)]
      right_inv := fun v => by
        dsimp only
        split_ifs with hpar
        · apply Subtype.ext
          simp only [Sum.elim_inl]
          have hgl : (v.1.dropLast ++ [v.1.getLast (hneG v) / 2]).getLast _ =
              v.1.getLast (hneG v) / 2 := List.getLast_append_singleton _
          have hdl : (v.1.dropLast ++ [v.1.getLast (hneG v) / 2]).dropLast = v.1.dropLast := by
            simp [List.dropLast_append_of_ne_nil]
          rw [hgl, hdl]
          have hmul : 2 * (v.1.getLast (hneG v) / 2) = v.1.getLast (hneG v) := by omega
          rw [hmul, List.dropLast_append_getLast (hneG v)]
        · apply Subtype.ext
          simp only [Sum.elim_inr]
          have hgl : (v.1.dropLast ++ [v.1.getLast (hneG v) / 2]).getLast _ =
              v.1.getLast (hneG v) / 2 := List.getLast_append_singleton _
          have hdl : (v.1.dropLast ++ [v.1.getLast (hneG v) / 2]).dropLast = v.1.dropLast := by
            simp [List.dropLast_append_of_ne_nil]
          rw [hgl, hdl]
          have hmul : 2 * (v.1.getLast (hneG v) / 2) + 1 = v.1.getLast (hneG v) := by omega
          rw [hmul, List.dropLast_append_getLast (hneG v)] }
  -- Gram matrix scaling on even and odd leaves of `G`:
  have hgram_even : ∀ (v : {v : List ℕ // P₁.IsLeafNode v}),
      (G.cumKraus (hG_leaf_equiv (Sum.inl v)).1)ᴴ * G.cumKraus (hG_leaf_equiv (Sum.inl v)).1 =
        α • ((P₁.cumKraus v.1)ᴴ * P₁.cumKraus v.1) := fun v => by
    have hne1 : v.1 ≠ [] := fun h0 => by
      have ht := v.2.2; rw [h0, hroot] at ht; exact Bool.noConfusion ht
    let k := v.1.getLast hne1
    let u := v.1.dropLast
    change (G.cumKraus (u ++ [2 * k]))ᴴ * G.cumKraus (u ++ [2 * k]) = _
    rw [glueRoot_cumKraus_gram]
    have hm : (2 * k) % 2 = 0 := by omega
    have hd : (2 * k) / 2 = k := by omega
    have hstep : ((Q (2 * k)).cumKraus u * localOp p₀ (A (2 * k)))ᴴ *
        ((Q (2 * k)).cumKraus u * localOp p₀ (A (2 * k))) =
        ((subtree P₁ k).cumKraus u * localOp p₀ (Real.sqrt α • P₁.kraus [] k))ᴴ *
        ((subtree P₁ k).cumKraus u * localOp p₀ (Real.sqrt α • P₁.kraus [] k)) := by
      have hQ_ev : Q (2 * k) = subtree P₁ (2 * k / 2) := by
        dsimp only [Q]; simp only [hm, ↓reduceIte]
      have hA_ev : A (2 * k) = Real.sqrt α • P₁.kraus [] (2 * k / 2) := by
        dsimp only [A]; simp only [hm, ↓reduceIte]
      rw [hQ_ev, hA_ev]
      have hstep_eq : ∀ (a b : ℕ), a = b →
          ((subtree P₁ a).cumKraus u * localOp p₀ (Real.sqrt α • P₁.kraus [] a))ᴴ *
          ((subtree P₁ a).cumKraus u * localOp p₀ (Real.sqrt α • P₁.kraus [] a)) =
          ((subtree P₁ b).cumKraus u * localOp p₀ (Real.sqrt α • P₁.kraus [] b))ᴴ *
          ((subtree P₁ b).cumKraus u * localOp p₀ (Real.sqrt α • P₁.kraus [] b)) := by
        intro a b h; subst h; rfl
      exact hstep_eq _ _ hd
    rw [hstep, localOp_smul_real, Matrix.mul_smul, conjTranspose_smul, star_trivial,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hα0,
      subtree_cumKraus_gram, List.dropLast_append_getLast hne1]
  have hgram_odd : ∀ (v : {v : List ℕ // P₂.IsLeafNode v}),
      (G.cumKraus (hG_leaf_equiv (Sum.inr v)).1)ᴴ * G.cumKraus (hG_leaf_equiv (Sum.inr v)).1 =
        (1 - α) • ((P₂.cumKraus v.1)ᴴ * P₂.cumKraus v.1) := fun v => by
    have hne2 : v.1 ≠ [] := fun h0 => by
      have ht := v.2.2; rw [h0, hroot2] at ht; exact Bool.noConfusion ht
    let k := v.1.getLast hne2
    let u := v.1.dropLast
    change (G.cumKraus (u ++ [2 * k + 1]))ᴴ * G.cumKraus (u ++ [2 * k + 1]) = _
    rw [glueRoot_cumKraus_gram]
    have hm : (2 * k + 1) % 2 ≠ 0 := by omega
    have hd : (2 * k + 1) / 2 = k := by omega
    have hstep : ((Q (2 * k + 1)).cumKraus u * localOp p₀ (A (2 * k + 1)))ᴴ *
        ((Q (2 * k + 1)).cumKraus u * localOp p₀ (A (2 * k + 1))) =
        ((subtree P₂ k).cumKraus u *
          localOp (P₂.party []) (Real.sqrt (1 - α) • P₂.kraus [] k))ᴴ *
        ((subtree P₂ k).cumKraus u *
          localOp (P₂.party []) (Real.sqrt (1 - α) • P₂.kraus [] k)) := by
      have hQ_od : Q (2 * k + 1) =
          (show Function.update d₀ (P₂.party []) (P₂.nextDim [] ((2 * k + 1) / 2)) =
            Function.update d₀ p₀ (nextD (2 * k + 1)) by rw [hp2, hnd2]) ▸
            subtree P₂ ((2 * k + 1) / 2) := by
        dsimp only [Q]; simp only [hm, ↓reduceIte]
      have hA_od : A (2 * k + 1) =
          (Real.sqrt (1 - α) • P₂.kraus [] ((2 * k + 1) / 2)).submatrix
            (Fin.cast (hnd2 _).symm) (Fin.cast (congrArg d₀ hp2.symm)) := by
        dsimp only [A]; simp only [hm, ↓reduceIte]
      rw [hQ_od, hA_od]
      have hcast_eq : ∀ (j : ℕ) (hj : j = k) (p' : Fin m) (hp' : P₂.party [] = p')
          (r' : ℕ) (hr' : P₂.nextDim [] j = r')
          (hupd : Function.update d₀ (P₂.party []) (P₂.nextDim [] j) = Function.update d₀ p' r'),
          (((hupd ▸ subtree P₂ j : FineGrainedLOCC m (Function.update d₀ p' r') (Fin n)).cumKraus
              u) *
            localOp p' ((Real.sqrt (1 - α) • P₂.kraus [] j).submatrix
              (Fin.cast hr'.symm) (Fin.cast (congrArg d₀ hp'.symm))))ᴴ *
          (((hupd ▸ subtree P₂ j : FineGrainedLOCC m (Function.update d₀ p' r') (Fin n)).cumKraus
              u) *
            localOp p' ((Real.sqrt (1 - α) • P₂.kraus [] j).submatrix
              (Fin.cast hr'.symm) (Fin.cast (congrArg d₀ hp'.symm)))) =
            ((subtree P₂ k).cumKraus u *
              localOp (P₂.party []) (Real.sqrt (1 - α) • P₂.kraus [] k))ᴴ *
            ((subtree P₂ k).cumKraus u *
              localOp (P₂.party []) (Real.sqrt (1 - α) • P₂.kraus [] k)) := by
        intro j hj p' hp' r' hr' hupd
        subst hj; subst hp'; subst hr'
        have hB : (Real.sqrt (1 - α) • P₂.kraus [] k).submatrix
            (Fin.cast rfl) (Fin.cast rfl) = Real.sqrt (1 - α) • P₂.kraus [] k := by
          ext a b; rfl
        rw [hB]
      exact hcast_eq ((2 * k + 1) / 2) hd p₀ hp2 (nextD (2 * k + 1)) (hnd2 _) _
    rw [hstep, localOp_smul_real, Matrix.mul_smul, conjTranspose_smul, star_trivial,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt (sub_nonneg.mpr hα1),
      subtree_cumKraus_gram, List.dropLast_append_getLast hne2]
  have hout_even : ∀ v : {v : List ℕ // P₁.IsLeafNode v},
      G.outcome (hG_leaf_equiv (Sum.inl v)).1 = P₁.outcome v.1 := fun v => by
    have hne1 : v.1 ≠ [] := fun h0 => by
      have ht := v.2.2; rw [h0, hroot] at ht; exact Bool.noConfusion ht
    change G.outcome (v.1.dropLast ++ [2 * v.1.getLast hne1]) = P₁.outcome v.1
    rw [glueRoot_outcome_append]
    have hm : (2 * v.1.getLast hne1) % 2 = 0 := by omega
    have hd : (2 * v.1.getLast hne1) / 2 = v.1.getLast hne1 := by omega
    dsimp only [Q]; simp only [hm, ↓reduceIte, subtree_outcome, hd, List.dropLast_append_getLast]
  have hout_odd : ∀ v : {v : List ℕ // P₂.IsLeafNode v},
      G.outcome (hG_leaf_equiv (Sum.inr v)).1 = P₂.outcome v.1 := fun v => by
    have hne2 : v.1 ≠ [] := fun h0 => by
      have ht := v.2.2; rw [h0, hroot2] at ht; exact Bool.noConfusion ht
    change G.outcome (v.1.dropLast ++ [2 * v.1.getLast hne2 + 1]) = P₂.outcome v.1
    rw [glueRoot_outcome_append]
    have hm : (2 * v.1.getLast hne2 + 1) % 2 ≠ 0 := by omega
    have hd : (2 * v.1.getLast hne2 + 1) / 2 = v.1.getLast hne2 := by omega
    dsimp only [Q]; simp only [hm, ↓reduceIte]
    have hcast_out : ∀ {d₁ d₂ : Fin m → ℕ} (h : d₁ = d₂) (R : FineGrainedLOCC m d₁ (Fin n)),
        (h ▸ R : FineGrainedLOCC m d₂ (Fin n)).outcome v.1.dropLast = R.outcome v.1.dropLast :=
      fun h _ => by subst h; rfl
    rw [hcast_out, subtree_outcome, hd, List.dropLast_append_getLast]
  have hG_term : G.Terminates := by
    rw [FineGrainedLOCC.terminates_iff, ← hG_leaf_equiv.hasSum_iff]
    have h1 : HasSum (fun x : {v // P₁.IsLeafNode v} ⊕ {v // P₂.IsLeafNode v} =>
        Sum.elim (fun v => α • ((P₁.cumKraus v.1)ᴴ * P₁.cumKraus v.1)) (fun _ => 0) x)
        (α • (1 : Matrix (MultiIdx d₀) (MultiIdx d₀) ℂ)) := by
      refine (hasSum_subtype_iff_of_support_subset (s := Set.range Sum.inl) ?_).mp ?_
      · rintro (x | y) hy
        · exact ⟨x, rfl⟩
        · simp at hy
      · let e : {v // P₁.IsLeafNode v} ≃ Set.range
            (Sum.inl : {v // P₁.IsLeafNode v} → {v // P₁.IsLeafNode v} ⊕ {v // P₂.IsLeafNode v}) :=
          Equiv.ofInjective Sum.inl Sum.inl_injective
        exact e.hasSum_iff.mp (((FineGrainedLOCC.terminates_iff _).mp hterm₁).const_smul α)
    have h2 : HasSum (fun x : {v // P₁.IsLeafNode v} ⊕ {v // P₂.IsLeafNode v} =>
        Sum.elim (fun _ => 0) (fun v => (1 - α) • ((P₂.cumKraus v.1)ᴴ * P₂.cumKraus v.1)) x)
        ((1 - α) • (1 : Matrix (MultiIdx d₀) (MultiIdx d₀) ℂ)) := by
      refine (hasSum_subtype_iff_of_support_subset (s := Set.range Sum.inr) ?_).mp ?_
      · rintro (x | y) hy
        · simp at hy
        · exact ⟨y, rfl⟩
      · let e : {v // P₂.IsLeafNode v} ≃ Set.range
            (Sum.inr : {v // P₂.IsLeafNode v} → {v // P₁.IsLeafNode v} ⊕ {v // P₂.IsLeafNode v}) :=
          Equiv.ofInjective Sum.inr Sum.inr_injective
        exact e.hasSum_iff.mp (((FineGrainedLOCC.terminates_iff _).mp hterm₂).const_smul (1 - α))
    have hsum : HasSum (fun x => (G.cumKraus (hG_leaf_equiv x).1)ᴴ *
        G.cumKraus (hG_leaf_equiv x).1) (α • 1 + (1 - α) • 1) :=
      (h1.add h2).congr_fun fun x => by
        cases x with
        | inl v => simp [hgram_even v]
        | inr v => simp [hgram_odd v]
    rwa [← add_smul, add_sub_cancel, one_smul] at hsum
  have hG_succ : G.successProb S = α * P₁.successProb S + (1 - α) * P₂.successProb S := by
    rw [G.successProb_eq_tsum S, ← hG_leaf_equiv.tsum_eq]
    have hterm_even : ∀ v : {v : List ℕ // P₁.IsLeafNode v},
        S.prob (G.outcome (hG_leaf_equiv (Sum.inl v)).1) *
          (G.cumCP (hG_leaf_equiv (Sum.inl v)).1
            (S.state (G.outcome (hG_leaf_equiv (Sum.inl v)).1))).trace.re =
        α * (S.prob (P₁.outcome v.1) * (P₁.cumCP v.1 (S.state (P₁.outcome v.1))).trace.re) :=
      fun v => by
        rw [hout_even v, FineGrainedLOCC.cumCP_apply, FineGrainedLOCC.cumCP_apply,
          Matrix.trace_mul_comm (G.cumKraus _ * _), Matrix.trace_mul_comm (P₁.cumKraus _ * _),
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, hgram_even v, Matrix.smul_mul,
          Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
        ring
    have hterm_odd : ∀ v : {v : List ℕ // P₂.IsLeafNode v},
        S.prob (G.outcome (hG_leaf_equiv (Sum.inr v)).1) *
          (G.cumCP (hG_leaf_equiv (Sum.inr v)).1
            (S.state (G.outcome (hG_leaf_equiv (Sum.inr v)).1))).trace.re =
        (1 - α) * (S.prob (P₂.outcome v.1) * (P₂.cumCP v.1 (S.state (P₂.outcome v.1))).trace.re) :=
      fun v => by
        rw [hout_odd v, FineGrainedLOCC.cumCP_apply, FineGrainedLOCC.cumCP_apply,
          Matrix.trace_mul_comm (G.cumKraus _ * _), Matrix.trace_mul_comm (P₂.cumKraus _ * _),
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, hgram_odd v, Matrix.smul_mul,
          Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
        ring
    have h1 : HasSum (fun x : {v // P₁.IsLeafNode v} ⊕ {v // P₂.IsLeafNode v} =>
        Sum.elim (fun v => α * (S.prob (P₁.outcome v.1) *
          (P₁.cumCP v.1 (S.state (P₁.outcome v.1))).trace.re)) (fun _ => 0) x)
        (α * P₁.successProb S) := by
      refine (hasSum_subtype_iff_of_support_subset (s := Set.range Sum.inl) ?_).mp ?_
      · rintro (x | y) hy
        · exact ⟨x, rfl⟩
        · simp at hy
      · let e : {v // P₁.IsLeafNode v} ≃ Set.range
            (Sum.inl : {v // P₁.IsLeafNode v} → {v // P₁.IsLeafNode v} ⊕ {v // P₂.IsLeafNode v}) :=
          Equiv.ofInjective Sum.inl Sum.inl_injective
        rw [P₁.successProb_eq_tsum S]
        exact e.hasSum_iff.mp ((P₁.summable_successProb S).hasSum.mul_left α)
    have h2 : HasSum (fun x : {v // P₁.IsLeafNode v} ⊕ {v // P₂.IsLeafNode v} =>
        Sum.elim (fun _ => 0) (fun v => (1 - α) * (S.prob (P₂.outcome v.1) *
          (P₂.cumCP v.1 (S.state (P₂.outcome v.1))).trace.re)) x)
        ((1 - α) * P₂.successProb S) := by
      refine (hasSum_subtype_iff_of_support_subset (s := Set.range Sum.inr) ?_).mp ?_
      · rintro (x | y) hy
        · simp at hy
        · exact ⟨y, rfl⟩
      · let e : {v // P₂.IsLeafNode v} ≃ Set.range
            (Sum.inr : {v // P₂.IsLeafNode v} → {v // P₁.IsLeafNode v} ⊕ {v // P₂.IsLeafNode v}) :=
          Equiv.ofInjective Sum.inr Sum.inr_injective
        rw [P₂.successProb_eq_tsum S]
        exact e.hasSum_iff.mp ((P₂.summable_successProb S).hasSum.mul_left (1 - α))
    have hsum : HasSum (fun x => S.prob (G.outcome (hG_leaf_equiv x).1) *
        (G.cumCP (hG_leaf_equiv x).1 (S.state (G.outcome (hG_leaf_equiv x).1))).trace.re)
        (α * P₁.successProb S + (1 - α) * P₂.successProb S) :=
      (h1.add h2).congr_fun fun x => by
        cases x with
        | inl v => simp [hterm_even v]
        | inr v => simp [hterm_odd v]
    exact hsum.tsum_eq
  exact ⟨G, hG_term,
    glueRoot_hasWidthAtMost p₀ (P₁.outcome []) nextD A hA_sum Q _ hA_width.1 hA_width.2 hQ_width,
    hG_succ⟩

/-- **Theorem 1 (`thm:main`, full finite- and infinite-depth statement)**:
for any normalized multipartite state ensemble `S` and any terminating (possibly infinite-depth)
LOCC protocol `P` achieving success probability `t = P.successProb S`, there exists a terminating
LOCC protocol `P'` achieving the exact same success probability `t` in which every measurement on
a `d_loc`-dimensional local system has at most `2 * d_loc^2` nonzero outcomes. (When `P` has
finite depth `ℓ`, `thm_main_finite_depth` additionally gives depth `≤ ℓ` and total width
`≤ 2^ℓ * d^(2*ℓ)`.) -/
theorem thm_main {m n : ℕ} {d₀ : Fin m → ℕ}
    (S : StateEnsemble m d₀ n) (P : FineGrainedLOCC m d₀ (Fin n)) (hterm : P.Terminates) :
    ∃ P' : FineGrainedLOCC m d₀ (Fin n),
      P'.Terminates ∧
      P'.HasWidthAtMost (fun d => 2 * d ^ 2) ∧
      P'.successProb S = P.successProb S := by
  have hw_mono : ∀ (R : FineGrainedLOCC m d₀ (Fin n)),
      R.IsSlim → R.HasWidthAtMost (fun d => 2 * d ^ 2) := fun R hR =>
    (FineGrainedLOCC.hasWidthAtMost_iff _ _).mpr fun v hv hnl => by
      obtain ⟨hf, hc⟩ := (FineGrainedLOCC.hasWidthAtMost_iff _ _).mp
        ((FineGrainedLOCC.isSlim_iff _).mp hR) v hv hnl
      exact ⟨hf, hc.trans (by omega)⟩
  obtain ⟨Ω, mΩ, μ, hμ, cω, hc0ω, hcompω, hae_term, hsameω, _, hslimω, hsucc⟩ :=
    thm_conv_slim_successProb P hterm
  let Qω : Ω → FineGrainedLOCC m d₀ (Fin n) := fun ω => P.scaleKraus (cω ω) (hc0ω ω) (hcompω ω)
  obtain ⟨hint, hint_eq⟩ := hsucc S
  obtain ⟨ω_hi, hterm_hi, hge_hi⟩ := exists_ae_ge_integral hint hae_term
  obtain ⟨ω_lo, hterm_lo, hle_lo⟩ := exists_ae_le_integral hint hae_term
  rw [hint_eq] at hge_hi hle_lo
  by_cases hroot : P.isLeaf [] = true
  · -- 0-round protocol: `Qω ω_hi` has exact same root leaf and success probability.
    have heq_succ : (Qω ω_hi).successProb S = P.successProb S := by
      have hleaf_only : ∀ v : List ℕ, P.IsLeafNode v ↔ v = [] := fun v => by
        cases v with
        | nil =>
          rw [FineGrainedLOCC.isLeafNode_iff]
          exact ⟨fun _ => rfl, fun _ => ⟨P.isActive_nil, hroot⟩⟩
        | cons a rest =>
          have hno : ¬ P.IsActive (a :: rest) := by
            intro hact
            have hrec : ∀ w : List ℕ, P.IsActive (a :: w) → P.isLeaf [] = false := fun w hw => by
              induction w with
              | nil => exact hw.2
              | cons b t ihw => exact ihw hw.1
            have hf := hrec rest hact
            rw [hroot] at hf; exact Bool.noConfusion hf
          rw [FineGrainedLOCC.isLeafNode_iff]; simp [hno]
      have hleaf_hi : ∀ v : List ℕ, (Qω ω_hi).IsLeafNode v ↔ v = [] := fun v =>
        (P.scaleKraus_isLeafNode _ _ _ v).trans (hleaf_only v)
      rw [(Qω ω_hi).successProb_eq_tsum S, P.successProb_eq_tsum S]
      rw [tsum_eq_single (⟨[], (hleaf_hi []).mpr rfl⟩ : {v // (Qω ω_hi).IsLeafNode v})
        (fun v hv => absurd (Subtype.ext ((hleaf_hi v.1).mp v.2)) hv)]
      rw [tsum_eq_single (⟨[], (hleaf_only []).mpr rfl⟩ : {v // P.IsLeafNode v})
        (fun v hv => absurd (Subtype.ext ((hleaf_only v.1).mp v.2)) hv)]
      simp [FineGrainedLOCC.cumCP_apply, FineGrainedLOCC.cumKraus_nil, Qω]
    exact ⟨Qω ω_hi, hterm_hi, hw_mono _ (hslimω ω_hi), heq_succ⟩
  · have hrootF : P.isLeaf [] = false := Bool.eq_false_iff.mpr hroot
    by_cases heq : (Qω ω_hi).successProb S = (Qω ω_lo).successProb S
    · exact ⟨Qω ω_hi, hterm_hi, hw_mono _ (hslimω ω_hi), by linarith⟩
    · have hlt : (Qω ω_lo).successProb S < (Qω ω_hi).successProb S :=
        lt_of_le_of_ne (hle_lo.trans hge_hi) (Ne.symm heq)
      let α : ℝ := (P.successProb S - (Qω ω_lo).successProb S) /
        ((Qω ω_hi).successProb S - (Qω ω_lo).successProb S)
      have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hle_lo) (sub_pos.mpr hlt).le
      have hα1 : α ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hge_hi _)
      have hsame12 : (Qω ω_lo).HasSameTreeStructure (Qω ω_hi) := by
        rw [FineGrainedLOCC.hasSameTreeStructure_iff]
        exact ⟨rfl, rfl, rfl, rfl⟩
      obtain ⟨P', hP'term, hP'w, hP's⟩ := mix_two_slim_protocols (Qω ω_hi) (Qω ω_lo)
        hterm_hi hterm_lo hsame12 hrootF (hslimω ω_hi) (hslimω ω_lo) hα0 hα1 S
      refine ⟨P', hP'term, hP'w, ?_⟩
      rw [hP's]
      have hden : (Qω ω_hi).successProb S - (Qω ω_lo).successProb S ≠ 0 := (sub_pos.mpr hlt).ne'
      dsimp only [α]
      field_simp [hden]
      ring

/-! ### 5. Non-degenerate 2-party, 2-qubit joint non-vacuity witnesses -/

/-- Concrete 2-party, 2-qubit (`m = 2, d₀ = ![2, 2], n = 2`) normalized state ensemble
consisting of `|00⟩⟨00|` and `|11⟩⟨11|` with equal prior probabilities `1/2, 1/2`. -/
noncomputable def twoQubitEnsemble : StateEnsemble 2 ![2, 2] 2 where
  prob := ![1 / 2, 1 / 2]
  state := fun i =>
    let k0 : MultiIdx ![2, 2] := fun j => Fin.cast (by fin_cases j <;> rfl) i
    Matrix.single k0 k0 1
  prob_nonneg := fun i => by fin_cases i <;> norm_num
  sum_prob_le_one := by simp [Fin.sum_univ_two]; norm_num
  isDensity := fun i => by
    let k0 : MultiIdx ![2, 2] := fun j => Fin.cast (by fin_cases j <;> rfl) i
    refine ⟨?_, by simp⟩
    have h1 : Matrix.single k0 k0 (1 : ℂ) =
        (Matrix.single k0 k0 (1 : ℂ))ᴴ * Matrix.single k0 k0 1 := by
      ext a b
      rw [Matrix.mul_apply]
      rw [Finset.sum_eq_single k0
        (fun x _ hx => by simp [Ne.symm hx])
        (fun h => absurd (Finset.mem_univ k0) h)]
      simp only [conjTranspose_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero]
      by_cases ha : k0 = a <;> by_cases hb : k0 = b <;> simp [ha, hb]
    rw [h1]
    exact posSemidef_conjTranspose_mul_self _

/-- Concrete 1-round LOCC protocol on 2 qubits (`d₀ = ![2, 2]`): Party 0 measures in the
computational basis `{|0⟩⟨0|, |1⟩⟨1|}` and outputs the measurement outcome, preserving global
output dimension `4` on every leaf. -/
noncomputable def twoQubitProtocol : FineGrainedLOCC 2 ![2, 2] (Fin 2) where
  isLeaf := fun v => decide (v ≠ [])
  outcome := fun v => match v with | 0 :: _ => 0 | _ => 1
  party := fun _ => 0
  nextDim := fun _ _ => 2
  kraus := fun v k =>
    if hk : k < 2 then
      (Matrix.single (⟨k, hk⟩ : Fin 2) (⟨k, hk⟩ : Fin 2) (1 : ℂ)).submatrix
        (Fin.cast rfl)
        (Fin.cast (by cases v with | nil => rfl | cons _ _ => rw [dimsOf_cons]; simp))
    else 0
  completeness := fun v _ => by
    have hdims2 : dimsOf ![2, 2] (fun _ => (0 : Fin 2)) (fun _ _ => 2) v 0 = 2 := by
      cases v with | nil => rfl | cons _ _ => rw [dimsOf_cons]; simp
    have hsum2 : ∑ k ∈ Finset.range 2,
        ((if hk : k < 2 then
            (Matrix.single (⟨k, hk⟩ : Fin 2) (⟨k, hk⟩ : Fin 2) (1 : ℂ)).submatrix
              (Fin.cast rfl) (Fin.cast hdims2) else 0)ᴴ *
          (if hk : k < 2 then
            (Matrix.single (⟨k, hk⟩ : Fin 2) (⟨k, hk⟩ : Fin 2) (1 : ℂ)).submatrix
              (Fin.cast rfl) (Fin.cast hdims2) else 0)) = 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      ext a b
      simp only [Nat.zero_lt_succ, Nat.lt_add_one, ↓reduceDIte, Matrix.add_apply, Matrix.mul_apply,
        conjTranspose_apply, submatrix_apply, Matrix.single_apply, Matrix.one_apply,
        Fin.sum_univ_two, Fin.cast_eq_self]
      have hcast_inj : Fin.cast hdims2 a = Fin.cast hdims2 b ↔ a = b := Fin.cast_inj _
      simp only [← hcast_inj]
      generalize Fin.cast hdims2 a = a'
      generalize Fin.cast hdims2 b = b'
      fin_cases a' <;> fin_cases b' <;> simp
    rw [← hsum2]
    exact hasSum_sum_of_ne_finset_zero (s := Finset.range 2) fun k hk => by
      rw [Finset.mem_range, not_lt] at hk
      simp [not_lt.mpr hk]

/-- Joint non-vacuity witness on a non-degenerate 2-party, 2-qubit system (`m = 2, d₀ = ![2, 2]`,
`n = 2`, output dimensions `D = ![4, 4]`): jointly inhabits all hypotheses of Theorems 1, 4, 7,
and 8, with `twoQubitProtocol.successProb twoQubitEnsemble = 1`. -/
theorem twoQubit_joint_witness :
    twoQubitEnsemble.IsNormalized ∧
    twoQubitProtocol.Terminates ∧
    twoQubitProtocol.HasDepthAtMost 1 ∧
    twoQubitProtocol.HasOutputDims ![4, 4] ∧
    twoQubitProtocol.successProb twoQubitEnsemble = 1 := by
  have hnorm : twoQubitEnsemble.IsNormalized := by
    rw [StateEnsemble.isNormalized_iff]; simp [twoQubitEnsemble, Fin.sum_univ_two]; norm_num
  have hdepth : twoQubitProtocol.HasDepthAtMost 1 :=
    (FineGrainedLOCC.hasDepthAtMost_iff _ _).mpr fun v hlen _ => by
      cases v with
      | nil => simp at hlen
      | cons _ _ => rfl
  have hterm : twoQubitProtocol.Terminates := twoQubitProtocol.terminates_of_hasDepthAtMost hdepth
  have hdims_all : ∀ v : List ℕ, twoQubitProtocol.dims v = ![2, 2] := fun v => by
    induction v with
    | nil => rfl
    | cons a rest ih =>
      change Function.update (twoQubitProtocol.dims rest) 0 2 = ![2, 2]
      rw [ih]; funext j; fin_cases j <;> simp
  have hD : twoQubitProtocol.HasOutputDims ![4, 4] := fun v hv => by
    have hcard : Fintype.card (MultiIdx (twoQubitProtocol.dims v)) = 4 := by
      rw [hdims_all v, card_multiIdx]; simp [Fin.prod_univ_two]
    rw [hcard]
    cases v with
    | nil => exact Bool.noConfusion hv.2
    | cons k _ => cases k <;> simp [twoQubitProtocol]
  have hsucc : twoQubitProtocol.successProb twoQubitEnsemble = 1 := by
    rw [twoQubitProtocol.successProb_eq_tsum twoQubitEnsemble]
    have hleaf_iff : ∀ v : List ℕ, twoQubitProtocol.IsLeafNode v ↔ ∃ k : ℕ, v = [k] := fun v => by
      cases v with
      | nil => rw [FineGrainedLOCC.isLeafNode_iff]; simp [twoQubitProtocol]
      | cons k rest =>
        cases rest with
        | nil =>
          exact ⟨fun _ => ⟨k, rfl⟩, fun _ => ⟨⟨twoQubitProtocol.isActive_nil, rfl⟩, rfl⟩⟩
        | cons b tail =>
          rw [FineGrainedLOCC.isLeafNode_iff, FineGrainedLOCC.isActive_cons]
          simp [twoQubitProtocol]
    let e : ℕ ≃ {v : List ℕ // twoQubitProtocol.IsLeafNode v} :=
      { toFun := fun k => ⟨[k], (hleaf_iff [k]).mpr ⟨k, rfl⟩⟩
        invFun := fun v => ((hleaf_iff v.1).mp v.2).choose
        left_inv := fun k => by
          have h := ((hleaf_iff [k]).mp ((hleaf_iff [k]).mpr ⟨k, rfl⟩)).choose_spec
          exact (List.cons.inj h).1.symm
        right_inv := fun v => Subtype.ext ((hleaf_iff v.1).mp v.2).choose_spec.symm }
    rw [← e.tsum_eq]
    have htr_diag : ∀ (i : Fin 2),
        (twoQubitProtocol.cumCP [i.1] (twoQubitEnsemble.state i)).trace.re = 1 := fun i => by
      rw [FineGrainedLOCC.cumCP_apply, FineGrainedLOCC.cumKraus_cons, FineGrainedLOCC.cumKraus_nil,
        Matrix.mul_one]
      let k0 : MultiIdx ![2, 2] := fun j => Fin.cast (by fin_cases j <;> rfl) i
      let K : Matrix (MultiIdx (Function.update (twoQubitProtocol.dims [])
          (twoQubitProtocol.party []) (twoQubitProtocol.nextDim [] i.1))) (MultiIdx ![2, 2]) ℂ :=
        localOp (twoQubitProtocol.party []) (twoQubitProtocol.kraus [] i.1)
      change (K * Matrix.single k0 k0 (1 : ℂ) * Kᴴ).trace.re = 1
      have htr_eq : (K * Matrix.single k0 k0 (1 : ℂ) * Kᴴ).trace =
          ∑ x, K x k0 * star (K x k0) := by
        rw [Matrix.trace]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.single_apply,
          mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single k0 (fun b _ hb => by simp [Ne.symm hb])
          (fun h => absurd (Finset.mem_univ k0) h)]
        rw [Finset.sum_eq_single k0 (fun b _ hb => by simp [Ne.symm hb])
          (fun h => absurd (Finset.mem_univ k0) h)]
        simp
      rw [htr_eq]
      let x0 : MultiIdx (Function.update (twoQubitProtocol.dims [])
          (twoQubitProtocol.party []) (twoQubitProtocol.nextDim [] i.1)) :=
        fun j => Fin.cast (by fin_cases j <;> rfl) i
      have hx0_val : K x0 k0 = 1 := by
        dsimp only [K]
        rw [localOp_apply]
        have hsnd : (splitPartyUpdate (twoQubitProtocol.dims []) (twoQubitProtocol.party [])
            (twoQubitProtocol.nextDim [] i.1) x0).2 =
            (splitParty (twoQubitProtocol.dims []) (twoQubitProtocol.party []) k0).2 := by
          funext j
          apply Fin.ext
          simp only [splitPartyUpdate_snd, splitParty_snd, Fin.val_cast, x0, k0]
        simp only [hsnd, ↓reduceIte, splitPartyUpdate_fst, splitParty_fst]
        simp only [twoQubitProtocol, i.2, ↓reduceDIte, submatrix_apply, Matrix.single_apply,
          Fin.cast_eq_self]
        have h1 : x0 0 = i := Fin.ext (by simp [x0])
        have h2 : Fin.cast (by simp) (k0 0) = i := Fin.ext (by simp [k0])
        rw [h1, h2]
        split_ifs with h
        · rfl
        · exact absurd ⟨Fin.ext rfl, Fin.ext rfl⟩ h
      have hx_ne : ∀ x, x ≠ x0 → K x k0 = 0 := fun x hx => by
        dsimp only [K]
        rw [localOp_apply]
        by_cases hsnd : (splitPartyUpdate (twoQubitProtocol.dims []) (twoQubitProtocol.party [])
            (twoQubitProtocol.nextDim [] i.1) x).2 =
            (splitParty (twoQubitProtocol.dims []) (twoQubitProtocol.party []) k0).2
        · simp only [hsnd, ↓reduceIte, splitPartyUpdate_fst, splitParty_fst]
          simp only [twoQubitProtocol, i.2, ↓reduceDIte, submatrix_apply, Matrix.single_apply,
            Fin.cast_eq_self]
          have h0ne : x 0 ≠ i := by
            intro hx0'
            apply hx; funext j
            fin_cases j
            · exact Fin.ext (by simpa [x0] using congrArg Fin.val hx0')
            · have hj := congrArg Fin.val (congrFun hsnd ⟨1, by decide⟩)
              simp only [splitPartyUpdate_snd, splitParty_snd, Fin.val_cast, k0] at hj
              exact Fin.ext (by simpa [x0] using hj)
          split_ifs with h
          · exact absurd (Fin.ext (congrArg Fin.val h.1.symm)) h0ne
          · rfl
        · simp only [hsnd, ↓reduceIte]
      rw [Finset.sum_eq_single x0 (fun x _ hx => by rw [hx_ne x hx]; simp)
        (fun h => absurd (Finset.mem_univ x0) h), hx0_val]
      simp
    have hterm_k : ∀ k : ℕ,
        twoQubitEnsemble.prob (twoQubitProtocol.outcome (e k).1) *
          (twoQubitProtocol.cumCP (e k).1
            (twoQubitEnsemble.state (twoQubitProtocol.outcome (e k).1))).trace.re =
          if k < 2 then 1 / 2 else 0 := fun k => by
      change twoQubitEnsemble.prob (twoQubitProtocol.outcome [k]) *
        (twoQubitProtocol.cumCP [k]
          (twoQubitEnsemble.state (twoQubitProtocol.outcome [k]))).trace.re = _
      by_cases hk : k < 2
      · simp only [hk, ↓reduceIte]
        have hk01 : k = 0 ∨ k = 1 := by omega
        rcases hk01 with rfl | rfl
        · have h1 : (twoQubitProtocol.cumCP [0] (twoQubitEnsemble.state 0)).trace.re = 1 :=
            htr_diag 0
          change twoQubitEnsemble.prob 0 *
            (twoQubitProtocol.cumCP [0] (twoQubitEnsemble.state 0)).trace.re = _
          rw [h1]; simp [twoQubitEnsemble]
        · have h1 : (twoQubitProtocol.cumCP [1] (twoQubitEnsemble.state 1)).trace.re = 1 :=
            htr_diag 1
          change twoQubitEnsemble.prob 1 *
            (twoQubitProtocol.cumCP [1] (twoQubitEnsemble.state 1)).trace.re = _
          rw [h1]; simp [twoQubitEnsemble]
      · simp only [hk, ↓reduceIte]
        rw [FineGrainedLOCC.cumCP_apply, FineGrainedLOCC.cumKraus_cons,
          FineGrainedLOCC.cumKraus_nil, Matrix.mul_one]
        have hk0 : twoQubitProtocol.kraus [] k = 0 := by
          dsimp only [twoQubitProtocol]; simp only [hk, ↓reduceDIte]
          rfl
        rw [hk0, localOp_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero,
          Complex.zero_re, mul_zero]
    simp_rw [hterm_k]
    rw [tsum_eq_sum (s := Finset.range 2) (fun k hk => by
      rw [Finset.mem_range, not_lt] at hk; simp [not_lt.mpr hk])]
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  exact ⟨hnorm, hterm, hdepth, hD, hsucc⟩

end MainResults

end Papers.arxiv_1904_10985

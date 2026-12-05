module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnold Filtser, Lee-Ad Gottlieb, Robert
   Krauthgamer, "Labelings vs. Embeddings: On Distributed Representations of Distances",
   arXiv:1907.06857, https://arxiv.org/abs/1907.06857. Original paper copyright (c) 2019 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1907_06857.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Graphs: Prioritized Distortion--Dimension Trade-offs

Formalizes Theorem 2.4 and
Corollary 2.5 of `arXiv:1907.06857`.
-/

public section

namespace Papers.arxiv_1907_06857

section Theorem24

/-- Minimum distance from `x` to a nonempty finite set `A ⊆ X`. -/
def distToFinset {X : Type*} [PseudoMetricSpace X] (x : X) (A : Finset X) (hA : A.Nonempty) : ℝ :=
  A.inf' hA (fun a ↦ dist x a)

private lemma distToFinset_le {X : Type*} [PseudoMetricSpace X] (x : X) {A : Finset X}
    (hA : A.Nonempty) {a : X} (ha : a ∈ A) : distToFinset x A hA ≤ dist x a :=
  Finset.inf'_le (f := fun b ↦ dist x b) ha

private lemma exists_mem_distToFinset_eq {X : Type*} [PseudoMetricSpace X] (x : X) {A : Finset X}
    (hA : A.Nonempty) : ∃ a ∈ A, dist x a = distToFinset x A hA := by
  obtain ⟨a, ha, h⟩ := Finset.exists_mem_eq_inf' hA (fun b ↦ dist x b)
  exact ⟨a, ha, h.symm⟩

private lemma distToFinset_eq_zero_of_mem {X : Type*} [PseudoMetricSpace X] {x : X} {A : Finset X}
    (hA : A.Nonempty) (hx : x ∈ A) : distToFinset x A hA = 0 := by
  apply le_antisymm
  · exact (distToFinset_le x hA hx).trans_eq (dist_self x)
  · exact Finset.le_inf' hA _ fun a _ ↦ dist_nonneg

private lemma abs_distToFinset_sub_le {X : Type*} [PseudoMetricSpace X] (x y : X) {A : Finset X}
    (hA : A.Nonempty) : |distToFinset x A hA - distToFinset y A hA| ≤ dist x y := by
  have h1 : distToFinset x A hA - distToFinset y A hA ≤ dist x y := by
    obtain ⟨a, ha, hya⟩ := exists_mem_distToFinset_eq y hA
    have hxa : distToFinset x A hA ≤ dist x a := distToFinset_le x hA ha
    have htri : dist x a ≤ dist x y + dist y a := dist_triangle x y a
    linarith
  have h2 : distToFinset y A hA - distToFinset x A hA ≤ dist x y := by
    obtain ⟨a, ha, hxa⟩ := exists_mem_distToFinset_eq x hA
    have hya : distToFinset y A hA ≤ dist y a := distToFinset_le y hA ha
    have htri : dist y a ≤ dist y x + dist x a := dist_triangle y x a
    rw [dist_comm y x] at htri
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- **Theorem 2.4 (`thm:GeneralGraphPriorirtyDistortionEmbedding`)**: given a finite metric space
`(X, d)` with priority ordering `π : Fin n ≃ X` and a monotone unbounded function `β : ℕ → ℕ`,
there is an embedding `f : X → LinfSpace n` with prioritized dimension `j ↦ β (χ_β j)` and
prioritized contractive distortion `j ↦ 2 * χ_β j`. -/
theorem thm_general_graph_priority_distortion_embedding {X : Type*} [MetricSpace X] {n : ℕ}
    (π : Fin n ≃ X) (β : ℕ → ℕ) (hmono : Monotone β) (hunb : ∀ j, ∃ i, 1 ≤ i ∧ j ≤ β i) :
    ∃ f : X → LinfSpace n,
      HasPrioritizedDim f π (fun j ↦ β (chiBeta β hunb j)) ∧
      HasPrioritizedContractiveDistortion f π (fun j ↦ 2 * (chiBeta β hunb j : ℝ)) := by
  classical
  let χ := chiBeta β hunb
  let S : ℕ → Finset X := fun i ↦
    if i = 0 then ∅ else (Finset.univ.filter fun k : Fin n ↦ k.val + 1 ≤ β i).image π
  let A : Fin n → Finset X := fun k ↦ insert (π k) (S (χ (k.val + 1) - 1))
  have hA_ne : ∀ k : Fin n, (A k).Nonempty := fun k ↦ Finset.insert_nonempty _ _
  let f : X → LinfSpace n := fun x ↦ WithLp.toLp ⊤ fun k : Fin n ↦ distToFinset x (A k) (hA_ne k)
  refine ⟨f, ?_, ?_⟩
  · rw [hasPrioritizedDim_iff]
    -- If `β (χ (j.val + 1)) ≤ k.val`, then `π j ∈ S (χ (k.val + 1) - 1)`.
    intro j k hjk
    have hlt : β (χ (j.val + 1)) < k.val + 1 := Nat.lt_succ_of_le hjk
    have hχlt : χ (j.val + 1) < χ (k.val + 1) := by
      by_contra hge
      have hle : χ (k.val + 1) ≤ χ (j.val + 1) := not_lt.mp hge
      have := (le_beta_chiBeta hunb (k.val + 1)).trans (hmono hle)
      omega
    have hχpos : 1 ≤ χ (j.val + 1) := one_le_chiBeta hunb _
    have hne0 : χ (k.val + 1) - 1 ≠ 0 := by omega
    have hmemS : π j ∈ S (χ (k.val + 1) - 1) := by
      dsimp only [S]
      simp only [hne0, ↓reduceIte]
      refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      have hle_χ : chiBeta β hunb (j.val + 1) ≤ χ (k.val + 1) - 1 := by
        change χ (j.val + 1) ≤ χ (k.val + 1) - 1
        omega
      exact (le_beta_chiBeta hunb (j.val + 1)).trans (hmono hle_χ)
    exact distToFinset_eq_zero_of_mem (hA_ne k) (Finset.mem_insert_of_mem hmemS)
  · rw [hasPrioritizedContractiveDistortion_iff]
    refine ⟨?_, ?_⟩
    · -- 1-Lipschitz.
      intro x y
      exact dist_linfSpace_le_of_forall (f x) (f y) dist_nonneg fun k ↦
        abs_distToFinset_sub_le x y (hA_ne k)
    · -- Prioritized contractive distortion `2 * χ (j.val + 1)`.
      intro j m _
      set x := π j
      set y := π m
      set Δ := dist x y
      set r := χ (j.val + 1)
      have hr1 : 1 ≤ r := one_le_chiBeta hunb (j.val + 1)
      have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
      by_cases hΔ : Δ = 0
      · rw [hΔ, mul_zero]; exact dist_nonneg
      have hΔpos : 0 < Δ := lt_of_le_of_ne dist_nonneg (Ne.symm hΔ)
      let pairDist (z : X) : ℝ := min (dist x z) (dist y z)
      let α : ℕ → WithTop ℝ := fun i ↦
        if h : (S i).Nonempty then (((S i).inf' h pairDist : ℝ) : WithTop ℝ) else ⊤
      have hα0 : α 0 = ⊤ := by simp [α, S]
      have hSr_mem : x ∈ S r := by
        dsimp only [S]
        simp only [show r ≠ 0 by omega, ↓reduceIte]
        exact Finset.mem_image.mpr
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_beta_chiBeta hunb (j.val + 1)⟩, rfl⟩
      have hαr : α r = (0 : ℝ) := by
        have hne : (S r).Nonempty := ⟨x, hSr_mem⟩
        dsimp only [α]
        simp only [hne, ↓reduceDIte]
        congr 1
        apply le_antisymm
        · exact (Finset.inf'_le (f := pairDist) hSr_mem).trans (by simp [pairDist])
        · exact Finset.le_inf' hne _ fun z _ ↦ le_min dist_nonneg dist_nonneg
      have hex_i : ∃ i < r, ∃ a : ℝ, α (i + 1) = a ∧ a ≤ Δ / 2 - Δ / (2 * r) ∧
          ((a + Δ / (2 * r) : ℝ) : WithTop ℝ) ≤ α i := by
        by_contra hno
        push Not at hno
        have hind : ∀ q ≤ r, ∃ a : ℝ, α (r - q) = a ∧ a ≤ (q : ℝ) * Δ / (2 * r) := by
          intro q hqr
          induction q with
          | zero =>
            refine ⟨0, by simpa using hαr, by positivity⟩
          | succ q ih =>
            obtain ⟨a, ha_eq, ha_le⟩ := ih (by omega)
            have hq_le : (q : ℝ) ≤ (r : ℝ) - 1 := by
              have : (q : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hqr
              linarith
            have ha_half : a ≤ Δ / 2 - Δ / (2 * r) := by
              have h1 : (q : ℝ) * Δ / (2 * r) ≤ ((r : ℝ) - 1) * Δ / (2 * r) := by gcongr
              have h2 : ((r : ℝ) - 1) * Δ / (2 * r) = Δ / 2 - Δ / (2 * r) := by field_simp
              linarith
            have hstep := hno (r - (q + 1)) (by omega) a
              (by rwa [show r - (q + 1) + 1 = r - q by omega]) ha_half
            cases hprev : α (r - (q + 1)) with
            | top => rw [hprev] at hstep; exact absurd le_top (not_le.mpr hstep)
            | coe b =>
              rw [hprev] at hstep
              have hlt_b : b < a + Δ / (2 * r) := by exact_mod_cast hstep
              refine ⟨b, rfl, ?_⟩
              have : ((q + 1 : ℕ) : ℝ) * Δ / (2 * r) = (q : ℝ) * Δ / (2 * r) + Δ / (2 * r) := by
                push_cast; ring
              linarith
        obtain ⟨a, ha0, _⟩ := hind r le_rfl
        rw [Nat.sub_self, hα0] at ha0
        cases ha0
      obtain ⟨i, hir, a, hαi1, ha_half, hαi_lb⟩ := hex_i
      have hSi1_ne : (S (i + 1)).Nonempty := by
        by_contra hemp
        dsimp only [α] at hαi1
        simp only [hemp, ↓reduceDIte] at hαi1
        cases hαi1
      have ha_eq : (S (i + 1)).inf' hSi1_ne pairDist = a := by
        dsimp only [α] at hαi1
        simp only [hSi1_ne, ↓reduceDIte] at hαi1
        exact WithTop.coe_injective hαi1
      obtain ⟨z, hz_mem, hz_dist_symm⟩ := Finset.exists_mem_eq_inf' hSi1_ne pairDist
      have hz_dist : pairDist z = a := hz_dist_symm.symm.trans ha_eq
      have hz_notMem : z ∉ S i := by
        intro hzSi
        have hSi_ne : (S i).Nonempty := ⟨z, hzSi⟩
        have hle_a : (S i).inf' hSi_ne pairDist ≤ a :=
          (Finset.inf'_le (f := pairDist) hzSi).trans_eq hz_dist
        dsimp only [α] at hαi_lb
        simp only [hSi_ne, ↓reduceDIte] at hαi_lb
        have hlb : a + Δ / (2 * r) ≤ (S i).inf' hSi_ne pairDist := by exact_mod_cast hαi_lb
        have : 0 < Δ / (2 * r) := by positivity
        linarith
      have hz_S : z ∈ (Finset.univ.filter fun k : Fin n ↦ k.val + 1 ≤ β (i + 1)).image π := by
        simpa [S] using hz_mem
      obtain ⟨k, hk_filt, rfl⟩ := Finset.mem_image.mp hz_S
      have hk_le : k.val + 1 ≤ β (i + 1) := (Finset.mem_filter.mp hk_filt).2
      have hχk_eq : χ (k.val + 1) = i + 1 := by
        apply le_antisymm
        · exact chiBeta_le hunb (Nat.succ_pos i) hk_le
        · by_contra hlt
          have hle : χ (k.val + 1) ≤ i := by omega
          have hi_pos : 1 ≤ i := le_trans (one_le_chiBeta hunb (k.val + 1)) hle
          have hmem_i : π k ∈ S i := by
            dsimp only [S]
            simp only [show i ≠ 0 by omega, ↓reduceIte]
            exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (le_beta_chiBeta hunb (k.val + 1)).trans (hmono hle)⟩, rfl⟩
          exact hz_notMem hmem_i
      have hAk_eq : A k = insert (π k) (S i) := by
        dsimp only [A]; rw [hχk_eq, Nat.add_sub_cancel]
      have hSi_lb : ∀ w ∈ S i, a + Δ / (2 * r) ≤ dist x w ∧ a + Δ / (2 * r) ≤ dist y w := by
        intro w hw
        have hSi_ne : (S i).Nonempty := ⟨w, hw⟩
        dsimp only [α] at hαi_lb
        simp only [hSi_ne, ↓reduceDIte] at hαi_lb
        have h1 : a + Δ / (2 * r) ≤ (S i).inf' hSi_ne pairDist := by exact_mod_cast hαi_lb
        have h2 : (S i).inf' hSi_ne pairDist ≤ pairDist w := Finset.inf'_le (f := pairDist) hw
        have h3 : a + Δ / (2 * r) ≤ min (dist x w) (dist y w) := h1.trans h2
        exact ⟨le_trans h3 (min_le_left _ _), le_trans h3 (min_le_right _ _)⟩
      have hcoord := abs_sub_le_dist_linfSpace (f x) (f y) k
      have hstep_gap : Δ / (2 * r) ≤
          |distToFinset x (A k) (hA_ne k) - distToFinset y (A k) (hA_ne k)| := by
        rcases le_total (dist x (π k)) (dist y (π k)) with hxy_le | hyx_le
        · have hxk : dist x (π k) = a := by
            dsimp only [pairDist] at hz_dist; rwa [min_eq_left hxy_le] at hz_dist
          have hfx_le : distToFinset x (A k) (hA_ne k) ≤ a :=
            (distToFinset_le x (hA_ne k) (Finset.mem_insert_self _ _)).trans_eq hxk
          have hyk : a + Δ / (2 * r) ≤ dist y (π k) := by
            have htri := dist_triangle x (π k) y
            rw [dist_comm (π k) y] at htri
            linarith
          have hfy_ge : a + Δ / (2 * r) ≤ distToFinset y (A k) (hA_ne k) := by
            refine Finset.le_inf' (hA_ne k) _ fun w hw ↦ ?_
            rw [hAk_eq, Finset.mem_insert] at hw
            rcases hw with rfl | hwSi
            · exact hyk
            · exact (hSi_lb w hwSi).2
          have : Δ / (2 * r) ≤ distToFinset y (A k) (hA_ne k) - distToFinset x (A k) (hA_ne k) := by
            linarith
          exact this.trans (by rw [abs_sub_comm]; exact le_abs_self _)
        · have hyk : dist y (π k) = a := by
            dsimp only [pairDist] at hz_dist; rwa [min_eq_right hyx_le] at hz_dist
          have hfy_le : distToFinset y (A k) (hA_ne k) ≤ a :=
            (distToFinset_le y (hA_ne k) (Finset.mem_insert_self _ _)).trans_eq hyk
          have hxk : a + Δ / (2 * r) ≤ dist x (π k) := by
            have htri := dist_triangle x (π k) y
            rw [dist_comm (π k) y] at htri
            linarith
          have hfx_ge : a + Δ / (2 * r) ≤ distToFinset x (A k) (hA_ne k) := by
            refine Finset.le_inf' (hA_ne k) _ fun w hw ↦ ?_
            rw [hAk_eq, Finset.mem_insert] at hw
            rcases hw with rfl | hwSi
            · exact hxk
            · exact (hSi_lb w hwSi).1
          have : Δ / (2 * r) ≤ distToFinset x (A k) (hA_ne k) - distToFinset y (A k) (hA_ne k) := by
            linarith
          exact this.trans (le_abs_self _)
      have hmul_eq : 1 / (2 * (r : ℝ)) * Δ = Δ / (2 * (r : ℝ)) := by ring
      rw [hmul_eq]
      exact hstep_gap.trans hcoord

/-- **Corollary 2.5 (Part 1, `cor:GeneralGraphPriorirtyDistortionEmbedding`)**: for every `t ≥ 1`,
every finite metric space with priority ordering `π` embeds into $\ell_\infty$ with prioritized
dimension `j ↦ 2^t * j` and prioritized contractive distortion `j ↦ 2 * max 1 ⌈(log₂ j) / t⌉₊`
(which equals `2 * ⌈(log₂ j) / t⌉₊` for every `j ≥ 2`). -/
theorem cor_general_graph_priority_distortion_embedding_log {X : Type*} [MetricSpace X] {n : ℕ}
    (π : Fin n ≃ X) {t : ℕ} (ht : 1 ≤ t) :
    ∃ f : X → LinfSpace n,
      HasPrioritizedDim f π (fun j ↦ 2 ^ t * j) ∧
      HasPrioritizedContractiveDistortion f π
        (fun j ↦ 2 * (max 1 ⌈Real.logb 2 j / (t : ℝ)⌉₊ : ℝ)) := by
  let β : ℕ → ℕ := fun i ↦ 2 ^ (t * i)
  have hmono : Monotone β := fun i₁ i₂ h ↦
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left t h)
  have hunb : ∀ j, ∃ i, 1 ≤ i ∧ j ≤ β i := fun j ↦
    ⟨j + 1, Nat.succ_pos j, by
      have h1 : j ≤ 2 ^ j := le_of_lt Nat.lt_two_pow_self
      have h2 : j ≤ t * (j + 1) := by nlinarith
      exact h1.trans (Nat.pow_le_pow_right (by norm_num) h2)⟩
  obtain ⟨f, hdim, hdist_all⟩ := thm_general_graph_priority_distortion_embedding π β hmono hunb
  obtain ⟨hlip, hdist⟩ := hasPrioritizedContractiveDistortion_iff.mp hdist_all
  have hχ_eq : ∀ j : ℕ, 1 ≤ j → chiBeta β hunb j = max 1 ⌈Real.logb 2 j / (t : ℝ)⌉₊ := by
    intro j hj
    set m := max 1 ⌈Real.logb 2 j / (t : ℝ)⌉₊
    have hm1 : 1 ≤ m := le_max_left _ _
    have htpos : (0 : ℝ) < (t : ℝ) := by positivity
    have hjpos : (0 : ℝ) < (j : ℝ) := by positivity
    apply le_antisymm
    · refine chiBeta_le hunb hm1 ?_
      have h1 : Real.logb 2 (j : ℝ) / (t : ℝ) ≤ (m : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
      have h2 : Real.logb 2 (j : ℝ) ≤ (t : ℝ) * (m : ℝ) := by
        have := (div_le_iff₀ htpos).mp h1; linarith
      have h3 : (j : ℝ) ≤ (2 : ℝ) ^ ((t : ℝ) * (m : ℝ)) := by
        rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hjpos]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
      have h4 : (2 : ℝ) ^ ((t : ℝ) * (m : ℝ)) = ((2 ^ (t * m) : ℕ) : ℝ) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, Nat.cast_mul]
      rw [h4] at h3
      exact_mod_cast h3
    · refine max_le (one_le_chiBeta hunb j) ?_
      refine Nat.ceil_le.mpr ?_
      rw [div_le_iff₀ htpos]
      have hle : (j : ℝ) ≤ ((2 ^ (t * chiBeta β hunb j) : ℕ) : ℝ) := by
        exact_mod_cast le_beta_chiBeta hunb j
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hjpos hle
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
        mul_one, Nat.cast_mul] at hlog
      linarith
  have hdim_le : ∀ j : ℕ, 1 ≤ j → β (chiBeta β hunb j) ≤ 2 ^ t * j := by
    intro j hj
    rcases eq_or_lt_of_le hj with rfl | hj2
    · rw [hχ_eq 1 le_rfl]
      simp [β]
    · have hχ_gt : 1 ≤ chiBeta β hunb j := one_le_chiBeta hunb j
      by_cases hχ1 : chiBeta β hunb j = 1
      · rw [hχ1]
        dsimp [β]
        rw [mul_one]
        exact Nat.le_mul_of_pos_right _ hj
      · have hpred_pos : 1 ≤ chiBeta β hunb j - 1 := by omega
        have hlt : β (chiBeta β hunb j - 1) < j :=
          beta_lt_of_lt_chiBeta hunb hpred_pos (by omega)
        have heq : β (chiBeta β hunb j) = 2 ^ t * β (chiBeta β hunb j - 1) := by
          have hsub : 1 + (chiBeta β hunb j - 1) = chiBeta β hunb j := by omega
          dsimp only [β]
          rw [← pow_add]
          congr 1
          calc t * chiBeta β hunb j = t * (1 + (chiBeta β hunb j - 1)) := by rw [hsub]
            _ = t + t * (chiBeta β hunb j - 1) := by ring
        rw [heq]
        exact Nat.mul_le_mul_left _ hlt.le
  refine ⟨f, hdim.mono hdim_le,
    hasPrioritizedContractiveDistortion_iff.mpr ⟨hlip, fun k m hkm ↦ ?_⟩⟩
  simpa [hχ_eq (k.val + 1) (Nat.succ_pos _)] using hdist k m hkm

/-- **Corollary 2.5 (Part 2, `cor:GeneralGraphPriorirtyDistortionEmbedding`)**: every finite metric
space with priority ordering `π` embeds into $\ell_\infty$ with prioritized dimension `j ↦ j²`
(for all `j ≥ 1`) and prioritized contractive distortion
`j ↦ 2 * max 1 ⌈log₂ (log₂ j)⌉₊` (which equals `2 * ⌈log₂ (log₂ j)⌉₊` for every `j ≥ 3`). -/
theorem cor_general_graph_priority_distortion_embedding_loglog {X : Type*} [MetricSpace X] {n : ℕ}
    (π : Fin n ≃ X) :
    ∃ f : X → LinfSpace n,
      HasPrioritizedDim f π (fun j ↦ j ^ 2) ∧
      HasPrioritizedContractiveDistortion f π
        (fun j ↦ 2 * (max 1 ⌈Real.logb 2 (Real.logb 2 j)⌉₊ : ℝ)) := by
  let β : ℕ → ℕ := fun i ↦ 2 ^ (2 ^ i)
  have hmono : Monotone β := fun i₁ i₂ h ↦
    Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)
  have hunb : ∀ j, ∃ i, 1 ≤ i ∧ j ≤ β i := fun j ↦
    ⟨j + 1, Nat.succ_pos j, by
      have h1 : j ≤ 2 ^ j := le_of_lt Nat.lt_two_pow_self
      have h2 : j ≤ 2 ^ (j + 1) := h1.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j))
      exact h1.trans (Nat.pow_le_pow_right (by norm_num) h2)⟩
  obtain ⟨f₀, hdim₀, hdist_all₀⟩ :=
    thm_general_graph_priority_distortion_embedding π β hmono hunb
  obtain ⟨hlip₀, hdist₀⟩ := hasPrioritizedContractiveDistortion_iff.mp hdist_all₀
  have hχ_eq : ∀ j : ℕ, 1 ≤ j → chiBeta β hunb j = max 1 ⌈Real.logb 2 (Real.logb 2 j)⌉₊ := by
    intro j hj
    rcases le_or_gt j 4 with hj4 | hj5
    · have hχ1 : chiBeta β hunb j = 1 :=
        le_antisymm (chiBeta_le hunb le_rfl (by dsimp [β]; omega)) (one_le_chiBeta hunb j)
      have hceil1 : ⌈Real.logb 2 (Real.logb 2 j)⌉₊ ≤ 1 := by
        refine Nat.ceil_le.mpr ?_
        have hlog1 : Real.logb 2 (j : ℝ) ≤ 2 := by
          have hj4' : (j : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ) := by exact_mod_cast hj4
          have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hj4'
          rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at this
        by_cases hpos : 0 < Real.logb 2 (j : ℝ)
        · have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hlog1
          rw [Real.logb_self_eq_one (by norm_num)] at this
          simpa using this
        · have hnonpos : Real.logb 2 (j : ℝ) ≤ 0 := not_lt.mp hpos
          have hj1 : j = 1 := by
            by_contra hne
            have : (1 : ℝ) < (j : ℝ) := by exact_mod_cast (show 1 < j by omega)
            linarith [Real.logb_pos (by norm_num : (1 : ℝ) < 2) this]
          subst hj1
          simp
      rw [hχ1]
      omega
    · set m := max 1 ⌈Real.logb 2 (Real.logb 2 j)⌉₊
      have hm1 : 1 ≤ m := le_max_left _ _
      have hjpos : (0 : ℝ) < (j : ℝ) := by positivity
      have hj2 : (2 : ℝ) < (j : ℝ) := by exact_mod_cast (show 2 < j by omega)
      have hlogj_gt1 : 1 < Real.logb 2 (j : ℝ) := by
        have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) hj2
        rwa [Real.logb_self_eq_one (by norm_num)] at this
      have hlogj_pos : 0 < Real.logb 2 (j : ℝ) := by linarith
      apply le_antisymm
      · refine chiBeta_le hunb hm1 ?_
        have h1 : Real.logb 2 (Real.logb 2 (j : ℝ)) ≤ (m : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
        have h2 : Real.logb 2 (j : ℝ) ≤ (2 : ℝ) ^ m := by
          rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hlogj_pos,
            ← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
        have h3 : (j : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) ^ m) := by
          rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num) hjpos]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h2
        have h4 : (2 : ℝ) ^ ((2 : ℝ) ^ m) = ((2 ^ (2 ^ m) : ℕ) : ℝ) := by
          rw [show ((2 : ℝ) ^ m) = ((2 ^ m : ℕ) : ℝ) by norm_cast, Real.rpow_natCast]
          norm_cast
        rw [h4] at h3
        exact_mod_cast h3
      · refine max_le (one_le_chiBeta hunb j) ?_
        refine Nat.ceil_le.mpr ?_
        have hle : (j : ℝ) ≤ ((2 ^ (2 ^ chiBeta β hunb j) : ℕ) : ℝ) := by
          exact_mod_cast le_beta_chiBeta hunb j
        have hlog1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hjpos hle
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
          mul_one] at hlog1
        have hlog2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hlogj_pos hlog1
        rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
          mul_one] at hlog2
        exact hlog2
  -- Shift `f₀` by `-f₀ (π 0)` when `n ≥ 1` so `π 0` maps to `0` (dimension `0 ≤ 1²`)!
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨f₀, hasPrioritizedDim_iff.mpr fun k ↦ Fin.elim0 k,
      hasPrioritizedContractiveDistortion_iff.mpr ⟨hlip₀, fun k ↦ Fin.elim0 k⟩⟩
  let x₀ : X := π ⟨0, hn⟩
  let f : X → LinfSpace n := fun x ↦ f₀ x - f₀ x₀
  have hdist_eq : ∀ x y : X, dist (f x) (f y) = dist (f₀ x) (f₀ y) := fun x y ↦ by
    simp only [f, dist_eq_norm, sub_sub_sub_cancel_right]
  refine ⟨f, hasPrioritizedDim_iff.mpr ?_, hasPrioritizedContractiveDistortion_iff.mpr ⟨?_, ?_⟩⟩
  · intro k i hi
    rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
    · have hk_eq : k = ⟨0, hn⟩ := Fin.ext hk0
      rw [hk_eq]
      simp [f, x₀]
    · have hdim_k : β (chiBeta β hunb (k.val + 1)) ≤ (k.val + 1) ^ 2 := by
        by_cases hχ1 : chiBeta β hunb (k.val + 1) = 1
        · rw [hχ1]; dsimp [β]; nlinarith
        · have hpred_pos : 1 ≤ chiBeta β hunb (k.val + 1) - 1 := by
            have := one_le_chiBeta hunb (k.val + 1); omega
          have hlt : β (chiBeta β hunb (k.val + 1) - 1) < k.val + 1 :=
            beta_lt_of_lt_chiBeta hunb hpred_pos (by
              have := one_le_chiBeta hunb (k.val + 1); omega)
          have hsq : β (chiBeta β hunb (k.val + 1)) =
              (β (chiBeta β hunb (k.val + 1) - 1)) ^ 2 := by
            have hsub : chiBeta β hunb (k.val + 1) - 1 + 1 = chiBeta β hunb (k.val + 1) := by
              have := one_le_chiBeta hunb (k.val + 1); omega
            dsimp only [β]
            rw [← pow_mul]
            congr 1
            rw [← pow_succ, hsub]
          rw [hsq]
          exact Nat.pow_le_pow_left hlt.le 2
      have hdim_0 : β (chiBeta β hunb 1) ≤ (k.val + 1) ^ 2 :=
        (hmono (chiBeta_mono hunb (Nat.succ_pos k.val))).trans hdim_k
      have hfk : f₀ (π k) i = 0 := (hasPrioritizedDim_iff.mp hdim₀) k i (hdim_k.trans hi)
      have hf0 : f₀ x₀ i = 0 := (hasPrioritizedDim_iff.mp hdim₀) ⟨0, hn⟩ i (hdim_0.trans hi)
      simp [f, hfk, hf0]
  · intro x y; rw [hdist_eq]; exact hlip₀ x y
  · intro k m hkm
    rw [hdist_eq]
    simpa [hχ_eq (k.val + 1) (Nat.succ_pos _)] using hdist₀ k m hkm

end Theorem24

end Papers.arxiv_1907_06857

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stasys Jukna and Andrzej Lingas, "Lower Bounds
   for DeMorgan Circuits of Bounded Negation Width", lipics-stacs-2019-41, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2019.41. Original paper copyright (c) Stasys Jukna and
   Andrzej Lingas, licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/3.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2019_41.CliqueApprox
public import Papers.lipics_stacs_2019_41.FormulaBalancing
import CslibFrontier.Computability.Circuit.Unfolding
import CslibFrontier.Computability.Circuit.Monotone.KarchmerWigderson
import CslibFrontier.Computability.Communication.Disjointness
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Minimax
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large Clique Depth and Formula Size Lower Bounds (Corollaries 6.3 and 6.4)

This module proves the linear monotone depth lower bound `D_+(CLIQUE(n, n / 2)) = Ω(n)` of
Raz and Wigderson via a self-contained 3-cycle public-coin reduction from Set Disjointness to the
monotone Karchmer–Wigderson game of `CLIQUE(n, n / 2)`, and derives Corollaries 6.3 and 6.4 of
Jukna and Lingas (STACS 2019):

- `clique_half_monotone_depth_lower_bound`: every monotone circuit computing `CLIQUE(n, n / 2)`
  satisfies `n / 2 - 2 ≤ 2 ^ 16 * C.depth + 2 ^ 12` (hence `D_+(CLIQUE(n, n / 2)) = Ω(n)`).
- `corollary_6_3`: for `n ≥ 2 ^ 27` and `w ≤ n / (2 ^ 21 * (log₂ n + 2))`, every DeMorgan circuit
  of negation width `w` computing `CLIQUE(n, n / 2)` has depth `≥ n / 2 ^ 19`.
- `corollary_6_4`: for `n ≥ 2 ^ 27` and `w ≤ n / (2 ^ 21 * (log₂ n + 2))`, every constant-free
  DeMorgan formula of negation width `w` computing `CLIQUE(n, n / 2)` has leaf size at least
  `2 ^ (n / (3 * 2 ^ 19))` (via Theorem 1.9 and Corollary 6.3).
-/

public section

namespace Papers.lipics_stacs_2019_41

open Cslib Cslib.Circuits Cslib.BitString.Graph Cslib.Circuits.Clique
open Cslib.Circuits.Monotone Cslib.Communication Cslib.Probability Finset

/-! ### 3-Cycle Raz–Wigderson Reduction from Disjointness to Monotone KW of `CLIQUE(n, n/2)` -/

section RazWigderson

/-- Post-composition of a deterministic communication protocol's output. -/
private def protocolMap {X Y Z Z' : Type*} (f : Z → Z') : Protocol X Y Z → Protocol X Y Z'
  | .output z => .output (f z)
  | .alice send p₀ p₁ => .alice send (protocolMap f p₀) (protocolMap f p₁)
  | .bob send p₀ p₁ => .bob send (protocolMap f p₀) (protocolMap f p₁)

private theorem run_protocolMap {X Y Z Z' : Type*} (f : Z → Z') (p : Protocol X Y Z) (x : X)
    (y : Y) : (protocolMap f p).run x y = f (p.run x y) := by
  induction p with
  | output z => rfl
  | alice send p₀ p₁ ih₀ ih₁ | bob send p₀ p₁ ih₀ ih₁ =>
    simp only [protocolMap, Protocol.run_alice, Protocol.run_bob]
    cases send _ <;> simp [ih₀, ih₁]

private theorem depth_protocolMap {X Y Z Z' : Type*} (f : Z → Z') (p : Protocol X Y Z) :
    (protocolMap f p).depth = p.depth := by
  induction p with
  | output z => rfl
  | alice _ _ _ ih₀ ih₁ | bob _ _ _ ih₀ ih₁ => simp [protocolMap, ih₀, ih₁]

/-- Distinguished vertex `u*` (index `0`). -/
private def rwU (n : ℕ) (hn : 6 ≤ n) : Fin n := ⟨0, by omega⟩

/-- Distinguished vertex `a₀` (index `1`). -/
private def rwA0 (n : ℕ) (hn : 6 ≤ n) : Fin n := ⟨1, by omega⟩

/-- Vertex `a_{j+1}` (index `2 * j + 3`). -/
private def rwA (n : ℕ) (_hn : 6 ≤ n) (j : Fin (n / 2 - 2)) : Fin n :=
  ⟨2 * j.1 + 3, by omega⟩

/-- Vertex `c_{j+1}` (index `2 * j + 4`). -/
private def rwC (n : ℕ) (_hn : 6 ≤ n) (j : Fin (n / 2 - 2)) : Fin n :=
  ⟨2 * j.1 + 4, by omega⟩

/-- Alice's `n / 2`-clique vertex set encoding `x : BitString (n / 2 - 2)`. -/
private def rwAliceSet (n : ℕ) (hn : 6 ≤ n) (x : BitString (n / 2 - 2)) : Finset (Fin n) :=
  insert (rwU n hn) (insert (rwA0 n hn)
    (Finset.univ.image fun j : Fin (n / 2 - 2) => if x j then rwA n hn j else rwC n hn j))

private theorem rwAliceSet_card (n : ℕ) (hn : 6 ≤ n) (x : BitString (n / 2 - 2)) :
    (rwAliceSet n hn x).card = n / 2 := by
  set img := Finset.univ.image fun j : Fin (n / 2 - 2) =>
    if x j then rwA n hn j else rwC n hn j
  have hinj : Function.Injective fun j : Fin (n / 2 - 2) =>
      if x j then rwA n hn j else rwC n hn j := by
    intro j₁ j₂ h
    have hv := congrArg Fin.val h
    cases hx1 : x j₁ <;> cases hx2 : x j₂ <;> simp [hx1, hx2, rwA, rwC] at hv <;>
      exact Fin.ext (by omega)
  have himg_card : img.card = n / 2 - 2 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have ha0_not : rwA0 n hn ∉ img := by
    rw [Finset.mem_image]
    rintro ⟨j, -, hj⟩
    have hv := congrArg Fin.val hj
    cases hx : x j <;> simp [hx, rwA0, rwA, rwC] at hv
  have hu_not : rwU n hn ∉ insert (rwA0 n hn) img := by
    rw [Finset.mem_insert, not_or]
    refine ⟨by intro h; have := congrArg Fin.val h; simp [rwU, rwA0] at this, ?_⟩
    rw [Finset.mem_image]
    rintro ⟨j, -, hj⟩
    have hv := congrArg Fin.val hj
    cases hx : x j <;> simp [hx, rwU, rwA, rwC] at hv
  rw [rwAliceSet, Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem ha0_not,
    himg_card]
  omega

/-- Bob's `(n / 2 - 1)`-coloring encoding `y : BitString (n / 2 - 2)`. -/
private def rwBobColor (n : ℕ) (hn : 6 ≤ n) (y : BitString (n / 2 - 2)) :
    Fin n → Fin (n / 2 - 1) := fun v =>
  if hv3 : v.1 < 3 then ⟨0, by omega⟩
  else if hvm : v.1 < 2 * (n / 2 - 2) + 3 then
    let j : Fin (n / 2 - 2) := ⟨(v.1 - 3) / 2, by omega⟩
    if (v.1 - 3) % 2 = 0 then
      if y j then ⟨0, by omega⟩ else ⟨j.1 + 1, by omega⟩
    else ⟨j.1 + 1, by omega⟩
  else ⟨0, by omega⟩

private theorem rwBobColor_u (n : ℕ) (hn : 6 ≤ n) (y : BitString (n / 2 - 2)) :
    (rwBobColor n hn y (rwU n hn)).1 = 0 := by
  simp [rwBobColor, rwU]

private theorem rwBobColor_a0 (n : ℕ) (hn : 6 ≤ n) (y : BitString (n / 2 - 2)) :
    (rwBobColor n hn y (rwA0 n hn)).1 = 0 := by
  simp [rwBobColor, rwA0]

private theorem rwBobColor_a (n : ℕ) (hn : 6 ≤ n) (y : BitString (n / 2 - 2))
    (j : Fin (n / 2 - 2)) :
    (rwBobColor n hn y (rwA n hn j)).1 = if y j then 0 else j.1 + 1 := by
  have h1 : ¬ (2 * j.1 + 3 < 3) := by omega
  have h2 : 2 * j.1 + 3 < 2 * (n / 2 - 2) + 3 := by omega
  have h3 : (2 * j.1 + 3 - 3) % 2 = 0 := by omega
  have h4 : (⟨(2 * j.1 + 3 - 3) / 2, by omega⟩ : Fin (n / 2 - 2)) = j :=
    Fin.ext (by dsimp only; omega)
  simp only [rwBobColor, rwA, h1, ↓reduceDIte, h2, h3, ↓reduceIte, h4]
  cases y j <;> simp

private theorem rwBobColor_c (n : ℕ) (hn : 6 ≤ n) (y : BitString (n / 2 - 2))
    (j : Fin (n / 2 - 2)) :
    (rwBobColor n hn y (rwC n hn j)).1 = j.1 + 1 := by
  have h1 : ¬ (2 * j.1 + 4 < 3) := by omega
  have h2 : 2 * j.1 + 4 < 2 * (n / 2 - 2) + 3 := by omega
  have h3 : ¬ ((2 * j.1 + 4 - 3) % 2 = 0) := by omega
  simp only [rwBobColor, rwC, h1, ↓reduceDIte, h2, h3, ↓reduceIte]
  omega

/-- When `disjointness x y = true`, `{u*, a₀}` is the unique monochromatic pair in `rwAliceSet x`
under `rwBobColor y`. -/
private theorem rw_unique_mono_of_disjoint (n : ℕ) (hn : 6 ≤ n) {x y : BitString (n / 2 - 2)}
    (hdisj : disjointness x y = true) {u v : Fin n} (huv : u ≠ v)
    (hu : u ∈ rwAliceSet n hn x) (hv : v ∈ rwAliceSet n hn x)
    (hcol : rwBobColor n hn y u = rwBobColor n hn y v) :
    ({u, v} : Finset (Fin n)) = {rwU n hn, rwA0 n hn} := by
  have hdisj' : ∀ j : Fin (n / 2 - 2), ¬(x j = true ∧ y j = true) := by
    simp only [disjointness, decide_eq_true_eq] at hdisj
    intro j ⟨hx, hy⟩
    have := hdisj j
    simp [hx, hy] at this
  have hcol_val : (rwBobColor n hn y u).1 = (rwBobColor n hn y v).1 := congrArg Fin.val hcol
  have hmem_elim : ∀ w ∈ rwAliceSet n hn x,
      w = rwU n hn ∨ w = rwA0 n hn ∨
      ∃ j : Fin (n / 2 - 2), w = (if x j then rwA n hn j else rwC n hn j) ∧
        (rwBobColor n hn y w).1 = j.1 + 1 := by
    intro w hw
    simp only [rwAliceSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hw
    rcases hw with rfl | rfl | ⟨j, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · refine Or.inr (Or.inr ⟨j, rfl, ?_⟩)
      cases hx : x j
      · simp [rwBobColor_c]
      · have hy : y j = false := by
          cases hy' : y j
          · rfl
          · exact (hdisj' j ⟨hx, hy'⟩).elim
        simp [rwBobColor_a, hy]
  rcases hmem_elim u hu with rfl | rfl | ⟨j₁, rfl, hj₁⟩ <;>
  rcases hmem_elim v hv with rfl | rfl | ⟨j₂, rfl, hj₂⟩
  · exact (huv rfl).elim
  · rfl
  · rw [rwBobColor_u, hj₂] at hcol_val; omega
  · exact Finset.pair_comm _ _
  · exact (huv rfl).elim
  · rw [rwBobColor_a0, hj₂] at hcol_val; omega
  · rw [hj₁, rwBobColor_u] at hcol_val; omega
  · rw [hj₁, rwBobColor_a0] at hcol_val; omega
  · rw [hj₁, hj₂] at hcol_val
    have : j₁ = j₂ := Fin.ext (by omega)
    subst this
    exact (huv rfl).elim

/-- The 3-cycle `(u*, a₀, a_j)`: maps `u* ↦ a₀ ↦ a_j ↦ u*` and fixes all other vertices. -/
private def rwCycle3 (n : ℕ) (hn : 6 ≤ n) (j : Fin (n / 2 - 2)) : Equiv.Perm (Fin n) :=
  Equiv.swap (rwU n hn) (rwA0 n hn) * Equiv.swap (rwA0 n hn) (rwA n hn j)

private theorem rwCycle3_u (n : ℕ) (hn : 6 ≤ n) (j : Fin (n / 2 - 2)) :
    rwCycle3 n hn j (rwU n hn) = rwA0 n hn := by
  have h1 : rwU n hn ≠ rwA0 n hn := fun h => by
    have := congrArg Fin.val h; simp [rwU, rwA0] at this
  have h3 : rwU n hn ≠ rwA n hn j := fun h => by
    have := congrArg Fin.val h; simp [rwU, rwA] at this
  simp [rwCycle3, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h3]

private theorem rwCycle3_a0 (n : ℕ) (hn : 6 ≤ n) (j : Fin (n / 2 - 2)) :
    rwCycle3 n hn j (rwA0 n hn) = rwA n hn j := by
  have h2 : rwA n hn j ≠ rwU n hn := fun h => by
    have := congrArg Fin.val h; simp [rwU, rwA] at this
  have h3 : rwA n hn j ≠ rwA0 n hn := fun h => by
    have := congrArg Fin.val h; simp [rwA0, rwA] at this
  simp [rwCycle3, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h2 h3]

private theorem rwCycle3_aj (n : ℕ) (hn : 6 ≤ n) (j : Fin (n / 2 - 2)) :
    rwCycle3 n hn j (rwA n hn j) = rwU n hn := by
  simp [rwCycle3, Equiv.Perm.mul_apply]

private theorem rwCycle3_other (n : ℕ) (hn : 6 ≤ n) (j : Fin (n / 2 - 2)) {v : Fin n}
    (hu : v ≠ rwU n hn) (ha0 : v ≠ rwA0 n hn) (haj : v ≠ rwA n hn j) :
    rwCycle3 n hn j v = v := by
  simp [rwCycle3, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne ha0 haj,
    Equiv.swap_apply_of_ne_of_ne hu ha0]

private theorem rwCycle3_preserves_aliceSet (n : ℕ) (hn : 6 ≤ n) {x : BitString (n / 2 - 2)}
    {j : Fin (n / 2 - 2)} (hx : x j = true) :
    (rwAliceSet n hn x).map (rwCycle3 n hn j).toEmbedding = rwAliceSet n hn x := by
  have hu : rwU n hn ∈ rwAliceSet n hn x := Finset.mem_insert_self _ _
  have ha0 : rwA0 n hn ∈ rwAliceSet n hn x :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have haj : rwA n hn j ∈ rwAliceSet n hn x :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, by simp [hx]⟩))
  refine Finset.eq_of_subset_of_card_le ?_ (by simp)
  intro w hw
  rw [Finset.mem_map] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  change rwCycle3 n hn j v ∈ rwAliceSet n hn x
  by_cases h1 : v = rwU n hn
  · subst h1; rw [rwCycle3_u]; exact ha0
  · by_cases h2 : v = rwA0 n hn
    · subst h2; rw [rwCycle3_a0]; exact haj
    · by_cases h3 : v = rwA n hn j
      · subst h3; rw [rwCycle3_aj]; exact hu
      · rw [rwCycle3_other n hn j h1 h2 h3]; exact hv

private theorem rwCycle3_preserves_bobColor (n : ℕ) (hn : 6 ≤ n) {y : BitString (n / 2 - 2)}
    {j : Fin (n / 2 - 2)} (hy : y j = true) (v : Fin n) :
    rwBobColor n hn y (rwCycle3 n hn j v) = rwBobColor n hn y v := by
  by_cases h1 : v = rwU n hn
  · subst h1; rw [rwCycle3_u]; exact Fin.ext (by rw [rwBobColor_a0, rwBobColor_u])
  · by_cases h2 : v = rwA0 n hn
    · subst h2; rw [rwCycle3_a0]
      exact Fin.ext (by simp [rwBobColor_a, hy, rwBobColor_a0])
    · by_cases h3 : v = rwA n hn j
      · subst h3; rw [rwCycle3_aj]
        exact Fin.ext (by simp [rwBobColor_u, rwBobColor_a, hy])
      · rw [rwCycle3_other n hn j h1 h2 h3]

/-- **Raz–Wigderson monotone depth lower bound for `CLIQUE(n, n / 2)`**:
every monotone circuit computing `CLIQUE(n, n / 2)` has depth satisfying
`n / 2 - 2 ≤ 2 ^ 16 * C.depth + 2 ^ 12`. -/
theorem clique_half_monotone_depth_lower_bound {n : ℕ} (hn : 6 ≤ n)
    {C : MonotoneCircuit (edgeCount n) 1}
    (hC : ∀ x, C.eval Monotone.interpretation x 0 = clique n (n / 2) x) :
    n / 2 - 2 ≤ 2 ^ 16 * C.depth + 2 ^ 12 := by
  classical
  have hedge_pos : 0 < edgeCount n := by
    rw [edgeCount_eq_choose]
    exact lt_of_lt_of_le (by decide : 0 < (6 : ℕ).choose 2) (Nat.choose_le_choose 2 hn)
  have : NeZero (edgeCount n) := ⟨by omega⟩
  let F : Formula Monotone.signature (edgeCount n) := C.toFormula 0
  have hF_eval : ∀ x, F.eval Monotone.interpretation x = clique n (n / 2) x := fun x => by
    rw [Circuit.eval_toFormula, hC x]
  have hF_depth : F.depthWith Monotone.binaryCost ≤ C.depth := by
    refine (C.depthWith_toFormula_le 0 Monotone.binaryCost).trans ?_
    exact C.depthWith_le_depth fun op => by cases op <;> simp [Monotone.binaryCost]
  let P : KWProtocol (Fin (edgeCount n)) := F.monotoneKWProtocol
  have hP_solves : P.Solves ExceedsAt {x | clique n (n / 2) x = true}
      {y | clique n (n / 2) y = false} :=
    fun x hx y hy =>
      F.exceedsAt_run_monotoneKWProtocol ((hF_eval x).trans hx) ((hF_eval y).trans hy)
  have hP_depth : P.depth ≤ C.depth := F.depth_monotoneKWProtocol_le.trans hF_depth
  set m := n / 2 - 2
  let aliceGraph (π : Equiv.Perm (Fin n)) (x : BitString m) : BitString (edgeCount n) :=
    ofFinset ((rwAliceSet n hn x).map π.toEmbedding)
  let bobGraph (π : Equiv.Perm (Fin n)) (y : BitString m) : BitString (edgeCount n) :=
    ofColoring (rwBobColor n hn y ∘ π.symm)
  let post (π : Equiv.Perm (Fin n)) (i : Fin (edgeCount n)) : Bool :=
    decide (((edgeEquiv n).symm i).1.toFinset = {π (rwU n hn), π (rwA0 n hn)})
  let protOf (π : Equiv.Perm (Fin n)) : Protocol (BitString m) (BitString m) Bool :=
    protocolMap (post π) (P.comap (aliceGraph π) (bobGraph π))
  let μ : PublicCoin (BitString m) (BitString m) Bool :=
    (PMF.uniformOfFintype (Equiv.Perm (Fin n))).map protOf
  have hμ_depth : μ.depth ≤ (P.depth : ℕ∞) := by
    refine PMF.maxCost_map_le_of_le Protocol.depth protOf _ fun π _ => ?_
    rw [depth_protocolMap, Protocol.depth_comap]
  have hμ_err_eq : ∀ x y : BitString m,
      μ.errorProb (fun x y b => disjointness x y = b) x y =
        ((Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
            disjointness x y ≠ (protOf π).run x y).card : ℝ) /
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    intro x y
    change (μ.toOuterMeasure {q | ¬(disjointness x y = q.run x y)}).toReal = _
    have hmap : μ.toOuterMeasure {q | ¬(disjointness x y = q.run x y)} =
        (PMF.uniformOfFintype (Equiv.Perm (Fin n))).toOuterMeasure
          {π | ¬(disjointness x y = (protOf π).run x y)} := by
      simp [μ, PMF.toOuterMeasure_map_apply]
    rw [hmap, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    have hunif : ∀ π : Equiv.Perm (Fin n),
        (PMF.uniformOfFintype (Equiv.Perm (Fin n)) π).toReal =
          (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹ := by
      intro π
      rw [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    simp only [Set.mem_ofPred_eq, ne_eq, hunif, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, div_eq_mul_inv]
  have hμ_solves : μ.Solves (1 / 3) (fun x y b => disjointness x y = b) Set.univ Set.univ := by
    intro x _ y _
    rw [hμ_err_eq x y]
    have hG_true : ∀ π : Equiv.Perm (Fin n), clique n (n / 2) (aliceGraph π x) = true := by
      intro π
      refine clique_ofFinset ?_
      rw [Finset.card_map, rwAliceSet_card]
    have hH_false : ∀ π : Equiv.Perm (Fin n), clique n (n / 2) (bobGraph π y) = false := by
      intro π
      exact clique_ofColoring (by omega) _
    cases hxy : disjointness x y
    · -- Intersecting case: `∃ j, x j = true ∧ y j = true`
      have hex : ∃ j : Fin m, x j = true ∧ y j = true := by
        simp only [disjointness, decide_eq_false_iff_not, not_forall] at hxy
        obtain ⟨j, hj⟩ := hxy
        cases hxj : x j <;> cases hyj : y j <;> simp [hxj, hyj] at hj
        exact ⟨j, hxj, hyj⟩
      obtain ⟨j, hxj, hyj⟩ := hex
      let τ : Equiv.Perm (Fin n) := rwCycle3 n hn j
      let E : Finset (Equiv.Perm (Fin n)) :=
        Finset.univ.filter fun π => false ≠ (protOf π).run x y
      have hA_inv : ∀ π : Equiv.Perm (Fin n), aliceGraph (π * τ) x = aliceGraph π x := by
        intro π
        simp only [aliceGraph]
        congr 1
        have hcomp : (π * τ).toEmbedding = τ.toEmbedding.trans π.toEmbedding := by
          ext v; rfl
        rw [hcomp, ← Finset.map_map, rwCycle3_preserves_aliceSet n hn hxj]
      have hB_inv : ∀ π : Equiv.Perm (Fin n), bobGraph (π * τ) y = bobGraph π y := by
        intro π
        simp only [bobGraph]
        congr 1
        funext v
        change rwBobColor n hn y (τ.symm (π.symm v)) = rwBobColor n hn y (π.symm v)
        have hinv := rwCycle3_preserves_bobColor n hn hyj (τ.symm (π.symm v))
        simpa [τ] using hinv.symm
      have hP_inv : ∀ π : Equiv.Perm (Fin n),
          P.run (aliceGraph (π * τ) x) (bobGraph (π * τ) y) =
            P.run (aliceGraph π x) (bobGraph π y) := fun π => by
        rw [hA_inv, hB_inv]
      have hP_inv2 : ∀ π : Equiv.Perm (Fin n),
          P.run (aliceGraph (π * τ * τ) x) (bobGraph (π * τ * τ) y) =
            P.run (aliceGraph π x) (bobGraph π y) := fun π => by
        rw [hP_inv (π * τ), hP_inv π]
      have hu_ne_a0 : rwU n hn ≠ rwA0 n hn := fun h => by
        have := congrArg Fin.val h; simp [rwU, rwA0] at this
      have ha0_ne_aj : rwA0 n hn ≠ rwA n hn j := fun h => by
        have := congrArg Fin.val h; simp [rwA0, rwA] at this
      have hu_ne_aj : rwU n hn ≠ rwA n hn j := fun h => by
        have := congrArg Fin.val h; simp [rwU, rwA] at this
      have hpost_eq : ∀ π : Equiv.Perm (Fin n), false ≠ (protOf π).run x y →
          ((edgeEquiv n).symm (P.run (aliceGraph π x) (bobGraph π y))).1.toFinset =
            {π (rwU n hn), π (rwA0 n hn)} := by
        intro π hπ
        simp only [protOf, run_protocolMap, Protocol.run_comap, post, ne_eq] at hπ
        by_contra hne
        exact hπ (by rw [decide_eq_false hne])
      have hdisj_step : ∀ σ : Equiv.Perm (Fin n), σ ∈ E → σ * τ ∉ E := by
        intro σ hσ hστ
        rw [Finset.mem_filter] at hσ hστ
        have h1 := hpost_eq σ hσ.2
        have h2 := hpost_eq (σ * τ) hστ.2
        rw [hP_inv σ, h1] at h2
        have hmem : σ (rwU n hn) ∈ ({(σ * τ) (rwU n hn), (σ * τ) (rwA0 n hn)} : Finset (Fin n)) :=
          h2 ▸ Finset.mem_insert_self _ _
        simp only [Equiv.Perm.mul_apply, τ, rwCycle3_u, rwCycle3_a0, Finset.mem_insert,
          Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact hu_ne_a0 (σ.injective h)
        · exact hu_ne_aj (σ.injective h)
      have hdisj_step2 : ∀ σ : Equiv.Perm (Fin n), σ ∈ E → σ * (τ * τ) ∉ E := by
        intro σ hσ hστ2
        rw [Finset.mem_filter] at hσ hστ2
        have h1 := hpost_eq σ hσ.2
        have h2 := hpost_eq (σ * (τ * τ)) hστ2.2
        rw [← mul_assoc, hP_inv2 σ, h1] at h2
        have hmem : σ (rwA0 n hn) ∈
            ({(σ * (τ * τ)) (rwU n hn), (σ * (τ * τ)) (rwA0 n hn)} : Finset (Fin n)) :=
          h2 ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Equiv.Perm.mul_apply, τ, rwCycle3_u, rwCycle3_a0, rwCycle3_aj, Finset.mem_insert,
          Finset.mem_singleton] at hmem
        rcases hmem with h | h
        · exact ha0_ne_aj (σ.injective h)
        · exact hu_ne_a0 (σ.injective h).symm
      let E1 := E.image (· * τ)
      let E2 := E.image (· * (τ * τ))
      have hE_E1 : Disjoint E E1 := Finset.disjoint_left.mpr fun π hπ hπ1 => by
        rw [Finset.mem_image] at hπ1
        obtain ⟨σ, hσ, rfl⟩ := hπ1
        exact hdisj_step σ hσ hπ
      have hE_E2 : Disjoint E E2 := Finset.disjoint_left.mpr fun π hπ hπ2 => by
        rw [Finset.mem_image] at hπ2
        obtain ⟨σ, hσ, rfl⟩ := hπ2
        exact hdisj_step2 σ hσ hπ
      have hE1_E2 : Disjoint E1 E2 := Finset.disjoint_left.mpr fun π hπ1 hπ2 => by
        rw [Finset.mem_image] at hπ1 hπ2
        obtain ⟨σ₁, hσ₁, rfl⟩ := hπ1
        obtain ⟨σ₂, hσ₂, hEq⟩ := hπ2
        have hEq' : σ₂ * τ = σ₁ := mul_right_cancel (by rw [mul_assoc]; exact hEq)
        exact hdisj_step σ₂ hσ₂ (hEq' ▸ hσ₁)
      have hcard_E1 : E1.card = E.card :=
        Finset.card_image_of_injective E (mul_left_injective τ)
      have hcard_E2 : E2.card = E.card :=
        Finset.card_image_of_injective E (mul_left_injective (τ * τ))
      have h3E : 3 * E.card ≤ Fintype.card (Equiv.Perm (Fin n)) := by
        have hunion : (E ∪ (E1 ∪ E2)).card ≤ Fintype.card (Equiv.Perm (Fin n)) :=
          Finset.card_le_univ _
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hE_E1, hE_E2⟩),
          Finset.card_union_of_disjoint hE1_E2, hcard_E1, hcard_E2] at hunion
        omega
      have hcard_pos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
        exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))
      rw [div_le_iff₀ hcard_pos]
      have h3ER : 3 * (E.card : ℝ) ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
        exact_mod_cast h3E
      change (E.card : ℝ) ≤ 1 / 3 * (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
      linarith
    · -- Disjoint case: error is `0`!
      have hempty : (Finset.univ.filter fun π : Equiv.Perm (Fin n) =>
          true ≠ (protOf π).run x y) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro π _
        push Not
        symm
        simp only [protOf, run_protocolMap, Protocol.run_comap, post, decide_eq_true_eq]
        have hex := hP_solves (aliceGraph π x) (hG_true π) (bobGraph π y) (hH_false π)
        set e := (edgeEquiv n).symm (P.run (aliceGraph π x) (bobGraph π y))
        have hA : e.1.toFinset ⊆ (rwAliceSet n hn x).map π.toEmbedding := by
          have h1 := hex.1
          simp only [aliceGraph, ofFinset, decide_eq_true_eq] at h1
          exact h1
        have hB : ∃ u' ∈ e.1.toFinset, ∃ v' ∈ e.1.toFinset,
            rwBobColor n hn y (π.symm u') = rwBobColor n hn y (π.symm v') ∧ u' ≠ v' := by
          have h2 := hex.2
          simp only [bobGraph, ofColoring, Function.comp_apply, decide_eq_false_iff_not,
            not_forall] at h2
          obtain ⟨u', hu', v', hv', hcol, hne⟩ := h2
          exact ⟨u', hu', v', hv', hcol, hne⟩
        obtain ⟨u', hu', v', hv', hcol, huv'⟩ := hB
        have he_eq : e.1.toFinset = {u', v'} := by
          have hcard : e.1.toFinset.card = 2 := Sym2.card_toFinset_of_not_isDiag _ e.2
          have hsub : ({u', v'} : Finset (Fin n)) ⊆ e.1.toFinset := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> assumption
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv', hcard])).symm
        have hu_mem : π.symm u' ∈ rwAliceSet n hn x := by
          have h1 := Finset.mem_map.mp (hA hu')
          obtain ⟨u0, hu0, hu0eq⟩ := h1
          have : π.symm u' = u0 := by rw [← hu0eq]; exact π.symm_apply_apply u0
          exact this ▸ hu0
        have hv_mem : π.symm v' ∈ rwAliceSet n hn x := by
          have h1 := Finset.mem_map.mp (hA hv')
          obtain ⟨v0, hv0, hv0eq⟩ := h1
          have : π.symm v' = v0 := by rw [← hv0eq]; exact π.symm_apply_apply v0
          exact this ▸ hv0
        have huv : π.symm u' ≠ π.symm v' := fun h => huv' (π.symm.injective h)
        have hpair := rw_unique_mono_of_disjoint n hn hxy huv hu_mem hv_mem hcol
        rw [he_eq]
        have himg : ({π.symm u', π.symm v'} : Finset (Fin n)).image π = {u', v'} := by
          simp
        rw [← himg, hpair]
        simp
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
      norm_num
  have hcc := PublicCoin.le_mul_ecomplexityFun_disjointness_add m
  have hle : PublicCoin.ecomplexityFun (1 / 3)
      (disjointness : BitString m → BitString m → Bool) ≤ (C.depth : ℕ∞) :=
    (PublicCoin.ecomplexity_le_depth hμ_solves).trans
      (hμ_depth.trans (Nat.cast_le.mpr hP_depth))
  have htot : (m : ℕ∞) ≤ ((2 ^ 16 * C.depth + 2 ^ 12 : ℕ) : ℕ∞) := by
    refine hcc.trans ?_
    calc 2 ^ 16 * PublicCoin.ecomplexityFun (1 / 3)
            (disjointness : BitString m → BitString m → Bool) + 2 ^ 12
        ≤ 2 ^ 16 * (C.depth : ℕ∞) + 2 ^ 12 := by gcongr
      _ = ((2 ^ 16 * C.depth + 2 ^ 12 : ℕ) : ℕ∞) := by push_cast; ring
  exact_mod_cast htot

end RazWigderson

/-! ### Corollaries 6.3 and 6.4 -/

/-- Helper: `2 ^ 20 * (3 * c + 6) ≤ 2 ^ c` for `c ≥ 27`. -/
private theorem two_pow_twenty_mul_le_two_pow {c : ℕ} (hc : 27 ≤ c) :
    2 ^ 20 * (3 * c + 6) ≤ 2 ^ c := by
  induction c, hc using Nat.le_induction with
  | base => norm_num
  | succ c _ ih => rw [pow_succ]; omega

/-- Corollary 6.3 (Large cliques, Section 6): For `n ≥ 2 ^ 27` and every `w : ℕ` with
`(w : ℝ) ≤ (n : ℝ) / (2 ^ 21 * ((Nat.log 2 n : ℝ) + 2))`, every DeMorgan circuit `C` of negation
width `w` computing `CLIQUE(n, n / 2)` has depth at least `(n : ℝ) / 2 ^ 19`. -/
theorem corollary_6_3 {n w : ℕ} (hn : 2 ^ 27 ≤ n)
    (hw : (w : ℝ) ≤ (n : ℝ) / (2 ^ 21 * ((Nat.log 2 n : ℝ) + 2)))
    {C : DeMorganCircuit (edgeCount n) 1}
    (hC : C.ComputesBool (clique n (n / 2)))
    (hCw : C.HasNegWidth (clique n (n / 2)) w) :
    (n : ℝ) / (2 ^ 19 : ℝ) ≤ (C.depth : ℝ) := by
  have hn6 : 6 ≤ n := le_trans (by norm_num) hn
  have hf : Monotone (clique n (n / 2)) := clique_monotone n (n / 2)
  have hk2 : 2 ≤ n / 2 := by omega
  have hpi_card : (primeImplicants (clique n (n / 2))).card = n.choose (n / 2) :=
    card_primeImplicants_clique hk2
  have hM : 2 ≤ (primeImplicants (clique n (n / 2))).card := by
    rw [hpi_card]
    have h6 : 2 ≤ (6 : ℕ).choose 3 := by decide
    have hle : n / 2 + 1 ≤ n := by omega
    calc 2 ≤ n / 2 + 1 := by omega
      _ = (n / 2 + 1).choose (n / 2) := (Nat.choose_succ_self_right _).symm
      _ ≤ n.choose (n / 2) := Nat.choose_le_choose _ hle
  have hm : 2 ≤ (n / 2).choose 2 := by
    have h3 : 2 ≤ (3 : ℕ).choose 2 := by decide
    have hle := Nat.choose_le_choose 2 (show 3 ≤ n / 2 by omega)
    omega
  have hplen : ∀ p ∈ primeImplicants (clique n (n / 2)), p.card ≤ (n / 2).choose 2 := fun p hp =>
    (card_mem_primeImplicants_clique hk2 hp).le
  have hC1 := one_le_size_and_depth_of_two_le_card_pi hf hC hM
  -- Monotone depth lower bound in ℝ: `C'.depth ≥ n / 2 ^ 18`
  have hmono_lb : ∀ C' : MonotoneCircuit (edgeCount n) 1,
      (∀ x, C'.eval Monotone.interpretation x 0 = clique n (n / 2) x) →
      (n : ℝ) / (2 ^ 18 : ℝ) ≤ (C'.depth : ℝ) := by
    intro C' hC'
    have hnat := clique_half_monotone_depth_lower_bound hn6 hC'
    have h4 : n ≤ 2 ^ 18 * C'.depth := by omega
    rw [div_le_iff₀ (by positivity)]
    have h4R : (n : ℝ) ≤ (2 ^ 18 * C'.depth : ℕ) := by exact_mod_cast h4
    push_cast at h4R; linarith
  -- Upper bound on `log₂ |PI(f)| ≤ n ≤ 2 ^ (Nat.log 2 n + 1)`
  have hlogM_le : Real.logb 2 ((primeImplicants (clique n (n / 2))).card : ℝ) ≤
      (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    rw [hpi_card]
    have hch_pos : (0 : ℝ) < (n.choose (n / 2) : ℝ) := by
      have : 2 ≤ n.choose (n / 2) := hpi_card ▸ hM
      exact_mod_cast (by omega : 0 < n.choose (n / 2))
    have hch_le : n.choose (n / 2) ≤ 2 ^ n := by
      calc n.choose (n / 2) ≤ ∑ i ∈ Finset.range (n + 1), n.choose i :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        _ = 2 ^ n := Nat.sum_range_choose n
    have h1 : Real.logb 2 (n.choose (n / 2) : ℝ) ≤ (n : ℝ) := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) hch_pos]
      have : (n.choose (n / 2) : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hch_le
      simpa [Real.rpow_natCast] using this
    have h2 : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).le
    exact h1.trans h2
  have hlog_ge27 : 27 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn
  have hlog_small : 3 * (Nat.log 2 n : ℝ) + 6 ≤ (n : ℝ) / (2 ^ 20 : ℝ) := by
    have h1 := two_pow_twenty_mul_le_two_pow hlog_ge27
    have h2 : 2 ^ 20 * (3 * Nat.log 2 n + 6) ≤ n :=
      h1.trans (Nat.pow_log_le_self 2 (by omega))
    rw [le_div_iff₀ (by positivity)]
    have h2R : ((2 ^ 20 * (3 * Nat.log 2 n + 6) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
    push_cast at h2R; linarith
  have hm_le : ((n / 2).choose 2 : ℝ) ≤ (2 : ℝ) ^ (2 * (Nat.log 2 n + 1)) := by
    have h1 : (n / 2).choose 2 ≤ n ^ 2 := by
      calc (n / 2).choose 2 ≤ (n / 2) ^ 2 := Nat.choose_le_pow _ 2
        _ ≤ n ^ 2 := Nat.pow_le_pow_left (Nat.div_le_self n 2) 2
    have h2 : n ^ 2 ≤ 2 ^ (2 * (Nat.log 2 n + 1)) := by
      calc n ^ 2 ≤ (2 ^ (Nat.log 2 n + 1)) ^ 2 :=
            Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).le 2
        _ = 2 ^ (2 * (Nat.log 2 n + 1)) := by rw [← pow_mul, mul_comm]
    exact_mod_cast h1.trans h2
  rcases Nat.lt_or_ge w 2 with hw_lt | hw2
  · rcases Nat.eq_zero_or_pos w with rfl | hw1
    · have hC' := lemma_3_1_w0 hf hC hCw
      have hlb := hmono_lb (monotoneSubcircuit C ∅) hC'
      have hd : ((monotoneSubcircuit C ∅).depth : ℝ) ≤ (C.depth : ℝ) := by
        exact_mod_cast monotoneSubcircuit_depth_le C ∅ hC1.2
      linarith
    · have hw_eq : w = 1 := by omega
      subst hw_eq
      obtain ⟨r, _, hr_le, Ys, hYs⟩ := lemma_3_1_w1 hf hC hCw (by omega) hplen hM
      have hlb := hmono_lb (balancedOrCircuits r (fun b => monotoneSubcircuit C (Ys b))) hYs
      have hd := balancedOrCircuits_depth_le r (fun b => monotoneSubcircuit C (Ys b))
        C.depth (fun b => monotoneSubcircuit_depth_le C (Ys b) hC1.2)
      have hdR : ((balancedOrCircuits r (fun b => monotoneSubcircuit C (Ys b))).depth : ℝ) ≤
          (C.depth : ℝ) + (r : ℝ) := by exact_mod_cast hd
      have harg_pos : 0 < 8 * (((n / 2).choose 2 : ℕ) : ℝ) *
          Real.logb 2 ((primeImplicants (clique n (n / 2))).card : ℝ) := by
        have hlog_pos : 0 < Real.logb 2 ((primeImplicants (clique n (n / 2))).card : ℝ) :=
          Real.logb_pos (by norm_num)
            (by exact_mod_cast (by omega : 1 < (primeImplicants (clique n (n / 2))).card))
        have hm_pos : (0 : ℝ) < ((n / 2).choose 2 : ℕ) := by
          exact_mod_cast (by omega : 0 < (n / 2).choose 2)
        positivity
      have harg_le : 8 * (((n / 2).choose 2 : ℕ) : ℝ) *
          Real.logb 2 ((primeImplicants (clique n (n / 2))).card : ℝ) ≤
          (2 : ℝ) ^ (3 * Nat.log 2 n + 6) := by
        have hlog_nn : 0 ≤ Real.logb 2 ((primeImplicants (clique n (n / 2))).card : ℝ) :=
          Real.logb_nonneg (by norm_num)
            (by exact_mod_cast (by omega : 1 ≤ (primeImplicants (clique n (n / 2))).card))
        calc 8 * (((n / 2).choose 2 : ℕ) : ℝ) *
              Real.logb 2 ((primeImplicants (clique n (n / 2))).card : ℝ)
            ≤ 8 * (2 : ℝ) ^ (2 * (Nat.log 2 n + 1)) * (2 : ℝ) ^ (Nat.log 2 n + 1) := by gcongr
          _ = (2 : ℝ) ^ 3 * (2 : ℝ) ^ (2 * (Nat.log 2 n + 1)) * (2 : ℝ) ^ (Nat.log 2 n + 1) := by
              norm_num
          _ = (2 : ℝ) ^ (3 * Nat.log 2 n + 6) := by
              rw [← pow_add, ← pow_add]; congr 1; ring
      have hr_bound : (r : ℝ) ≤ 3 * (Nat.log 2 n : ℝ) + 6 := by
        have h1 : Real.logb 2 (8 * (((n / 2).choose 2 : ℕ) : ℝ) *
            Real.logb 2 ((primeImplicants (clique n (n / 2))).card : ℝ)) ≤
            ((3 * Nat.log 2 n + 6 : ℕ) : ℝ) := by
          rw [Real.logb_le_iff_le_rpow (by norm_num) harg_pos, Real.rpow_natCast]
          exact harg_le
        push_cast at h1; linarith
      linarith
  · obtain ⟨C', hC', _, hC'd⟩ := theorem_1_6_circuit hf hC hCw hm hw2 hplen hM
    have hlb := hmono_lb C' hC'
    have hmin_pos : 0 < min (((n / 2).choose 2) ^ w) (w ^ ((n / 2).choose 2)) :=
      lt_min (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    have hlog_pos : 0 < Real.logb 2 ((primeImplicants (clique n (n / 2))).card : ℝ) :=
      Real.logb_pos (by norm_num)
        (by exact_mod_cast (by omega : 1 < (primeImplicants (clique n (n / 2))).card))
    have harg_pos : 0 < 8 * ((min (((n / 2).choose 2) ^ w) (w ^ ((n / 2).choose 2)) : ℕ) : ℝ) *
        Real.logb 2 ((primeImplicants (clique n (n / 2))).card : ℝ) := by
      have : (0 : ℝ) < (min (((n / 2).choose 2) ^ w) (w ^ ((n / 2).choose 2)) : ℕ) := by
        exact_mod_cast hmin_pos
      positivity
    have hmin_le : ((min (((n / 2).choose 2) ^ w) (w ^ ((n / 2).choose 2)) : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (2 * w * (Nat.log 2 n + 1)) := by
      calc ((min (((n / 2).choose 2) ^ w) (w ^ ((n / 2).choose 2)) : ℕ) : ℝ)
          ≤ ((((n / 2).choose 2) ^ w : ℕ) : ℝ) := Nat.cast_le.mpr (min_le_left _ _)
        _ = (((n / 2).choose 2 : ℕ) : ℝ) ^ w := by push_cast; rfl
        _ ≤ ((2 : ℝ) ^ (2 * (Nat.log 2 n + 1))) ^ w := pow_le_pow_left₀ (by positivity) hm_le w
        _ = (2 : ℝ) ^ (2 * w * (Nat.log 2 n + 1)) := by rw [← pow_mul]; congr 1; ring
    have harg_le : 8 * ((min (((n / 2).choose 2) ^ w) (w ^ ((n / 2).choose 2)) : ℕ) : ℝ) *
        Real.logb 2 ((primeImplicants (clique n (n / 2))).card : ℝ) ≤
        (2 : ℝ) ^ (2 * w * (Nat.log 2 n + 1) + Nat.log 2 n + 4) := by
      calc 8 * ((min (((n / 2).choose 2) ^ w) (w ^ ((n / 2).choose 2)) : ℕ) : ℝ) *
            Real.logb 2 ((primeImplicants (clique n (n / 2))).card : ℝ)
          ≤ 8 * (2 : ℝ) ^ (2 * w * (Nat.log 2 n + 1)) * (2 : ℝ) ^ (Nat.log 2 n + 1) := by
            gcongr
        _ = (2 : ℝ) ^ 3 * (2 : ℝ) ^ (2 * w * (Nat.log 2 n + 1)) * (2 : ℝ) ^ (Nat.log 2 n + 1) := by
            norm_num
        _ = (2 : ℝ) ^ (2 * w * (Nat.log 2 n + 1) + Nat.log 2 n + 4) := by
            rw [← pow_add, ← pow_add]; congr 1; ring
    have hlogK_le : Real.logb 2
        (8 * ((min (((n / 2).choose 2) ^ w) (w ^ ((n / 2).choose 2)) : ℕ) : ℝ) *
          Real.logb 2 ((primeImplicants (clique n (n / 2))).card : ℝ)) ≤
        2 * (w : ℝ) * ((Nat.log 2 n : ℝ) + 1) + (Nat.log 2 n : ℝ) + 4 := by
      have h1 : Real.logb 2
          (8 * ((min (((n / 2).choose 2) ^ w) (w ^ ((n / 2).choose 2)) : ℕ) : ℝ) *
            Real.logb 2 ((primeImplicants (clique n (n / 2))).card : ℝ)) ≤
          ((2 * w * (Nat.log 2 n + 1) + Nat.log 2 n + 4 : ℕ) : ℝ) := by
        rw [Real.logb_le_iff_le_rpow (by norm_num) harg_pos, Real.rpow_natCast]
        exact harg_le
      exact h1.trans_eq (by push_cast; ring)
    have hw_term : 2 * (w : ℝ) * ((Nat.log 2 n : ℝ) + 1) ≤ (n : ℝ) / (2 ^ 20 : ℝ) := by
      have hposL : 0 < (Nat.log 2 n : ℝ) + 2 := by positivity
      have h1 : (w : ℝ) * (2 ^ 21 * ((Nat.log 2 n : ℝ) + 2)) ≤ (n : ℝ) :=
        (le_div_iff₀ (by positivity)).mp hw
      have h2 : 2 * (w : ℝ) * ((Nat.log 2 n : ℝ) + 1) * (2 ^ 20 : ℝ) ≤ (n : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) w]
      exact (le_div_iff₀ (by positivity)).mpr h2
    linarith

private theorem leafSize_pos_of_constFree {n : ℕ} {F : Formula Monotone.signature n}
    (hcf : FormulaIsConstFree F) : 1 ≤ F.leafSize := by
  induction hcf with
  | input _ => simp [Formula.leafSize]
  | and _ _ ih0 _ => simp only [Formula.leafSize, Fin.sum_univ_two]; omega
  | or _ _ ih0 _ => simp only [Formula.leafSize, Fin.sum_univ_two]; omega

/-- Corollary 6.4 (Large cliques for formulas, Section 6): For `n ≥ 2 ^ 27` and every `w : ℕ` with
`(w : ℝ) ≤ (n : ℝ) / (2 ^ 21 * ((Nat.log 2 n : ℝ) + 2))`, every constant-free DeMorgan formula `F`
of negation width `w` computing `CLIQUE(n, n / 2)` has leaf size at least
`2 ^ ((n : ℝ) / (3 * 2 ^ 19)) = 2 ^ Ω(n)`. -/
theorem corollary_6_4 {n w : ℕ} (hn : 2 ^ 27 ≤ n)
    (hw : (w : ℝ) ≤ (n : ℝ) / (2 ^ 21 * ((Nat.log 2 n : ℝ) + 2)))
    {F : DeMorganFormula (edgeCount n)} (hFcf : FormulaIsConstFree F)
    (hF : F.ComputesBool (clique n (n / 2)))
    (hFw : F.HasNegWidth (clique n (n / 2)) w) :
    (2 : ℝ) ^ ((n : ℝ) / (3 * 2 ^ 19 : ℝ)) ≤ (F.leafSize : ℝ) := by
  obtain ⟨G, -, hG, hGd, hGw⟩ := theorem_1_9 hFcf hF hFw
  let C : DeMorganCircuit (edgeCount n) 1 := G.toCircuit
  have hC : C.ComputesBool (clique n (n / 2)) := fun x => by
    change (G.toCircuit.eval Monotone.interpretation (dualInput x) 0) = clique n (n / 2) x
    rw [Formula.eval_toCircuit]
    exact hG x
  have hCw : C.HasNegWidth (clique n (n / 2)) w :=
    (DeMorganFormula.hasNegWidth_toCircuit_iff G (clique n (n / 2)) w).mpr hGw
  have hCd : (C.depth : ℝ) ≤ (G.depth : ℝ) := by
    exact_mod_cast Formula.depth_toCircuit_le G
  have hlb := corollary_6_3 hn hw hC hCw
  have hFpos : (0 : ℝ) < (F.leafSize : ℝ) := by
    exact_mod_cast leafSize_pos_of_constFree hFcf
  have hlog : (n : ℝ) / (3 * 2 ^ 19 : ℝ) ≤ Real.logb 2 (F.leafSize : ℝ) := by
    linarith
  exact (Real.le_logb_iff_rpow_le (by norm_num) hFpos).mp hlog

end Papers.lipics_stacs_2019_41

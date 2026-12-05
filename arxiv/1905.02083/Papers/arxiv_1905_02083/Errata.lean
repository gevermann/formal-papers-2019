module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Randazzo, "Arboretum for a
   generalization of Ramanujan polynomials", arXiv:1905.02083, https://arxiv.org/abs/1905.02083.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1905_02083.Polynomials
public import Papers.arxiv_1905_02083.CayleyRewritingCore

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Formalization Notes: Counterexamples and Non-Vacuity Witnesses

Standard-Lean-axioms counterexamples for the five discrepancies in Lucas Randazzo, *"Arboretum for a
generalization of Ramanujan polynomials"* (`arXiv:1905.02083v1`, `greg.tex`), plus non-vacuity
witnesses for `GregTree 9` and trivalent phylogenetic `GregTree 4`.

## Main declarations
- **Notes 1–4**: `genRamanujanPoly_eval_zero_one_three_ne{,_eval_one_zero}`,
  `gregTreePolyRaw_two_ne_{genRamanujanPoly,sum_gregTree,sum_cayleyTree}`,
  `shiftGenRamanujanPoly_eval_one_one_two_ne_gregTreePoly_two`,
  `fig1RawGregTree_gap_six_ne_singleton`.
- **Note 5**: `RawGregTree.minBetaChild`, `rawContractChild`, `rawContractMinBeta`, `T₀`,
  `S₀`, `k₀`, `T_min`, `rawPhi_S0_minBetaChild_eq_two`, `minBetaContract_S0_ne_T0`,
  `psi_phi_S0_eq_T0`.
- **Non-Vacuity**: `exists_nondegenerate_gregTree_witness`,
  `exists_trivalent_phylogenetic_witness`.

## Source correspondence
`greg.tex`: lines 106, 193, 200, 209, 222, 230, 358–360, 378.
See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_1905_02083

open Finset MvPolynomial

/-! ### 1. Erratum 1 (`greg.tex:106`): $Q_3(x, y, 0, 1) \neq P_3(x, y)$ -/

/-- Counterexample at $n = 3$ to $Q_n(x, y, 0, 1) = P_n(x, y)$ (`greg.tex:106`). -/
theorem genRamanujanPoly_eval_zero_one_three_ne :
    bind₁ ![X 0, X 1, (0 : MvPolynomial (Fin 2) ℤ), 1] (genRamanujanPoly 3) ≠
      ramanujanPoly 3 := by
  intro h; have hev := congrArg (MvPolynomial.eval ![0, (1 : ℤ)]) h
  rw [genRamanujanPoly_three, ramanujanPoly_three] at hev
  simp only [map_add, map_mul, map_pow, map_ofNat, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.cons_val_three, bind₁_X_right] at hev; norm_num at hev

/-- Contrast at $n = 3$ between $Q_3(x, y, 0, 1)$ and `genRamanujanPoly_eval_one_zero`. -/
theorem genRamanujanPoly_eval_zero_one_three_ne_eval_one_zero :
    bind₁ ![X 0, X 1, (0 : MvPolynomial (Fin 2) ℤ), 1] (genRamanujanPoly 3) ≠
      bind₁ ![X 0, X 1, (1 : MvPolynomial (Fin 2) ℤ), 0] (genRamanujanPoly 3) := by
  rw [genRamanujanPoly_eval_one_zero 3]; exact genRamanujanPoly_eval_zero_one_three_ne

/-! ### 2. Erratum 2 (`greg.tex:193, 200, 209`): `gregTreePolyRaw` Fails at $n = 2$ -/

/-- Literal `gregTreePolyRaw` fails Eq. (4) at $n = 2$. -/
theorem gregTreePolyRaw_two_ne_genRamanujanPoly :
    gregTreePolyRaw 2 ≠ eval₂ Polynomial.C ![1, Polynomial.X + 1, 1, 0] (genRamanujanPoly 1) := by
  intro h; have hev := congrArg (Polynomial.eval 1) h
  rw [gregTreePolyRaw_two, genRamanujanPoly_one, eval₂_one] at hev; simp at hev

/-- Literal `gregTreePolyRaw` fails the Greg-tree sum in Proposition 2.7 (Eq. (5)) at $n = 2$. -/
theorem gregTreePolyRaw_two_ne_sum_gregTree :
    gregTreePolyRaw 2 ≠ ∑ T : GregTree 2, Polynomial.X ^ T.unl := by
  have hsum : (∑ T : GregTree 2, (Polynomial.X : Polynomial ℤ) ^ T.unl) = 1 := by
    rw [Fintype.sum_unique]; simp [GregTree.unl_eq_zero_of_le_two (le_refl 2)]
  intro h; rw [gregTreePolyRaw_two, hsum] at h
  have hev := congrArg (Polynomial.eval 1) h; simp at hev

/-- Literal `gregTreePolyRaw` fails the Cayley-tree sum in Proposition 2.7 (Eq. (5)) at $n = 2$. -/
theorem gregTreePolyRaw_two_ne_sum_cayleyTree :
    gregTreePolyRaw 2 ≠ ∑ T : CayleyTree 2, (1 + Polynomial.X) ^ T.impe := by
  classical
  have himpe : ∀ T : CayleyTree 2, T.impe = 0 := fun T ↦ by
    rw [CayleyTree.impe_eq_ncard, Set.ncard_eq_zero, Set.eq_empty_iff_forall_notMem]
    rintro j ⟨hne, hlt⟩
    have hbv : (T.betaVert j).1 ≠ 1 := fun h ↦ hne (T.isTree.isAncestor_root_iff.mp
      ((T.mem_descendants_iff).mp ((Subtype.ext (h.trans T.root_val.symm) :
        T.betaVert j = T.root) ▸ T.betaVert_mem_descendants j)))
    have h1 := (T.betaVert j).2.1; have h2 := (T.parent j).2.2
    rw [T.beta_def] at hlt; omega
  have hsum : (∑ T : CayleyTree 2, (1 + (Polynomial.X : Polynomial ℤ)) ^ T.impe) = 1 := by
    simp only [himpe, pow_zero, Finset.sum_const, Finset.card_univ,
      card_cayleyTree 2 (by decide), Nat.sub_self, one_smul]
  intro h; rw [gregTreePolyRaw_two, hsum] at h
  have hev := congrArg (Polynomial.eval 1) h; simp at hev

/-! ### 3. Erratum 3 (`greg.tex:222`): $R_2(1, y, 1, 1) \neq H_2(y)$ -/

/-- Counterexample at $n = 2$ to $R_n(1, y, 1, 1) = H_n(y)$ (`greg.tex:222`). -/
theorem shiftGenRamanujanPoly_eval_one_one_two_ne_gregTreePoly_two :
    eval₂ Polynomial.C ![1, Polynomial.X, 1, 1] (shiftGenRamanujanPoly 2) ≠ gregTreePoly 2 := by
  intro h; have hev := congrArg (Polynomial.eval 0) h
  rw [shiftGenRamanujanPoly_two, gregTreePoly_two] at hev; simp at hev

/-! ### 4. Erratum 4 (`greg.tex:230`): Inline Example $\mathrm{gap}(6) \neq (6)$ on Figure 1 -/

/-- Counterexample to `\bap(6) = (6)` on Figure 1 (`greg.tex:230`). -/
theorem fig1RawGregTree_gap_six_ne_singleton :
    fig1RawGregTree.gap ⟨6, by decide⟩ ≠ [.inl ⟨6, by decide⟩] := by
  rw [fig1RawGregTree_gap_six]; simp

/-! ### 5. Erratum 5 (`greg.tex:358-360, 378`): Minimum-$\beta$ Contraction Fails -/

namespace RawGregTree

/-- Child of unlabelled vertex `k` in `R` attaining `R.beta (.inr k)` (minimum `β`). -/
noncomputable def minBetaChild {n : ℕ} (R : RawGregTree n) (k : Fin R.unl) : GregVert n R.unl :=
  Classical.choose (R.exists_child_beta_eq_of_inr k)

theorem minBetaChild_def {n : ℕ} (R : RawGregTree n) (k : Fin R.unl) :
    R.minBetaChild k = Classical.choose (R.exists_child_beta_eq_of_inr k) := by rfl
theorem minBetaChild_mem {n : ℕ} (R : RawGregTree n) (k : Fin R.unl) :
    R.minBetaChild k ∈ R.children (.inr k) :=
  (Classical.choose_spec (R.exists_child_beta_eq_of_inr k)).1
theorem beta_minBetaChild {n : ℕ} (R : RawGregTree n) (k : Fin R.unl) :
    R.beta (R.minBetaChild k) = R.beta (.inr k) :=
  (Classical.choose_spec (R.exists_child_beta_eq_of_inr k)).2
theorem minBetaChild_eq_of {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    {j : GregVert n R.unl} (hj : j ∈ R.children (.inr k)) (hb : R.beta j = R.beta (.inr k)) :
    R.minBetaChild k = j :=
  R.beta_injOn_children (.inr k) (R.minBetaChild_mem k) hj ((R.beta_minBetaChild k).trans hb.symm)

end RawGregTree

private def cLift {n : ℕ} (R : RawGregTree n) (k : Fin R.unl) :
    LabVert n ⊕ {m : Fin R.unl // m ≠ k} → GregVert n R.unl
  | .inl i => .inl i | .inr m => .inr m.1
private def cUnlift {n : ℕ} (R : RawGregTree n) (k : Fin R.unl) (v : GregVert n R.unl)
    (hv : v ≠ .inr k) : LabVert n ⊕ {m : Fin R.unl // m ≠ k} :=
  match v with | .inl i => .inl i | .inr m => .inr ⟨m, fun h ↦ hv (congrArg Sum.inr h)⟩
private theorem cLift_inj {n : ℕ} (R : RawGregTree n) (k : Fin R.unl) :
    Function.Injective (cLift R k) := by rintro (_ | ⟨_, _⟩) (_ | ⟨_, _⟩) h <;> cases h <;> rfl
private theorem cLift_cUnlift {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    (v : GregVert n R.unl) (hv : v ≠ .inr k) : cLift R k (cUnlift R k v hv) = v := by
  cases v <;> rfl
private noncomputable def childAux {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    (j v : GregVert n R.unl) : GregVert n R.unl := by
  classical exact if v = j then R.parent (.inr k)
    else if R.parent v = .inr k then j else R.parent v
private theorem childAux_ne {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    {j : GregVert n R.unl} (hj : j ∈ R.children (.inr k)) {v : GregVert n R.unl} :
    childAux R k j v ≠ .inr k := by
  classical dsimp only [childAux]; split_ifs with h1 h2
  · have hc := R.isTree.isChild_treeParent
      ((by intro h; rw [R.root_eq_inl] at h; cases h) : (.inr k : GregVert n R.unl) ≠ R.root)
    rw [← R.parent_def] at hc; exact R.graph.ne_of_adj hc.adj
  · exact ((R.mem_children_iff).mp hj).ne.symm
  · exact h2
private noncomputable def childPar {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    (j : GregVert n R.unl) (hj : j ∈ R.children (.inr k))
    (v : LabVert n ⊕ {m : Fin R.unl // m ≠ k}) : LabVert n ⊕ {m : Fin R.unl // m ≠ k} :=
  cUnlift R k (childAux R k j (cLift R k v)) (childAux_ne R k hj)

/-- Raw Greg tree obtained by contracting unlabelled vertex `k` into child `j` (`greg.tex:358`). -/
noncomputable def rawContractChild {n : ℕ} (R : RawGregTree n) (k : Fin R.unl)
    (j : GregVert n R.unl) (hj : j ∈ R.children (.inr k)) : RawGregTree n := by
  classical
  have hroot : childPar R k j hj (.inl (rootVert R.one_le)) = .inl (rootVert R.one_le) := by
    apply cLift_inj R k; rw [childPar, cLift_cUnlift]; change childAux R k j R.root = R.root
    dsimp only [childAux]; rw [ite_eq_right ((R.mem_children_iff).mp hj).ne_root.symm,
      ite_eq_right (by rw [R.parent_root, R.root_eq_inl]; simp), R.parent_root]
  have hreach : ∀ v, ∃ m : ℕ, (childPar R k j hj)^[m] v = .inl (rootVert R.one_le) := by
    let rk : GregVert n R.unl → ℕ := fun x ↦
      R.graph.vertexLength R.root x * 2 + (if R.parent x = .inr k ∧ x ≠ j then 1 else 0)
    have hrk_le : ∀ y, rk y ≤ R.graph.vertexLength R.root y * 2 + 1 := fun y ↦ by
      dsimp only [rk]; split_ifs <;> omega
    have hrk_j : rk j = R.graph.vertexLength R.root j * 2 := by
      dsimp only [rk]; rw [ite_eq_right (fun h ↦ h.2 rfl), add_zero]
    refine fun v ↦ PhiTree.exists_iterate_eq_of_rank (fun u ↦ rk (cLift R k u)) (fun u hu ↦ ?_) v
    have hx_root : cLift R k u ≠ R.root := fun h ↦ hu (cLift_inj R k h)
    change rk (cLift R k (childPar R k j hj u)) < rk (cLift R k u); rw [childPar, cLift_cUnlift]
    have hk_len := R.parent_def (.inr k) ▸ R.isTree.vertexLength_treeParent_add_one
      (fun h ↦ by rw [R.root_eq_inl] at h; cases h)
    have hj_len : R.graph.vertexLength R.root (.inr k) + 1 = R.graph.vertexLength R.root j :=
      ((R.mem_children_iff).mp hj).vertexLength_eq.symm
    dsimp only [childAux]; split_ifs with h1 h2
    · have := hrk_le (R.parent (.inr k)); rw [h1, hrk_j]; omega
    · have hx_len := ((R.isTree.treeParent_eq_iff hx_root).mp (R.parent_def _ ▸ h2) :
        R.isTree.IsChild R.root (.inr k) (cLift R k u)).vertexLength_eq.symm
      have hrx : rk (cLift R k u) = R.graph.vertexLength R.root (cLift R k u) * 2 + 1 := by
        dsimp only [rk]; rw [ite_eq_left ⟨h2, h1⟩]
      rw [hrk_j, hrx]; omega
    · have hx_len := R.parent_def _ ▸ R.isTree.vertexLength_treeParent_add_one hx_root
      have := hrk_le (R.parent (cLift R k u)); dsimp only [rk] at *; omega
  have hdeg : ∀ w : {m : Fin R.unl // m ≠ k},
      ∃ c₁ c₂, c₁ ≠ c₂ ∧ c₁ ≠ .inl (rootVert R.one_le) ∧ c₂ ≠ .inl (rootVert R.one_le) ∧
        childPar R k j hj c₁ = .inr w ∧ childPar R k j hj c₂ = .inr w := fun w ↦ by
    obtain ⟨a₀, ha₀, b₀, hb₀, hab⟩ := Finset.one_lt_card.mp (R.two_le_card_children_inr w.1)
    let tr : GregVert n R.unl → GregVert n R.unl := fun x ↦ if x = .inr k then j else x
    have hj_ch := (R.mem_children_iff).mp hj
    have hpar_ch : ∀ {u v}, v ∈ R.children u → R.parent v = u := fun h ↦
      R.isTree.isAncestor_treeParent_of_isChild ((R.mem_children_iff).mp h)
    have htr_mem : ∀ x ∈ R.children (.inr w.1),
        tr x ≠ .inr k ∧ childAux R k j (tr x) = .inr w.1 := fun x hx ↦ by
      have hpx := hpar_ch hx; by_cases hxk : x = .inr k
      · subst hxk; refine ⟨by dsimp only [tr]; rw [ite_eq_left rfl]; exact hj_ch.ne.symm, ?_⟩
        dsimp only [tr, childAux]; rw [ite_eq_left rfl, ite_eq_left rfl, hpx]
      · have hxj : x ≠ j := fun h ↦ w.2 (Sum.inr.inj (hpx.symm.trans (h ▸ hpar_ch hj)))
        have hnk : R.parent x ≠ .inr k := by rw [hpx]; exact fun h ↦ w.2 (Sum.inr.inj h)
        refine ⟨by dsimp only [tr]; rw [ite_eq_right hxk]; exact hxk, ?_⟩
        dsimp only [tr, childAux]; rw [ite_eq_right hxk, ite_eq_right hxj, ite_eq_right hnk, hpx]
    have htr_inj : tr a₀ ≠ tr b₀ := fun heq ↦ hab <| by
      dsimp only [tr] at heq; split_ifs at heq with ha hb hb
      exacts [ha.trans hb.symm,
        absurd (Sum.inr.inj ((hpar_ch hb₀).symm.trans (heq ▸ hpar_ch hj))) w.2,
        absurd (Sum.inr.inj ((hpar_ch ha₀).symm.trans (heq.symm ▸ hpar_ch hj))) w.2, heq]
    have hroot_x : ∀ x ∈ R.children (.inr w.1), tr x ≠ R.root := fun x hx htr ↦ by
      dsimp only [tr] at htr; split_ifs at htr
      exacts [hj_ch.ne_root htr, ((R.mem_children_iff).mp hx).ne_root htr]
    have hmk : ∀ x ∈ R.children (.inr w.1), ∃ u, cLift R k u = tr x ∧
        u ≠ .inl (rootVert R.one_le) ∧ childPar R k j hj u = .inr w := fun x hx ↦
      ⟨cUnlift R k (tr x) (htr_mem x hx).1, cLift_cUnlift R k _ _,
        fun h ↦ hroot_x x hx (by rw [← cLift_cUnlift R k _ (htr_mem x hx).1, h]; rfl),
        cLift_inj R k (by rw [childPar, cLift_cUnlift, cLift_cUnlift]; exact (htr_mem x hx).2)⟩
    obtain ⟨u₁, hu₁, hr₁, hp₁⟩ := hmk a₀ ha₀; obtain ⟨u₂, hu₂, hr₂, hp₂⟩ := hmk b₀ hb₀
    exact ⟨u₁, u₂, fun h ↦ htr_inj (by rw [← hu₁, ← hu₂, h]), hr₁, hr₂, hp₁, hp₂⟩
  exact PhiTree.mkRaw R.one_le {m : Fin R.unl // m ≠ k} (childPar R k j hj) hroot hreach hdeg

/-- Minimum-$\beta$ contraction of `R` at unlabelled vertex `k` (`greg.tex:358`). -/
noncomputable def rawContractMinBeta {n : ℕ} (R : RawGregTree n) (k : Fin R.unl) : RawGregTree n :=
  rawContractChild R k (R.minBetaChild k) (R.minBetaChild_mem k)

theorem rawContractMinBeta_def {n : ℕ} (R : RawGregTree n) (k : Fin R.unl) :
    rawContractMinBeta R k = rawContractChild R k (R.minBetaChild k) (R.minBetaChild_mem k) :=
  by rfl
theorem rawContractMinBeta_unl {n : ℕ} (R : RawGregTree n) (k : Fin R.unl) :
    (rawContractMinBeta R k).unl + 1 = R.unl := by
  classical dsimp only [rawContractMinBeta, rawContractChild]
  rw [PhiTree.mkRaw_unl, Fintype.card_subtype,
    show Finset.univ.filter (fun m : Fin R.unl ↦ m ≠ k) = Finset.univ.erase k by ext; simp,
    Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
  have hk : 0 < R.unl := Fin.pos k; omega

private abbrev v1 : LabVert 3 := ⟨1, by decide⟩
private abbrev v2 : LabVert 3 := ⟨2, by decide⟩
private abbrev v3 : LabVert 3 := ⟨3, by decide⟩
private theorem labVert3_cases (i : LabVert 3) : i = v1 ∨ i = v2 ∨ i = v3 := by
  rcases i with ⟨a, h1, h2⟩; have ha : a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases ha with rfl | rfl | rfl; exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
private def p0 (i : LabVert 3) : LabVert 3 := if i = v2 then v3 else v1
private theorem p0_root : p0 (rootVert (by decide : 1 ≤ 3)) = rootVert (by decide : 1 ≤ 3) := rfl
private theorem p0_reach (j : LabVert 3) : ∃ k, p0^[k] j = rootVert (by decide : 1 ≤ 3) :=
  ⟨2, by rcases labVert3_cases j with rfl | rfl | rfl <;> rfl⟩

/-- Explicit counterexample Cayley tree `T₀ : CayleyTree 3` with edges `{1 - 3, 3 - 2}`. -/
noncomputable def T₀ : CayleyTree 3 :=
  ⟨SimpleGraph.graphOfParentMap p0, SimpleGraph.isTree_graphOfParentMap p0_root p0_reach⟩

private theorem T0_def : T₀ =
    ⟨SimpleGraph.graphOfParentMap p0, SimpleGraph.isTree_graphOfParentMap p0_root p0_reach⟩ := rfl
private theorem T0_parent (i : LabVert 3) : T₀.parent i = p0 i :=
  PhiTree.treeParent_graphOfParentMap p0_root p0_reach i
private theorem T0_beta_eq (i : LabVert 3) : T₀.beta i = if i = v1 then 1 else 2 := by
  have hmem : ∀ a b : LabVert 3, b ∈ T₀.descendants a → ∃ m : ℕ, p0^[m] b = a := fun a b hb ↦ by
    rw [T₀.mem_descendants_iff, T0_def] at hb
    exact (PhiTree.isAncestor_graphOfParentMap_iff p0_root p0_reach).mp hb
  rcases labVert3_cases i with rfl | rfl | rfl
  · exact le_antisymm (T₀.beta_le_self v1) (T₀.betaVert v1).2.1
  · refine le_antisymm (T₀.beta_le_self v2) ?_
    obtain ⟨_ | m, hm⟩ := hmem v2 _ (T₀.betaVert_mem_descendants v2)
    · rw [Function.iterate_zero, id_eq] at hm; rw [T₀.beta_def, hm]; decide
    · rw [Function.iterate_succ_apply'] at hm; exfalso
      rcases labVert3_cases (p0^[m] (T₀.betaVert v2)) with h | h | h <;> rw [h] at hm <;> cases hm
  · have h2 : v2 ∈ T₀.descendants v3 := by
      rw [T₀.mem_descendants_iff, T0_def]
      exact (PhiTree.isAncestor_graphOfParentMap_iff p0_root p0_reach).mpr ⟨1, rfl⟩
    refine le_antisymm (T₀.beta_le_of_mem_descendants h2) ?_
    obtain ⟨m, hm⟩ := hmem v3 _ (T₀.betaVert_mem_descendants v3)
    rcases labVert3_cases (T₀.betaVert v3) with h | h | h
    · rw [h, Function.iterate_fixed (rfl : p0 v1 = v1)] at hm; cases hm
    all_goals (rw [T₀.beta_def, h]; decide)
private theorem T0_improperChildren_eq (i : LabVert 3) :
    T₀.improperChildren i = if i = v3 then {v2} else ∅ := by
  have hch : ∀ a b : LabVert 3, b ∈ T₀.children a ↔ b ≠ v1 ∧ p0 b = a := fun a b ↦ by
    rw [T₀.mem_children_iff]; by_cases hb : b = T₀.root
    · subst hb; exact ⟨fun h ↦ absurd rfl h.ne_root, fun ⟨h, _⟩ ↦ absurd rfl h⟩
    · rw [← T₀.isTree.treeParent_eq_iff hb, ← T₀.parent_def, T0_parent]
      exact ⟨fun h ↦ ⟨hb, h⟩, fun ⟨_, h⟩ ↦ h⟩
  ext j; rw [T₀.mem_improperChildren_iff, hch]
  rcases labVert3_cases i with rfl | rfl | rfl <;>
    rcases labVert3_cases j with rfl | rfl | rfl <;> simp [T0_beta_eq, p0]

theorem T0_improperChildren_three : T₀.improperChildren ⟨3, by decide⟩ = {⟨2, by decide⟩} := by
  simp [T0_improperChildren_eq]

/-- Improper-parent finset of `T₀` is `{3}`. -/
theorem T0_imppSet : T₀.imppSet = {⟨3, by decide⟩} := by
  ext a; rw [T₀.mem_imppSet_iff_improperChildren_nonempty, T0_improperChildren_eq]
  rcases labVert3_cases a with rfl | rfl | rfl <;> simp

/-- Selection function `S₀ : Sel T₀` choosing `{2}` at `3` and `∅` at `1` and `2`. -/
def S₀ : Sel T₀ :=
  ⟨fun a ↦ if a = v3 then {v2} else ∅, fun a b hb ↦ by
    dsimp only at hb; split_ifs at hb with ha
    · subst ha; rw [Finset.mem_singleton] at hb; subst hb
      rw [T0_improperChildren_three]; exact Finset.mem_singleton_self _
    · exact absurd hb (Finset.notMem_empty _)⟩

theorem S0_apply_one : S₀.1 ⟨1, by decide⟩ = ∅ := by
  change (if v1 = v3 then {v2} else ∅) = ∅; rw [ite_eq_right (by decide)]
theorem S0_apply_two : S₀.1 ⟨2, by decide⟩ = ∅ := by
  change (if v2 = v3 then {v2} else ∅) = ∅; rw [ite_eq_right (by decide)]
theorem S0_apply_three : S₀.1 ⟨3, by decide⟩ = {⟨2, by decide⟩} := by
  change (if v3 = v3 then {v2} else ∅) = {v2}; rw [ite_eq_left rfl]

private theorem v2_mem_S0_v3 : v2 ∈ S₀.1 v3 := by
  rw [S0_apply_three]; exact Finset.mem_singleton_self _
private abbrev s₀ : SelVert S₀ := ⟨v3, v2, v2_mem_S0_v3⟩
private theorem selVert_S0_eq (s : SelVert S₀) : s = s₀ := by
  rcases s with ⟨a, b, hb⟩; rcases labVert3_cases a with rfl | rfl | rfl
  · rw [S0_apply_one] at hb; exact absurd hb (Finset.notMem_empty _)
  · rw [S0_apply_two] at hb; exact absurd hb (Finset.notMem_empty _)
  · rw [S0_apply_three, Finset.mem_singleton] at hb; subst hb; rfl

theorem rawPhi_S0_unl : (rawPhi S₀).unl = 1 := by
  rw [rawPhi_unl, T0_imppSet, Finset.sum_singleton, S0_apply_three, Finset.card_singleton]

/-- Unique unlabelled vertex of `rawPhi S₀`. -/
noncomputable def k₀ : Fin (rawPhi S₀).unl := ⟨0, by rw [rawPhi_S0_unl]; exact Nat.zero_lt_one⟩

private theorem rawPhiEquiv_S0_inr : rawPhiEquiv S₀ (.inr s₀) = .inr k₀ := by
  cases h : rawPhiEquiv S₀ (.inr s₀) with
  | inl i =>
    have h1 := congrArg (rawPhiEquiv S₀).symm h
    rw [Equiv.symm_apply_apply, rawPhiEquiv_symm_inl] at h1; cases h1
  | inr k =>
    exact congrArg Sum.inr
      (Fin.ext (by have hk : k.1 < 1 := rawPhi_S0_unl ▸ k.2; change k.1 = 0; omega))
private theorem phiParent_S0_inl_one : phiParent S₀ (.inl v1) = .inl v1 := phiParent_inl_root S₀
private theorem phiParent_S0_inl_two : phiParent S₀ (.inl v2) = .inr s₀ := by
  have hSc : ¬ ∃ b ∈ S₀.1 v2, True := by simp [S0_apply_two]
  have hA : ∃ b ∈ S₀.1 v3, T₀.beta v2 ≤ T₀.beta b := ⟨v2, v2_mem_S0_v3, le_rfl⟩
  rw [phiParent_inl_neg S₀ (by decide) hSc, T0_parent, show p0 v2 = v3 by rfl,
    attachAt_pos S₀ v3 (T₀.beta v2) hA, selBetaMin_eq_of _ hA v2_mem_S0_v3 le_rfl fun x hx _ ↦ by
      rw [S0_apply_three, Finset.mem_singleton] at hx; rw [hx]]
private theorem phiParent_S0_inl_three : phiParent S₀ (.inl v3) = .inr s₀ := by
  have hSc : ∃ b ∈ S₀.1 v3, True := ⟨v2, v2_mem_S0_v3, trivial⟩
  rw [phiParent_inl_pos S₀ (by decide) hSc, selBetaMax_eq_of _ hSc v2_mem_S0_v3 trivial
    fun x hx _ ↦ by rw [S0_apply_three, Finset.mem_singleton] at hx; rw [hx]]
private theorem phiParent_S0_inr : phiParent S₀ (.inr s₀) = .inl v1 := by
  have hA : ¬ ∃ b' ∈ S₀.1 v3, T₀.beta b' < T₀.beta v2 := by
    rintro ⟨b', hb', hlt⟩; rw [S0_apply_three, Finset.mem_singleton] at hb'
    subst hb'; exact Nat.lt_irrefl _ hlt
  rw [phiParent_inr_neg S₀ v2_mem_S0_v3 hA, T0_parent, show p0 v3 = v1 by rfl,
    attachAt_neg S₀ v1 (T₀.beta v3) (by simp [S0_apply_one])]
private theorem phiParent_S0_iter_ge2 (k : ℕ) (i : LabVert 3) :
    (phiParent S₀)^[k + 2] (.inl i) = .inl v1 := by
  induction k with
  | zero =>
    change phiParent S₀ (phiParent S₀ (.inl i)) = .inl v1
    rcases labVert3_cases i with rfl | rfl | rfl <;>
      simp [phiParent_S0_inl_one, phiParent_S0_inl_two, phiParent_S0_inl_three, phiParent_S0_inr]
  | succ k ih => rw [Function.iterate_succ_apply', ih, phiParent_S0_inl_one]
private theorem rawPhi_S0_children_inr_iff (c : GregVert 3 (rawPhi S₀).unl) :
    c ∈ (rawPhi S₀).children (.inr k₀) ↔ c = .inl v2 ∨ c = .inl v3 := by
  obtain ⟨v, rfl⟩ := (rawPhiEquiv S₀).surjective c
  rw [← rawPhiEquiv_S0_inr, rawPhi_mem_children_iff]; rcases v with i | s
  · rcases labVert3_cases i with rfl | rfl | rfl
    · rw [rawPhiEquiv_inl]; exact ⟨fun ⟨h, _⟩ ↦ absurd rfl h, by rintro (h | h) <;> cases h⟩
    · rw [phiParent_S0_inl_two, rawPhiEquiv_inl]
      exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨(by intro h; cases h), rfl⟩⟩
    · rw [phiParent_S0_inl_three, rawPhiEquiv_inl]
      exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨(by intro h; cases h), rfl⟩⟩
  · rw [selVert_S0_eq s, phiParent_S0_inr]; simp [rawPhiEquiv_S0_inr]
private theorem rawPhi_S0_beta_inl_of_ne_one {x : LabVert 3} (hx : x = v2 ∨ x = v3) :
    (rawPhi S₀).beta (.inl x) = x.1 := by
  rw [RawGregTree.beta_eq_iff]; refine ⟨⟨x, (rawPhi S₀).self_mem_descendants _, rfl⟩, fun i hi ↦ ?_⟩
  rw [← rawPhiEquiv_inl S₀ i, ← rawPhiEquiv_inl S₀ x, rawPhi_mem_descendants_iff] at hi
  obtain ⟨_ | _ | m, hm⟩ := hi
  · cases hm; exact le_rfl
  · rcases labVert3_cases i with rfl | rfl | rfl <;> rw [Function.iterate_one] at hm
    · rw [phiParent_S0_inl_one] at hm; rcases hx with rfl | rfl <;> cases hm
    · rw [phiParent_S0_inl_two] at hm; cases hm
    · rw [phiParent_S0_inl_three] at hm; cases hm
  · rw [phiParent_S0_iter_ge2] at hm; rcases hx with rfl | rfl <;> cases hm
private theorem rawPhi_S0_beta_inr : (rawPhi S₀).beta (.inr k₀) = 2 := by
  rw [RawGregTree.beta_eq_iff]; refine ⟨⟨v2, ?_, rfl⟩, fun i hi ↦ ?_⟩
  · rw [← rawPhiEquiv_inl S₀ v2, ← rawPhiEquiv_S0_inr, rawPhi_mem_descendants_iff]
    exact ⟨1, by simp [phiParent_S0_inl_two]⟩
  · rw [← rawPhiEquiv_inl S₀ i, ← rawPhiEquiv_S0_inr, rawPhi_mem_descendants_iff] at hi
    obtain ⟨_ | _ | m, hm⟩ := hi
    · cases hm
    · rcases labVert3_cases i with rfl | rfl | rfl
      · rw [Function.iterate_one, phiParent_S0_inl_one] at hm; cases hm
      · exact le_rfl
      · decide
    · rw [phiParent_S0_iter_ge2] at hm; cases hm

/-- Minimum-$\beta$ vs. maximum-$\beta$ child of `.inr k₀` in `rawPhi S₀`. -/
theorem rawPhi_S0_minBetaChild_eq_two :
    (rawPhi S₀).minBetaChild k₀ = .inl ⟨2, by decide⟩ ∧
      (rawPhi S₀).maxBetaChild k₀ = .inl ⟨3, by decide⟩ := by
  have hb2 : (rawPhi S₀).beta (.inl v2) = 2 := rawPhi_S0_beta_inl_of_ne_one (Or.inl rfl)
  have hb3 : (rawPhi S₀).beta (.inl v3) = 3 := rawPhi_S0_beta_inl_of_ne_one (Or.inr rfl)
  refine ⟨(rawPhi S₀).minBetaChild_eq_of k₀
    ((rawPhi_S0_children_inr_iff (.inl v2)).mpr (Or.inl rfl)) (hb2.trans rawPhi_S0_beta_inr.symm),
    (rawPhi S₀).maxBetaChild_eq_of k₀ ((rawPhi_S0_children_inr_iff (.inl v3)).mpr (Or.inr rfl))
      fun c hc ↦ ?_⟩
  rw [rawPhi_S0_children_inr_iff] at hc
  rcases hc with rfl | rfl; exacts [by rw [hb2, hb3]; decide, le_rfl]

private theorem rawContractMinBeta_S0_unl : (rawContractMinBeta (rawPhi S₀) k₀).unl = 0 := by
  have h := rawContractMinBeta_unl (rawPhi S₀) k₀; rw [rawPhi_S0_unl] at h; exact Nat.succ.inj h

/-- Cayley tree from literal minimum-$\beta$ contraction (`greg.tex:358`) of `rawPhi S₀`. -/
noncomputable def T_min : CayleyTree 3 :=
  cayleyTreeEquivRawGregTreeZero.symm ⟨rawContractMinBeta (rawPhi S₀) k₀, rawContractMinBeta_S0_unl⟩

/-- Minimum-$\beta$ child contraction fails to invert $\varphi$: `T_min ≠ T₀` (`greg.tex:358`). -/
theorem minBetaContract_S0_ne_T0 : T_min ≠ T₀ := by
  have hc2 : (.inl v2 : GregVert 3 (rawPhi S₀).unl) ∈ (rawPhi S₀).children (.inr k₀) :=
    (rawPhi_S0_children_inr_iff (.inl v2)).mpr (Or.inl rfl)
  let R' := rawContractChild (rawPhi S₀) k₀ (.inl v2) hc2
  have hReq : rawContractMinBeta (rawPhi S₀) k₀ = R' := by
    rw [rawContractMinBeta_def]
    have hsubst : ∀ {j} (hj : j ∈ (rawPhi S₀).children (.inr k₀)), j = .inl v2 →
        rawContractChild (rawPhi S₀) k₀ j hj = R' := by rintro _ hj rfl; rfl
    exact hsubst _ rawPhi_S0_minBetaChild_eq_two.1
  have hpar_inr : (rawPhi S₀).parent (.inr k₀) = .inl v1 := by
    rw [← rawPhiEquiv_S0_inr, rawPhi_parent_apply, phiParent_S0_inr, rawPhiEquiv_inl]
  have hpar2 : R'.parent (.inl v2) = .inl v1 := by
    dsimp only [R', rawContractChild]
    rw [← PhiTree.mkRawEquiv_inl _ _ (childPar _ _ _ _) _ _ _ v2, PhiTree.mkRaw_parent_apply]
    suffices h : childPar (rawPhi S₀) k₀ (.inl v2) hc2 (.inl v2) = .inl v1 by
      rw [h, PhiTree.mkRawEquiv_inl]
    apply cLift_inj; rw [childPar, cLift_cUnlift]
    change childAux (rawPhi S₀) k₀ (.inl v2) (.inl v2) = .inl v1
    dsimp only [childAux]; rw [ite_eq_left rfl, hpar_inr]
  have hadj_R' : R'.graph.Adj (.inl v1) (.inl v2) := by
    have hv2 : (.inl v2 : GregVert 3 R'.unl) ≠ R'.root := fun h ↦ by
      rw [R'.root_eq_inl] at h; have h' := congrArg (fun x : LabVert 3 ↦ x.1) (Sum.inl.inj h)
      change 2 = 1 at h'; cases h'
    have hc := R'.isTree.isChild_treeParent hv2; rw [← R'.parent_def, hpar2] at hc; exact hc.adj
  have hadj_raw : (rawContractMinBeta (rawPhi S₀) k₀).graph.Adj (.inl v1) (.inl v2) :=
    Eq.ndrec (motive := fun T : RawGregTree 3 ↦ T.graph.Adj (.inl v1) (.inl v2))
      hadj_R' hReq.symm
  have hadj_Tmin : T_min.graph.Adj v1 v2 :=
    (cayleyTreeEquivRawGregTreeZero_symm_apply_adj
      ⟨rawContractMinBeta (rawPhi S₀) k₀, rawContractMinBeta_S0_unl⟩ v1 v2).mpr hadj_raw
  have hnot_T0 : ¬ T₀.graph.Adj v1 v2 := by
    rw [T0_def, SimpleGraph.graphOfParentMap_adj]; rintro ⟨_, h | h⟩ <;> cases h
  intro heq; rw [heq] at hadj_Tmin; exact hnot_T0 hadj_Tmin

/-- The repaired confluent rewriting map `psi` (`MaxBetaStep`) recovers `T₀` from `phi S₀`. -/
theorem psi_phi_S0_eq_T0 : psi (phi S₀) = T₀ := by
  let R' := rawContractUnl (rawPhi S₀) k₀
  have hR'_unl : R'.unl = 0 := by
    have h := rawContractUnl_unl (rawPhi S₀) k₀; rw [rawPhi_S0_unl] at h; exact Nat.succ.inj h
  have h2_desc_3 : .inl v2 ∈ R'.descendants (.inl v3) := by
    rw [rawContractUnl_mem_descendants_iff, rawContractUnlLift_inl, rawContractUnlLift_inl,
      ite_eq_left rawPhi_S0_minBetaChild_eq_two.2.symm, ← rawPhiEquiv_inl S₀ v2,
      ← rawPhiEquiv_S0_inr, rawPhi_mem_descendants_iff]
    exact ⟨1, by simp [phiParent_S0_inl_two]⟩
  have h3_ndesc_2 : .inl v3 ∉ R'.descendants (.inl v2) := by
    rw [rawContractUnl_mem_descendants_iff, rawContractUnlLift_inl, rawContractUnlLift_inl,
      ite_eq_right (by rw [rawPhi_S0_minBetaChild_eq_two.2]; simp),
      ← rawPhiEquiv_inl S₀ v3, ← rawPhiEquiv_inl S₀ v2, rawPhi_mem_descendants_iff]
    rintro ⟨_ | _ | m, hm⟩
    · cases hm
    · rw [Function.iterate_one, phiParent_S0_inl_three] at hm; cases hm
    · rw [phiParent_S0_iter_ge2] at hm; cases hm
  have hv_ne : ∀ i : LabVert 3, i ≠ v1 → (.inl i : GregVert 3 R'.unl) ≠ R'.root := fun i hi h ↦
    hi (Sum.inl.inj (h.trans R'.root_eq_inl))
  have hpar2 : R'.parent (.inl v2) = .inl v3 := by
    have hanc := ((R'.isTree.isAncestor_iff_eq_or_isAncestor_treeParent (hv_ne v2 (by decide))).mp
      ((R'.mem_descendants_iff).mp h2_desc_3)).resolve_left (by simp)
    rw [← R'.parent_def] at hanc; rcases hp : R'.parent (.inl v2) with j | m
    · rcases labVert3_cases j with rfl | rfl | rfl
      · rw [hp, show (.inl v1 : GregVert 3 R'.unl) = R'.root from rfl,
          R'.isTree.isAncestor_root_iff] at hanc; cases hanc
      · have hc := R'.isTree.isChild_treeParent (hv_ne v2 (by decide))
        rw [← R'.parent_def, hp] at hc; exact absurd rfl hc.ne
      · rfl
    · exact absurd (m.2.trans_eq hR'_unl) (Nat.not_lt_zero _)
  have hpar3 : R'.parent (.inl v3) = .inl v1 := by
    rcases hp : R'.parent (.inl v3) with j | m
    · rcases labVert3_cases j with rfl | rfl | rfl
      · rfl
      · have hanc := R'.isTree.treeParent_isAncestor (hv_ne v3 (by decide))
        rw [← R'.parent_def, hp, ← R'.mem_descendants_iff] at hanc; exact absurd hanc h3_ndesc_2
      · have hc := R'.isTree.isChild_treeParent (hv_ne v3 (by decide))
        rw [← R'.parent_def, hp] at hc; exact absurd rfl hc.ne
    · exact absurd (m.2.trans_eq hR'_unl) (Nat.not_lt_zero _)
  let R0 := (cayleyTreeEquivRawGregTreeZero T₀).1
  let e : GregVert 3 R'.unl ≃ GregVert 3 R0.unl :=
    (labVertEquivGregVertOfEqZero hR'_unl).symm.trans
      (labVertEquivGregVertOfEqZero (cayleyTreeEquivRawGregTreeZero_apply_unl T₀))
  have hcomm : ∀ u : GregVert 3 R'.unl, R0.parent (e u) = e (R'.parent u) := fun u ↦ by
    rcases u with i | m
    · rw [show e (.inl i) = .inl i from rfl, parent_cayleyTreeEquivRawGregTreeZero, T0_parent]
      rcases labVert3_cases i with rfl | rfl | rfl
      exacts [by rw [show R'.parent (.inl v1) = .inl v1 from R'.parent_root]; rfl,
        by rw [hpar2]; rfl, by rw [hpar3]; rfl]
    · exact absurd (m.2.trans_eq hR'_unl) (Nat.not_lt_zero _)
  have hiso : R'.Iso R0 := by
    rw [RawGregTree.iso_iff]; refine ⟨⟨e, fun {u v} ↦ ?_⟩, fun _ ↦ rfl⟩
    rw [PhiTree.rawGregTree_graph_eq_graphOfParentMap R',
      PhiTree.rawGregTree_graph_eq_graphOfParentMap R0]
    simp only [SimpleGraph.graphOfParentMap_adj, hcomm, e.injective.ne_iff, e.injective.eq_iff]
  have hstep : MaxBetaStep (phi S₀) (cayleyTreeEquivGregTreeZero T₀).1 := by
    rw [maxBetaStep_iff]; refine ⟨rawPhi S₀, k₀, phi_def S₀, ?_⟩
    rw [cayleyTreeEquivGregTreeZero_apply_val, GregTree.mk_eq_mk_iff]; exact hiso.symm
  exact (psi_eq_of_maxBetaStep hstep).trans (psi_cayleyTreeEquivGregTreeZero T₀)

/-! ### 6. Non-Vacuity Witnesses (`NonVacuity`) -/

/-- Non-vacuity witness on `GregTree 9` (`fig1GregTree`, `figures/atree.tex`). -/
theorem exists_nondegenerate_gregTree_witness :
    ∃ (T : GregTree 9), T.unl = 1 ∧ T.degRoot = 2 ∧ T.impe = 4 ∧ T.impp = 3 ∧ T.lead = 4 :=
  ⟨fig1GregTree, fig1GregTree_unl, fig1GregTree_degRoot, fig1GregTree_impe,
    fig1GregTree_impp, fig1GregTree_lead⟩

private abbrev phyloRoot : GregVert 4 2 := .inl ⟨1, by decide⟩
private def phyloParent : GregVert 4 2 → GregVert 4 2
  | .inr 0 => .inl ⟨1, by decide⟩ | .inr 1 => .inr 0 | .inl ⟨2, _⟩ => .inr 0
  | .inl ⟨3, _⟩ => .inr 1 | .inl ⟨4, _⟩ => .inr 1 | _ => .inl ⟨1, by decide⟩
private def phyloGraph : SimpleGraph (GregVert 4 2) where
  Adj u v := (u ≠ phyloRoot ∧ phyloParent u = v) ∨ (v ≠ phyloRoot ∧ phyloParent v = u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact
    (by decide : ∀ x : GregVert 4 2, x ≠ phyloRoot → phyloParent x ≠ x) u h1 h2⟩
private local instance instDecidableRelPhyloGraph : DecidableRel phyloGraph.Adj := fun _ _ ↦
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))
private def phyloPathAux :
    (m : ℕ) → (v : GregVert 4 2) → phyloParent^[m] v = phyloRoot → phyloGraph.Walk phyloRoot v
  | 0, v, h => by rw [Function.iterate_zero, id_eq] at h; subst h; exact .nil
  | m + 1, v, h => if hv : v = phyloRoot then hv ▸ .nil else
    (phyloPathAux m (phyloParent v) (by simpa [Function.iterate_succ_apply] using h)).concat
      (Or.inr ⟨hv, rfl⟩)
private def phyloPath (v : GregVert 4 2) : phyloGraph.Walk phyloRoot v :=
  phyloPathAux 3 v (by revert v; decide)
@[reducible] private def phyloRawGregTree : RawGregTree 4 :=
  ⟨2, by decide, phyloGraph, by
    rw [SimpleGraph.isTree_iff_connected_and_card]
    refine ⟨⟨fun u v ↦ ⟨(phyloPath u).reverse.append (phyloPath v)⟩⟩, ?_⟩
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card,
      card_gregVert]; decide,
    fun k ↦ by rw [phyloGraph.ncard_neighborSet (.inr k)]; revert k; decide⟩
private theorem phyloRawGregTree_uniquePath_eq (v : GregVert 4 2) :
    phyloRawGregTree.isTree.uniquePath phyloRawGregTree.root v = phyloPath v :=
  (phyloRawGregTree.isTree.uniquePath_eq_of_isPath (by
    rw [SimpleGraph.Walk.isPath_def]; revert v; decide : (phyloPath v).IsPath)).symm
private def phyloBeta (u : GregVert 4 2) : ℕ := ((Finset.univ.filter fun i : LabVert 4 ↦
  u ∈ (phyloPath (.inl i)).support).min' (by revert u; decide)).1
private theorem phyloRawGregTree_beta_eq (u : GregVert 4 2) :
    phyloRawGregTree.beta u = phyloBeta u := by
  let S := Finset.univ.filter fun i : LabVert 4 ↦ u ∈ (phyloPath (.inl i)).support
  have hS : S.Nonempty := by revert u; decide
  refine RawGregTree.beta_eq_iff.mpr ⟨⟨S.min' hS, ?_, rfl⟩, fun i hi ↦ Finset.min'_le S i ?_⟩
  · rw [RawGregTree.mem_descendants_iff, phyloRawGregTree.isTree.isAncestor_def,
      phyloRawGregTree_uniquePath_eq]; exact (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  · rw [RawGregTree.mem_descendants_iff, phyloRawGregTree.isTree.isAncestor_def,
      phyloRawGregTree_uniquePath_eq] at hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩

/-- Non-vacuity witness: 4-leaf trivalent phylogenetic `GregTree 4`. -/
theorem exists_trivalent_phylogenetic_witness :
    ∃ (T : GregTree 4), (∀ i : LabVert 4, T.labelledDegree i = 1) ∧
      T.unl = 2 ∧ T.degRoot = 1 ∧ T.impp = 0 ∧ T.lead = 2 := by
  refine ⟨GregTree.mk phyloRawGregTree, ?_, GregTree.unl_mk phyloRawGregTree, ?_, ?_, ?_⟩
  · intro i; rw [GregTree.labelledDegree_mk, phyloRawGregTree.graph.ncard_neighborSet (.inl i)]
    change (phyloGraph.neighborFinset (.inl i)).card = 1; revert i; decide
  · rw [GregTree.degRoot_mk, phyloRawGregTree.degRoot_eq_ncard_neighborSet,
      phyloRawGregTree.graph.ncard_neighborSet]
    change (phyloGraph.neighborFinset phyloRoot).card = 1; decide
  · rw [GregTree.impp_mk, phyloRawGregTree.impp_eq_ncard_labVert]; classical
    rw [show {i : LabVert 4 | phyloRawGregTree.isImproperParent (.inl i)} =
      ↑(Finset.univ.filter fun i : LabVert 4 ↦ phyloBeta (.inl i) ≠ i.1) from by
        ext i; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        rw [phyloRawGregTree.isImproperParent_iff, ← phyloRawGregTree_beta_eq (.inl i)]
        exact ⟨fun ⟨_, hj, hne⟩ ↦ (Sum.inl.inj hj.symm) ▸ hne, fun hne ↦ ⟨i, rfl, hne⟩⟩,
      Set.ncard_coe_finset]; decide
  · rw [GregTree.lead_mk, phyloRawGregTree.lead_eq_ncard]; classical
    let g (i : LabVert 4) : GregVert 4 2 := (((phyloPath (.inl i)).support.reverse.takeWhile
      (Sum.elim (fun j ↦ decide (i.1 ≤ j.1)) (fun _ ↦ true))).reverse).head (by revert i; decide)
    have hgh : ∀ i : LabVert 4, phyloRawGregTree.gapHead i = g i := fun i ↦ Option.some.inj (by
      rw [RawGregTree.gapHead_def, ← List.head?_eq_some_head (phyloRawGregTree.gap_ne_nil i),
        RawGregTree.gap_def, phyloRawGregTree_uniquePath_eq, List.head?_eq_some_head]; rfl)
    rw [show {i : LabVert 4 | phyloRawGregTree.isLeading i} =
      ↑(Finset.univ.filter fun i : LabVert 4 ↦ phyloBeta (g i) = i.1) from by
        ext i; simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        rw [RawGregTree.isLeading_iff, hgh i, ← phyloRawGregTree_beta_eq (g i)],
      Set.ncard_coe_finset]; decide

end Papers.arxiv_1905_02083

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan Anh Pham, "On restricted colorings of
   $(d,s)$-edge colorable graphs", arXiv:1904.07728v2 (2019-05-25),
   https://arxiv.org/abs/1904.07728. Original paper copyright (c) 2019 Lan Anh Pham, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.GroupTheory.GeometricGroupTheory.CayleyGraph
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_1904_07728.Defs
import Mathlib.Data.Set.Card

/-!
# Cayley Graph Families of $(d, s)$-Edge Colorable Graphs

Formalization of the Section 3 Cayley graph constructions (Lemmas 3.3 and 3.4) from Lan Anh Pham,
*"On restricted colorings of $(d,s)$-edge colorable graphs"*, `arXiv:1904.07728v2` (2019-05-25),
formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1904_07728.rightCayley_isRegularOfDegree`: any undirected right-action Cayley graph
  `SimpleGraph.rightCayley (S : Set Γ)` over a finite symmetric identity-free set $S$ is
  $|S|$-regular.
* `Papers.arxiv_1904_07728.cayley1_isDSEdgeColorable`: Lemma 3.3 — if every element of $S$ is an
  involution and $S_c \subseteq S$ of size $s$ commutes with all of $S$, then
  $\mathrm{Cay}(\Gamma, S)$ is $(d, s)$-edge colorable.
* `Papers.arxiv_1904_07728.cayley2_isDSEdgeColorable_sub_one`: sharp general repair of Lemma 3.4 —
  under the cyclic-product decomposition hypotheses with even orders $d_i$,
  $\mathrm{Cay}(\Gamma, S)$ is $(d, d - 1)$-edge colorable.
* `Papers.arxiv_1904_07728.cayley2_isDSEdgeColorable_of_order_le_four`: $(d, d)$-edge colorability
  under Lemma 3.4 when additionally $d_i \le 4$ for every $i$.
* `Papers.arxiv_1904_07728.zmodSixGenSet`, `Papers.arxiv_1904_07728.zmodSixGenSeq`,
  `Papers.arxiv_1904_07728.zmodSixOrd`, `Papers.arxiv_1904_07728.not_cayley2_literal_zmod_six`,
  and `Papers.arxiv_1904_07728.not_cayley2_literal`: explicit counterexample on
  `Multiplicative (ZMod 6)` ($C_6$) refuting literal $(d, d)$-edge colorability in Lemma 3.4.

## Source correspondence

* Section 3 (`main.tex`, lines 599–674):
  * Lines 602–610: regularity of `Cay(G, S)` (`rightCayley_isRegularOfDegree`).
  * Lemma 3.3 (lines 611–626): `cayley1_isDSEdgeColorable`.
  * Lemma 3.4 (lines 628–674): `cayley2_isDSEdgeColorable_sub_one`,
    `cayley2_isDSEdgeColorable_of_order_le_four`, `not_cayley2_literal_zmod_six`, and
    `not_cayley2_literal`.

## Formalization notes

Literal Lemma 3.4 asserts that $\mathrm{Cay}(G, S)$ is $(d, d)$-edge colorable. This fails for
$G = \mathbb{Z}_6$ (`Multiplicative (ZMod 6)`) with $S = \{1, 5\}$, $S_k = \{1\}$, and $d_1 = 6$,
since $\mathrm{Cay}(\mathbb{Z}_6, \{1, 5\}) \cong C_6$ has $d = 2$ and contains no $4$-cycles at
all (`not_cayley2_literal_zmod_six`). In general, the construction in Lemma 3.4 places every edge
in at least $d - 2$ $2$-colored $4$-cycles, yielding $(d, d - 1)$-edge colorability
(`cayley2_isDSEdgeColorable_sub_one`), and reaches $(d, d)$-edge colorability whenever $d_i \le 4$
for every $i$ (`cayley2_isDSEdgeColorable_of_order_le_four`).
-/

public section

namespace Papers.arxiv_1904_07728

open SimpleGraph
open scoped Pointwise

/-! ### Regularity and general coloring helpers on `SimpleGraph.rightCayley` -/

section Helpers

/-- Any right-action Cayley graph `SimpleGraph.rightCayley (S : Set Γ)` over a finite symmetric
identity-free subset $S \subseteq \Gamma$ is regular of degree $|S|$. -/
theorem rightCayley_isRegularOfDegree {Γ : Type*} [Group Γ] (S : Finset Γ)
    [(SimpleGraph.rightCayley (S : Set Γ)).LocallyFinite]
    (hone : (1 : Γ) ∉ S) (hsymm : (S : Set Γ)⁻¹ = S) :
    (SimpleGraph.rightCayley (S : Set Γ)).IsRegularOfDegree S.card := by
  intro u
  let e : S ≃ (SimpleGraph.rightCayley (S : Set Γ)).neighborSet u :=
    { toFun := fun a ↦ ⟨(a : Γ) * u, by
        rw [mem_neighborSet, SimpleGraph.rightCayley_adj_of_symm hsymm]
        refine ⟨?_, ?_⟩
        · intro heq
          apply hone
          have ha1 : (a : Γ) = 1 :=
            mul_right_cancel (heq.symm.trans (one_mul u).symm)
          simpa [ha1] using a.2
        · simp⟩
      invFun := fun v ↦ ⟨(v : Γ) * u⁻¹, by
        have hv : (SimpleGraph.rightCayley (S : Set Γ)).Adj u v := v.2
        rw [SimpleGraph.rightCayley_adj_of_symm hsymm] at hv
        exact Finset.mem_coe.mp hv.2⟩
      left_inv := fun a ↦ Subtype.ext (mul_inv_cancel_right (a : Γ) u)
      right_inv := fun v ↦ Subtype.ext (inv_mul_cancel_right (v : Γ) u) }
  rw [← card_neighborSet_eq_degree, ← Fintype.card_congr e, Fintype.card_coe]

private lemma isDSEdgeColorable_of_finset_coloring {V K : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (S : Finset K) {d s : ℕ} (hcard : S.card = d) (hs : s ≤ d)
    (hreg : G.IsRegularOfDegree d) (φ : G.EdgeLabeling S) (hprop : G.IsProperEdgeColoring φ)
    (hcyc : ∀ e : G.edgeSet, s ≤ (twoColoredFourCyclesContaining G φ e).ncard + 1) :
    IsDSEdgeColorable G d s := by
  let e : S ≃ Fin d := Finset.equivFinOfCardEq hcard
  rw [isDSEdgeColorable_iff]
  refine ⟨φ.compRight e, isStandardColoring_iff.mpr
    ⟨hreg, hs, hprop.compRight_of_injective e.injective, fun edge ↦ ?_⟩⟩
  rw [twoColoredFourCyclesContaining_compRight e.bijective]
  exact hcyc edge

private noncomputable def cayleyEdgeColor {Γ : Type*} [Group Γ] (S : Finset Γ)
    (f : Γ → Γ → Γ)
    (hf_symm : ∀ u v, (SimpleGraph.rightCayley (S : Set Γ)).Adj u v → f u v = f v u)
    (hf_mem : ∀ u v, (SimpleGraph.rightCayley (S : Set Γ)).Adj u v → f u v ∈ S) :
    (SimpleGraph.rightCayley (S : Set Γ)).EdgeLabeling S := by
  classical
  let g : Γ → Γ → Γ := fun u v ↦
    if (SimpleGraph.rightCayley (S : Set Γ)).Adj u v then f u v else 1
  have hg_symm : ∀ u v, g u v = g v u := by
    intro u v
    dsimp only [g]
    split_ifs with h1 h2 h2
    · exact hf_symm u v h1
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  intro ⟨e, he⟩
  refine ⟨Sym2.lift ⟨g, hg_symm⟩ e, ?_⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : (SimpleGraph.rightCayley (S : Set Γ)).Adj u v := he
    change g u v ∈ S
    dsimp only [g]
    simp only [huv, ↓reduceIte]
    exact hf_mem u v huv

private lemma cayleyEdgeColor_get {Γ : Type*} [Group Γ] (S : Finset Γ)
    (f : Γ → Γ → Γ)
    (hf_symm : ∀ u v, (SimpleGraph.rightCayley (S : Set Γ)).Adj u v → f u v = f v u)
    (hf_mem : ∀ u v, (SimpleGraph.rightCayley (S : Set Γ)).Adj u v → f u v ∈ S)
    {u v : Γ} (huv : (SimpleGraph.rightCayley (S : Set Γ)).Adj u v) :
    ((cayleyEdgeColor S f hf_symm hf_mem).get u v huv : Γ) = f u v := by
  classical
  change (if (SimpleGraph.rightCayley (S : Set Γ)).Adj u v then f u v else 1) = f u v
  simp only [huv, ↓reduceIte]

private lemma cayleyEdge_get_eq_of_eq {Γ : Type*} [Group Γ] {S : Finset Γ} {K : Type*}
    (φ : (SimpleGraph.rightCayley (S : Set Γ)).EdgeLabeling K)
    {x y y' : Γ} (hxy : (SimpleGraph.rightCayley (S : Set Γ)).Adj x y) (hy : y = y')
    (hxy' : (SimpleGraph.rightCayley (S : Set Γ)).Adj x y') :
    φ.get x y hxy = φ.get x y' hxy' := by
  subst hy
  rfl

private lemma symm_of_forall_eq_inv {Γ : Type*} [Group Γ] {S : Finset Γ}
    (hinv : ∀ a ∈ S, a = a⁻¹) : (S : Set Γ)⁻¹ = S := by
  ext x
  simp only [Set.mem_inv, Finset.mem_coe]
  constructor
  · intro hx
    have h := hinv x⁻¹ hx
    rw [inv_inv] at h
    rwa [← h]
  · intro hx
    rwa [← hinv x hx]

private lemma inv_mem_of_symm {Γ : Type*} [Group Γ] {S : Finset Γ}
    (hsymm : (S : Set Γ)⁻¹ = S) {a : Γ} (ha : a ∈ S) : a⁻¹ ∈ S := by
  have hmem : a ∈ ((S : Set Γ)⁻¹ : Set Γ) := by rwa [hsymm]
  simpa using hmem

end Helpers

/-! ### Lemma 3.3 -/

section Cayley1

/-- **Lemma 3.3**: Let $\mathrm{Cay}(\Gamma, S)$ be an undirected right-action
Cayley graph over $S \subseteq \Gamma \setminus \{1\}$ with $|S| = d$. If $a = a^{-1}$ for every
$a \in S$ and there exists $S_c \subseteq S$ of size $s$ whose elements commute with every element
of $S$, then $\mathrm{Cay}(\Gamma, S)$ is $(d, s)$-edge colorable. -/
theorem cayley1_isDSEdgeColorable {Γ : Type*} [Group Γ]
    (S Sc : Finset Γ) [(SimpleGraph.rightCayley (S : Set Γ)).LocallyFinite]
    {d s : ℕ} (hone : (1 : Γ) ∉ S) (hcard : S.card = d)
    (hinv : ∀ a ∈ S, a = a⁻¹) (hsub : Sc ⊆ S) (hcard_c : Sc.card = s)
    (hcomm : ∀ b ∈ Sc, ∀ a ∈ S, Commute b a) :
    IsDSEdgeColorable (SimpleGraph.rightCayley (S : Set Γ)) d s := by
  classical
  have hsymm : (S : Set Γ)⁻¹ = S := symm_of_forall_eq_inv hinv
  have hreg : (SimpleGraph.rightCayley (S : Set Γ)).IsRegularOfDegree d := by
    simpa [hcard] using rightCayley_isRegularOfDegree S hone hsymm
  have hs_le : s ≤ d := by
    rw [← hcard_c, ← hcard]
    exact Finset.card_le_card hsub
  have hf_mem : ∀ u v, (SimpleGraph.rightCayley (S : Set Γ)).Adj u v → v * u⁻¹ ∈ S := by
    intro u v huv
    rw [SimpleGraph.rightCayley_adj_of_symm hsymm] at huv
    exact huv.2
  have hf_symm : ∀ u v, (SimpleGraph.rightCayley (S : Set Γ)).Adj u v → v * u⁻¹ = u * v⁻¹ := by
    intro u v huv
    have heq := hinv (v * u⁻¹) (hf_mem u v huv)
    rwa [mul_inv_rev, inv_inv] at heq
  let φ : (SimpleGraph.rightCayley (S : Set Γ)).EdgeLabeling S :=
    cayleyEdgeColor S (fun u v ↦ v * u⁻¹) hf_symm hf_mem
  have hget : ∀ {u v : Γ} (huv : (SimpleGraph.rightCayley (S : Set Γ)).Adj u v),
      (φ.get u v huv : Γ) = v * u⁻¹ := fun huv ↦ cayleyEdgeColor_get S _ hf_symm hf_mem huv
  have hprop : (SimpleGraph.rightCayley (S : Set Γ)).IsProperEdgeColoring φ := by
    rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ hcol
    have hval : (φ.get v w₁ h₁ : Γ) = (φ.get v w₂ h₂ : Γ) :=
      congrArg Subtype.val (by simpa [EdgeLabeling.get_eq] using hcol)
    rw [hget h₁, hget h₂] at hval
    exact mul_right_cancel hval
  refine isDSEdgeColorable_of_finset_coloring _ S hcard hs_le hreg φ hprop ?_
  intro e
  obtain ⟨e_val, he⟩ := e
  induction e_val using Sym2.ind with
  | _ u v =>
    have huv : (SimpleGraph.rightCayley (S : Set Γ)).Adj u v := he
    let a : Γ := v * u⁻¹
    have ha_mem : a ∈ S := hf_mem u v huv
    have hva : v = a * u := (inv_mul_cancel_right v u).symm
    have ha_ne1 : a ≠ 1 := fun h ↦ hone (h ▸ ha_mem)
    have ha_inv : a = a⁻¹ := hinv a ha_mem
    let T := Sc.erase a
    have hT_card : s - 1 ≤ T.card := by
      have hle : Sc.card - 1 ≤ (Sc.erase a).card := Finset.pred_card_le_card_erase
      simpa [T, hcard_c] using hle
    have mkCycle : ∀ (b : Γ) (hbT : b ∈ T),
        let C : Set (Sym2 Γ) := {s(u, v), s(v, b * v), s(b * v, b * u), s(b * u, u)}
        C ∈ twoColoredFourCyclesContaining (SimpleGraph.rightCayley (S : Set Γ)) φ
            ⟨s(u, v), he⟩ ∧
          cycleColors φ C = {φ.get u v huv, ⟨b, hsub (Finset.mem_of_mem_erase hbT)⟩} := by
      intro b hbT
      have hb_ne_a : b ≠ a := (Finset.mem_erase.mp hbT).1
      have hbSc : b ∈ Sc := (Finset.mem_erase.mp hbT).2
      have hbS : b ∈ S := hsub hbSc
      have hb_ne1 : b ≠ 1 := fun h ↦ hone (h ▸ hbS)
      have hba : b * a = a * b := (hcomm b hbSc a ha_mem).eq
      let z : Γ := b * v
      let t : Γ := b * u
      have huz : u ≠ z := by
        intro heq
        have hba1 : b * a = 1 := by
          have : (b * a) * u = 1 * u := by
            calc
              (b * a) * u = b * (a * u) := mul_assoc b a u
              _ = z := by rw [← hva]
              _ = u := heq.symm
              _ = 1 * u := (one_mul u).symm
          exact mul_right_cancel this
        exact hb_ne_a ((eq_inv_of_mul_eq_one_left hba1).trans ha_inv.symm)
      have hut : u ≠ t := fun heq ↦ hb_ne1
        (mul_right_cancel ((one_mul u).trans heq)).symm
      have hvz_ne : v ≠ z := fun heq ↦ hb_ne1
        (mul_right_cancel ((one_mul v).trans heq)).symm
      have hvt : v ≠ t := fun heq ↦ hb_ne_a (mul_right_cancel (hva.symm.trans heq)).symm
      have hzt_eq : z = a * t := by
        calc
          z = b * (a * u) := by rw [← hva]
          _ = (b * a) * u := (mul_assoc b a u).symm
          _ = (a * b) * u := by rw [hba]
          _ = a * (b * u) := mul_assoc a b u
      have hzt_ne : z ≠ t := fun heq ↦ ha_ne1
        (mul_right_cancel (hzt_eq.symm.trans (heq.trans (one_mul t).symm)))
      have hvz : (SimpleGraph.rightCayley (S : Set Γ)).Adj v z := by
        rw [SimpleGraph.rightCayley_adj_of_symm hsymm]
        exact ⟨hvz_ne, by simpa [z] using hbS⟩
      have hzt : (SimpleGraph.rightCayley (S : Set Γ)).Adj z t := by
        rw [SimpleGraph.rightCayley_adj_of_symm hsymm]
        refine ⟨hzt_ne, ?_⟩
        have htz_inv : t * z⁻¹ = a := by
          rw [hzt_eq, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul, ← ha_inv]
        rw [htz_inv]
        exact ha_mem
      have htu : (SimpleGraph.rightCayley (S : Set Γ)).Adj t u := by
        rw [SimpleGraph.rightCayley_adj_of_symm hsymm]
        refine ⟨hut.symm, ?_⟩
        have hut_inv : u * t⁻¹ = b := by
          dsimp [t]
          rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul, ← hinv b hbS]
        rw [hut_inv]
        exact hbS
      have hc1 : φ.get u v huv = φ.get z t hzt := by
        apply Subtype.ext
        rw [hget huv, hget hzt, hzt_eq, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
        exact ha_inv
      have hc2 : φ.get v z hvz = φ.get t u htu := by
        apply Subtype.ext
        rw [hget hvz, hget htu]
        dsimp [z, t]
        rw [mul_inv_cancel_right, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
        exact hinv b hbS
      have hcol_vz : φ.get v z hvz = ⟨b, hbS⟩ := by
        apply Subtype.ext
        rw [hget hvz]
        simp [z]
      have hne_col : φ.get u v huv ≠ φ.get v z hvz := by
        intro h
        have hval : (φ.get u v huv : Γ) = (φ.get v z hvz : Γ) := congrArg Subtype.val h
        rw [hget huv, hget hvz] at hval
        simp only [z, mul_inv_cancel_right] at hval
        exact hb_ne_a hval.symm
      have hC4 : IsTwoColoredFourCycle (SimpleGraph.rightCayley (S : Set Γ)) φ
          {s(u, v), s(v, z), s(z, t), s(t, u)} := by
        rw [isTwoColoredFourCycle_iff]
        exact ⟨u, v, z, t, huv.ne, huz, hut, hvz_ne, hvt, hzt_ne,
          huv, hvz, hzt, htu, rfl, hc1, hc2, hne_col⟩
      refine ⟨mem_twoColoredFourCyclesContaining_iff.mpr ⟨hC4, by simp⟩, ?_⟩
      rw [IsTwoColoredFourCycle.cycleColors_eq_pair hc1 hc2, hcol_vz]
    let fCyc : T → twoColoredFourCyclesContaining (SimpleGraph.rightCayley (S : Set Γ)) φ
        ⟨s(u, v), he⟩ :=
      fun ⟨b, hb⟩ ↦ ⟨_, (mkCycle b hb).1⟩
    have hfCyc_inj : Function.Injective fCyc := by
      rintro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ heq
      have hSet : ({s(u, v), s(v, b₁ * v), s(b₁ * v, b₁ * u), s(b₁ * u, u)} : Set (Sym2 Γ)) =
          {s(u, v), s(v, b₂ * v), s(b₂ * v, b₂ * u), s(b₂ * u, u)} :=
        congrArg Subtype.val heq
      have hColEq := congrArg (cycleColors φ) hSet
      rw [(mkCycle b₁ hb₁).2, (mkCycle b₂ hb₂).2] at hColEq
      have hb₁_mem : (⟨b₁, hsub (Finset.mem_of_mem_erase hb₁)⟩ : S) ∈
          ({φ.get u v huv, ⟨b₂, hsub (Finset.mem_of_mem_erase hb₂)⟩} : Set S) := by
        rw [← hColEq]
        simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff] at hb₁_mem
      rcases hb₁_mem with h | h
      · exfalso
        have : b₁ = a := by simpa [hget huv, a] using h
        exact (Finset.mem_erase.mp hb₁).1 this
      · exact Subtype.ext h
    have _ : Finite (twoColoredFourCyclesContaining (SimpleGraph.rightCayley (S : Set Γ)) φ
        ⟨s(u, v), he⟩) :=
      (finite_twoColoredFourCyclesContaining hprop ⟨s(u, v), he⟩).to_subtype
    have hcard_le : Nat.card T ≤ Nat.card
        (twoColoredFourCyclesContaining (SimpleGraph.rightCayley (S : Set Γ)) φ
          ⟨s(u, v), he⟩) :=
      Nat.card_le_card_of_injective fCyc hfCyc_inj
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_coe_set_eq] at hcard_le
    omega

end Cayley1

/-! ### Lemma 3.4: sharp `(d, d - 1)` and order-`≤ 4` `(d, d)` repairs -/

section Cayley2

private lemma pow_mod_eq_pow {Γ : Type*} [Group Γ] {a : Γ} {m : ℕ} (hm : a ^ m = 1) (n : ℕ) :
    a ^ (n % m) = a ^ n := by
  have hdiv : m * (n / m) + n % m = n := Nat.div_add_mod n m
  calc
    a ^ (n % m) = 1 * a ^ (n % m) := (one_mul _).symm
    _ = (a ^ m) ^ (n / m) * a ^ (n % m) := by rw [hm, one_pow]
    _ = a ^ (m * (n / m)) * a ^ (n % m) := by rw [pow_mul]
    _ = a ^ (m * (n / m) + n % m) := (pow_add a _ _).symm
    _ = a ^ n := by rw [hdiv]

private lemma even_mod_iff {m n : ℕ} (hm : Even m) : Even (n % m) ↔ Even n := by
  rcases hm with ⟨k, rfl⟩
  have hdiv : (k + k) * (n / (k + k)) + n % (k + k) = n := Nat.div_add_mod n (k + k)
  have hev : Even ((k + k) * (n / (k + k))) := by
    refine ⟨k * (n / (k + k)), ?_⟩
    ring
  calc
    Even (n % (k + k)) ↔ Even ((k + k) * (n / (k + k)) + n % (k + k)) := by
      simp [Nat.even_add, hev]
    _ ↔ Even n := by rw [hdiv]

private lemma index_eq_of_mem_pair {Γ : Type*} [Group Γ] {k : ℕ} {s : Fin k → Γ}
    (hs_inj : Function.Injective s) (hs_no_inv : ∀ i j, i ≠ j → s i ≠ (s j)⁻¹)
    {a : Γ} {i j : Fin k} (hi : a = s i ∨ a = (s i)⁻¹) (hj : a = s j ∨ a = (s j)⁻¹) :
    i = j := by
  by_contra hne
  rcases hi with rfl | rfl <;> rcases hj with h | h
  · exact hne (hs_inj h)
  · exact hs_no_inv i j hne h
  · exact hs_no_inv j i (Ne.symm hne) h.symm
  · exact hne (hs_inj (inv_injective h))

private lemma cayley2_coord_setup {Γ : Type*} [CommGroup Γ] {k : ℕ} {s : Fin k → Γ}
    {d_vec : Fin k → ℕ} (hord : ∀ i, Even (d_vec i) ∧ 0 < d_vec i ∧ (s i) ^ (d_vec i) = 1)
    (huniq : ∀ g : Γ, ∃! x : (i : Fin k) → Fin (d_vec i), (∏ i, (s i) ^ (x i : ℕ)) = g) :
    ∃ coord : Γ → (i : Fin k) → Fin (d_vec i),
      (∀ g, (∏ i, (s i) ^ (coord g i : ℕ)) = g) ∧
      (∀ g i j, j ≠ i → coord (g * s i) j = coord g j) ∧
      (∀ g i, Even (coord (g * s i) i : ℕ) ↔ ¬ Even (coord g i : ℕ)) := by
  classical
  let coord : Γ → (i : Fin k) → Fin (d_vec i) := fun g ↦ Classical.choose (huniq g).exists
  have hprod : ∀ g, (∏ i, (s i) ^ (coord g i : ℕ)) = g :=
    fun g ↦ Classical.choose_spec (huniq g).exists
  have hmul : ∀ g i, coord (g * s i) =
      Function.update (coord g) i ⟨((coord g i : ℕ) + 1) % d_vec i,
        Nat.mod_lt _ (hord i).2.1⟩ := by
    intro g i
    let x' : (j : Fin k) → Fin (d_vec j) :=
      Function.update (coord g) i ⟨((coord g i : ℕ) + 1) % d_vec i, Nat.mod_lt _ (hord i).2.1⟩
    apply (huniq (g * s i)).unique (hprod (g * s i))
    have hpow : (s i) ^ (x' i : ℕ) = (s i) ^ (coord g i : ℕ) * s i := by
      simp only [x', Function.update_self]
      rw [pow_mod_eq_pow (hord i).2.2, pow_succ]
    calc
      ∏ j, (s j) ^ (x' j : ℕ)
          = (s i) ^ (x' i : ℕ) * ∏ j ∈ Finset.univ.erase i, (s j) ^ (x' j : ℕ) := by
            rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (s j) ^ (x' j : ℕ))
              (Finset.mem_univ i)]
      _ = ((s i) ^ (coord g i : ℕ) * s i) *
            ∏ j ∈ Finset.univ.erase i, (s j) ^ (coord g j : ℕ) := by
            rw [hpow]
            congr 1
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            have hne : j ≠ i := (Finset.mem_erase.mp hj).1
            simp [x', Function.update_of_ne hne]
      _ = ((s i) ^ (coord g i : ℕ) *
            ∏ j ∈ Finset.univ.erase i, (s j) ^ (coord g j : ℕ)) * s i := by
            rw [mul_assoc, mul_comm (s i), ← mul_assoc]
      _ = (∏ j, (s j) ^ (coord g j : ℕ)) * s i := by
            rw [Finset.mul_prod_erase Finset.univ (fun j ↦ (s j) ^ (coord g j : ℕ))
              (Finset.mem_univ i)]
      _ = g * s i := by rw [hprod g]
  refine ⟨coord, hprod, ?_, ?_⟩
  · intro g i j hne
    rw [hmul g i]
    simp [Function.update_of_ne hne]
  · intro g i
    rw [hmul g i]
    simp only [Function.update_self]
    rw [even_mod_iff (hord i).1, Nat.even_add_one]

private structure Cayley2ColorData {Γ : Type*} [CommGroup Γ] (S : Finset Γ) {k : ℕ}
    (s : Fin k → Γ) (d_vec : Fin k → ℕ) where
  φ : (SimpleGraph.rightCayley (S : Set Γ)).EdgeLabeling S
  coord : Γ → (i : Fin k) → Fin (d_vec i)
  genIdx : ∀ {a : Γ}, a ∈ S → Fin k
  prop : (SimpleGraph.rightCayley (S : Set Γ)).IsProperEdgeColoring φ
  coord_ne : ∀ g i j, j ≠ i → coord (g * s i) j = coord g j
  even_mul : ∀ g i, Even (coord (g * s i) i : ℕ) ↔ ¬ Even (coord g i : ℕ)
  genIdx_spec : ∀ {a : Γ} (ha : a ∈ S), a = s (genIdx ha) ∨ a = (s (genIdx ha))⁻¹
  get_mul : ∀ u i (huv : (SimpleGraph.rightCayley (S : Set Γ)).Adj u (u * s i)),
    (φ.get u (u * s i) huv : Γ) = if Even (coord u i : ℕ) then s i else (s i)⁻¹
  get_mul_inv : ∀ u i (huv : (SimpleGraph.rightCayley (S : Set Γ)).Adj u (u * (s i)⁻¹)),
    (φ.get u (u * (s i)⁻¹) huv : Γ) = if Even (coord u i : ℕ) then (s i)⁻¹ else s i
  get_pair : ∀ {u v : Γ} (huv : (SimpleGraph.rightCayley (S : Set Γ)).Adj u v)
    (i : Fin k), (v * u⁻¹ = s i ∨ v * u⁻¹ = (s i)⁻¹) →
    (φ.get u v huv : Γ) = s i ∨ (φ.get u v huv : Γ) = (s i)⁻¹

private lemma cayley2_coloring_exists {Γ : Type*} [CommGroup Γ]
    (S : Finset Γ) {k : ℕ} (s : Fin k → Γ) (d_vec : Fin k → ℕ)
    (hsymm : (S : Set Γ)⁻¹ = S)
    (hs_mem : ∀ i, s i ∈ S) (hs_inj : Function.Injective s)
    (hs_no_inv : ∀ i j, i ≠ j → s i ≠ (s j)⁻¹)
    (hS_eq : (S : Set Γ) = Set.range s ∪ Set.range (fun i ↦ (s i)⁻¹))
    (hord : ∀ i, Even (d_vec i) ∧ 0 < d_vec i ∧ (s i) ^ (d_vec i) = 1)
    (huniq : ∀ g : Γ, ∃! x : (i : Fin k) → Fin (d_vec i), (∏ i, (s i) ^ (x i : ℕ)) = g) :
    Nonempty (Cayley2ColorData S s d_vec) := by
  classical
  obtain ⟨coord, _, hcoord_ne, heven_mul⟩ := cayley2_coord_setup hord huniq
  have hmem_pair : ∀ {a : Γ}, a ∈ S → ∃ i : Fin k, a = s i ∨ a = (s i)⁻¹ := by
    intro a ha
    have ha' : a ∈ (Set.range s ∪ Set.range (fun i ↦ (s i)⁻¹) : Set Γ) := by
      rw [← hS_eq]
      exact ha
    rcases ha' with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact ⟨i, Or.inl hi.symm⟩
    · exact ⟨i, Or.inr hi.symm⟩
  let genIdx : ∀ {a : Γ}, a ∈ S → Fin k := fun ha ↦ Classical.choose (hmem_pair ha)
  have hgenIdx_spec : ∀ {a : Γ} (ha : a ∈ S), a = s (genIdx ha) ∨ a = (s (genIdx ha))⁻¹ :=
    fun ha ↦ Classical.choose_spec (hmem_pair ha)
  have hgenIdx_eq : ∀ {a : Γ} (ha : a ∈ S) (i : Fin k),
      (a = s i ∨ a = (s i)⁻¹) → genIdx ha = i :=
    fun ha i hi ↦ index_eq_of_mem_pair hs_inj hs_no_inv (hgenIdx_spec ha) hi
  have hadj_mem : ∀ u v, (SimpleGraph.rightCayley (S : Set Γ)).Adj u v → v * u⁻¹ ∈ S := by
    intro u v huv
    rw [SimpleGraph.rightCayley_adj_of_symm hsymm] at huv
    exact huv.2
  let colFun : Γ → Γ → Γ := fun u v ↦
    if h : (SimpleGraph.rightCayley (S : Set Γ)).Adj u v then
      let i := genIdx (hadj_mem u v h)
      if v = u * s i then
        if Even (coord u i : ℕ) then s i else (s i)⁻¹
      else
        if Even (coord v i : ℕ) then s i else (s i)⁻¹
    else 1
  have hcol_eq : ∀ {u v : Γ} (huv : (SimpleGraph.rightCayley (S : Set Γ)).Adj u v)
      {i : Fin k} (hi : v * u⁻¹ = s i ∨ v * u⁻¹ = (s i)⁻¹),
      colFun u v =
        if v = u * s i then (if Even (coord u i : ℕ) then s i else (s i)⁻¹)
        else (if Even (coord v i : ℕ) then s i else (s i)⁻¹) := by
    intro u v huv i hi
    simp only [colFun, huv, ↓reduceDIte]
    rw [hgenIdx_eq (hadj_mem u v huv) i hi]
  have hcol_symm : ∀ u v, (SimpleGraph.rightCayley (S : Set Γ)).Adj u v →
      colFun u v = colFun v u := by
    intro u v huv
    have hvu : (SimpleGraph.rightCayley (S : Set Γ)).Adj v u := huv.symm
    have ha_u : v * u⁻¹ ∈ S := hadj_mem u v huv
    let i := genIdx ha_u
    have hpair : v * u⁻¹ = s i ∨ v * u⁻¹ = (s i)⁻¹ := hgenIdx_spec ha_u
    have hvu_pair : u * v⁻¹ = s i ∨ u * v⁻¹ = (s i)⁻¹ := by
      rcases hpair with h | h
      · right; rw [← h, mul_inv_rev, inv_inv]
      · left; rw [← inv_inv (s i), ← h, mul_inv_rev, inv_inv]
    rw [hcol_eq huv hpair, hcol_eq hvu hvu_pair]
    by_cases hinv_si : s i = (s i)⁻¹
    · simp only [← hinv_si, ite_self]
    · by_cases h1 : v = u * s i
      · have h2 : u ≠ v * s i := by
          intro h2
          apply hinv_si
          have hsq : v * (s i * s i) = v := by
            calc
              v * (s i * s i) = (v * s i) * s i := (mul_assoc v (s i) (s i)).symm
              _ = u * s i := by rw [← h2]
              _ = v := h1.symm
          have hsq1 : s i * s i = 1 := mul_left_cancel (hsq.trans (mul_one v).symm)
          exact eq_inv_of_mul_eq_one_left hsq1
        rw [h1] at h2 ⊢
        simp [h2]
      · have h2 : u = v * s i := by
          rcases hpair with h | h
          · exfalso
            apply h1
            calc
              v = (v * u⁻¹) * u := (inv_mul_cancel_right v u).symm
              _ = s i * u := by rw [h]
              _ = u * s i := mul_comm (s i) u
          · calc
              u = (u * v⁻¹) * v := (inv_mul_cancel_right u v).symm
              _ = (v * u⁻¹)⁻¹ * v := by rw [mul_inv_rev, inv_inv]
              _ = s i * v := by rw [h, inv_inv]
              _ = v * s i := mul_comm (s i) v
        rw [h2] at h1 ⊢
        simp [h1]
  have hcol_mem : ∀ u v, (SimpleGraph.rightCayley (S : Set Γ)).Adj u v → colFun u v ∈ S := by
    intro u v huv
    rw [hcol_eq huv (hgenIdx_spec (hadj_mem u v huv))]
    split_ifs <;> first | exact hs_mem _ | exact inv_mem_of_symm hsymm (hs_mem _)
  let φ : (SimpleGraph.rightCayley (S : Set Γ)).EdgeLabeling S :=
    cayleyEdgeColor S colFun hcol_symm hcol_mem
  have hget : ∀ {u v : Γ} (huv : (SimpleGraph.rightCayley (S : Set Γ)).Adj u v),
      (φ.get u v huv : Γ) = colFun u v :=
    fun huv ↦ cayleyEdgeColor_get S colFun hcol_symm hcol_mem huv
  have hget_mul : ∀ u i (huv : (SimpleGraph.rightCayley (S : Set Γ)).Adj u (u * s i)),
      (φ.get u (u * s i) huv : Γ) = if Even (coord u i : ℕ) then s i else (s i)⁻¹ := by
    intro u i huv
    have hval : (u * s i) * u⁻¹ = s i := by rw [mul_comm u (s i), mul_inv_cancel_right]
    rw [hget huv, hcol_eq huv (Or.inl hval)]
    simp only [↓reduceIte]
  have hget_mul_inv : ∀ u i (huv : (SimpleGraph.rightCayley (S : Set Γ)).Adj u (u * (s i)⁻¹)),
      (φ.get u (u * (s i)⁻¹) huv : Γ) = if Even (coord u i : ℕ) then (s i)⁻¹ else s i := by
    intro u i huv
    have hval : (u * (s i)⁻¹) * u⁻¹ = (s i)⁻¹ := by
      rw [mul_comm u (s i)⁻¹, mul_inv_cancel_right]
    rw [hget huv, hcol_eq huv (Or.inr hval)]
    by_cases hinv_si : s i = (s i)⁻¹
    · simp only [← hinv_si, ite_self]
    · have hne : u * (s i)⁻¹ ≠ u * s i := fun heq ↦ hinv_si (mul_left_cancel heq).symm
      simp only [hne, ↓reduceIte]
      have hu_eq : (u * (s i)⁻¹) * s i = u := by rw [mul_assoc, inv_mul_cancel, mul_one]
      have hev_iff : Even (coord (u * (s i)⁻¹) i : ℕ) ↔ ¬ Even (coord u i : ℕ) := by
        have h := heven_mul (u * (s i)⁻¹) i
        rw [hu_eq] at h
        exact iff_not_comm.mp h
      by_cases hEv : Even (coord u i : ℕ) <;> simp [hEv, hev_iff]
  have hget_pair : ∀ {u v : Γ} (huv : (SimpleGraph.rightCayley (S : Set Γ)).Adj u v)
      (i : Fin k), (v * u⁻¹ = s i ∨ v * u⁻¹ = (s i)⁻¹) →
      (φ.get u v huv : Γ) = s i ∨ (φ.get u v huv : Γ) = (s i)⁻¹ := by
    intro u v huv i hi
    rw [hget huv, hcol_eq huv hi]
    split_ifs <;> tauto
  have hprop : (SimpleGraph.rightCayley (S : Set Γ)).IsProperEdgeColoring φ := by
    rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj]
    intro v w₁ w₂ h₁ h₂ hcol
    have hval : (φ.get v w₁ h₁ : Γ) = (φ.get v w₂ h₂ : Γ) :=
      congrArg Subtype.val (by simpa [EdgeLabeling.get_eq] using hcol)
    let i₁ := genIdx (hadj_mem v w₁ h₁)
    let i₂ := genIdx (hadj_mem v w₂ h₂)
    have hp₁ := hget_pair h₁ i₁ (hgenIdx_spec (hadj_mem v w₁ h₁))
    have hp₂ := hget_pair h₂ i₂ (hgenIdx_spec (hadj_mem v w₂ h₂))
    rw [hval] at hp₁
    have hi_eq : i₁ = i₂ := index_eq_of_mem_pair hs_inj hs_no_inv hp₁ hp₂
    let i := i₁
    have hw₁ : w₁ = v * s i ∨ w₁ = v * (s i)⁻¹ := by
      rcases hgenIdx_spec (hadj_mem v w₁ h₁) with h | h
      · left
        calc
          w₁ = (w₁ * v⁻¹) * v := (inv_mul_cancel_right w₁ v).symm
          _ = s i * v := by rw [h]
          _ = v * s i := mul_comm (s i) v
      · right
        calc
          w₁ = (w₁ * v⁻¹) * v := (inv_mul_cancel_right w₁ v).symm
          _ = (s i)⁻¹ * v := by rw [h]
          _ = v * (s i)⁻¹ := mul_comm (s i)⁻¹ v
    have hw₂ : w₂ = v * s i ∨ w₂ = v * (s i)⁻¹ := by
      rcases hgenIdx_spec (hadj_mem v w₂ h₂) with h | h
      · left
        calc
          w₂ = (w₂ * v⁻¹) * v := (inv_mul_cancel_right w₂ v).symm
          _ = s i₂ * v := by rw [h]
          _ = v * s i := by rw [← hi_eq, mul_comm (s i) v]
      · right
        calc
          w₂ = (w₂ * v⁻¹) * v := (inv_mul_cancel_right w₂ v).symm
          _ = (s i₂)⁻¹ * v := by rw [h]
          _ = v * (s i)⁻¹ := by rw [← hi_eq, mul_comm (s i)⁻¹ v]
    rcases hw₁ with hw₁_eq | hw₁_eq <;> rcases hw₂ with hw₂_eq | hw₂_eq
    · exact hw₁_eq.trans hw₂_eq.symm
    · have h₁' : (SimpleGraph.rightCayley (S : Set Γ)).Adj v (v * s i) := hw₁_eq ▸ h₁
      have h₂' : (SimpleGraph.rightCayley (S : Set Γ)).Adj v (v * (s i)⁻¹) := hw₂_eq ▸ h₂
      have h1g : (φ.get v w₁ h₁ : Γ) = (φ.get v (v * s i) h₁' : Γ) :=
        congrArg Subtype.val (cayleyEdge_get_eq_of_eq φ h₁ hw₁_eq h₁')
      have h2g : (φ.get v w₂ h₂ : Γ) = (φ.get v (v * (s i)⁻¹) h₂' : Γ) :=
        congrArg Subtype.val (cayleyEdge_get_eq_of_eq φ h₂ hw₂_eq h₂')
      rw [h1g, h2g, hget_mul v i h₁', hget_mul_inv v i h₂'] at hval
      rw [hw₁_eq, hw₂_eq]
      by_cases hEv : Even (coord v i : ℕ)
      · simp only [hEv, ↓reduceIte] at hval; exact congrArg (v * ·) hval
      · simp only [hEv, ↓reduceIte] at hval; exact congrArg (v * ·) hval.symm
    · have h₁' : (SimpleGraph.rightCayley (S : Set Γ)).Adj v (v * (s i)⁻¹) := hw₁_eq ▸ h₁
      have h₂' : (SimpleGraph.rightCayley (S : Set Γ)).Adj v (v * s i) := hw₂_eq ▸ h₂
      have h1g : (φ.get v w₁ h₁ : Γ) = (φ.get v (v * (s i)⁻¹) h₁' : Γ) :=
        congrArg Subtype.val (cayleyEdge_get_eq_of_eq φ h₁ hw₁_eq h₁')
      have h2g : (φ.get v w₂ h₂ : Γ) = (φ.get v (v * s i) h₂' : Γ) :=
        congrArg Subtype.val (cayleyEdge_get_eq_of_eq φ h₂ hw₂_eq h₂')
      rw [h1g, h2g, hget_mul_inv v i h₁', hget_mul v i h₂'] at hval
      rw [hw₁_eq, hw₂_eq]
      by_cases hEv : Even (coord v i : ℕ)
      · simp only [hEv, ↓reduceIte] at hval; exact congrArg (v * ·) hval
      · simp only [hEv, ↓reduceIte] at hval; exact congrArg (v * ·) hval.symm
    · exact hw₁_eq.trans hw₂_eq.symm
  exact ⟨⟨φ, coord, @genIdx, hprop, hcoord_ne, heven_mul, @hgenIdx_spec, hget_mul, hget_mul_inv,
    @hget_pair⟩⟩

private lemma cayley2_root_step {Γ : Type*} [CommGroup Γ] {S : Finset Γ} {k : ℕ}
    {s : Fin k → Γ} {d_vec : Fin k → ℕ} (D : Cayley2ColorData S s d_vec)
    (hsymm : (S : Set Γ)⁻¹ = S) {u v : Γ} (huv : (SimpleGraph.rightCayley (S : Set Γ)).Adj u v) :
    let i := D.genIdx ((SimpleGraph.rightCayley_adj_of_symm hsymm).mp huv).2
    ∃ u₀ v₀ : Γ, s(u, v) = s(u₀, v₀) ∧
      (SimpleGraph.rightCayley (S : Set Γ)).Adj u₀ v₀ ∧ v₀ = u₀ * s i := by
  have ha_mem : v * u⁻¹ ∈ S := ((SimpleGraph.rightCayley_adj_of_symm hsymm).mp huv).2
  let i := D.genIdx ha_mem
  rcases D.genIdx_spec ha_mem with h | h
  · refine ⟨u, v, rfl, huv, ?_⟩
    calc
      v = (v * u⁻¹) * u := (inv_mul_cancel_right v u).symm
      _ = s i * u := by rw [h]
      _ = u * s i := mul_comm (s i) u
  · refine ⟨v, u, Sym2.eq_swap, huv.symm, ?_⟩
    calc
      u = (u * v⁻¹) * v := (inv_mul_cancel_right u v).symm
      _ = (v * u⁻¹)⁻¹ * v := by rw [mul_inv_rev, inv_inv]
      _ = s i * v := by rw [h, inv_inv]
      _ = v * s i := mul_comm (s i) v

private lemma cayley2_mk_cycle {Γ : Type*} [CommGroup Γ] {S : Finset Γ} {k : ℕ}
    {s : Fin k → Γ} {d_vec : Fin k → ℕ} (D : Cayley2ColorData S s d_vec)
    (hone : (1 : Γ) ∉ S) (hsymm : (S : Set Γ)⁻¹ = S)
    (hs_mem : ∀ i, s i ∈ S) (hs_inj : Function.Injective s)
    (hs_no_inv : ∀ i j, i ≠ j → s i ≠ (s j)⁻¹)
    {u v u₀ v₀ : Γ} (he : s(u, v) ∈ (SimpleGraph.rightCayley (S : Set Γ)).edgeSet)
    (hswap_eq : s(u, v) = s(u₀, v₀))
    (huv₀ : (SimpleGraph.rightCayley (S : Set Γ)).Adj u₀ v₀)
    {i : Fin k} (hv₀_eq : v₀ = u₀ * s i)
    {c : Γ} (hcS : c ∈ S) (hc_ne_s : c ≠ s i) (hc_ne_inv : c ≠ (s i)⁻¹) :
    let z := v₀ * c
    let t := u₀ * c
    ∃ (_hvz : (SimpleGraph.rightCayley (S : Set Γ)).Adj v₀ z)
      (_hzt : (SimpleGraph.rightCayley (S : Set Γ)).Adj z t)
      (htu : (SimpleGraph.rightCayley (S : Set Γ)).Adj t u₀),
      ({s(u₀, v₀), s(v₀, z), s(z, t), s(t, u₀)} : Set (Sym2 Γ)) ∈
        twoColoredFourCyclesContaining (SimpleGraph.rightCayley (S : Set Γ)) D.φ
          ⟨s(u, v), he⟩ ∧
      cycleColors D.φ {s(u₀, v₀), s(v₀, z), s(z, t), s(t, u₀)} =
        {D.φ.get u₀ v₀ huv₀, D.φ.get u₀ t htu.symm} ∧
      (D.φ.get u₀ t htu.symm : Γ) ≠ s i ∧
      (D.φ.get u₀ t htu.symm : Γ) ≠ (s i)⁻¹ := by
  have hc_ne1 : c ≠ 1 := fun h ↦ hone (h ▸ hcS)
  have hsi_ne1 : s i ≠ 1 := fun h ↦ hone (h ▸ hs_mem i)
  let j := D.genIdx hcS
  have hj_ne_i : j ≠ i := by
    intro heq
    rcases D.genIdx_spec hcS with h | h
    · exact hc_ne_s (h.trans (congrArg s heq))
    · exact hc_ne_inv (h.trans (congrArg (fun x ↦ (s x)⁻¹) heq))
  let z := v₀ * c
  let t := u₀ * c
  have huz : u₀ ≠ z := by
    intro heq
    have h1 : s i * c = 1 := by
      have : u₀ * (s i * c) = u₀ * 1 := by
        calc
          u₀ * (s i * c) = (u₀ * s i) * c := (mul_assoc u₀ (s i) c).symm
          _ = z := by rw [← hv₀_eq]
          _ = u₀ := heq.symm
          _ = u₀ * 1 := (mul_one u₀).symm
      exact mul_left_cancel this
    exact hc_ne_inv (eq_inv_of_mul_eq_one_right h1)
  have hut : u₀ ≠ t := fun heq ↦ hc_ne1 (mul_left_cancel ((mul_one u₀).trans heq)).symm
  have hvz_ne : v₀ ≠ z := fun heq ↦ hc_ne1 (mul_left_cancel ((mul_one v₀).trans heq)).symm
  have hvt : v₀ ≠ t := fun heq ↦ hc_ne_s (mul_left_cancel (hv₀_eq.symm.trans heq)).symm
  have hz_eq : z = t * s i := by
    dsimp only [z, t]
    rw [hv₀_eq, mul_assoc, mul_comm (s i) c, ← mul_assoc]
  have hzt_ne : z ≠ t := fun heq ↦ hsi_ne1
    (mul_left_cancel (hz_eq.symm.trans (heq.trans (mul_one t).symm)))
  have hvz : (SimpleGraph.rightCayley (S : Set Γ)).Adj v₀ z := by
    rw [SimpleGraph.rightCayley_adj_of_symm hsymm]
    exact ⟨hvz_ne, by simpa [z, mul_comm v₀ c, mul_inv_cancel_right] using hcS⟩
  have hzt : (SimpleGraph.rightCayley (S : Set Γ)).Adj z t := by
    rw [SimpleGraph.rightCayley_adj_of_symm hsymm]
    refine ⟨hzt_ne, ?_⟩
    have ht_inv : t * z⁻¹ = (s i)⁻¹ := by
      rw [hz_eq, mul_comm t (s i), mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
    rw [ht_inv]
    exact inv_mem_of_symm hsymm (hs_mem i)
  have htu : (SimpleGraph.rightCayley (S : Set Γ)).Adj t u₀ := by
    rw [SimpleGraph.rightCayley_adj_of_symm hsymm]
    refine ⟨hut.symm, ?_⟩
    have hu_inv : u₀ * t⁻¹ = c⁻¹ := by
      dsimp [t]
      rw [mul_comm u₀ c, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
    rw [hu_inv]
    exact inv_mem_of_symm hsymm hcS
  have hcoord_ti : D.coord t i = D.coord u₀ i := by
    rcases D.genIdx_spec hcS with hc_eq | hc_eq
    · change D.coord (u₀ * c) i = D.coord u₀ i
      rw [hc_eq]
      exact D.coord_ne u₀ j i hj_ne_i.symm
    · have hu_eq : u₀ = t * s j := by
        dsimp [t]
        rw [hc_eq, mul_assoc, inv_mul_cancel, mul_one]
      have h := D.coord_ne t j i hj_ne_i.symm
      rw [← hu_eq] at h
      exact h.symm
  have hcoord_vj : D.coord v₀ j = D.coord u₀ j := by
    rw [hv₀_eq]
    exact D.coord_ne u₀ i j hj_ne_i
  have hc1 : D.φ.get u₀ v₀ huv₀ = D.φ.get z t hzt := by
    rw [← EdgeLabeling.get_comm z t hzt.symm]
    apply Subtype.ext
    have huv₀' : (SimpleGraph.rightCayley (S : Set Γ)).Adj u₀ (u₀ * s i) := hv₀_eq ▸ huv₀
    have htz' : (SimpleGraph.rightCayley (S : Set Γ)).Adj t (t * s i) := hz_eq ▸ hzt.symm
    rw [cayleyEdge_get_eq_of_eq D.φ huv₀ hv₀_eq huv₀',
      cayleyEdge_get_eq_of_eq D.φ hzt.symm hz_eq htz',
      D.get_mul u₀ i huv₀', D.get_mul t i htz', hcoord_ti]
  have hc2 : D.φ.get v₀ z hvz = D.φ.get t u₀ htu := by
    rw [← EdgeLabeling.get_comm t u₀ htu.symm]
    apply Subtype.ext
    rcases D.genIdx_spec hcS with hc_eq | hc_eq
    · have hvz_eq : z = v₀ * s j := by dsimp only [z]; rw [hc_eq]
      have hut_eq : t = u₀ * s j := by dsimp only [t]; rw [hc_eq]
      have hvz' : (SimpleGraph.rightCayley (S : Set Γ)).Adj v₀ (v₀ * s j) := hvz_eq ▸ hvz
      have hut' : (SimpleGraph.rightCayley (S : Set Γ)).Adj u₀ (u₀ * s j) := hut_eq ▸ htu.symm
      rw [cayleyEdge_get_eq_of_eq D.φ hvz hvz_eq hvz',
        cayleyEdge_get_eq_of_eq D.φ htu.symm hut_eq hut',
        D.get_mul v₀ j hvz', D.get_mul u₀ j hut', hcoord_vj]
    · have hvz_eq : z = v₀ * (s j)⁻¹ := by dsimp only [z]; rw [hc_eq]
      have hut_eq : t = u₀ * (s j)⁻¹ := by dsimp only [t]; rw [hc_eq]
      have hvz' : (SimpleGraph.rightCayley (S : Set Γ)).Adj v₀ (v₀ * (s j)⁻¹) := hvz_eq ▸ hvz
      have hut' : (SimpleGraph.rightCayley (S : Set Γ)).Adj u₀ (u₀ * (s j)⁻¹) := hut_eq ▸ htu.symm
      rw [cayleyEdge_get_eq_of_eq D.φ hvz hvz_eq hvz',
        cayleyEdge_get_eq_of_eq D.φ htu.symm hut_eq hut',
        D.get_mul_inv v₀ j hvz', D.get_mul_inv u₀ j hut', hcoord_vj]
  have hcol_ut_pair : (D.φ.get u₀ t htu.symm : Γ) = s j ∨
      (D.φ.get u₀ t htu.symm : Γ) = (s j)⁻¹ := by
    apply D.get_pair htu.symm j
    have ht_inv : t * u₀⁻¹ = c := by simp [t, mul_comm u₀ c, mul_inv_cancel_right]
    rw [ht_inv]
    exact D.genIdx_spec hcS
  have hcol_ut_ne_s : (D.φ.get u₀ t htu.symm : Γ) ≠ s i := by
    intro heq
    rw [heq] at hcol_ut_pair
    exact hj_ne_i (index_eq_of_mem_pair hs_inj hs_no_inv hcol_ut_pair (Or.inl rfl))
  have hcol_ut_ne_inv : (D.φ.get u₀ t htu.symm : Γ) ≠ (s i)⁻¹ := by
    intro heq
    rw [heq] at hcol_ut_pair
    exact hj_ne_i (index_eq_of_mem_pair hs_inj hs_no_inv hcol_ut_pair (Or.inr rfl))
  have hne_col : D.φ.get u₀ v₀ huv₀ ≠ D.φ.get v₀ z hvz := by
    intro heq
    have heq' : (D.φ.get u₀ v₀ huv₀ : Γ) = (D.φ.get u₀ t htu.symm : Γ) := by
      rw [← EdgeLabeling.get_comm t u₀ htu.symm] at hc2
      exact congrArg Subtype.val (heq.trans hc2)
    have hcol_uv_pair : (D.φ.get u₀ v₀ huv₀ : Γ) = s i ∨
        (D.φ.get u₀ v₀ huv₀ : Γ) = (s i)⁻¹ := by
      apply D.get_pair huv₀ i
      left
      rw [hv₀_eq, mul_comm u₀ (s i), mul_inv_cancel_right]
    rcases hcol_uv_pair with h | h
    · exact hcol_ut_ne_s (heq'.symm.trans h)
    · exact hcol_ut_ne_inv (heq'.symm.trans h)
  have hC4 : IsTwoColoredFourCycle (SimpleGraph.rightCayley (S : Set Γ)) D.φ
      {s(u₀, v₀), s(v₀, z), s(z, t), s(t, u₀)} := by
    rw [isTwoColoredFourCycle_iff]
    exact ⟨u₀, v₀, z, t, huv₀.ne, huz, hut, hvz_ne, hvt, hzt_ne,
      huv₀, hvz, hzt, htu, rfl, hc1, hc2, hne_col⟩
  have hmem_edge : s(u, v) ∈ ({s(u₀, v₀), s(v₀, z), s(z, t), s(t, u₀)} : Set (Sym2 Γ)) := by
    rw [hswap_eq]
    simp
  have hcolors : cycleColors D.φ {s(u₀, v₀), s(v₀, z), s(z, t), s(t, u₀)} =
      {D.φ.get u₀ v₀ huv₀, D.φ.get u₀ t htu.symm} := by
    rw [IsTwoColoredFourCycle.cycleColors_eq_pair hc1 hc2, hc2,
      ← EdgeLabeling.get_comm t u₀ htu.symm]
  exact ⟨hvz, hzt, htu, mem_twoColoredFourCyclesContaining_iff.mpr ⟨hC4, hmem_edge⟩,
    hcolors, hcol_ut_ne_s, hcol_ut_ne_inv⟩

private lemma cayley2_mk_cycle_inj {Γ : Type*} [CommGroup Γ] [DecidableEq Γ] {S : Finset Γ}
    {k : ℕ} {s : Fin k → Γ} {d_vec : Fin k → ℕ} (D : Cayley2ColorData S s d_vec)
    (hone : (1 : Γ) ∉ S) (hsymm : (S : Set Γ)⁻¹ = S)
    (hs_mem : ∀ i, s i ∈ S) (hs_inj : Function.Injective s)
    (hs_no_inv : ∀ i j, i ≠ j → s i ≠ (s j)⁻¹)
    {u v u₀ v₀ : Γ} (he : s(u, v) ∈ (SimpleGraph.rightCayley (S : Set Γ)).edgeSet)
    (hswap_eq : s(u, v) = s(u₀, v₀))
    (huv₀ : (SimpleGraph.rightCayley (S : Set Γ)).Adj u₀ v₀)
    {i : Fin k} (hv₀_eq : v₀ = u₀ * s i) :
    Function.Injective (fun c : (S.erase (s i)).erase (s i)⁻¹ ↦
      (⟨_, (cayley2_mk_cycle D hone hsymm hs_mem hs_inj hs_no_inv he hswap_eq huv₀ hv₀_eq
        (Finset.mem_erase.mp (Finset.mem_erase.mp c.2).2).2
        (Finset.mem_erase.mp (Finset.mem_erase.mp c.2).2).1
        (Finset.mem_erase.mp c.2).1).2.2.2.1⟩ :
        twoColoredFourCyclesContaining (SimpleGraph.rightCayley (S : Set Γ)) D.φ
          ⟨s(u, v), he⟩)) := by
  rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ heq
  have hc₁_ne_inv : c₁ ≠ (s i)⁻¹ := (Finset.mem_erase.mp hc₁).1
  have hc₁_ne_s : c₁ ≠ s i := (Finset.mem_erase.mp (Finset.mem_erase.mp hc₁).2).1
  have hc₁_S : c₁ ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hc₁).2).2
  have hc₂_ne_inv : c₂ ≠ (s i)⁻¹ := (Finset.mem_erase.mp hc₂).1
  have hc₂_ne_s : c₂ ≠ s i := (Finset.mem_erase.mp (Finset.mem_erase.mp hc₂).2).1
  have hc₂_S : c₂ ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hc₂).2).2
  obtain ⟨_, _, htu₁, _, hcol₁, hne1s, hne1i⟩ :=
    cayley2_mk_cycle D hone hsymm hs_mem hs_inj hs_no_inv he hswap_eq huv₀ hv₀_eq
      hc₁_S hc₁_ne_s hc₁_ne_inv
  obtain ⟨_, _, htu₂, _, hcol₂, _, _⟩ :=
    cayley2_mk_cycle D hone hsymm hs_mem hs_inj hs_no_inv he hswap_eq huv₀ hv₀_eq
      hc₂_S hc₂_ne_s hc₂_ne_inv
  have hSet : ({s(u₀, v₀), s(v₀, v₀ * c₁), s(v₀ * c₁, u₀ * c₁), s(u₀ * c₁, u₀)} :
        Set (Sym2 Γ)) =
      {s(u₀, v₀), s(v₀, v₀ * c₂), s(v₀ * c₂, u₀ * c₂), s(u₀ * c₂, u₀)} :=
    congrArg Subtype.val heq
  have hColEq := congrArg (cycleColors D.φ) hSet
  rw [hcol₁, hcol₂] at hColEq
  have hm : D.φ.get u₀ (u₀ * c₁) htu₁.symm ∈
      ({D.φ.get u₀ v₀ huv₀, D.φ.get u₀ (u₀ * c₂) htu₂.symm} : Set S) := by
    rw [← hColEq]
    simp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
  rcases hm with hm | hm
  · exfalso
    have huv_pair : (D.φ.get u₀ v₀ huv₀ : Γ) = s i ∨ (D.φ.get u₀ v₀ huv₀ : Γ) = (s i)⁻¹ := by
      apply D.get_pair huv₀ i
      left
      rw [hv₀_eq, mul_comm u₀ (s i), mul_inv_cancel_right]
    have hval := congrArg Subtype.val hm
    rcases huv_pair with h | h
    · exact hne1s (hval.trans h)
    · exact hne1i (hval.trans h)
  · have hprop := D.prop
    rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj] at hprop
    have htu_eq := hprop u₀ (u₀ * c₁) (u₀ * c₂) htu₁.symm htu₂.symm
      (by simpa [EdgeLabeling.get_eq] using hm)
    exact Subtype.ext (mul_left_cancel htu_eq)

/-- Sharp general repair of **Lemma 3.4**: under the Abelian cyclic-product
decomposition hypotheses with even orders $d_i > 0$, $\mathrm{Cay}(\Gamma, S)$ is $(d, d - 1)$-edge
colorable. (Literal $(d, d)$ fails on $C_6 = \mathrm{Cay}(\mathbb{Z}_6, \{1, 5\})$; see
`not_cayley2_literal_zmod_six`.) -/
theorem cayley2_isDSEdgeColorable_sub_one {Γ : Type*} [CommGroup Γ]
    (S : Finset Γ) [(SimpleGraph.rightCayley (S : Set Γ)).LocallyFinite]
    {d k : ℕ} (s : Fin k → Γ) (d_vec : Fin k → ℕ)
    (hone : (1 : Γ) ∉ S) (hcard : S.card = d) (hsymm : (S : Set Γ)⁻¹ = S)
    (hs_mem : ∀ i, s i ∈ S) (hs_inj : Function.Injective s)
    (hs_no_inv : ∀ i j, i ≠ j → s i ≠ (s j)⁻¹)
    (hS_eq : (S : Set Γ) = Set.range s ∪ Set.range (fun i ↦ (s i)⁻¹))
    (hord : ∀ i, Even (d_vec i) ∧ 0 < d_vec i ∧ (s i) ^ (d_vec i) = 1)
    (huniq : ∀ g : Γ, ∃! x : (i : Fin k) → Fin (d_vec i), (∏ i, (s i) ^ (x i : ℕ)) = g) :
    IsDSEdgeColorable (SimpleGraph.rightCayley (S : Set Γ)) d (d - 1) := by
  classical
  have hreg : (SimpleGraph.rightCayley (S : Set Γ)).IsRegularOfDegree d := by
    simpa [hcard] using rightCayley_isRegularOfDegree S hone hsymm
  obtain ⟨D⟩ := cayley2_coloring_exists S s d_vec hsymm hs_mem hs_inj hs_no_inv hS_eq hord huniq
  refine isDSEdgeColorable_of_finset_coloring _ S hcard (Nat.sub_le d 1) hreg D.φ D.prop ?_
  intro e
  obtain ⟨e_val, he⟩ := e
  induction e_val using Sym2.ind with
  | _ u v =>
    have huv : (SimpleGraph.rightCayley (S : Set Γ)).Adj u v := he
    obtain ⟨u₀, v₀, hswap_eq, huv₀, hv₀_eq⟩ := cayley2_root_step D hsymm huv
    let i := D.genIdx ((SimpleGraph.rightCayley_adj_of_symm hsymm).mp huv).2
    let T := (S.erase (s i)).erase (s i)⁻¹
    have hT_card : d - 2 ≤ T.card := by
      have h1 : S.card - 1 ≤ (S.erase (s i)).card := Finset.pred_card_le_card_erase
      have h2 : (S.erase (s i)).card - 1 ≤ T.card := Finset.pred_card_le_card_erase
      omega
    let fCyc : T → twoColoredFourCyclesContaining (SimpleGraph.rightCayley (S : Set Γ)) D.φ
        ⟨s(u, v), he⟩ :=
      fun ⟨c, hc⟩ ↦ ⟨_, (cayley2_mk_cycle D hone hsymm hs_mem hs_inj hs_no_inv
        he hswap_eq huv₀ hv₀_eq
        (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
        (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
        (Finset.mem_erase.mp hc).1).2.2.2.1⟩
    have hfCyc_inj : Function.Injective fCyc :=
      cayley2_mk_cycle_inj D hone hsymm hs_mem hs_inj hs_no_inv he hswap_eq huv₀ hv₀_eq
    have _ : Finite (twoColoredFourCyclesContaining (SimpleGraph.rightCayley (S : Set Γ)) D.φ
        ⟨s(u, v), he⟩) :=
      (finite_twoColoredFourCyclesContaining D.prop ⟨s(u, v), he⟩).to_subtype
    have hcard_le : Nat.card T ≤ Nat.card
        (twoColoredFourCyclesContaining (SimpleGraph.rightCayley (S : Set Γ)) D.φ
          ⟨s(u, v), he⟩) :=
      Nat.card_le_card_of_injective fCyc hfCyc_inj
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_coe_set_eq] at hcard_le
    omega

/-- Conditional $(d, d)$-edge colorability in **Lemma 3.4**: if in addition
every generator $s_i$ has order $d_i \le 4$ (so $d_i \in \{2, 4\}$), then $\mathrm{Cay}(\Gamma, S)$
is $(d, d)$-edge colorable. -/
theorem cayley2_isDSEdgeColorable_of_order_le_four {Γ : Type*} [CommGroup Γ]
    (S : Finset Γ) [(SimpleGraph.rightCayley (S : Set Γ)).LocallyFinite]
    {d k : ℕ} (s : Fin k → Γ) (d_vec : Fin k → ℕ)
    (hone : (1 : Γ) ∉ S) (hcard : S.card = d) (hsymm : (S : Set Γ)⁻¹ = S)
    (hs_mem : ∀ i, s i ∈ S) (hs_inj : Function.Injective s)
    (hs_no_inv : ∀ i j, i ≠ j → s i ≠ (s j)⁻¹)
    (hS_eq : (S : Set Γ) = Set.range s ∪ Set.range (fun i ↦ (s i)⁻¹))
    (hord : ∀ i, Even (d_vec i) ∧ 0 < d_vec i ∧ (s i) ^ (d_vec i) = 1)
    (hle4 : ∀ i, d_vec i ≤ 4)
    (huniq : ∀ g : Γ, ∃! x : (i : Fin k) → Fin (d_vec i), (∏ i, (s i) ^ (x i : ℕ)) = g) :
    IsDSEdgeColorable (SimpleGraph.rightCayley (S : Set Γ)) d d := by
  classical
  have hreg : (SimpleGraph.rightCayley (S : Set Γ)).IsRegularOfDegree d := by
    simpa [hcard] using rightCayley_isRegularOfDegree S hone hsymm
  obtain ⟨D⟩ := cayley2_coloring_exists S s d_vec hsymm hs_mem hs_inj hs_no_inv hS_eq hord huniq
  refine isDSEdgeColorable_of_finset_coloring _ S hcard le_rfl hreg D.φ D.prop ?_
  intro e
  obtain ⟨e_val, he⟩ := e
  induction e_val using Sym2.ind with
  | _ u v =>
    have huv : (SimpleGraph.rightCayley (S : Set Γ)).Adj u v := he
    obtain ⟨u₀, v₀, hswap_eq, huv₀, hv₀_eq⟩ := cayley2_root_step D hsymm huv
    let i := D.genIdx ((SimpleGraph.rightCayley_adj_of_symm hsymm).mp huv).2
    have hsi_ne1 : s i ≠ 1 := fun h ↦ hone (h ▸ hs_mem i)
    let T := (S.erase (s i)).erase (s i)⁻¹
    let fCyc : T → twoColoredFourCyclesContaining (SimpleGraph.rightCayley (S : Set Γ)) D.φ
        ⟨s(u, v), he⟩ :=
      fun ⟨c, hc⟩ ↦ ⟨_, (cayley2_mk_cycle D hone hsymm hs_mem hs_inj hs_no_inv
        he hswap_eq huv₀ hv₀_eq
        (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
        (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
        (Finset.mem_erase.mp hc).1).2.2.2.1⟩
    have hfCyc_inj : Function.Injective fCyc :=
      cayley2_mk_cycle_inj D hone hsymm hs_mem hs_inj hs_no_inv he hswap_eq huv₀ hv₀_eq
    have _ : Finite (twoColoredFourCyclesContaining (SimpleGraph.rightCayley (S : Set Γ)) D.φ
        ⟨s(u, v), he⟩) :=
      (finite_twoColoredFourCyclesContaining D.prop ⟨s(u, v), he⟩).to_subtype
    have hord_cases : d_vec i = 2 ∨ d_vec i = 4 := by
      obtain ⟨⟨m, hm⟩, hpos, _⟩ := hord i
      have hle := hle4 i
      omega
    rcases hord_cases with h2 | h4
    · have hsq : s i ^ 2 = 1 := by
        have := (hord i).2.2
        rwa [h2] at this
      have hinv_eq : (s i)⁻¹ = s i :=
        (eq_inv_of_mul_eq_one_left (by simpa [sq] using hsq)).symm
      have hT_eq : T = S.erase (s i) := by
        dsimp [T]
        rw [hinv_eq, Finset.erase_idem]
      have hT_card : d - 1 ≤ T.card := by
        rw [hT_eq, Finset.card_erase_of_mem (hs_mem i), hcard]
      have hcard_le : Nat.card T ≤ Nat.card
          (twoColoredFourCyclesContaining (SimpleGraph.rightCayley (S : Set Γ)) D.φ
            ⟨s(u, v), he⟩) :=
        Nat.card_le_card_of_injective fCyc hfCyc_inj
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_coe_set_eq] at hcard_le
      omega
    · have hpow4 : s i ^ 4 = 1 := by
        have := (hord i).2.2
        rwa [h4] at this
      have hpow_ne1 : ∀ r : ℕ, 0 < r → r < 4 → s i ^ r ≠ 1 := by
        intro r hr0 hr4 hpow1
        let x0 : (j : Fin k) → Fin (d_vec j) := fun j ↦ ⟨0, (hord j).2.1⟩
        let xr : (j : Fin k) → Fin (d_vec j) :=
          Function.update x0 i ⟨r, by rwa [h4]⟩
        have hx0 : (∏ j, (s j) ^ (x0 j : ℕ)) = 1 := by simp [x0]
        have hxr : (∏ j, (s j) ^ (xr j : ℕ)) = 1 := by
          rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (s j) ^ (xr j : ℕ))
            (Finset.mem_univ i)]
          have hrest : ∏ j ∈ Finset.univ.erase i, (s j) ^ (xr j : ℕ) = 1 := by
            refine Finset.prod_eq_one fun j hj ↦ ?_
            have hne : j ≠ i := (Finset.mem_erase.mp hj).1
            simp [xr, Function.update_of_ne hne, x0]
          rw [hrest, mul_one]
          simpa [xr] using hpow1
        have heq_coord : xr = x0 := (huniq 1).unique hxr hx0
        have hi_eq := congrArg (fun f ↦ (f i : ℕ)) heq_coord
        simp [xr, x0] at hi_eq
        omega
      have hsi_ne_inv : s i ≠ (s i)⁻¹ := by
        intro heq
        apply hpow_ne1 2 (by decide) (by decide)
        rw [sq, mul_eq_one_iff_eq_inv.mpr heq]
      let z := v₀ * s i
      let t := u₀ * (s i)⁻¹
      have hz_pow : z = u₀ * s i ^ 2 := by
        dsimp [z]
        rw [hv₀_eq, mul_assoc, sq]
      have ht_pow : t = u₀ * s i ^ 3 := by
        dsimp [t]
        have : (s i)⁻¹ = s i ^ 3 := by
          refine (eq_inv_of_mul_eq_one_right ?_).symm
          calc
            s i * s i ^ 3 = s i ^ 1 * s i ^ 3 := by rw [pow_one]
            _ = s i ^ (1 + 3) := (pow_add (s i) 1 3).symm
            _ = 1 := hpow4
        rw [this]
      have huz : u₀ ≠ z := fun heq ↦ hpow_ne1 2 (by decide) (by decide)
        (mul_left_cancel ((mul_one u₀).trans (heq.trans hz_pow))).symm
      have hut : u₀ ≠ t := fun heq ↦ hpow_ne1 3 (by decide) (by decide)
        (mul_left_cancel ((mul_one u₀).trans (heq.trans ht_pow))).symm
      have hvz_ne : v₀ ≠ z := fun heq ↦ hsi_ne1
        (mul_left_cancel ((mul_one v₀).trans heq)).symm
      have hvt : v₀ ≠ t := by
        intro heq
        apply hpow_ne1 2 (by decide) (by decide)
        have hs13 : s i = s i ^ 3 := mul_left_cancel (hv₀_eq.symm.trans (heq.trans ht_pow))
        have hs21 : s i ^ 2 * s i = 1 * s i := by
          rw [← pow_succ, ← hs13, one_mul]
        exact mul_right_cancel hs21
      have hz_t_step : t = z * s i := by
        rw [hz_pow, ht_pow, mul_assoc, ← pow_succ]
      have hu_t_step : u₀ = t * s i := by
        dsimp [t]
        rw [mul_assoc, inv_mul_cancel, mul_one]
      have hzt_ne : z ≠ t := fun heq ↦ hsi_ne1
        (mul_left_cancel ((mul_one z).trans (heq.trans hz_t_step))).symm
      have hvz : (SimpleGraph.rightCayley (S : Set Γ)).Adj v₀ z := by
        rw [SimpleGraph.rightCayley_adj_of_symm hsymm]
        exact ⟨hvz_ne, by simpa [z, mul_comm v₀ (s i)] using hs_mem i⟩
      have hzt : (SimpleGraph.rightCayley (S : Set Γ)).Adj z t := by
        rw [SimpleGraph.rightCayley_adj_of_symm hsymm]
        refine ⟨hzt_ne, ?_⟩
        rw [hz_t_step, mul_comm z (s i), mul_inv_cancel_right]
        exact hs_mem i
      have htu : (SimpleGraph.rightCayley (S : Set Γ)).Adj t u₀ := by
        rw [SimpleGraph.rightCayley_adj_of_symm hsymm]
        refine ⟨hut.symm, ?_⟩
        rw [hu_t_step, mul_comm t (s i), mul_inv_cancel_right]
        exact hs_mem i
      have hev_v : Even (D.coord v₀ i : ℕ) ↔ ¬ Even (D.coord u₀ i : ℕ) := by
        rw [hv₀_eq]; exact D.even_mul u₀ i
      have hev_z : Even (D.coord z i : ℕ) ↔ Even (D.coord u₀ i : ℕ) := by
        change Even (D.coord (v₀ * s i) i : ℕ) ↔ Even (D.coord u₀ i : ℕ)
        rw [D.even_mul v₀ i, hev_v, not_not]
      have hev_t : Even (D.coord t i : ℕ) ↔ ¬ Even (D.coord u₀ i : ℕ) := by
        rw [hz_t_step, D.even_mul z i, hev_z]
      have huv₀' : (SimpleGraph.rightCayley (S : Set Γ)).Adj u₀ (u₀ * s i) := hv₀_eq ▸ huv₀
      have hzt' : (SimpleGraph.rightCayley (S : Set Γ)).Adj z (z * s i) := hz_t_step ▸ hzt
      have htu' : (SimpleGraph.rightCayley (S : Set Γ)).Adj t (t * s i) := hu_t_step ▸ htu
      have hget_uv : (D.φ.get u₀ v₀ huv₀ : Γ) =
          if Even (D.coord u₀ i : ℕ) then s i else (s i)⁻¹ := by
        rw [cayleyEdge_get_eq_of_eq D.φ huv₀ hv₀_eq huv₀', D.get_mul u₀ i huv₀']
      have hget_vz : (D.φ.get v₀ z hvz : Γ) =
          if Even (D.coord u₀ i : ℕ) then (s i)⁻¹ else s i := by
        rw [D.get_mul v₀ i hvz]
        by_cases hEv : Even (D.coord u₀ i : ℕ)
        · have hNot : ¬ Even (D.coord v₀ i : ℕ) := hev_v.not.mpr (not_not.mpr hEv)
          simp [hEv, hNot]
        · have hYes : Even (D.coord v₀ i : ℕ) := hev_v.mpr hEv
          simp [hEv, hYes]
      have hget_zt : (D.φ.get z t hzt : Γ) =
          if Even (D.coord u₀ i : ℕ) then s i else (s i)⁻¹ := by
        rw [cayleyEdge_get_eq_of_eq D.φ hzt hz_t_step hzt', D.get_mul z i hzt']
        by_cases hEv : Even (D.coord u₀ i : ℕ)
        · simp [hEv, hev_z.mpr hEv]
        · simp [hEv, mt hev_z.mp hEv]
      have hget_tu : (D.φ.get t u₀ htu : Γ) =
          if Even (D.coord u₀ i : ℕ) then (s i)⁻¹ else s i := by
        rw [cayleyEdge_get_eq_of_eq D.φ htu hu_t_step htu', D.get_mul t i htu']
        by_cases hEv : Even (D.coord u₀ i : ℕ)
        · have hNot : ¬ Even (D.coord t i : ℕ) := hev_t.not.mpr (not_not.mpr hEv)
          simp [hEv, hNot]
        · have hYes : Even (D.coord t i : ℕ) := hev_t.mpr hEv
          simp [hEv, hYes]
      have hc1 : D.φ.get u₀ v₀ huv₀ = D.φ.get z t hzt :=
        Subtype.ext (hget_uv.trans hget_zt.symm)
      have hc2 : D.φ.get v₀ z hvz = D.φ.get t u₀ htu :=
        Subtype.ext (hget_vz.trans hget_tu.symm)
      have hne_col : D.φ.get u₀ v₀ huv₀ ≠ D.φ.get v₀ z hvz := by
        intro heq
        have hval : (D.φ.get u₀ v₀ huv₀ : Γ) = (D.φ.get v₀ z hvz : Γ) :=
          congrArg Subtype.val heq
        rw [hget_uv, hget_vz] at hval
        by_cases hEv : Even (D.coord u₀ i : ℕ)
        · simp only [hEv, ↓reduceIte] at hval
          exact hsi_ne_inv hval
        · simp only [hEv, ↓reduceIte] at hval
          exact hsi_ne_inv hval.symm
      have hC_extra : IsTwoColoredFourCycle (SimpleGraph.rightCayley (S : Set Γ)) D.φ
          {s(u₀, v₀), s(v₀, z), s(z, t), s(t, u₀)} := by
        rw [isTwoColoredFourCycle_iff]
        exact ⟨u₀, v₀, z, t, huv₀.ne, huz, hut, hvz_ne, hvt, hzt_ne,
          huv₀, hvz, hzt, htu, rfl, hc1, hc2, hne_col⟩
      have hC_extra_mem : ({s(u₀, v₀), s(v₀, z), s(z, t), s(t, u₀)} : Set (Sym2 Γ)) ∈
          twoColoredFourCyclesContaining (SimpleGraph.rightCayley (S : Set Γ)) D.φ
            ⟨s(u, v), he⟩ :=
        mem_twoColoredFourCyclesContaining_iff.mpr
          ⟨hC_extra, by change s(u, v) ∈ _; rw [hswap_eq]; simp⟩
      have hcol_extra : cycleColors D.φ {s(u₀, v₀), s(v₀, z), s(z, t), s(t, u₀)} =
          {D.φ.get u₀ v₀ huv₀, D.φ.get v₀ z hvz} :=
        IsTwoColoredFourCycle.cycleColors_eq_pair hc1 hc2
      let gCyc : Option T →
          twoColoredFourCyclesContaining (SimpleGraph.rightCayley (S : Set Γ)) D.φ
            ⟨s(u, v), he⟩
        | none => ⟨_, hC_extra_mem⟩
        | some x => fCyc x
      have hgCyc_inj : Function.Injective gCyc := by
        have not_mem_range : ∀ c ∈ T,
            ({s(u₀, v₀), s(v₀, z), s(z, t), s(t, u₀)} : Set (Sym2 Γ)) ≠
              {s(u₀, v₀), s(v₀, v₀ * c), s(v₀ * c, u₀ * c), s(u₀ * c, u₀)} := by
          intro c hc heq
          obtain ⟨_, _, htu_c, _, hcol_c, hnes, hnei⟩ :=
            cayley2_mk_cycle D hone hsymm hs_mem hs_inj hs_no_inv
              he hswap_eq huv₀ hv₀_eq
              (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
              (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
              (Finset.mem_erase.mp hc).1
          have hColEq := congrArg (cycleColors D.φ) heq
          rw [hcol_extra, hcol_c] at hColEq
          have hm : D.φ.get u₀ (u₀ * c) htu_c.symm ∈
              ({D.φ.get u₀ v₀ huv₀, D.φ.get v₀ z hvz} : Set S) := by
            rw [hColEq]
            simp
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
          rcases hm with hm | hm
          · have hval := (congrArg Subtype.val hm).trans hget_uv
            by_cases hEv : Even (D.coord u₀ i : ℕ)
            · simp only [hEv, ↓reduceIte] at hval; exact hnes hval
            · simp only [hEv, ↓reduceIte] at hval; exact hnei hval
          · have hval := (congrArg Subtype.val hm).trans hget_vz
            by_cases hEv : Even (D.coord u₀ i : ℕ)
            · simp only [hEv, ↓reduceIte] at hval; exact hnei hval
            · simp only [hEv, ↓reduceIte] at hval; exact hnes hval
        rintro (_ | ⟨c₁, hc₁⟩) (_ | ⟨c₂, hc₂⟩) heq
        · rfl
        · exfalso
          exact not_mem_range c₂ hc₂ (congrArg Subtype.val heq)
        · exfalso
          exact not_mem_range c₁ hc₁ (congrArg Subtype.val heq).symm
        · exact congrArg some (hfCyc_inj heq)
      have hT_card : T.card = d - 2 := by
        have hinv_mem : (s i)⁻¹ ∈ S.erase (s i) :=
          Finset.mem_erase.mpr ⟨hsi_ne_inv.symm, inv_mem_of_symm hsymm (hs_mem i)⟩
        dsimp [T]
        rw [Finset.card_erase_of_mem hinv_mem, Finset.card_erase_of_mem (hs_mem i), hcard]
        omega
      have hd_ge2 : 2 ≤ d := by
        have hsub : {s i, (s i)⁻¹} ⊆ S := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hs_mem i
          · exact inv_mem_of_symm hsymm (hs_mem i)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair hsi_ne_inv, hcard] at hle
        exact hle
      have hcard_le : Nat.card (Option T) ≤ Nat.card
          (twoColoredFourCyclesContaining (SimpleGraph.rightCayley (S : Set Γ)) D.φ
            ⟨s(u, v), he⟩) :=
        Nat.card_le_card_of_injective gCyc hgCyc_inj
      rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_coe, hT_card,
        Nat.card_coe_set_eq] at hcard_le
      omega

end Cayley2

/-! ### Counterexample and disproof of literal Lemma 3.4 on `Multiplicative (ZMod 6)` -/

section Counterexample

/-- The generating set $S = \{1, 5\} \subseteq \mathbb{Z}_6$ written in
`Multiplicative (ZMod 6)`. -/
def zmodSixGenSet : Finset (Multiplicative (ZMod 6)) :=
  {Multiplicative.ofAdd (1 : ZMod 6), Multiplicative.ofAdd (5 : ZMod 6)}

lemma zmodSixGenSet_def :
    zmodSixGenSet = {Multiplicative.ofAdd (1 : ZMod 6), Multiplicative.ofAdd (5 : ZMod 6)} := by
  rfl

@[simp, grind =]
theorem mem_zmodSixGenSet_iff {x : Multiplicative (ZMod 6)} :
    x ∈ zmodSixGenSet ↔
      x = Multiplicative.ofAdd (1 : ZMod 6) ∨ x = Multiplicative.ofAdd (5 : ZMod 6) := by
  simp [zmodSixGenSet]

/-- The single generator sequence $s : \mathrm{Fin}\, 1 \to \mathbb{Z}_6$ picking
$1 \in \mathbb{Z}_6$. -/
def zmodSixGenSeq : Fin 1 → Multiplicative (ZMod 6) :=
  fun _ ↦ Multiplicative.ofAdd (1 : ZMod 6)

lemma zmodSixGenSeq_def :
    zmodSixGenSeq = fun _ : Fin 1 ↦ Multiplicative.ofAdd (1 : ZMod 6) := by
  rfl

@[simp, grind =]
theorem zmodSixGenSeq_apply (i : Fin 1) :
    zmodSixGenSeq i = Multiplicative.ofAdd (1 : ZMod 6) := by
  rfl

/-- The order vector $d_0 = 6$ for `zmodSixGenSeq`. -/
def zmodSixOrd : Fin 1 → ℕ :=
  fun _ ↦ 6

lemma zmodSixOrd_def : zmodSixOrd = fun _ : Fin 1 ↦ 6 := by
  rfl

@[simp, grind =]
theorem zmodSixOrd_apply (i : Fin 1) : zmodSixOrd i = 6 := by
  rfl

private lemma zmodSix_one_not_mem : (1 : Multiplicative (ZMod 6)) ∉ zmodSixGenSet := by
  rw [mem_zmodSixGenSet_iff]
  rintro (h | h)
  · exact absurd (Multiplicative.ofAdd.injective (ofAdd_zero.symm.trans h)) (by decide)
  · exact absurd (Multiplicative.ofAdd.injective (ofAdd_zero.symm.trans h)) (by decide)

private lemma zmodSix_card : zmodSixGenSet.card = 2 := by
  rw [zmodSixGenSet_def, Finset.card_pair]
  intro h
  exact absurd (Multiplicative.ofAdd.injective h) (by decide)

private lemma zmodSix_inv_one :
    (Multiplicative.ofAdd (1 : ZMod 6))⁻¹ = Multiplicative.ofAdd (5 : ZMod 6) := by
  rw [← ofAdd_neg]
  exact congrArg Multiplicative.ofAdd (by decide : (-1 : ZMod 6) = 5)

private lemma zmodSix_inv_five :
    (Multiplicative.ofAdd (5 : ZMod 6))⁻¹ = Multiplicative.ofAdd (1 : ZMod 6) := by
  rw [← zmodSix_inv_one, inv_inv]

private lemma zmodSix_symm :
    (zmodSixGenSet : Set (Multiplicative (ZMod 6)))⁻¹ = zmodSixGenSet := by
  ext x
  simp only [Set.mem_inv, Finset.mem_coe, mem_zmodSixGenSet_iff]
  constructor
  · rintro (h | h)
    · right
      have := congrArg Inv.inv h
      simpa [zmodSix_inv_one] using this
    · left
      have := congrArg Inv.inv h
      simpa [zmodSix_inv_five] using this
  · rintro (rfl | rfl)
    · right; exact zmodSix_inv_one
    · left; exact zmodSix_inv_five

/-- Canonical `LocallyFinite` instance on `SimpleGraph.rightCayley zmodSixGenSet`. -/
noncomputable instance instLocallyFiniteRightCayleyZModSix :
    (SimpleGraph.rightCayley (zmodSixGenSet : Set (Multiplicative (ZMod 6)))).LocallyFinite :=
  SimpleGraph.locallyFiniteRightCayley zmodSixGenSet.finite_toSet

private lemma zmodSix_closure :
    Subgroup.closure (zmodSixGenSet : Set (Multiplicative (ZMod 6))) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  let a : ZMod 6 := Multiplicative.toAdd g
  have hmem : Multiplicative.ofAdd (1 : ZMod 6) ∈
      (zmodSixGenSet : Set (Multiplicative (ZMod 6))) := by
    simp
  have hpow : (Multiplicative.ofAdd (1 : ZMod 6)) ^ a.val = g := by
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rfl
  rw [← hpow]
  exact Subgroup.pow_mem _ (Subgroup.subset_closure hmem) a.val

private lemma zmodSix_range :
    (zmodSixGenSet : Set (Multiplicative (ZMod 6))) =
      Set.range zmodSixGenSeq ∪ Set.range (fun i ↦ (zmodSixGenSeq i)⁻¹) := by
  ext x
  simp only [Finset.mem_coe, mem_zmodSixGenSet_iff, Set.mem_union, Set.mem_range,
    zmodSixGenSeq_apply, exists_const, zmodSix_inv_one, eq_comm]

private lemma zmodSix_ord_spec (i : Fin 1) :
    Even (zmodSixOrd i) ∧ 0 < zmodSixOrd i ∧ (zmodSixGenSeq i) ^ (zmodSixOrd i) = 1 := by
  rw [zmodSixGenSeq_apply, zmodSixOrd_apply]
  refine ⟨⟨3, rfl⟩, by decide, ?_⟩
  rw [← ofAdd_nsmul]
  change Multiplicative.ofAdd (6 • (1 : ZMod 6)) = Multiplicative.ofAdd 0
  exact congrArg Multiplicative.ofAdd (by decide)

private lemma zmodSix_uniq (g : Multiplicative (ZMod 6)) :
    ∃! x : (i : Fin 1) → Fin (zmodSixOrd i), (∏ i, (zmodSixGenSeq i) ^ (x i : ℕ)) = g := by
  let a : ZMod 6 := Multiplicative.toAdd g
  refine ⟨fun _ ↦ ⟨a.val, ZMod.val_lt a⟩, ?_, ?_⟩
  · simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
      zmodSixGenSeq_apply]
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rfl
  · intro y hy
    simp only [Fin.prod_univ_one, zmodSixGenSeq_apply] at hy
    rw [← ofAdd_nsmul, nsmul_eq_mul, mul_one] at hy
    have hcast : ((y 0 : ℕ) : ZMod 6) = a := Multiplicative.ofAdd.injective hy
    have hval : (y 0 : ℕ) = a.val := by
      have hv := congrArg ZMod.val hcast
      have hlt : (y 0 : ℕ) < 6 := by simpa [zmodSixOrd_apply] using (y 0).isLt
      rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hv
    funext i
    rw [Subsingleton.elim i 0]
    exact Fin.ext hval

/-- Explicit counterexample to literal **Lemma 3.4**:
$\mathrm{Cay}(\mathbb{Z}_6, \{1, 5\})$ satisfies every hypothesis of Lemma 3.4 with $d = 2$ and
$d_1 = 6$, yet is not $(2, 2)$-edge colorable because it is isomorphic to $C_6$ and contains no
$4$-cycles. -/
theorem not_cayley2_literal_zmod_six :
    ¬ IsDSEdgeColorable
      (SimpleGraph.rightCayley (zmodSixGenSet : Set (Multiplicative (ZMod 6)))) 2 2 := by
  intro hcol
  rw [isDSEdgeColorable_iff] at hcol
  rcases hcol with ⟨φ, hstd⟩
  rw [isStandardColoring_iff] at hstd
  rcases hstd with ⟨_, _, _, hcyc⟩
  have hadj0 : (SimpleGraph.rightCayley (zmodSixGenSet : Set (Multiplicative (ZMod 6)))).Adj
      1 (Multiplicative.ofAdd (1 : ZMod 6)) := by
    rw [SimpleGraph.rightCayley_adj_of_symm zmodSix_symm]
    refine ⟨?_, ?_⟩
    · intro h
      exact absurd (Multiplicative.ofAdd.injective (ofAdd_zero.symm.trans h)) (by decide)
    · simp
  let e₀ : (SimpleGraph.rightCayley (zmodSixGenSet : Set (Multiplicative (ZMod 6)))).edgeSet :=
    ⟨s(1, Multiplicative.ofAdd (1 : ZMod 6)), hadj0⟩
  have hncard_pos : 0 <
      (twoColoredFourCyclesContaining
        (SimpleGraph.rightCayley (zmodSixGenSet : Set (Multiplicative (ZMod 6)))) φ e₀).ncard := by
    have hle := hcyc e₀
    omega
  obtain ⟨C, hC⟩ := Set.nonempty_of_ncard_ne_zero hncard_pos.ne'
  rw [mem_twoColoredFourCyclesContaining_iff] at hC
  rcases hC with ⟨hC4, -⟩
  rw [isTwoColoredFourCycle_iff] at hC4
  rcases hC4 with ⟨u, v, z, t, _, huz, _, _, hvt, _, huv, hvz, hzt, htu, -, -, -, -⟩
  have hadj_step : ∀ {x y : Multiplicative (ZMod 6)},
      (SimpleGraph.rightCayley (zmodSixGenSet : Set (Multiplicative (ZMod 6)))).Adj x y →
      Multiplicative.toAdd y - Multiplicative.toAdd x = 1 ∨
        Multiplicative.toAdd y - Multiplicative.toAdd x = 5 := by
    intro x y hxy
    rw [SimpleGraph.rightCayley_adj_of_symm zmodSix_symm] at hxy
    have hmem : y * x⁻¹ ∈ zmodSixGenSet := hxy.2
    rw [mem_zmodSixGenSet_iff] at hmem
    rcases hmem with h | h
    · left
      rw [sub_eq_add_neg]
      simpa using congrArg Multiplicative.toAdd h
    · right
      rw [sub_eq_add_neg]
      simpa using congrArg Multiplicative.toAdd h
  let δ₁ := Multiplicative.toAdd v - Multiplicative.toAdd u
  let δ₂ := Multiplicative.toAdd z - Multiplicative.toAdd v
  let δ₃ := Multiplicative.toAdd t - Multiplicative.toAdd z
  let δ₄ := Multiplicative.toAdd u - Multiplicative.toAdd t
  have hsum : δ₁ + δ₂ + δ₃ + δ₄ = 0 := by
    dsimp [δ₁, δ₂, δ₃, δ₄]
    abel
  have hzero : ∀ a b c d : ZMod 6,
      (a = 1 ∨ a = 5) → (b = 1 ∨ b = 5) → (c = 1 ∨ c = 5) → (d = 1 ∨ d = 5) →
      a + b + c + d = 0 → a + b = 0 ∨ b + c = 0 := by
    decide
  rcases hzero δ₁ δ₂ δ₃ δ₄ (hadj_step huv) (hadj_step hvz) (hadj_step hzt) (hadj_step htu)
      hsum with h12 | h23
  · apply huz
    have hdiff : Multiplicative.toAdd z - Multiplicative.toAdd u = 0 := by
      calc
        Multiplicative.toAdd z - Multiplicative.toAdd u = δ₁ + δ₂ := by
          dsimp [δ₁, δ₂]; abel
        _ = 0 := h12
    exact Multiplicative.toAdd.injective (sub_eq_zero.mp hdiff).symm
  · apply hvt
    have hdiff : Multiplicative.toAdd t - Multiplicative.toAdd v = 0 := by
      calc
        Multiplicative.toAdd t - Multiplicative.toAdd v = δ₂ + δ₃ := by
          dsimp [δ₂, δ₃]; abel
        _ = 0 := h23
    exact Multiplicative.toAdd.injective (sub_eq_zero.mp hdiff).symm

/-- Universal negation of literal **Lemma 3.4**: the claim that every finite
Abelian Cayley graph satisfying the cyclic-product decomposition with even generator orders is
$(d, d)$-edge colorable is false (refuted by `Multiplicative (ZMod 6)`). -/
theorem not_cayley2_literal :
    ¬ (∀ (Γ : Type) [CommGroup Γ] [Fintype Γ] [DecidableEq Γ]
      (S : Finset Γ) [(SimpleGraph.rightCayley (S : Set Γ)).LocallyFinite]
      {d k : ℕ} (s : Fin k → Γ) (d_vec : Fin k → ℕ),
      (1 : Γ) ∉ S → S.card = d → (S : Set Γ)⁻¹ = S →
      Subgroup.closure (S : Set Γ) = ⊤ →
      (∀ i, s i ∈ S) → Function.Injective s →
      (∀ i j, i ≠ j → s i ≠ (s j)⁻¹) →
      (S : Set Γ) = Set.range s ∪ Set.range (fun i ↦ (s i)⁻¹) →
      (∀ i, Even (d_vec i) ∧ 0 < d_vec i ∧ (s i) ^ (d_vec i) = 1) →
      (∀ g : Γ, ∃! x : (i : Fin k) → Fin (d_vec i), (∏ i, (s i) ^ (x i : ℕ)) = g) →
      IsDSEdgeColorable (SimpleGraph.rightCayley (S : Set Γ)) d d) := by
  intro hLit
  exact not_cayley2_literal_zmod_six
    (hLit (Multiplicative (ZMod 6)) zmodSixGenSet zmodSixGenSeq zmodSixOrd
      zmodSix_one_not_mem zmodSix_card zmodSix_symm zmodSix_closure
      (fun _ ↦ by simp) (fun i j _ ↦ Subsingleton.elim i j)
      (fun i j hne ↦ False.elim (hne (Subsingleton.elim i j)))
      zmodSix_range zmodSix_ord_spec zmodSix_uniq)

end Counterexample

end Papers.arxiv_1904_07728

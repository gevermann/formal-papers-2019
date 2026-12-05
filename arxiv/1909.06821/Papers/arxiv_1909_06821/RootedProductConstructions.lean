module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzaneh Ramezani, "Some non-sign-symmetric
   signed graphs with symmetric spectrum", arXiv:1909.06821, https://arxiv.org/abs/1909.06821v1.
   Original paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Farzaneh Ramezani,
"Some non-sign-symmetric signed graphs with symmetric spectrum", arXiv:1909.06821 (v1),
https://arxiv.org/abs/1909.06821v1. Original paper copyright (c) 2019 Farzaneh Ramezani,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedGraph.RootedProduct
public import PaperLib.Combinatorics.SignedGraph.Simple
public import PaperLib.Combinatorics.SignedGraph.Spectrum
public import Papers.arxiv_1909_06821.CospectralGraphs
public import Papers.arxiv_1909_06821.SymmetricSpectrumNeps

/-!
# Rooted Product Constructions for Symmetric Spectra and Cospectral Signed Graphs

Formalization of the preliminaries on rooted products (Theorems 2–3 and Proposition 1) and the
main rooted-product results in Sections 3.2 and 3.3 of Farzaneh Ramezani,
*Some non-sign-symmetric signed graphs with symmetric spectrum*, `arXiv:1909.06821v1`
(`main.tex`), proved under standard Lean axioms.

## Main declarations

- **Preliminaries on rooted-product characteristic polynomials**:
  `charpoly_unsigned_rootedProduct`, `algebraMap_charpoly_unsigned_uniformRootedProduct`,
  `eval_charpoly_unsigned_uniformRootedProduct`, `charpoly_signed_rootedProduct`.
- **Symmetric spectra via rooted products (Section 3.2)**:
  `hasSymmetricSpectrum_uniformRootedProduct`,
  `hasSymmetricSpectrum_uniformRootedProduct_of_isBipartite`,
  `not_isSignSymmetric_uniformRootedProduct_of_complete`,
  `not_isSignSymmetric_sk8_uniformRootedProduct`, `sk8_uniformRootedProduct_witness`,
  `infinite_connected_nonSignSymmetric_symmetricSpectrum_sk8`,
  `uniformRootedProduct_star_preserves_nonSignSymmetric`.
- **Cospectrally rooted graphs, coiso condition, and witnesses (Section 3.3)**:
  `AreCospectrallyRooted`, `IsRootedIso`, `IsRootedCoiso`,
  `SignedAreCospectrallyRooted`, `IsSignedRootedIso`, `IsSignedRootedCoiso`,
  `isRootedCoiso_iff_areCospectrallyRooted`,
  `isSignedRootedCoiso_iff_signedAreCospectrallyRooted`,
  `AreCospectrallyRooted.toAllPos`, `AreCospectrallyRooted.toAllNeg`,
  `areCospectral_uniformRootedProduct_toAllPos`, `areCospectrallyRooted_fig2G_fig2H`,
  `not_isSwitchingIso_uniformRootedProduct_fig2_of_connected`,
  `not_isSwitchingIso_uniformRootedProduct_fig2`,
  `areCospectral_rootedProduct_of_signedCoiso`,
  `areCospectral_rootedProduct_toAllPos_of_coiso`,
  `areCospectral_rootedProduct_toAllNeg_of_coiso`,
  `heteroFig2Product₁`, `heteroFig2Product₂`, `heteroFig2Product_witness`.

## Source correspondence

`main.tex` (`arXiv:1909.06821v1`):
- Section 2.2, Theorem 2 (, `main.tex` lines 229–231):
  `charpoly_unsigned_rootedProduct`.
- Section 2.2, Theorem 3 (, `main.tex` lines 233–235):
  `algebraMap_charpoly_unsigned_uniformRootedProduct`,
  `eval_charpoly_unsigned_uniformRootedProduct`.
- Section 2.2.1, Proposition 1 (, `main.tex` lines 246–248):
  `charpoly_signed_rootedProduct`.
- Section 3.2, Proposition 2 (`main.tex` lines 296–314):
  `hasSymmetricSpectrum_uniformRootedProduct`,
  `hasSymmetricSpectrum_uniformRootedProduct_of_isBipartite`.
- Section 3.2, Lemma 1 (`main.tex` lines 316–320):
  `not_isSignSymmetric_uniformRootedProduct_of_complete`,
  `not_isSignSymmetric_sk8_uniformRootedProduct`.
- Section 3.2, Conclusion 1 (`main.tex` lines 322–323): `sk8_uniformRootedProduct_witness`,
  `infinite_connected_nonSignSymmetric_symmetricSpectrum_sk8`,
  `uniformRootedProduct_star_preserves_nonSignSymmetric`.
- Section 3.3, Proposition 3 (, `main.tex` lines 325–339): `AreCospectrallyRooted`,
  `IsRootedIso`, `IsRootedCoiso`, `areCospectral_uniformRootedProduct_toAllPos`.
- Section 3.3, Figure 2 (, `main.tex` lines 340–369):
  `areCospectrallyRooted_fig2G_fig2H`,
  `not_isSwitchingIso_uniformRootedProduct_fig2_of_connected`,
  `not_isSwitchingIso_uniformRootedProduct_fig2`.
- Section 3.3, Ending Remark (`main.tex` line 371): `SignedAreCospectrallyRooted`,
  `IsSignedRootedIso`, `IsSignedRootedCoiso`, `areCospectral_rootedProduct_of_signedCoiso`,
  `areCospectral_rootedProduct_toAllPos_of_coiso`,
  `areCospectral_rootedProduct_toAllNeg_of_coiso`, `heteroFig2Product₁`, `heteroFig2Product₂`,
  `heteroFig2Product_witness`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_1909_06821

open SimpleGraph SimpleGraph.SignedGraph

/-! ### 1. Preliminaries: Godsil–McKay and Schwenk Formulas (Theorems 2–3, Proposition 1) -/

/-- **Theorem 2 (, Godsil–McKay 1978)**: the characteristic polynomial of an
unsigned heterogeneous rooted product `G.rootedProduct H r` equals the determinant of its
polynomial Godsil–McKay matrix. -/
theorem charpoly_unsigned_rootedProduct {V : Type*} {W : V → Type*} [Fintype V] [DecidableEq V]
    [∀ v, Fintype (W v)] [∀ v, DecidableEq (W v)] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : ∀ v, SimpleGraph (W v)) [∀ v, DecidableRel (H v).Adj] (r : ∀ v, W v) :
    ((G.rootedProduct H r).adjMatrix ℝ).charpoly = (G.godsilMcKayMatrix H r).det :=
  SimpleGraph.charpoly_rootedProduct G H r

/-- **Theorem 3 (, Schwenk 1974, rational identity in `RatFunc ℝ`)**: algebraic form
of Schwenk's formula for the characteristic polynomial of the uniform unsigned rooted product
`G.uniformRootedProduct H r`. -/
theorem algebraMap_charpoly_unsigned_uniformRootedProduct {V W : Type*} [Fintype V]
    [DecidableEq V] [Fintype W] [DecidableEq W] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : SimpleGraph W) [DecidableRel H.Adj] (r : W) :
    algebraMap (Polynomial ℝ) (RatFunc ℝ) ((G.uniformRootedProduct H r).adjMatrix ℝ).charpoly =
      (algebraMap (Polynomial ℝ) (RatFunc ℝ)
          ((H.induce {w : W | w ≠ r}).adjMatrix ℝ).charpoly) ^ Fintype.card V *
        Polynomial.aeval (algebraMap (Polynomial ℝ) (RatFunc ℝ) (H.adjMatrix ℝ).charpoly /
          algebraMap (Polynomial ℝ) (RatFunc ℝ) ((H.induce {w : W | w ≠ r}).adjMatrix ℝ).charpoly)
          (G.adjMatrix ℝ).charpoly :=
  SimpleGraph.algebraMap_charpoly_uniformRootedProduct G H r

/-- **Theorem 3 (, Schwenk 1974, pointwise evaluation)**: for any `μ : ℝ` that is
not an eigenvalue of `H - r`, the characteristic polynomial of `G.uniformRootedProduct H r` at `μ`
is given by Schwenk's rational substitution formula. -/
theorem eval_charpoly_unsigned_uniformRootedProduct {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W)
    [DecidableRel H.Adj] (r : W) {μ : ℝ}
    (hμ : (((H.induce {w : W | w ≠ r}).adjMatrix ℝ).charpoly).eval μ ≠ 0) :
    (((G.uniformRootedProduct H r).adjMatrix ℝ).charpoly).eval μ =
      ((((H.induce {w : W | w ≠ r}).adjMatrix ℝ).charpoly).eval μ) ^ Fintype.card V *
        ((G.adjMatrix ℝ).charpoly).eval (((H.adjMatrix ℝ).charpoly).eval μ /
          (((H.induce {w : W | w ≠ r}).adjMatrix ℝ).charpoly).eval μ) :=
  SimpleGraph.eval_charpoly_uniformRootedProduct G H r hμ

/-- **Proposition 1 (, Signed Godsil–McKay Determinant Theorem)**: the real
characteristic polynomial of `S.rootedProduct P r` equals the determinant of its signed
polynomial Godsil–McKay matrix. -/
theorem charpoly_signed_rootedProduct {V : Type*} {W : V → Type*} [Fintype V]
    [∀ v, Fintype (W v)] (S : SignedGraph V) (P : ∀ v, SignedGraph (W v)) (r : ∀ v, W v) :
    (S.rootedProduct P r).charpoly = by classical exact (S.godsilMcKayMatrix P r).det :=
  SignedGraph.charpoly_rootedProduct S P r

/-! ### 2. Section 3.2: Symmetric Spectra via Rooted Products (Prop. 2, Lemma 1, Conclusion 1) -/

/-- **Proposition 2 (Section 3.2)**: if finite signed graphs `S`, `P`, and `P.deleteVertex r` all
have symmetric spectra, then the uniform signed rooted product `S.uniformRootedProduct P r` has a
symmetric spectrum. -/
theorem hasSymmetricSpectrum_uniformRootedProduct {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq W] (S : SignedGraph V) (P : SignedGraph W) (r : W)
    (hS : S.HasSymmetricSpectrum) (hP : P.HasSymmetricSpectrum)
    (hPr : (P.deleteVertex r).HasSymmetricSpectrum) :
    (S.uniformRootedProduct P r).HasSymmetricSpectrum := by
  let _ : DecidableEq V := Classical.typeDecidableEq V
  have hP_comp : P.charpoly.comp (-Polynomial.X) =
      (-1 : Polynomial ℝ) ^ Fintype.card W * P.charpoly :=
    (hasSymmetricSpectrum_iff_charpoly_comp_neg P).mp hP
  have hPr_comp : (P.deleteVertex r).charpoly.comp (-Polynomial.X) =
      (-1 : Polynomial ℝ) ^ Fintype.card {w : W // w ≠ r} * (P.deleteVertex r).charpoly :=
    (hasSymmetricSpectrum_iff_charpoly_comp_neg (P.deleteVertex r)).mp hPr
  have hcardW : Fintype.card W = Fintype.card {w : W // w ≠ r} + 1 := by
    rw [← Fintype.card_congr (Equiv.sumCompl (· = r)), Fintype.card_sum,
      Fintype.card_subtype_eq r, add_comm]
  let φ : ℝ[X] →+* ℝ[X] := Polynomial.compRingHom (-Polynomial.X)
  have hmat : φ.mapMatrix (S.godsilMcKayMatrix (fun _ ↦ P) (fun _ ↦ r)) =
      ((-1 : ℝ[X]) ^ Fintype.card W) •
        ((-S).godsilMcKayMatrix (fun _ ↦ P) (fun _ ↦ r)) := by
    refine Matrix.ext fun u v ↦ ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_compRingHom_apply,
      Matrix.smul_apply, smul_eq_mul, SignedGraph.godsilMcKayMatrix_apply,
      SignedGraph.godsilMcKayMatrix_apply]
    by_cases huv : u = v
    · subst huv; simpa using hP_comp
    · simp only [huv, ↓reduceIte]
      rw [Polynomial.mul_comp, Polynomial.neg_comp, Polynomial.C_comp, hPr_comp,
        adjMatrix_neg, Matrix.neg_apply, map_neg, hcardW, pow_succ]
      ring
  have hdet := congrArg Matrix.det hmat
  rw [← RingHom.map_det, Polynomial.coe_compRingHom_apply, Matrix.det_smul,
    ← S.charpoly_uniformRootedProduct_eq_det P r,
    ← (-S).charpoly_uniformRootedProduct_eq_det P r,
    ← pow_mul, mul_comm (Fintype.card W), ← Fintype.card_prod] at hdet
  have hS_char : S.charpoly = (-S).charpoly :=
    areCospectral_iff_charpoly_eq.mp ((hasSymmetricSpectrum_iff_areCospectral_neg S).mp hS)
  have hprod_char : (S.uniformRootedProduct P r).charpoly =
      ((-S).uniformRootedProduct P r).charpoly := by
    apply IsFractionRing.injective (Polynomial ℝ) (RatFunc ℝ)
    rw [S.algebraMap_charpoly_uniformRootedProduct P r,
      (-S).algebraMap_charpoly_uniformRootedProduct P r, ← hS_char]
  rw [← hprod_char] at hdet
  exact (hasSymmetricSpectrum_iff_charpoly_comp_neg (S.uniformRootedProduct P r)).mpr hdet

private lemma isBipartite_induce {W : Type*} {G : SimpleGraph W} (hG : G.IsBipartite)
    (s : Set W) : (G.induce s).IsBipartite := by
  obtain ⟨c⟩ := hG
  exact ⟨Coloring.mk (fun x ↦ c x.1) fun h ↦ c.valid h⟩

/-- **Proposition 2 (Bipartite fiber specialization)**: if `S` has a symmetric spectrum and
`P.ground` is bipartite, then `S.uniformRootedProduct P r` has a symmetric spectrum. -/
theorem hasSymmetricSpectrum_uniformRootedProduct_of_isBipartite {V W : Type*} [Fintype V]
    [Fintype W] (S : SignedGraph V) (P : SignedGraph W) (r : W)
    (hS : S.HasSymmetricSpectrum) (hP : P.ground.IsBipartite) :
    (S.uniformRootedProduct P r).HasSymmetricSpectrum := by
  let _ : DecidableEq W := Classical.typeDecidableEq W
  have hdel_bip : (P.deleteVertex r).ground.IsBipartite := by
    rw [ground_deleteVertex]
    exact isBipartite_induce hP {w : W | w ≠ r}
  exact hasSymmetricSpectrum_uniformRootedProduct S P r hS
    (hasSymmetricSpectrum_of_isBipartite hP) (hasSymmetricSpectrum_of_isBipartite hdel_bip)

private lemma isNClique_map_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {n : ℕ} {s : Finset V₁} (hs : G₁.IsNClique n s) (e : G₁ ≃g G₂) :
    G₂.IsNClique n (s.map e.toEquiv.toEmbedding) := by
  rw [isNClique_iff] at hs ⊢
  refine ⟨fun x hx y hy hne ↦ ?_, by simpa using hs.2⟩
  rcases Finset.mem_map.mp hx with ⟨a, ha, rfl⟩
  rcases Finset.mem_map.mp hy with ⟨b, hb, rfl⟩
  exact e.map_adj_iff.mpr (hs.1 ha hb fun hab ↦ hne (congrArg e hab))

/-- **General complete-center non-sign-symmetry lemma**: if `S` has complete ground graph
`K_n` with `n ≥ 3`, `S` is not sign-symmetric, and `P` has a bipartite ground graph (even on an
arbitrary possibly infinite vertex type `W`), then `S.uniformRootedProduct P r` is not
sign-symmetric. -/
theorem not_isSignSymmetric_uniformRootedProduct_of_complete {V W : Type*} [Fintype V]
    {S : SignedGraph V} (hV : 3 ≤ Fintype.card V) (hS_top : S.ground = ⊤)
    (hS_nsym : ¬ S.IsSignSymmetric) (P : SignedGraph W) (r : W)
    (hP : P.ground.IsBipartite) :
    ¬ (S.uniformRootedProduct P r).IsSignSymmetric := by
  classical
  intro hsym
  obtain ⟨e, hind⟩ := hsym.exists_iso_and_induce
  let sRoot : Set (V × W) := {p : V × W | p.2 = r}
  let c : Finset (V × W) :=
    Finset.univ.map ⟨fun v ↦ (v, r), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  have hground₁ : (S.uniformRootedProduct P r).ground =
      (⊤ : SimpleGraph V).uniformRootedProduct P.ground r := by
    rw [ground_uniformRootedProduct, hS_top]
  have hground₂ : (-(S.uniformRootedProduct P r)).ground =
      (⊤ : SimpleGraph V).uniformRootedProduct P.ground r := by rw [ground_neg, hground₁]
  have hc₁ : (S.uniformRootedProduct P r).ground.IsNClique (Fintype.card V) c := by
    rw [hground₁]; exact isNClique_top_uniformRootedProduct P.ground r
  have hc₂ : ((⊤ : SimpleGraph V).uniformRootedProduct P.ground r).IsNClique
      (Fintype.card V) (c.map e.toEquiv.toEmbedding) := by
    rw [← hground₂]; exact isNClique_map_iso hc₁ e
  have hcmap : c.map e.toEquiv.toEmbedding = c :=
    (isNClique_top_uniformRootedProduct_iff hV hP (c.map e.toEquiv.toEmbedding)).mp hc₂
  have hmem_c (p : V × W) : p ∈ c ↔ p ∈ sRoot := by
    simp only [c, sRoot, Finset.mem_map, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨fun ⟨v, hv⟩ ↦ by subst hv; rfl, fun hp ↦ ⟨p.1, Prod.ext rfl hp.symm⟩⟩
  have hroot_pres : ∀ p : V × W, p ∈ sRoot ↔ e p ∈ sRoot := fun p ↦ by
    rw [← hmem_c p, ← hmem_c (e p)]; conv_rhs => rw [← hcmap]
    exact (Finset.mem_map' e.toEquiv.toEmbedding).symm
  have hind_iso : ((S.uniformRootedProduct P r).induce sRoot).IsSwitchingIso
      ((-(S.uniformRootedProduct P r)).induce sRoot) := hind sRoot sRoot hroot_pres
  have hφ : S.IsSwitchingIso ((S.uniformRootedProduct P r).induce sRoot) :=
    IsSignedIso.isSwitchingIso ⟨S.uniformRootedProductRootSignedIso P r⟩
  have hφneg : ((-(S.uniformRootedProduct P r)).induce sRoot).IsSwitchingIso (-S) := by
    rw [induce_neg]
    exact (IsSignedIso.isSwitchingIso ⟨(S.uniformRootedProductRootSignedIso P r).neg⟩).symm
  exact hS_nsym (hφ.trans (hind_iso.trans hφneg))

/-- **Lemma 1 (Section 3.2)**: for any signed bipartite graph `P` with root `r`, the uniform
signed rooted product `sk8.uniformRootedProduct P r` is not sign-symmetric. -/
theorem not_isSignSymmetric_sk8_uniformRootedProduct {W : Type*} (P : SignedGraph W) (r : W)
    (hP : P.ground.IsBipartite) : ¬ (sk8.uniformRootedProduct P r).IsSignSymmetric :=
  not_isSignSymmetric_uniformRootedProduct_of_complete (S := sk8) (by decide) ground_sk8
    not_isSignSymmetric_sk8 P r hP

private lemma connected_top_of_nonempty {V : Type*} [Nonempty V] :
    (⊤ : SimpleGraph V).Connected where
  preconnected u v := by
    by_cases huv : u = v
    · subst huv; exact .refl _
    · exact Adj.reachable huv
  nonempty := inferInstance

/-- **Conclusion 1 (`SK_8` witness)**: for any finite connected signed bipartite graph `P` with
root `r`, `sk8.uniformRootedProduct P r` is connected, has a symmetric spectrum, and is not
sign-symmetric. -/
theorem sk8_uniformRootedProduct_witness {W : Type*} [Fintype W] (P : SignedGraph W) (r : W)
    (hconn : P.ground.Connected) (hbip : P.ground.IsBipartite) :
    (sk8.uniformRootedProduct P r).ground.Connected ∧
      (sk8.uniformRootedProduct P r).HasSymmetricSpectrum ∧
      ¬ (sk8.uniformRootedProduct P r).IsSignSymmetric := by
  have hsk8_conn : sk8.ground.Connected := by rw [ground_sk8]; exact connected_top_of_nonempty
  have hconn_prod : (sk8.uniformRootedProduct P r).ground.Connected := by
    rw [ground_uniformRootedProduct]; exact hsk8_conn.uniformRootedProduct hconn r
  exact ⟨hconn_prod, hasSymmetricSpectrum_uniformRootedProduct_of_isBipartite sk8 P r
      sk8_hasSymmetricSpectrum hbip, not_isSignSymmetric_sk8_uniformRootedProduct P r hbip⟩

private lemma connected_completeBipartiteGraph_unit_succ (n : ℕ) :
    (completeBipartiteGraph Unit (Fin (n + 1))).Connected where
  preconnected x y := by
    have hreach : ∀ z : Unit ⊕ Fin (n + 1),
        (completeBipartiteGraph Unit (Fin (n + 1))).Reachable (.inl ()) z := by
      rintro (⟨⟩ | j); · exact .refl _
      exact Adj.reachable (by simp)
    exact (hreach x).symm.trans (hreach y)
  nonempty := ⟨.inl ()⟩

/-- **Conclusion 1 (Infinite connected family from `SK_8`)**: for every `n : ℕ`, taking the
all-positive star `K_{1, n+1}^+` yields a connected non-sign-symmetric signed graph with symmetric
spectrum on at least `n` vertices. -/
theorem infinite_connected_nonSignSymmetric_symmetricSpectrum_sk8 :
    ∀ n : ℕ, ∃ (W : Type) (_ : Fintype W) (P : SignedGraph W) (r : W),
      n ≤ Fintype.card (Fin 8 × W) ∧ (sk8.uniformRootedProduct P r).ground.Connected ∧
        (sk8.uniformRootedProduct P r).HasSymmetricSpectrum ∧
        ¬ (sk8.uniformRootedProduct P r).IsSignSymmetric := by
  intro n
  refine ⟨Unit ⊕ Fin (n + 1), inferInstance,
    (completeBipartiteGraph Unit (Fin (n + 1))).toAllPos,
    (Sum.inl () : Unit ⊕ Fin (n + 1)), ?_, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, Fintype.card_unique]; omega
  · exact sk8_uniformRootedProduct_witness _ (Sum.inl ())
      (connected_completeBipartiteGraph_unit_succ n)
      (SimpleGraph.IsBipartite.completeBipartiteGraph Unit (Fin (n + 1)))

private lemma connected_completeBipartiteGraph_unit_of_pos {m : ℕ} (hm : 0 < m) :
    (completeBipartiteGraph Unit (Fin m)).Connected := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  exact connected_completeBipartiteGraph_unit_succ k

private lemma two_le_degree_uniformRootedProduct_star_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ} (hm : 2 ≤ m)
    (p : V × (Unit ⊕ Fin m)) :
    2 ≤ (G.uniformRootedProduct (completeBipartiteGraph Unit (Fin m)) (.inl ())).degree p ↔
      p.2 = .inl () := by
  let H := completeBipartiteGraph Unit (Fin m)
  let Q := G.uniformRootedProduct H (.inl ())
  rcases p with ⟨v, ⟨⟩ | j⟩
  · simp only [iff_true]
    let q₀ : V × (Unit ⊕ Fin m) := (v, .inr ⟨0, by omega⟩)
    let q₁ : V × (Unit ⊕ Fin m) := (v, .inr ⟨1, by omega⟩)
    have hq01 : q₀ ≠ q₁ := fun h ↦ by
      have h' := congrArg (fun x ↦ x.2) h; simp [q₀, q₁] at h'
    have hmem₀ : q₀ ∈ Q.neighborFinset (v, .inl ()) := by
      rw [mem_neighborFinset]; exact uniformRootedProduct_adj_same_fst.mpr (by simp [H])
    have hmem₁ : q₁ ∈ Q.neighborFinset (v, .inl ()) := by
      rw [mem_neighborFinset]; exact uniformRootedProduct_adj_same_fst.mpr (by simp [H])
    have hsub : {q₀, q₁} ⊆ Q.neighborFinset (v, .inl ()) := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hmem₀
      · rwa [Finset.mem_singleton.mp hx']
    rw [← card_neighborFinset_eq_degree, ← Finset.card_pair hq01]
    exact Finset.card_le_card hsub
  · have hnei : Q.neighborFinset (v, .inr j) = {(v, .inl ())} := by
      ext q
      rw [mem_neighborFinset, Finset.mem_singleton, uniformRootedProduct_adj_of_ne_root (by simp)]
      refine ⟨fun ⟨hq1, hH⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨rfl, by simp [H]⟩⟩
      rcases q with ⟨v', ⟨⟩ | j'⟩
      · exact congrArg (·, Sum.inl ()) hq1
      · simp [H] at hH
    have hdeg : Q.degree (v, .inr j) = 1 := by
      rw [← card_neighborFinset_eq_degree, hnei, Finset.card_singleton]
    change Q.degree (v, .inr j) ≥ 2 ↔ Sum.inr j = Sum.inl ()
    rw [hdeg]; simp

/-- **Conclusion 1 (General non-sign-symmetric center)**: for *any* finite signed graph `S`
having symmetric spectrum and failing to be sign-symmetric, and any `m ≥ 2`, the uniform rooted
product `S.uniformRootedProduct (completeBipartiteGraph Unit (Fin m)).toAllPos (.inl ())` has
`Fintype.card V * (1 + m)` vertices, has a symmetric spectrum, is not sign-symmetric (because
root vertices are characterized by having degree at least `2`), and is connected whenever
`S.ground` is connected. -/
theorem uniformRootedProduct_star_preserves_nonSignSymmetric {V : Type*} [Fintype V]
    (S : SignedGraph V) (hS_spec : S.HasSymmetricSpectrum) (hS_nsym : ¬ S.IsSignSymmetric)
    {m : ℕ} (hm : 2 ≤ m) :
    Fintype.card (V × (Unit ⊕ Fin m)) = Fintype.card V * (1 + m) ∧
      (S.uniformRootedProduct (completeBipartiteGraph Unit (Fin m)).toAllPos
        (.inl ())).HasSymmetricSpectrum ∧
      ¬ (S.uniformRootedProduct (completeBipartiteGraph Unit (Fin m)).toAllPos
          (.inl ())).IsSignSymmetric ∧
      (S.ground.Connected →
        (S.uniformRootedProduct (completeBipartiteGraph Unit (Fin m)).toAllPos
          (.inl ())).ground.Connected) := by
  let H := completeBipartiteGraph Unit (Fin m)
  let P : SignedGraph (Unit ⊕ Fin m) := H.toAllPos
  have hbip : P.ground.IsBipartite := SimpleGraph.IsBipartite.completeBipartiteGraph Unit (Fin m)
  refine ⟨by simp, hasSymmetricSpectrum_uniformRootedProduct_of_isBipartite S P (.inl ())
      hS_spec hbip, ?_, ?_⟩
  · let _ : DecidableEq V := Classical.typeDecidableEq V
    let _ : DecidableRel S.ground.Adj := Classical.decRel _
    intro hsym; obtain ⟨e, hind⟩ := hsym.exists_iso_and_induce
    have hgr₁ : (S.uniformRootedProduct P (.inl ())).ground =
        S.ground.uniformRootedProduct H (.inl ()) := by
      rw [ground_uniformRootedProduct, ground_toAllPos]
    have hgr₂ : (-(S.uniformRootedProduct P (.inl ()))).ground =
        S.ground.uniformRootedProduct H (.inl ()) := by rw [ground_neg, hgr₁]
    let eG : (S.ground.uniformRootedProduct H (.inl ())) ≃g
        (S.ground.uniformRootedProduct H (.inl ())) :=
      { toEquiv := e.toEquiv
        map_rel_iff' := by
          intro a b
          conv_lhs => rw [← hgr₂]
          conv_rhs => rw [← hgr₁]
          exact e.map_rel_iff }
    let sRoot : Set (V × (Unit ⊕ Fin m)) := {p | p.2 = .inl ()}
    have hroot_pres : ∀ p : V × (Unit ⊕ Fin m), p ∈ sRoot ↔ e p ∈ sRoot := fun p ↦ by
      have hdeg' : (S.ground.uniformRootedProduct H (.inl ())).degree (e p) =
          (S.ground.uniformRootedProduct H (.inl ())).degree p := eG.degree_eq p
      simp only [sRoot, Set.mem_ofPred_eq]
      rw [← two_le_degree_uniformRootedProduct_star_iff S.ground hm p,
        ← two_le_degree_uniformRootedProduct_star_iff S.ground hm (e p), hdeg']
    have hind_iso : ((S.uniformRootedProduct P (.inl ())).induce sRoot).IsSwitchingIso
        ((-(S.uniformRootedProduct P (.inl ()))).induce sRoot) := hind sRoot sRoot hroot_pres
    have hφ : S.IsSwitchingIso ((S.uniformRootedProduct P (.inl ())).induce sRoot) :=
      IsSignedIso.isSwitchingIso ⟨S.uniformRootedProductRootSignedIso P (.inl ())⟩
    have hφneg : ((-(S.uniformRootedProduct P (.inl ()))).induce sRoot).IsSwitchingIso (-S) := by
      rw [induce_neg]
      exact (IsSignedIso.isSwitchingIso
        ⟨(S.uniformRootedProductRootSignedIso P (.inl ())).neg⟩).symm
    exact hS_nsym (hφ.trans (hind_iso.trans hφneg))
  · intro hconn
    have hm_pos : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_two hm
    rw [ground_uniformRootedProduct, ground_toAllPos]
    exact hconn.uniformRootedProduct
      (connected_completeBipartiteGraph_unit_of_pos hm_pos) (.inl ())

/-! ### 3. Section 3.3: Cospectral Rooted Graphs, Proposition 3, Figure 2, and Ending Remark -/

/-- Two finite rooted simple graphs `(G, u)` and `(H, v)` are *cospectrally rooted* if `G` is
cospectral to `H` and `G - u` is cospectral to `H - v`. -/
def AreCospectrallyRooted {W₁ W₂ : Type*} [Fintype W₁] [DecidableEq W₁] [Fintype W₂]
    [DecidableEq W₂] (G : SimpleGraph W₁) [DecidableRel G.Adj] (u : W₁)
    (H : SimpleGraph W₂) [DecidableRel H.Adj] (v : W₂) : Prop :=
  G.AreCospectral H ∧
    (G.induce {w : W₁ | w ≠ u}).AreCospectral (H.induce {w : W₂ | w ≠ v})

theorem areCospectrallyRooted_def {W₁ W₂ : Type*} [Fintype W₁] [DecidableEq W₁] [Fintype W₂]
    [DecidableEq W₂] (G : SimpleGraph W₁) [DecidableRel G.Adj] (u : W₁)
    (H : SimpleGraph W₂) [DecidableRel H.Adj] (v : W₂) :
    AreCospectrallyRooted G u H v ↔
      G.AreCospectral H ∧
        (G.induce {w : W₁ | w ≠ u}).AreCospectral (H.induce {w : W₂ | w ≠ v}) := by rfl

/-- Two rooted simple graphs `(G, u)` and `(H, v)` are *rooted-isomorphic* if there exists a
graph isomorphism `e : G ≃g H` sending `u` to `v`. -/
def IsRootedIso {W₁ W₂ : Type*} (G : SimpleGraph W₁) (u : W₁) (H : SimpleGraph W₂) (v : W₂) :
    Prop :=
  ∃ e : G ≃g H, e u = v

theorem isRootedIso_def {W₁ W₂ : Type*} (G : SimpleGraph W₁) (u : W₁) (H : SimpleGraph W₂)
    (v : W₂) : IsRootedIso G u H v ↔ ∃ e : G ≃g H, e u = v := by rfl

/-- Rooted-isomorphic finite simple graphs are cospectrally rooted. -/
theorem IsRootedIso.areCospectrallyRooted {W₁ W₂ : Type*} [Fintype W₁] [DecidableEq W₁]
    [Fintype W₂] [DecidableEq W₂] {G : SimpleGraph W₁} [DecidableRel G.Adj] {u : W₁}
    {H : SimpleGraph W₂} [DecidableRel H.Adj] {v : W₂} (h : IsRootedIso G u H v) :
    AreCospectrallyRooted G u H v := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.areCospectral, ?_⟩
  have hsub : ∀ w : W₁, w ≠ u ↔ e w ≠ v := fun w ↦ by rw [← he]; exact e.injective.ne_iff.symm
  let eDel : G.induce {w : W₁ | w ≠ u} ≃g H.induce {w : W₂ | w ≠ v} :=
    { toFun := fun x ↦ ⟨e x.1, (hsub x.1).mp x.2⟩
      invFun := fun y ↦
        ⟨e.symm y.1, (hsub (e.symm y.1)).mpr (by rw [e.apply_symm_apply]; exact y.2)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_rel_iff' := e.map_adj_iff }
  exact eDel.areCospectral

/-- The *coiso condition* (Ending Remark) for unsigned rooted simple graphs: `(G, u)` and
`(H, v)` are either cospectrally rooted or rooted-isomorphic. -/
def IsRootedCoiso {W₁ W₂ : Type*} [Fintype W₁] [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂]
    (G : SimpleGraph W₁) [DecidableRel G.Adj] (u : W₁) (H : SimpleGraph W₂)
    [DecidableRel H.Adj] (v : W₂) : Prop :=
  AreCospectrallyRooted G u H v ∨ IsRootedIso G u H v

theorem isRootedCoiso_def {W₁ W₂ : Type*} [Fintype W₁] [DecidableEq W₁] [Fintype W₂]
    [DecidableEq W₂] (G : SimpleGraph W₁) [DecidableRel G.Adj] (u : W₁)
    (H : SimpleGraph W₂) [DecidableRel H.Adj] (v : W₂) :
    IsRootedCoiso G u H v ↔ AreCospectrallyRooted G u H v ∨ IsRootedIso G u H v := by rfl

/-- Since rooted isomorphism implies cospectral rootedness, `IsRootedCoiso` is equivalent to
`AreCospectrallyRooted`. -/
theorem isRootedCoiso_iff_areCospectrallyRooted {W₁ W₂ : Type*} [Fintype W₁] [DecidableEq W₁]
    [Fintype W₂] [DecidableEq W₂] (G : SimpleGraph W₁) [DecidableRel G.Adj] (u : W₁)
    (H : SimpleGraph W₂) [DecidableRel H.Adj] (v : W₂) :
    IsRootedCoiso G u H v ↔ AreCospectrallyRooted G u H v :=
  ⟨fun h ↦ h.elim id IsRootedIso.areCospectrallyRooted, Or.inl⟩

/-- Two finite rooted signed graphs `(P₁, r₁)` and `(P₂, r₂)` are *cospectrally rooted* if `P₁`
is cospectral to `P₂` and `P₁.deleteVertex r₁` is cospectral to `P₂.deleteVertex r₂`. -/
def SignedAreCospectrallyRooted {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (P₁ : SignedGraph W₁) (r₁ : W₁) (P₂ : SignedGraph W₂) (r₂ : W₂) : Prop := by
  classical exact P₁.AreCospectral P₂ ∧ (P₁.deleteVertex r₁).AreCospectral (P₂.deleteVertex r₂)

theorem signedAreCospectrallyRooted_def {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (P₁ : SignedGraph W₁) (r₁ : W₁) (P₂ : SignedGraph W₂) (r₂ : W₂) :
    SignedAreCospectrallyRooted P₁ r₁ P₂ r₂ ↔ by
      classical
      exact P₁.AreCospectral P₂ ∧ (P₁.deleteVertex r₁).AreCospectral (P₂.deleteVertex r₂) := by
  rfl

/-- Two rooted signed graphs `(P₁, r₁)` and `(P₂, r₂)` are *rooted-isomorphic* if there exists a
signed isomorphism `φ : SignedIso P₁ P₂` sending `r₁` to `r₂`. -/
def IsSignedRootedIso {W₁ W₂ : Type*} (P₁ : SignedGraph W₁) (r₁ : W₁)
    (P₂ : SignedGraph W₂) (r₂ : W₂) : Prop :=
  ∃ φ : SignedIso P₁ P₂, φ r₁ = r₂

theorem isSignedRootedIso_def {W₁ W₂ : Type*} (P₁ : SignedGraph W₁) (r₁ : W₁)
    (P₂ : SignedGraph W₂) (r₂ : W₂) :
    IsSignedRootedIso P₁ r₁ P₂ r₂ ↔ ∃ φ : SignedIso P₁ P₂, φ r₁ = r₂ := by rfl

/-- Signed rooted-isomorphic finite signed graphs are cospectrally rooted. -/
theorem IsSignedRootedIso.signedAreCospectrallyRooted {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    {P₁ : SignedGraph W₁} {r₁ : W₁} {P₂ : SignedGraph W₂} {r₂ : W₂}
    (h : IsSignedRootedIso P₁ r₁ P₂ r₂) :
    SignedAreCospectrallyRooted P₁ r₁ P₂ r₂ := by
  classical
  obtain ⟨φ, hr⟩ := h
  refine ⟨φ.areCospectral, ?_⟩
  have hsub : ∀ w : W₁, w ∈ {x : W₁ | x ≠ r₁} ↔ φ w ∈ {y : W₂ | y ≠ r₂} := fun w ↦ by
    simp only [Set.mem_ofPred_eq, ← hr]
    exact φ.toIso.injective.ne_iff.symm
  exact (φ.induce {x : W₁ | x ≠ r₁} {y : W₂ | y ≠ r₂} hsub).areCospectral

/-- The signed *coiso condition* (Ending Remark): `(P₁, r₁)` and `(P₂, r₂)` are either signed
cospectrally rooted or signed rooted-isomorphic. -/
def IsSignedRootedCoiso {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (P₁ : SignedGraph W₁) (r₁ : W₁) (P₂ : SignedGraph W₂) (r₂ : W₂) : Prop :=
  SignedAreCospectrallyRooted P₁ r₁ P₂ r₂ ∨ IsSignedRootedIso P₁ r₁ P₂ r₂

theorem isSignedRootedCoiso_def {W₁ W₂ : Type*} [Fintype W₁] [Fintype W₂]
    (P₁ : SignedGraph W₁) (r₁ : W₁) (P₂ : SignedGraph W₂) (r₂ : W₂) :
    IsSignedRootedCoiso P₁ r₁ P₂ r₂ ↔
      SignedAreCospectrallyRooted P₁ r₁ P₂ r₂ ∨ IsSignedRootedIso P₁ r₁ P₂ r₂ := by rfl

/-- Since signed rooted isomorphism implies signed cospectral rootedness, `IsSignedRootedCoiso` is
equivalent to `SignedAreCospectrallyRooted`. -/
theorem isSignedRootedCoiso_iff_signedAreCospectrallyRooted {W₁ W₂ : Type*} [Fintype W₁]
    [Fintype W₂] (P₁ : SignedGraph W₁) (r₁ : W₁) (P₂ : SignedGraph W₂) (r₂ : W₂) :
    IsSignedRootedCoiso P₁ r₁ P₂ r₂ ↔ SignedAreCospectrallyRooted P₁ r₁ P₂ r₂ :=
  ⟨fun h ↦ h.elim id IsSignedRootedIso.signedAreCospectrallyRooted, Or.inl⟩

private lemma areCospectral_toAllNeg_of_areCospectral {W₁ W₂ : Type*} [Fintype W₁]
    [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂] {G : SimpleGraph W₁} [DecidableRel G.Adj]
    {H : SimpleGraph W₂} [DecidableRel H.Adj] (h : G.AreCospectral H) :
    G.toAllNeg.AreCospectral H.toAllNeg := by
  have hpos : G.toAllPos.spectrumMultiset = H.toAllPos.spectrumMultiset :=
    (SignedGraph.areCospectral_def _ _).mp (areCospectral_toAllPos_iff.mpr h)
  rw [SignedGraph.areCospectral_def, ← neg_toAllPos G, ← neg_toAllPos H,
    spectrumMultiset_neg, spectrumMultiset_neg, hpos]

/-- Cospectrally rooted unsigned graphs lift to cospectrally rooted all-positive signed graphs. -/
theorem AreCospectrallyRooted.toAllPos {W₁ W₂ : Type*} [Fintype W₁] [DecidableEq W₁]
    [Fintype W₂] [DecidableEq W₂] {G : SimpleGraph W₁} [DecidableRel G.Adj] {u : W₁}
    {H : SimpleGraph W₂} [DecidableRel H.Adj] {v : W₂} (h : AreCospectrallyRooted G u H v) :
    SignedAreCospectrallyRooted G.toAllPos u H.toAllPos v := by
  classical
  refine ⟨areCospectral_toAllPos_iff.mpr h.1, ?_⟩
  rw [deleteVertex_toAllPos, deleteVertex_toAllPos]
  convert areCospectral_toAllPos_iff.mpr h.2

/-- Cospectrally rooted unsigned graphs lift to cospectrally rooted all-negative signed graphs. -/
theorem AreCospectrallyRooted.toAllNeg {W₁ W₂ : Type*} [Fintype W₁] [DecidableEq W₁]
    [Fintype W₂] [DecidableEq W₂] {G : SimpleGraph W₁} [DecidableRel G.Adj] {u : W₁}
    {H : SimpleGraph W₂} [DecidableRel H.Adj] {v : W₂} (h : AreCospectrallyRooted G u H v) :
    SignedAreCospectrallyRooted G.toAllNeg u H.toAllNeg v := by
  classical
  refine ⟨areCospectral_toAllNeg_of_areCospectral h.1, ?_⟩
  rw [deleteVertex_toAllNeg, deleteVertex_toAllNeg]
  convert areCospectral_toAllNeg_of_areCospectral h.2

/-- **Ending Remark (Signed heterogeneous generalization)**: if `P₁ v` and `P₂ v` satisfy the
signed coiso condition at `r₁ v` and `r₂ v` for every vertex `v` of `S`, then
`S.rootedProduct P₁ r₁` and `S.rootedProduct P₂ r₂` are cospectral. -/
theorem areCospectral_rootedProduct_of_signedCoiso {V : Type*} {W₁ W₂ : V → Type*} [Fintype V]
    [∀ v, Fintype (W₁ v)] [∀ v, Fintype (W₂ v)] (S : SignedGraph V)
    (P₁ : ∀ v, SignedGraph (W₁ v)) (r₁ : ∀ v, W₁ v)
    (P₂ : ∀ v, SignedGraph (W₂ v)) (r₂ : ∀ v, W₂ v)
    (hcoiso : ∀ v, IsSignedRootedCoiso (P₁ v) (r₁ v) (P₂ v) (r₂ v)) :
    (S.rootedProduct P₁ r₁).AreCospectral (S.rootedProduct P₂ r₂) := by
  classical
  rw [areCospectral_iff_charpoly_eq, charpoly_signed_rootedProduct, charpoly_signed_rootedProduct]
  have hmat : S.godsilMcKayMatrix P₁ r₁ = S.godsilMcKayMatrix P₂ r₂ := by
    refine Matrix.ext fun u v ↦ ?_
    have hcos := (isSignedRootedCoiso_iff_signedAreCospectrallyRooted _ _ _ _).mp (hcoiso u)
    have hdiag : (P₁ u).charpoly = (P₂ u).charpoly := areCospectral_iff_charpoly_eq.mp hcos.1
    have hdel : ((P₁ u).deleteVertex (r₁ u)).charpoly =
        ((P₂ u).deleteVertex (r₂ u)).charpoly :=
      areCospectral_iff_charpoly_eq.mp hcos.2
    rw [SignedGraph.godsilMcKayMatrix_apply, SignedGraph.godsilMcKayMatrix_apply]
    split_ifs with huv
    · exact hdiag
    · rw [hdel]
  exact congrArg Matrix.det hmat

/-- **Ending Remark (All-positive heterogeneous coiso)**: if `(H₁ v, r₁ v)` and `(H₂ v, r₂ v)`
satisfy the unsigned coiso condition for every `v`, then
`S.rootedProduct (fun v ↦ (H₁ v).toAllPos) r₁` and
`S.rootedProduct (fun v ↦ (H₂ v).toAllPos) r₂` are cospectral. -/
theorem areCospectral_rootedProduct_toAllPos_of_coiso {V : Type*} {W₁ W₂ : V → Type*}
    [Fintype V] [∀ v, Fintype (W₁ v)] [∀ v, DecidableEq (W₁ v)]
    [∀ v, Fintype (W₂ v)] [∀ v, DecidableEq (W₂ v)]
    (S : SignedGraph V) (H₁ : ∀ v, SimpleGraph (W₁ v)) [∀ v, DecidableRel (H₁ v).Adj]
    (r₁ : ∀ v, W₁ v) (H₂ : ∀ v, SimpleGraph (W₂ v)) [∀ v, DecidableRel (H₂ v).Adj]
    (r₂ : ∀ v, W₂ v)
    (hcoiso : ∀ v, IsRootedCoiso (H₁ v) (r₁ v) (H₂ v) (r₂ v)) :
    (S.rootedProduct (fun v ↦ (H₁ v).toAllPos) r₁).AreCospectral
      (S.rootedProduct (fun v ↦ (H₂ v).toAllPos) r₂) :=
  areCospectral_rootedProduct_of_signedCoiso S _ r₁ _ r₂ fun v ↦
    Or.inl ((isRootedCoiso_iff_areCospectrallyRooted _ _ _ _).mp (hcoiso v)).toAllPos

/-- **Ending Remark (All-negative heterogeneous coiso)**: if `(H₁ v, r₁ v)` and `(H₂ v, r₂ v)`
satisfy the unsigned coiso condition for every `v`, then
`S.rootedProduct (fun v ↦ (H₁ v).toAllNeg) r₁` and
`S.rootedProduct (fun v ↦ (H₂ v).toAllNeg) r₂` are cospectral. -/
theorem areCospectral_rootedProduct_toAllNeg_of_coiso {V : Type*} {W₁ W₂ : V → Type*}
    [Fintype V] [∀ v, Fintype (W₁ v)] [∀ v, DecidableEq (W₁ v)]
    [∀ v, Fintype (W₂ v)] [∀ v, DecidableEq (W₂ v)]
    (S : SignedGraph V) (H₁ : ∀ v, SimpleGraph (W₁ v)) [∀ v, DecidableRel (H₁ v).Adj]
    (r₁ : ∀ v, W₁ v) (H₂ : ∀ v, SimpleGraph (W₂ v)) [∀ v, DecidableRel (H₂ v).Adj]
    (r₂ : ∀ v, W₂ v)
    (hcoiso : ∀ v, IsRootedCoiso (H₁ v) (r₁ v) (H₂ v) (r₂ v)) :
    (S.rootedProduct (fun v ↦ (H₁ v).toAllNeg) r₁).AreCospectral
      (S.rootedProduct (fun v ↦ (H₂ v).toAllNeg) r₂) :=
  areCospectral_rootedProduct_of_signedCoiso S _ r₁ _ r₂ fun v ↦
    Or.inl ((isRootedCoiso_iff_areCospectrallyRooted _ _ _ _).mp (hcoiso v)).toAllNeg

/-- **Proposition 3 (, Section 3.3)**: for any finite signed graph `S` and any
cospectrally rooted finite graphs `(G, u)` and `(H, v)`, the uniform signed rooted products
`S.uniformRootedProduct G.toAllPos u` and `S.uniformRootedProduct H.toAllPos v` are cospectral. -/
theorem areCospectral_uniformRootedProduct_toAllPos {V W₁ W₂ : Type*} [Fintype V] [Fintype W₁]
    [DecidableEq W₁] [Fintype W₂] [DecidableEq W₂] (S : SignedGraph V)
    (G : SimpleGraph W₁) [DecidableRel G.Adj] (u : W₁)
    (H : SimpleGraph W₂) [DecidableRel H.Adj] (v : W₂)
    (hcos : AreCospectrallyRooted G u H v) :
    (S.uniformRootedProduct G.toAllPos u).AreCospectral
      (S.uniformRootedProduct H.toAllPos v) :=
  (S.uniformRootedProductSignedIso G.toAllPos u).areCospectral.trans
    ((areCospectral_rootedProduct_toAllPos_of_coiso S _ _ _ _ fun _ ↦ Or.inl hcos).trans
      (S.uniformRootedProductSignedIso H.toAllPos v).symm.areCospectral)

/-- **Figure 2 (, Section 3.3)**: `(fig2G, fig2RootU)` and `(fig2H, fig2RootV)` are
cospectrally rooted. -/
theorem areCospectrallyRooted_fig2G_fig2H :
    AreCospectrallyRooted fig2G fig2RootU fig2H fig2RootV :=
  ⟨areCospectral_fig2G_fig2H, areCospectral_fig2G_delete_fig2H_delete⟩

/-- For any connected signed graph `S`, `S.uniformRootedProduct fig2G.toAllPos fig2RootU` and
`S.uniformRootedProduct fig2H.toAllPos fig2RootV` are not switching-isomorphic (the former has
isolated vertices `(v, 6)` and is disconnected, whereas the latter is connected). -/
theorem not_isSwitchingIso_uniformRootedProduct_fig2_of_connected {V : Type*}
    (S : SignedGraph V) (hS : S.ground.Connected) :
    ¬ (S.uniformRootedProduct fig2G.toAllPos fig2RootU).IsSwitchingIso
        (S.uniformRootedProduct fig2H.toAllPos fig2RootV) := by
  intro hiso
  obtain ⟨e⟩ := hiso.ground_nonempty_iso
  have hconnH : (S.uniformRootedProduct fig2H.toAllPos fig2RootV).ground.Connected := by
    rw [ground_uniformRootedProduct, ground_toAllPos]
    exact hS.uniformRootedProduct fig2H_connected fig2RootV
  have hconnG : (S.uniformRootedProduct fig2G.toAllPos fig2RootU).ground.Connected :=
    e.connected_iff.mpr hconnH
  obtain ⟨v₀⟩ := hS.nonempty
  obtain ⟨w⟩ := hconnG.preconnected (v₀, 6) (v₀, 0)
  cases w with
  | cons hadj _ =>
    rw [ground_uniformRootedProduct, ground_toAllPos,
      uniformRootedProduct_adj_of_ne_root (by simp [fig2RootU_def])] at hadj
    exact not_adj_fig2G_six_left _ hadj.2

/-- **Figure 2 cospectral non-switching-isomorphic witnesses**: instantiating Proposition 3 on
both `sk8` and `K₂⁺ = (⊤ : SimpleGraph (Fin 2)).toAllPos` produces pairs of cospectral signed
graphs that are not switching-isomorphic. -/
theorem not_isSwitchingIso_uniformRootedProduct_fig2 :
    ((sk8.uniformRootedProduct fig2G.toAllPos fig2RootU).AreCospectral
        (sk8.uniformRootedProduct fig2H.toAllPos fig2RootV) ∧
      ¬ (sk8.uniformRootedProduct fig2G.toAllPos fig2RootU).IsSwitchingIso
          (sk8.uniformRootedProduct fig2H.toAllPos fig2RootV)) ∧
    ((((⊤ : SimpleGraph (Fin 2)).toAllPos).uniformRootedProduct fig2G.toAllPos
          fig2RootU).AreCospectral
        (((⊤ : SimpleGraph (Fin 2)).toAllPos).uniformRootedProduct fig2H.toAllPos fig2RootV) ∧
      ¬ (((⊤ : SimpleGraph (Fin 2)).toAllPos).uniformRootedProduct fig2G.toAllPos
            fig2RootU).IsSwitchingIso
          (((⊤ : SimpleGraph (Fin 2)).toAllPos).uniformRootedProduct fig2H.toAllPos
            fig2RootV)) := by
  have hsk8_conn : sk8.ground.Connected := by
    rw [ground_sk8]
    exact connected_top_of_nonempty
  have hk2_conn : ((⊤ : SimpleGraph (Fin 2)).toAllPos).ground.Connected :=
    connected_top_of_nonempty
  refine ⟨⟨areCospectral_uniformRootedProduct_toAllPos sk8 fig2G fig2RootU fig2H fig2RootV
      areCospectrallyRooted_fig2G_fig2H,
    not_isSwitchingIso_uniformRootedProduct_fig2_of_connected sk8 hsk8_conn⟩,
    ⟨areCospectral_uniformRootedProduct_toAllPos ((⊤ : SimpleGraph (Fin 2)).toAllPos)
        fig2G fig2RootU fig2H fig2RootV areCospectrallyRooted_fig2G_fig2H,
      not_isSwitchingIso_uniformRootedProduct_fig2_of_connected _ hk2_conn⟩⟩

section HeterogeneousWitness

/-- Fiber simple graph family on `Bool`: `G₀` at `true` and `K₁` at `false`. -/
abbrev heteroFig2Graph (G₀ : SimpleGraph (Fin 7)) (b : Bool) :
    SimpleGraph (cond b (Fin 7) (Fin 1)) :=
  Bool.casesOn b ⊤ G₀

/-- Fiber root family on `Bool`: `r₀` at `true` and `0 : Fin 1` at `false`. -/
abbrev heteroFig2Root (r₀ : Fin 7) (b : Bool) : cond b (Fin 7) (Fin 1) :=
  Bool.casesOn b (0 : Fin 1) r₀

/-- First heterogeneous signed rooted product on `K₂⁺` attaching `(fig2G⁺, fig2RootU)` at `true`
and `(K₁⁺, 0)` at `false`. -/
noncomputable def heteroFig2Product₁ : SignedGraph (Σ b : Bool, cond b (Fin 7) (Fin 1)) :=
  ((⊤ : SimpleGraph Bool).toAllPos).rootedProduct
    (fun b ↦ (heteroFig2Graph fig2G b).toAllPos) (heteroFig2Root fig2RootU)

theorem heteroFig2Product₁_def :
    heteroFig2Product₁ =
      ((⊤ : SimpleGraph Bool).toAllPos).rootedProduct
        (fun b ↦ (heteroFig2Graph fig2G b).toAllPos) (heteroFig2Root fig2RootU) := by rfl

/-- Second heterogeneous signed rooted product on `K₂⁺` attaching `(fig2H⁺, fig2RootV)` at `true`
and `(K₁⁺, 0)` at `false`. -/
noncomputable def heteroFig2Product₂ : SignedGraph (Σ b : Bool, cond b (Fin 7) (Fin 1)) :=
  ((⊤ : SimpleGraph Bool).toAllPos).rootedProduct
    (fun b ↦ (heteroFig2Graph fig2H b).toAllPos) (heteroFig2Root fig2RootV)

theorem heteroFig2Product₂_def :
    heteroFig2Product₂ =
      ((⊤ : SimpleGraph Bool).toAllPos).rootedProduct
        (fun b ↦ (heteroFig2Graph fig2H b).toAllPos) (heteroFig2Root fig2RootV) := by rfl

private lemma connected_rootedProduct {V : Type*} {W : V → Type*} {G : SimpleGraph V}
    {H : ∀ v, SimpleGraph (W v)} (hG : G.Connected) (hH : ∀ v, (H v).Connected) (r : ∀ v, W v) :
    (G.rootedProduct H r).Connected where
  preconnected := fun ⟨v₁, w₁⟩ ⟨v₂, w₂⟩ ↦ by
    let f : ∀ v, H v →g G.rootedProduct H r := fun v ↦
      ⟨fun w ↦ ⟨v, w⟩, rootedProduct_adj_mk_same.mpr⟩
    let g : G →g G.rootedProduct H r := ⟨fun v ↦ ⟨v, r v⟩, rootedProduct_adj_root.mpr⟩
    exact ((hH v₁).preconnected w₁ (r v₁)).map (f v₁) |>.trans
      (((hG.preconnected v₁ v₂).map g).trans (((hH v₂).preconnected (r v₂) w₂).map (f v₂)))
  nonempty := let ⟨v₀⟩ := hG.nonempty; ⟨⟨v₀, r v₀⟩⟩

/-- Scoped `Fintype` instance for the `Bool`-indexed fiber types `cond b (Fin 7) (Fin 1)`. -/
scoped instance instFintypeBoolCondSevenOne : ∀ b : Bool, Fintype (cond b (Fin 7) (Fin 1))
  | true => inferInstanceAs (Fintype (Fin 7))
  | false => inferInstanceAs (Fintype (Fin 1))

/-- **Ending Remark concrete heterogeneous witness**: `heteroFig2Product₁` and
`heteroFig2Product₂` are cospectral yet not switching-isomorphic. -/
theorem heteroFig2Product_witness :
    heteroFig2Product₁.AreCospectral heteroFig2Product₂ ∧
      ¬ heteroFig2Product₁.IsSwitchingIso heteroFig2Product₂ := by
  have hcos : heteroFig2Product₁.AreCospectral heteroFig2Product₂ := by
    let _ : ∀ b : Bool, DecidableEq (cond b (Fin 7) (Fin 1)) :=
      fun _ ↦ Classical.typeDecidableEq _
    let _ : ∀ b : Bool, DecidableRel (heteroFig2Graph fig2G b).Adj :=
      fun _ ↦ Classical.decRel _
    let _ : ∀ b : Bool, DecidableRel (heteroFig2Graph fig2H b).Adj :=
      fun _ ↦ Classical.decRel _
    rw [heteroFig2Product₁_def, heteroFig2Product₂_def]
    refine areCospectral_rootedProduct_toAllPos_of_coiso
      ((⊤ : SimpleGraph Bool).toAllPos) _ _ _ _ fun b ↦ ?_
    cases b
    · exact Or.inr ⟨Iso.refl, rfl⟩
    · exact Or.inl (by convert areCospectrallyRooted_fig2G_fig2H <;> rfl)
  refine ⟨hcos, fun hiso ↦ ?_⟩
  obtain ⟨e⟩ := hiso.ground_nonempty_iso
  have hconn₂ : heteroFig2Product₂.ground.Connected := by
    rw [heteroFig2Product₂_def, ground_rootedProduct, ground_toAllPos]
    refine connected_rootedProduct connected_top_of_nonempty (fun b ↦ ?_) _
    cases b
    · exact connected_top_of_nonempty (V := Fin 1)
    · exact fig2H_connected
  have hconn₁ : heteroFig2Product₁.ground.Connected := e.connected_iff.mpr hconn₂
  obtain ⟨w⟩ := hconn₁.preconnected ⟨true, (6 : Fin 7)⟩ ⟨false, (0 : Fin 1)⟩
  cases w with
  | @cons _ b _ hadj _ =>
    rw [heteroFig2Product₁_def, ground_rootedProduct, rootedProduct_adj] at hadj
    rcases hadj with ⟨heq, hadjH⟩ | ⟨_, h6, _⟩
    · rcases b with ⟨i, x⟩
      dsimp only at heq hadjH
      subst heq
      exact not_adj_fig2G_six_left _ hadjH
    · dsimp only [heteroFig2Root] at h6
      rw [fig2RootU_def] at h6
      exact absurd (Fin.val_eq_of_eq h6) (by decide)

end HeterogeneousWitness

end Papers.arxiv_1909_06821

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Bezhanishvili, Jim de Groot, Yde
   Venema, "Coalgebraic Geometric Logic: Basic Theory", arXiv:1903.08837,
   https://arxiv.org/abs/1903.08837, DOI: https://doi.org/10.46298/LMCS-18(4:10)2022. Original
   paper copyright (c) 2019 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1903_08837.VietorisFrame
public import PaperLib.Order.Frame.CompletelyRegularIdeal
import all Papers.arxiv_1903_08837.AxiomsCompleteness
import all Papers.arxiv_1903_08837.VietorisFrame

/-!
# Vietoris Locale Duality and Completeness for Normal Geometric Modal Logic

Formalizes Vietoris duality for compact Hausdorff spaces and soundness and completeness of normal
geometric modal logic `N` from Section 5 (Example 5.5, Example 5.15) of
`cgl-lmcs-revision1.tex` (`arXiv:1903.08837v7`): the objectwise homeomorphism `vietorisDualHomeo`,
the natural frame isomorphism `vietorisEta`, invertibility of the soundness natural transformation
(`soundNatTrans_viet_isIso`), and soundness, completeness, consistency, and non-vacuity of `N` with
respect to `vietorisCompHaus`-coalgebras (`vietoris_gml_sound_and_complete`).

## Main definitions

- `vietZeta`, `vietTheta`, `vietorisDualHomeo`: objectwise homeomorphism
  `Locale.PT (VietorisFrame (Opens X)) ≃ₜ Compacts X`.
- `vietorisEta`, `vietorisEtaNatIso`: natural isomorphism `V(Ω X) ≅ Ω(V_kh X)` in `Frm` and
  `KRFrmCatᵒᵖ`.

## Main results

- `vietZeta_inter_iff`, `vietZeta_subset_iff`, `vietTheta_vietZeta`, `vietZeta_vietTheta`:
  characterizations and inverse identities for Vietoris duality.
- `vietorisEta_naturality`, `axFunctor_viet_preserves_KRFrmProp`, `rhoApp_eq_vietorisEta`,
  `soundNatTrans_viet_isIso`: naturality of `vietorisEta` and invertibility of `ρ_Y`.
- `vietoris_gml_sound`, `vietoris_gml_complete`, `vietoris_gml_sound_and_complete`,
  `vietoris_gml_consistent`, `vietoris_gml_nontrivial_model_witness`: soundness, completeness
  (Example 5.15), consistency, and non-vacuity of normal geometric modal logic `N` wrt
  `vietorisCompHaus`-coalgebras.

## Source correspondence

- `cgl-lmcs-revision1.tex` (`arXiv:1903.08837v7`, §5.1–§5.2):
  Example 5.5 (`L1867-1871`), Example 5.15 (`L2150-2157`).

## Formalization notes

None.

## References

- Nick Bezhanishvili, Jim de Groot, Yde Venema, *Coalgebraic Geometric Logic: Basic Theory*,
  `arXiv:1903.08837v7`, LMCS 18(4:10), 2022, DOI: `10.46298/LMCS-18(4:10)2022`.
- J. M. Dunn, *Positive Modal Logic*, Studia Logica 55 (1995), 301–317.
- P. T. Johnstone, *Vietoris locales and localic semilattices*, Continuous Lattices and Their
  Applications, Dekker, 1985, pp. 155–180.
- E. Michael, *Topologies on spaces of subsets*, Trans. Amer. Math. Soc. 71 (1951), 152–182.
- B. Banaschewski and C. J. Mulvey, *Stone–Čech compactifications of locales I*, Houston J. Math.
  6 (1980), 301–312.
-/

public section

namespace Papers.arxiv_1903_08837

open CategoryTheory Order TopologicalSpace Locale

universe u v u_Ψ

private lemma directedOn_exists_upper_finset {α : Type*} [Preorder α] {A : Set α}
    (hAne : A.Nonempty) (hAdir : DirectedOn (· ≤ ·) A) (F : Finset α)
    (hFA : (F : Set α) ⊆ A) : ∃ b ∈ A, ∀ c ∈ F, c ≤ b := by
  classical
  induction F using Finset.induction_on with
  | empty => obtain ⟨b, hb⟩ := hAne; exact ⟨b, hb, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert a s _ ih =>
    obtain ⟨b₀, hb₀A, hb₀⟩ := ih fun x hx ↦ hFA (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))
    obtain ⟨b, hbA, hab, hb₀b⟩ :=
      hAdir a (hFA (Finset.mem_coe.mpr (Finset.mem_insert_self a s))) b₀ hb₀A
    exact ⟨b, hbA, fun c hc ↦ (Finset.mem_insert.mp hc).elim (· ▸ hab) fun h ↦ (hb₀ c h).trans hb₀b⟩

/-! ### Objectwise duality `pt(V(opn X)) ≃ₜ Compacts X` -/

section ObjectwiseDuality

/-- Map `ζ : pt(V(opn X)) → Compacts X` sending a localic point `p` to the closed (hence compact)
set `{ x : X | ∀ a : Opens X, x ∈ a → p (◇ a) }`. -/
def vietZeta (X : CompHaus.{u}) (p : PT (VietorisFrame (Opens X))) : Compacts X where
  carrier := { x : X | ∀ a : Opens X, x ∈ a → p (VietorisFrame.diamond a) }
  isCompact' := by
    refine IsClosed.isCompact (isOpen_compl_iff.mp ?_)
    have hcompl :
        ({ x : X | ∀ a : Opens X, x ∈ a → p (VietorisFrame.diamond a) }ᶜ : Set X) =
          ⋃ a ∈ { a : Opens X | ¬ p (VietorisFrame.diamond a) }, (a : Set X) := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨a, hxa, hpa⟩ ↦ ⟨a, hpa, hxa⟩, fun ⟨a, hpa, hxa⟩ ↦ ⟨a, hxa, hpa⟩⟩
    rw [hcompl]; exact isOpen_biUnion fun a _ ↦ a.isOpen

@[simp]
theorem mem_vietZeta_iff (X : CompHaus.{u}) (p : PT (VietorisFrame (Opens X))) (x : X) :
    x ∈ vietZeta X p ↔ ∀ a : Opens X, x ∈ a → p (VietorisFrame.diamond a) := Iff.rfl

/-- Intersection characterization of `vietZeta`: `K_p ∩ a ≠ ∅ ↔ p (◇ a)`. -/
theorem vietZeta_inter_iff (X : CompHaus.{u}) (p : PT (VietorisFrame (Opens X))) (a : Opens X) :
    ((vietZeta X p : Set X) ∩ a).Nonempty ↔ p (VietorisFrame.diamond a) := by
  refine ⟨fun ⟨x, hxZ, hxa⟩ ↦ hxZ a hxa, fun hpa ↦ ?_⟩
  by_contra hne
  let S : Set (Opens X) := { b : Opens X | b ≤ a ∧ ¬ p (VietorisFrame.diamond b) }
  have hSne : S.Nonempty := ⟨⊥, bot_le, fun h ↦ by
    rw [VietorisFrame.diamond_bot, map_bot] at h; exact h⟩
  have hSdir : DirectedOn (· ≤ ·) S := fun b₁ hb₁ b₂ hb₂ ↦ ⟨b₁ ⊔ b₂, ⟨sup_le hb₁.1 hb₂.1,
    fun hsup ↦ by
      rw [VietorisFrame.diamond_sup, map_sup] at hsup
      exact hsup.elim hb₁.2 hb₂.2⟩, le_sup_left, le_sup_right⟩
  have ha_eq : a = sSup S := by
    refine le_antisymm (fun x hxa ↦ ?_) (sSup_le fun _ hb ↦ hb.1)
    have hxZ : x ∉ vietZeta X p := fun hx ↦ hne ⟨x, hx, hxa⟩
    rw [mem_vietZeta_iff, not_forall] at hxZ
    obtain ⟨c, hxc, hpc⟩ := by simpa only [not_imp] using hxZ
    have hbc : a ⊓ c ∈ S := ⟨inf_le_left, fun h ↦
      hpc (OrderHomClass.mono p (VietorisFrame.diamond_mono inf_le_right) h)⟩
    exact Opens.mem_sSup.mpr ⟨a ⊓ c, hbc, hxa, hxc⟩
  have hsup : p (VietorisFrame.diamond (sSup S)) := ha_eq ▸ hpa
  rw [VietorisFrame.diamond_sSup_directed hSne hSdir] at hsup
  simp only [map_iSup, iSup_Prop_eq, exists_prop] at hsup
  obtain ⟨b, hbS, hpb⟩ := hsup
  exact hbS.2 hpb

/-- Inclusion characterization of `vietZeta`: `K_p ⊆ a ↔ p (□ a)`. -/
theorem vietZeta_subset_iff (X : CompHaus.{u}) (p : PT (VietorisFrame (Opens X))) (a : Opens X) :
    (vietZeta X p : Set X) ⊆ a ↔ p (VietorisFrame.box a) := by
  refine ⟨fun hsub ↦ ?_, fun hpa ↦ ?_⟩
  · let S : Set (Opens X) := { b : Opens X | ¬ p (VietorisFrame.diamond b) }
    have hcov : (a : Set X)ᶜ ⊆ ⋃ b ∈ S, (b : Set X) := by
      intro x hxa
      have hxZ : x ∉ vietZeta X p := fun hx ↦ hxa (hsub hx)
      rw [mem_vietZeta_iff, not_forall] at hxZ
      obtain ⟨b, hxb, hpb⟩ := by simpa only [not_imp] using hxZ
      exact Set.mem_iUnion₂.mpr ⟨b, hpb, hxb⟩
    obtain ⟨F, hFS, hFfin, haF⟩ :=
      a.isOpen.isClosed_compl.isCompact.elim_finite_subcover_image (fun b _ ↦ b.isOpen) hcov
    classical
    let b₀ : Opens X := hFfin.toFinset.sup id
    have hnb₀ : ¬ p (VietorisFrame.diamond b₀) := by
      have hfin : ∀ G : Finset (Opens X), (∀ b ∈ G, ¬ p (VietorisFrame.diamond b)) →
          ¬ p (VietorisFrame.diamond (G.sup id)) := by
        intro G
        induction G using Finset.induction_on with
        | empty =>
          intro _ hbot; rw [Finset.sup_empty, VietorisFrame.diamond_bot, map_bot] at hbot
          exact hbot
        | insert b G _ ih =>
          intro hG hsup; rw [Finset.sup_insert, id_eq, VietorisFrame.diamond_sup, map_sup] at hsup
          exact hsup.elim (hG b (Finset.mem_insert_self b G))
            (ih fun c hc ↦ hG c (Finset.mem_insert_of_mem hc))
      exact hfin hFfin.toFinset fun b hb ↦ hFS (hFfin.mem_toFinset.mp hb)
    have hab₀ : a ⊔ b₀ = ⊤ := Opens.ext (Set.eq_univ_iff_forall.mpr fun x ↦ by
      by_cases hxa : x ∈ a
      · exact Or.inl hxa
      · obtain ⟨b, hbF, hxb⟩ := Set.mem_iUnion₂.mp (haF hxa)
        exact Or.inr (Finset.le_sup (f := id) (hFfin.mem_toFinset.mpr hbF) hxb))
    have htop : p (VietorisFrame.box a ⊔ VietorisFrame.diamond b₀) := by
      rw [VietorisFrame.box_sup_diamond_eq_top hab₀, map_top]; trivial
    rw [map_sup] at htop; exact htop.resolve_right hnb₀
  · have _ : Order.IsRegularFrame (Opens X) :=
      Opens.isRegularFrame_iff_regularSpace.mpr inferInstance
    have hsup : p (VietorisFrame.box (sSup { a' : Opens X | Order.RatherBelow a' a })) :=
      (Order.IsRegularFrame.eq_sSup_ratherBelow a) ▸ hpa
    rw [VietorisFrame.box_sSup_directed (Order.nonempty_ratherBelow a)
      (Order.directedOn_ratherBelow a)] at hsup
    simp only [map_iSup, iSup_Prop_eq, exists_prop] at hsup
    obtain ⟨a', ha'_rb, hpa'⟩ := hsup
    obtain ⟨b, hab_bot, hba_top⟩ := Order.ratherBelow_iff_exists.mp ha'_rb
    intro x hxZ; by_contra hxa
    have hxba : x ∈ b ⊔ a := by rw [hba_top]; exact Opens.mem_top x
    have hxb : x ∈ b := hxba.resolve_right hxa
    have hbot : p (VietorisFrame.box a' ⊓ VietorisFrame.diamond b) := by
      rw [map_inf]; exact ⟨hpa', hxZ b hxb⟩
    rw [VietorisFrame.box_inf_diamond_eq_bot hab_bot, map_bot] at hbot; exact hbot

/-- Map `θ : Compacts X → pt(V(opn X))` sending `K` to the frame homomorphism
`□ a ↦ (K ⊆ a)` and `◇ a ↦ ((K ∩ a).Nonempty)`. -/
noncomputable def vietTheta (X : CompHaus.{u}) (K : Compacts X) :
    PT (VietorisFrame (Opens X)) :=
  VietorisFrame.lift (fun a : Opens X ↦ (K : Set X) ⊆ a)
    (fun a : Opens X ↦ ((K : Set X) ∩ a).Nonempty)
    (fun _ _ _ ↦ trivial)
    (fun _ _ ⟨hx, hy⟩ ↦ Set.subset_inter hx hy)
    (fun _ _ hxy hx ↦ hx.trans hxy)
    (fun _ _ ⟨hx, z, hzK, hzy⟩ ↦ ⟨z, hzK, hx hzK, hzy⟩)
    (fun A hne hdir hK ↦ by
      rw [Opens.coe_sSup] at hK
      obtain ⟨F, hFA, hFfin, hKF⟩ :=
        K.isCompact.elim_finite_subcover_image (fun b _ ↦ b.isOpen) hK
      obtain ⟨a, haA, ha⟩ :=
        directedOn_exists_upper_finset hne hdir hFfin.toFinset (by simpa using hFA)
      simp only [iSup_Prop_eq, exists_prop]
      exact ⟨a, haA, hKF.trans (Set.iUnion₂_subset fun b hbF ↦ ha b (hFfin.mem_toFinset.mpr hbF))⟩)
    (eq_false fun ⟨_, _, h⟩ ↦ h)
    (fun _ _ ⟨z, hzK, hz⟩ ↦ hz.elim (fun hzx ↦ Or.inl ⟨z, hzK, hzx⟩)
      (fun hzy ↦ Or.inr ⟨z, hzK, hzy⟩))
    (fun _ _ hxy ⟨z, hzK, hzx⟩ ↦ ⟨z, hzK, hxy hzx⟩)
    (fun x _ hsub ↦ by
      classical
      by_cases hx : (K : Set X) ⊆ x
      · exact Or.inl hx
      · obtain ⟨z, hzK, hzx⟩ := Set.not_subset.mp hx
        exact Or.inr ⟨z, hzK, (hsub hzK).resolve_left hzx⟩)
    (fun A _ _ ⟨z, hzK, hz⟩ ↦ by
      rw [Opens.coe_sSup, Set.mem_iUnion₂] at hz
      obtain ⟨a, haA, hza⟩ := hz
      simp only [iSup_Prop_eq, exists_prop]
      exact ⟨a, haA, z, hzK, hza⟩)

@[simp]
theorem vietTheta_box (X : CompHaus.{u}) (K : Compacts X) (a : Opens X) :
    vietTheta X K (VietorisFrame.box a) ↔ (K : Set X) ⊆ a :=
  eq_iff_iff.mp (VietorisFrame.lift_box _ _ _ _ _ _ _ _ _ _ _ _ a)

@[simp]
theorem vietTheta_diamond (X : CompHaus.{u}) (K : Compacts X) (a : Opens X) :
    vietTheta X K (VietorisFrame.diamond a) ↔ ((K : Set X) ∩ a).Nonempty :=
  eq_iff_iff.mp (VietorisFrame.lift_diamond _ _ _ _ _ _ _ _ _ _ _ _ a)

@[simp]
theorem vietTheta_vietZeta (X : CompHaus.{u}) (p : PT (VietorisFrame (Opens X))) :
    vietTheta X (vietZeta X p) = p := by
  apply VietorisFrame.ext_hom
  · intro a
    exact propext ((vietTheta_box X (vietZeta X p) a).trans (vietZeta_subset_iff X p a))
  · intro a
    exact propext ((vietTheta_diamond X (vietZeta X p) a).trans (vietZeta_inter_iff X p a))

@[simp]
theorem vietZeta_vietTheta (X : CompHaus.{u}) (K : Compacts X) :
    vietZeta X (vietTheta X K) = K := by
  ext x
  change x ∈ vietZeta X (vietTheta X K) ↔ x ∈ K
  simp only [mem_vietZeta_iff, vietTheta_diamond]
  refine ⟨fun hall ↦ ?_, fun hxK a hxa ↦ ⟨x, hxK, hxa⟩⟩
  by_contra hxK
  let a : Opens X := ⟨(K : Set X)ᶜ, K.isCompact.isClosed.isOpen_compl⟩
  obtain ⟨y, hyK, hya⟩ := hall a hxK
  exact hya hyK

theorem continuous_vietZeta (X : CompHaus.{u}) : Continuous (vietZeta X) := by
  rw [Compacts.topology, TopologicalSpace.vietoris, continuous_induced_rng,
    continuous_generateFrom_iff]
  rintro _ (⟨U, hU, rfl⟩ | ⟨U, hU, rfl⟩)
  · have heq : (SetLike.coe ∘ vietZeta X) ⁻¹' U.powerset =
        { p : PT (VietorisFrame (Opens X)) | p (VietorisFrame.box ⟨U, hU⟩) } := by
      ext p; exact vietZeta_subset_iff X p ⟨U, hU⟩
    rw [heq]; exact (Locale.PT.isOpen_iff _ _).mpr ⟨VietorisFrame.box ⟨U, hU⟩, rfl⟩
  · have heq : (SetLike.coe ∘ vietZeta X) ⁻¹' { s | (s ∩ U).Nonempty } =
        { p : PT (VietorisFrame (Opens X)) | p (VietorisFrame.diamond ⟨U, hU⟩) } := by
      ext p; exact vietZeta_inter_iff X p ⟨U, hU⟩
    rw [heq]; exact (Locale.PT.isOpen_iff _ _).mpr ⟨VietorisFrame.diamond ⟨U, hU⟩, rfl⟩

theorem continuous_vietTheta (X : CompHaus.{u}) : Continuous (vietTheta X) := by
  rw [continuous_def]
  intro U hU
  obtain ⟨u, rfl⟩ := (Locale.PT.isOpen_iff _ U).mp hU
  clear hU
  induction u using VietorisFrame.closure_induction with
  | hbox a =>
    have heq : vietTheta X ⁻¹' { p | p (VietorisFrame.box a) } =
        { K : Compacts X | (K : Set X) ⊆ a } := by ext K; exact vietTheta_box X K a
    rw [heq]; exact Compacts.isOpen_subsets_of_isOpen a.isOpen
  | hdiamond a =>
    have heq : vietTheta X ⁻¹' { p | p (VietorisFrame.diamond a) } =
        { K : Compacts X | ((K : Set X) ∩ a).Nonempty } := by ext K; exact vietTheta_diamond X K a
    rw [heq]; exact Compacts.isOpen_inter_nonempty_of_isOpen a.isOpen
  | htop =>
    have heq : vietTheta X ⁻¹' { p : PT (VietorisFrame (Opens X)) | p ⊤ } = Set.univ := by
      ext K; simp [map_top]
    rw [heq]; exact isOpen_univ
  | hinf x y ihx ihy =>
    have heq : vietTheta X ⁻¹' { p : PT (VietorisFrame (Opens X)) | p (x ⊓ y) } =
        (vietTheta X ⁻¹' { p | p x }) ∩ (vietTheta X ⁻¹' { p | p y }) := by
      ext K
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, map_inf, inf_Prop_eq, Set.mem_inter_iff]
    rw [heq]; exact ihx.inter ihy
  | hsSup S hS =>
    have heq : vietTheta X ⁻¹' { p : PT (VietorisFrame (Opens X)) | p (sSup S) } =
        ⋃ v ∈ S, vietTheta X ⁻¹' { p | p v } := by
      ext K
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, map_sSup, sSup_Prop_eq, Set.mem_image,
        exists_exists_and_eq_and, Set.mem_iUnion, exists_prop]
    rw [heq]; exact isOpen_biUnion hS

/-- Objectwise Vietoris duality `pt(V(opn X)) ≃ₜ Compacts X` (Example 5.5). -/
@[expose] noncomputable def vietorisDualHomeo (X : CompHaus.{u}) :
    PT (VietorisFrame (Opens X)) ≃ₜ Compacts X where
  toFun := vietZeta X
  invFun := vietTheta X
  left_inv := vietTheta_vietZeta X
  right_inv := vietZeta_vietTheta X
  continuous_toFun := continuous_vietZeta X
  continuous_invFun := continuous_vietTheta X

@[simp]
theorem vietorisDualHomeo_apply (X : CompHaus.{u}) (p : PT (VietorisFrame (Opens X))) :
    vietorisDualHomeo X p = vietZeta X p := rfl

@[simp]
theorem vietorisDualHomeo_symm_apply (X : CompHaus.{u}) (K : Compacts X) :
    (vietorisDualHomeo X).symm K = vietTheta X K := rfl

end ObjectwiseDuality

/-! ### Natural isomorphism `vietorisEta` and invertibility of `soundNatTrans` -/

section FunctorIso

private def homeoOpensOrderIso {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (e : α ≃ₜ β) : Opens α ≃o Opens β where
  toFun u := Opens.comap ⟨e.symm, e.symm.continuous⟩ u
  invFun v := Opens.comap ⟨e, e.continuous⟩ v
  left_inv u := by ext x; simp
  right_inv v := by ext y; simp
  map_rel_iff' {u₁ u₂} := by
    refine ⟨fun h x hx ↦ ?_, fun h y hy ↦ h hy⟩
    have hx' : e x ∈ Opens.comap ⟨e.symm, e.symm.continuous⟩ u₁ := by simpa using hx
    have := h hx'
    simpa using this

/-- Natural frame isomorphism `η_X : V(opn X) ≅ opn(Compacts X)` (Example 5.5,
Example 5.15). -/
noncomputable def vietorisEta (X : CompHaus.{u}) :
    Frm.of (VietorisFrame (Opens X)) ≅ Frm.of (Opens (Compacts X)) :=
  let _ : Order.IsCompactFrame (Opens X) := Opens.isCompactFrame_iff_compactSpace.mpr inferInstance
  let _ : Order.IsRegularFrame (Opens X) := Opens.isRegularFrame_iff_regularSpace.mpr inferInstance
  let _ : Order.IsSpatial (VietorisFrame (Opens X)) :=
    Order.IsCompactFrame.isSpatial_of_isRegularFrame
  Frm.Iso.mk ((Locale.spatialOpenOrderIso (VietorisFrame (Opens X))).trans
    (homeoOpensOrderIso (vietorisDualHomeo X)))

@[simp]
theorem vietorisEta_hom_box (X : CompHaus.{u}) (a : Opens X) :
    (vietorisEta X).hom (VietorisFrame.box a) =
      ⟨{ K : Compacts X | (K : Set X) ⊆ a }, Compacts.isOpen_subsets_of_isOpen a.isOpen⟩ := by
  ext K
  change ((vietorisDualHomeo X).symm K) (VietorisFrame.box a) ↔ (K : Set X) ⊆ a
  rw [vietorisDualHomeo_symm_apply, vietTheta_box]

@[simp]
theorem vietorisEta_hom_diamond (X : CompHaus.{u}) (a : Opens X) :
    (vietorisEta X).hom (VietorisFrame.diamond a) =
      ⟨{ K : Compacts X | ((K : Set X) ∩ a).Nonempty },
        Compacts.isOpen_inter_nonempty_of_isOpen a.isOpen⟩ := by
  ext K
  change ((vietorisDualHomeo X).symm K) (VietorisFrame.diamond a) ↔ ((K : Set X) ∩ a).Nonempty
  rw [vietorisDualHomeo_symm_apply, vietTheta_diamond]

@[simp]
theorem vietorisEta_inv_box (X : CompHaus.{u}) (a : Opens X) :
    (vietorisEta X).inv
        ⟨{ K : Compacts X | (K : Set X) ⊆ a }, Compacts.isOpen_subsets_of_isOpen a.isOpen⟩ =
      VietorisFrame.box a := by
  rw [← vietorisEta_hom_box X a]; exact Frm.inv_hom_apply (vietorisEta X) (VietorisFrame.box a)

@[simp]
theorem vietorisEta_inv_diamond (X : CompHaus.{u}) (a : Opens X) :
    (vietorisEta X).inv
        ⟨{ K : Compacts X | ((K : Set X) ∩ a).Nonempty },
          Compacts.isOpen_inter_nonempty_of_isOpen a.isOpen⟩ =
      VietorisFrame.diamond a := by
  rw [← vietorisEta_hom_diamond X a]
  exact Frm.inv_hom_apply (vietorisEta X) (VietorisFrame.diamond a)

/-- Naturality of `vietorisEta` with respect to morphisms in `CompHaus`. -/
theorem vietorisEta_naturality {X Y : CompHaus.{u}} (f : X ⟶ Y) :
    vietorisFrameFunctor.map (Frm.ofHom (Opens.comap f.hom.hom)) ≫ (vietorisEta X).hom =
      (vietorisEta Y).hom ≫ Frm.ofHom (Opens.comap (vietorisCompHaus.map f).hom.hom) := by
  apply Frm.hom_ext; apply VietorisFrame.ext_hom
  · intro a
    change (vietorisEta X).hom (vietorisFrameMap (Opens.comap f.hom.hom) (VietorisFrame.box a)) =
      Opens.comap (vietorisCompHaus.map f).hom.hom ((vietorisEta Y).hom (VietorisFrame.box a))
    rw [vietorisFrameMap_box, vietorisEta_hom_box, vietorisEta_hom_box]
    ext K; exact Set.image_subset_iff.symm
  · intro a
    change (vietorisEta X).hom
        (vietorisFrameMap (Opens.comap f.hom.hom) (VietorisFrame.diamond a)) =
      Opens.comap (vietorisCompHaus.map f).hom.hom ((vietorisEta Y).hom (VietorisFrame.diamond a))
    rw [vietorisFrameMap_diamond, vietorisEta_hom_diamond, vietorisEta_hom_diamond]
    ext K
    exact ⟨fun ⟨x, hxK, hx⟩ ↦ ⟨f x, ⟨x, hxK, rfl⟩, hx⟩,
      fun ⟨_, ⟨x, hxK, rfl⟩, hx⟩ ↦ ⟨x, hxK, hx⟩⟩

/-- Natural isomorphism `vietorisCompHaus ⋙ compHausToKRFrmOp ≅ compHausToKRFrmOp ⋙
vietorisKRFrmFunctor.op` in `KRFrmCatᵒᵖ`. -/
noncomputable def vietorisEtaNatIso :
    vietorisCompHaus.{u} ⋙ Locale.compHausToKRFrmOp.{u} ≅
      Locale.compHausToKRFrmOp.{u} ⋙ vietorisKRFrmFunctor.{u}.op :=
  NatIso.ofComponents
    (fun X ↦ (ObjectProperty.isoMk Locale.KRFrmProp (vietorisEta X)).op)
    fun {X Y} f ↦ Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ (by
      exact (vietorisEta_naturality f).symm))

/-- Preservation of `Locale.KRFrmProp` by `axFunctor ... vietSystem`. -/
theorem axFunctor_viet_preserves_KRFrmProp (F : Frm.{u}) (hF : Locale.KRFrmProp F) :
    Locale.KRFrmProp
      ((axFunctor.{u, u + 1, 0, u, u + 1} vietorisSig.{u}.Op vietorisSig.{u}.arity
        vietSystem.{u}).obj F) :=
  let _ : Order.IsCompactFrame F := hF.1
  let _ : Order.IsRegularFrame F := hF.2
  ⟨VietorisFrame.instIsCompactFrame, VietorisFrame.instIsRegularFrame⟩

/-- Factorization `ρ_X = vietorisEta_X` on `Opens X` for `X : CompHaus.{u}`. -/
theorem rhoApp_eq_vietorisEta (X : CompHaus.{u}) :
    rhoApp vietorisSig.{u} vietSystem_isSound.{u} X = (vietorisEta X).hom := by
  apply Frm.hom_ext; apply VietorisFrame.ext_hom
  · intro a
    have h := rhoApp_of vietorisSig.{u} vietSystem_isSound.{u} X .box (fun _ ↦ a)
    change rhoApp vietorisSig.{u} vietSystem_isSound.{u} X (VietorisFrame.box a) =
      vietorisBoxLifting.app X (fun _ ↦ a) at h
    exact h.trans (vietorisEta_hom_box X a).symm
  · intro a
    have h := rhoApp_of vietorisSig.{u} vietSystem_isSound.{u} X .diamond (fun _ ↦ a)
    change rhoApp vietorisSig.{u} vietSystem_isSound.{u} X (VietorisFrame.diamond a) =
      vietorisDiamondLifting.app X (fun _ ↦ a) at h
    exact h.trans (vietorisEta_hom_diamond X a).symm

/-- The component `(soundNatTrans vietorisSig vietSystem_isSound).app (op Y)` is an isomorphism
for every `Y : CompHaus.{u}`. -/
theorem soundNatTrans_viet_isIso (Y : CompHaus.{u}) :
    IsIso ((soundNatTrans vietorisSig.{u} vietSystem_isSound.{u}).app (Opposite.op Y)) := by
  change IsIso (rhoApp vietorisSig.{u} vietSystem_isSound.{u} Y)
  rw [rhoApp_eq_vietorisEta Y]; exact (vietorisEta Y).isIso_hom

end FunctorIso

/-! ### Soundness and completeness of normal geometric modal logic `N` (Example 5.15) -/

section Completeness

/-- Soundness of normal geometric modal logic `N` with respect to `vietorisCompHaus`-models. -/
theorem vietoris_gml_sound {Ψ : Type u_Ψ}
    {φ ψ : GML.{u_Ψ, 0, max v u} Ψ vietorisSig.{u}.Op vietorisSig.{u}.arity}
    (hd : GMLDerivation.{u + 1, u_Ψ, 0, v, u, u + 1} Ψ vietSystem.{u} φ ψ) :
    SemConseq vietorisSig.{u} φ ψ :=
  GMLDerivation.sound vietorisSig.{u} vietSystem_isSound.{u} hd

/-- Completeness of normal geometric modal logic `N` without proposition letters wrt
`vietorisCompHaus`-coalgebras (Example 5.15, `L2150-2157`). -/
theorem vietoris_gml_complete
    (φ ψ : GML.{u, 0, u} PEmpty.{u + 1} vietorisSig.{u}.Op vietorisSig.{u}.arity)
    (hsem : SemConseq vietorisSig.{u} φ ψ) :
    GMLDerivation.{u + 1, u, 0, u, u, u + 1} PEmpty.{u + 1} vietSystem.{u} φ ψ :=
  thm_cor_com
    vietorisSig.{u} vietSystem_isSound.{u} (vietSystem_provesScottCont.{u} PEmpty.{u + 1})
    Locale.KRFrmProp.{u} CompHaus.{u} (𝟭 CompHaus.{u}) vietorisCompHaus.{u}
    (NatIso.ofComponents (fun X ↦ Iso.refl (vietorisCompHaus.{u}.obj X)) (fun _ ↦ by
      simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
        Iso.refl_hom, Category.comp_id, Category.id_comp]))
    axFunctor_viet_preserves_KRFrmProp.{u} Locale.compHausEquivKRFrmOp.{u}
    (NatIso.ofComponents (fun X ↦ Iso.refl (Frm.of (Opens X.unop))) (fun _ ↦ by rfl))
    (fun Y ↦ soundNatTrans_viet_isIso.{u} Y) hsem

/-- Soundness and completeness of normal geometric modal logic `N` (Example 5.15). -/
theorem vietoris_gml_sound_and_complete
    (φ ψ : GML.{u, 0, u} PEmpty.{u + 1} vietorisSig.{u}.Op vietorisSig.{u}.arity) :
    GMLDerivation.{u + 1, u, 0, u, u, u + 1} PEmpty.{u + 1} vietSystem.{u} φ ψ ↔
      SemConseq vietorisSig.{u} φ ψ :=
  ⟨vietoris_gml_sound, vietoris_gml_complete φ ψ⟩

/-- Non-vacuity / consistency witness: `⊤ ⊢ ⊥` is not derivable in `vietSystem`. -/
theorem vietoris_gml_consistent :
    ¬ GMLDerivation.{u + 1, u, 0, u, u, u + 1} PEmpty.{u + 1} vietSystem.{u} .top GML.bot := by
  intro hder
  let X : CompHaus.{u} := CompHaus.of PUnit.{u + 1}
  let M : GeometricModel compHausToTop.{u} vietorisCompHaus.{u} PEmpty.{u + 1} :=
    ⟨⟨X, CompHausLike.ofHom _ ⟨fun _ ↦ (⊥ : Compacts X), continuous_const⟩⟩, isEmptyElim⟩
  have hle := vietoris_gml_sound
    (φ := (.top : GML.{u, 0, u} PEmpty.{u + 1} vietorisSig.{u}.Op vietorisSig.{u}.arity))
    (ψ := GML.bot) hder M
  have hmem : (PUnit.unit : X) ∈
      (GML.bot : GML.{u, 0, u} PEmpty.{u + 1} vietorisSig.{u}.Op vietorisSig.{u}.arity).eval
        vietorisSig.{u} M := by
    apply hle; rw [GML.eval_top]; exact Opens.mem_top _
  rw [GML.eval_bot] at hmem; exact hmem

/-- Non-vacuity witness: a nontrivial two-point `CompHaus` `vietorisCompHaus`-coalgebra
separating `□` and `◇` (`□ ⊥ ⊬ ◇ ⊤` and `◇ ⊤ ⊬ □ ⊥`), and showing `⊤ ⊢ ◇ ⊥` is
unprovable in `vietSystem`. -/
theorem vietoris_gml_nontrivial_model_witness :
    ∃ M : GeometricModel compHausToTop.{u} vietorisCompHaus.{u} PEmpty.{u + 1},
      Nontrivial M.coalg.V ∧
      ¬ GMLDerivation.{u + 1, u, 0, u, u, u + 1} PEmpty.{u + 1} vietSystem.{u}
        (.mod .box fun _ ↦ GML.bot) (.mod .diamond fun _ ↦ .top) ∧
      ¬ GMLDerivation.{u + 1, u, 0, u, u, u + 1} PEmpty.{u + 1} vietSystem.{u}
        (.mod .diamond fun _ ↦ .top) (.mod .box fun _ ↦ GML.bot) ∧
      ¬ GMLDerivation.{u + 1, u, 0, u, u, u + 1} PEmpty.{u + 1} vietSystem.{u}
        .top (.mod .diamond fun _ ↦ GML.bot) := by
  let X : CompHaus.{u} := CompHaus.of (ULift.{u} Bool)
  let γ : X → Compacts X := fun x ↦ if x.down then ⊤ else ⊥
  let M : GeometricModel compHausToTop.{u} vietorisCompHaus.{u} PEmpty.{u + 1} :=
    ⟨⟨X, CompHausLike.ofHom _ ⟨γ, continuous_of_discreteTopology⟩⟩, isEmptyElim⟩
  have hne : Nontrivial M.coalg.V :=
    ⟨⟨⟨true⟩, ⟨false⟩, fun h ↦ Bool.noConfusion (congrArg ULift.down h)⟩⟩
  let vb : vietorisSig.{u}.Op := VietorisOp.box
  let vd : vietorisSig.{u}.Op := VietorisOp.diamond
  refine ⟨M, hne, fun hder ↦ ?_, fun hder ↦ ?_, fun hder ↦ ?_⟩
  · have hmem := vietoris_gml_sound hder M (x := (⟨false⟩ : X)) (by
      change (⟨false⟩ : X) ∈ GML.eval vietorisSig M (.mod vb fun _ ↦ GML.bot)
      rw [GML.eval_mod, GML.eval_bot]; exact fun _ h ↦ h)
    change (⟨false⟩ : X) ∈ GML.eval vietorisSig M (.mod vd fun _ ↦ .top) at hmem
    rw [GML.eval_mod] at hmem
    obtain ⟨_, h, _⟩ := hmem; exact h
  · have hmem := vietoris_gml_sound hder M (x := (⟨true⟩ : X)) (by
      change (⟨true⟩ : X) ∈ GML.eval vietorisSig M (.mod vd fun _ ↦ .top)
      rw [GML.eval_mod, GML.eval_top]; exact ⟨⟨true⟩, trivial, Opens.mem_top _⟩)
    change (⟨true⟩ : X) ∈ GML.eval vietorisSig M (.mod vb fun _ ↦ GML.bot) at hmem
    rw [GML.eval_mod, GML.eval_bot] at hmem
    exact hmem (Set.mem_univ (⟨true⟩ : X))
  · have hmem := vietoris_gml_sound hder M (x := (⟨true⟩ : X))
      (by rw [GML.eval_top]; exact Opens.mem_top _)
    change (⟨true⟩ : X) ∈ GML.eval vietorisSig M (.mod vd fun _ ↦ GML.bot) at hmem
    rw [GML.eval_mod, GML.eval_bot] at hmem
    obtain ⟨_, _, h⟩ := hmem; exact h

end Completeness

end Papers.arxiv_1903_08837

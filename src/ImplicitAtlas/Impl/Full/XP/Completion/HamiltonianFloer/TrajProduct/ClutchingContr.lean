import ImplicitAtlas.Impl.Full.GW.GromovSeparated.Stabilization
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveSplitIso
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.Genus0ThreePoint

set_option synthInstance.maxHeartbeats 200000

/-!
# Structural Contraction Helpers for Clutching (`ClutchingContr`)
Provides `restrictMarks`, `iso_of_contr_same_collapsed`, `subset_empty_of_ext_le_two`,
`cross_hits_qStar`, and the canonical left/right collapsing contractions `clutchLeftContr`
and `clutchRightContr`.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Set
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.StableComponents
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.Collapse
open ImplicitAtlas.Impl.Full.GW.GromovSeparated
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.DualTree
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutching
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.CurveClutchingMap
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.Genus0ThreePoint

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingContr

/-- Restrict a marked curve `A` along an injection `ι : Fin m ↪ Fin n`. -/
def restrictMarks {g n m : ℕ} (A : MarkedCurve g n) (ι : Fin m ↪ Fin n) : MarkedCurve g m where
  curve := A.curve
  mark i := A.mark (ι i)
  legal := ⟨fun _ _ h => ι.injective (A.legal.1 h), fun i => A.legal.2 (ι i)⟩
  genus_eq := A.genus_eq

/-- Every stable curve satisfies `NoConst` for the constant map to `Unit`. -/
theorem noConst_unit {g n : ℕ} (B : StableMarked g n) :
    NoConst B.val (fun _ : B.val.curve.C => ()) :=
  fun K hK _ => noUnstableRational_of_isStable g n B.val B.property K hK

/-- Two `Contr` maps with the same collapsed set and matching marks have isomorphic targets. -/
theorem iso_of_contr_same_collapsed {g n : ℕ} {A B₁ B₂ : MarkedCurve g n}
    {p₁ : A.curve.C → B₁.curve.C} {p₂ : A.curve.C → B₂.curve.C}
    (c₁ : Contr A.curve B₁.curve p₁) (c₂ : Contr A.curve B₂.curve p₂)
    (hm₁ : ∀ i, p₁ (A.mark i) = B₁.mark i) (hm₂ : ∀ i, p₂ (A.mark i) = B₂.mark i)
    (hcol : ∀ x, Collapsed A.curve B₁.curve p₁ x ↔ Collapsed A.curve B₂.curve p₂ x) :
    Nonempty (MarkedCurve.Iso B₁ B₂) := by
  obtain ⟨S₁, f₁, j₁, hS₁, hc₁, hf₁, hj₁, hs₁, hr₁⟩ := c₁.sect
  obtain ⟨S₂, f₂, j₂, hS₂, hc₂, hf₂, hj₂, hs₂, hr₂⟩ := c₂.sect
  have hSS : S₁ = S₂ := by
    ext x; constructor <;> intro hx <;> by_contra h'
    · exact not_collapsed_of_section hS₂ hr₂ h' ((hcol x).mp (hc₁ x hx))
    · exact not_collapsed_of_section hS₁ hr₁ h' ((hcol x).mpr (hc₂ x hx))
  subst hSS
  have hfac : ∀ z z' : A.curve.C, p₁ z = p₁ z' → p₂ z = p₂ z' := by
    intro z z' hzz
    haveI := B₂.curve.t2Space_C; haveI := locallyConnected A
    haveI := finite_connectedComponents A.curve.N
    let F := p₁ ⁻¹' {p₁ z}
    have hF : IsPreconnected (p₂ '' F) := (c₁.conn _).image _ c₂.quot.continuous.continuousOn
    have hfin : (p₂ '' F).Finite := by
      let rep : ConnectedComponents A.curve.N → A.curve.N :=
        Function.surjInv ConnectedComponents.surjective_coe
      refine (((B₁.curve.fibre_finite (p₁ z)).image (fun y => p₂ (A.curve.ν (j₁ y)))).union
        (finite_range fun K => p₂ (A.curve.ν (rep K)))).subset ?_
      rintro _ ⟨z'', hz'', rfl⟩; obtain ⟨x, rfl⟩ := A.curve.ν_surjective z''
      by_cases hx : x ∈ S₁
      · refine Or.inr ⟨ConnectedComponents.mk x, ?_⟩
        exact hc₂ x hx _ (ConnectedComponents.coe_eq_coe'.mp
          (Function.surjInv_eq ConnectedComponents.surjective_coe _))
      · exact Or.inl ⟨f₁ x, by rw [mem_preimage, mem_singleton_iff, (hr₁ x hx).2]; exact hz'',
          by simp only [(hr₁ x hx).1]⟩
    have hsub : (p₂ '' F).Subsingleton := fun a ha b hb => by
      by_contra hne; exact (hF.infinite_of_nontrivial ⟨a, ha, b, hb, hne⟩) hfin
    exact hsub ⟨z, rfl, rfl⟩ ⟨z', hzz.symm, rfl⟩
  have hfac' : ∀ z z' : A.curve.C, p₂ z = p₂ z' → p₁ z = p₁ z' := by
    intro z z' hzz
    haveI := B₁.curve.t2Space_C; haveI := locallyConnected A
    haveI := finite_connectedComponents A.curve.N
    let F := p₂ ⁻¹' {p₂ z}
    have hF : IsPreconnected (p₁ '' F) := (c₂.conn _).image _ c₁.quot.continuous.continuousOn
    have hfin : (p₁ '' F).Finite := by
      let rep : ConnectedComponents A.curve.N → A.curve.N :=
        Function.surjInv ConnectedComponents.surjective_coe
      refine (((B₂.curve.fibre_finite (p₂ z)).image (fun y => p₁ (A.curve.ν (j₂ y)))).union
        (finite_range fun K => p₁ (A.curve.ν (rep K)))).subset ?_
      rintro _ ⟨z'', hz'', rfl⟩; obtain ⟨x, rfl⟩ := A.curve.ν_surjective z''
      by_cases hx : x ∈ S₁
      · refine Or.inr ⟨ConnectedComponents.mk x, ?_⟩
        exact hc₁ x hx _ (ConnectedComponents.coe_eq_coe'.mp
          (Function.surjInv_eq ConnectedComponents.surjective_coe _))
      · exact Or.inl ⟨f₂ x, by rw [mem_preimage, mem_singleton_iff, (hr₂ x hx).2]; exact hz'',
          by simp only [(hr₂ x hx).1]⟩
    have hsub : (p₁ '' F).Subsingleton := fun a ha b hb => by
      by_contra hne; exact (hF.infinite_of_nontrivial ⟨a, ha, b, hb, hne⟩) hfin
    exact hsub ⟨z, rfl, rfl⟩ ⟨z', hzz.symm, rfl⟩
  let s₁ := Function.surjInv c₁.quot.surjective
  let s₂ := Function.surjInv c₂.quot.surjective
  have hs₁' : ∀ z, p₁ (s₁ z) = z := Function.surjInv_eq c₁.quot.surjective
  have hs₂' : ∀ z, p₂ (s₂ z) = z := Function.surjInv_eq c₂.quot.surjective
  let hom : B₁.curve.C ≃ B₂.curve.C :=
    { toFun := fun z => p₂ (s₁ z), invFun := fun z => p₁ (s₂ z)
      left_inv := fun z => (hfac' _ _ (hs₂' _)).trans (hs₁' _)
      right_inv := fun z => (hfac _ _ (hs₁' _)).trans (hs₂' _) }
  have hom_p : ∀ z, hom (p₁ z) = p₂ z := fun z => hfac _ _ (hs₁' _)
  let lift : B₁.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ B₂.curve.N :=
    { toFun := f₂ ∘ j₁, invFun := f₁ ∘ j₂
      left_inv := fun y => by show f₁ (j₂ (f₂ (j₁ y))) = y; rw [(hr₂ _ (hs₁ y).1).1, (hs₁ y).2]
      right_inv := fun y => by show f₂ (j₁ (f₁ (j₂ y))) = y; rw [(hr₁ _ (hs₂ y).1).1, (hs₂ y).2]
      contMDiff_toFun := hf₂.comp_contMDiff hj₁ (fun y => (hs₁ y).1)
      contMDiff_invFun := hf₁.comp_contMDiff hj₂ (fun y => (hs₂ y).1) }
  refine ⟨⟨lift, hom, fun a => ?_, fun i => by rw [← hm₁ i, hom_p, hm₂ i]⟩⟩
  have h1 : B₁.curve.ν a = p₁ (A.curve.ν (j₁ a)) := by
    have h2 := (hr₁ (j₁ a) (hs₁ a).1).2; rwa [(hs₁ a).2] at h2
  rw [h1, hom_p]; exact ((hr₂ (j₁ a) (hs₁ a).1).2).symm

/-- Double-counting on a subset `S` of components of a stable genus-0 curve `B`:
if every special point on components in `S` that is not an internal node of `S`
lies in a finite set `E` with `E.card ≤ 2`, then `S` is empty. -/
theorem subset_empty_of_ext_le_two {m : ℕ} (B : StableMarked 0 m)
    (S : Finset (ConnectedComponents B.val.curve.N)) (E : Finset B.val.curve.N) (hE : E.card ≤ 2)
    (hspec : ∀ L ∈ S, ∀ y ∈ specialOn B.val L,
      (∃ y', y ≠ y' ∧ B.val.curve.ν y = B.val.curve.ν y' ∧ ConnectedComponents.mk y' ∈ S) ∨
      y ∈ E) : S = ∅ := by
  by_contra hne
  haveI : LocallyConnectedSpace B.val.curve.N := ChartedSpace.locallyConnectedSpace ℂ _
  haveI := finite_connectedComponents B.val.curve.N
  haveI : Fintype (ConnectedComponents B.val.curve.N) := Fintype.ofFinite _
  have hS : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
  let G := dualGraph B.val.curve
  have htree := (genusZero_tree_facts B.val.curve B.val.genus_eq).2.2.2.2
  have hdeg := tree_subset_sum_deg_le G htree.IsAcyclic S hS
  have hbd_le : (G.edgeFinset.filter (fun e => ∃ u ∈ S, ∃ w ∉ S, e = s(u, w))).card ≤
      ∑ v ∈ S, ((G.neighborFinset v).filter (· ∉ S)).card := by
    have hsub : G.edgeFinset.filter (fun e => ∃ u ∈ S, ∃ w ∉ S, e = s(u, w)) ⊆
        S.biUnion fun v => ((G.neighborFinset v).filter (· ∉ S)).image fun w => s(v, w) := by
      intro e he; obtain ⟨heG, u, hu, w, hw, rfl⟩ := Finset.mem_filter.mp he
      exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_image.mpr
        ⟨w, Finset.mem_filter.mpr ⟨(G.mem_neighborFinset u w).mpr (SimpleGraph.mem_edgeFinset.mp heG), hw⟩, rfl⟩⟩
    exact (Finset.card_le_card hsub).trans
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le))
  have hsplit : ∑ v ∈ S, (S.filter (G.Adj v)).card +
      ∑ v ∈ S, ((G.neighborFinset v).filter (· ∉ S)).card = ∑ v ∈ S, G.degree v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← G.card_neighborFinset_eq_degree v]
    have h1 : S.filter (G.Adj v) = (G.neighborFinset v).filter (· ∈ S) := by
      ext w; simp [G.mem_neighborFinset, and_comm]
    rw [h1]; exact Finset.filter_card_add_filter_neg_card_eq_card _
  have hint_sum : ∑ v ∈ S, (S.filter (G.Adj v)).card ≤ 2 * (S.card - 1) := by omega
  have hper : ∀ L ∈ S, 3 ≤ (S.filter (G.Adj L)).card +
      (E.filter (fun y => ConnectedComponents.mk y = L)).card := by
    intro L hL
    have hfin : (specialOn B.val L).Finite := by
      refine ((B.val.curve.nodes_finite.biUnion fun p _ => B.val.curve.fibre_finite p).union
        (Set.finite_iUnion fun i : Fin m => B.val.curve.fibre_finite (B.val.mark i))).subset fun y hy => ?_
      rcases hy.2 with ⟨y', hne', hν⟩ | ⟨i, hi⟩
      · exact Or.inl (Set.mem_biUnion ⟨y, y', hne', rfl, hν.symm⟩ rfl)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨i, hi.symm⟩)
    have hge3 : 3 ≤ (specialOn B.val L).ncard := by
      by_contra hlt; push_neg at hlt
      exact noUnstableRational_of_isStable 0 m B.val B.property L
        ⟨genusZero_componentGenus_eq_zero B.val.genus_eq L, hfin, by omega⟩
    let intSet : Set B.val.curve.N :=
      {y ∈ specialOn B.val L | ∃ y', y ≠ y' ∧ B.val.curve.ν y = B.val.curve.ν y' ∧
        ConnectedComponents.mk y' ∈ S}
    let extSet : Set B.val.curve.N := {y ∈ specialOn B.val L | y ∈ E}
    have hcov : specialOn B.val L ⊆ intSet ∪ extSet := fun y hy =>
      (hspec L hL y hy).elim (fun h => Or.inl ⟨hy, h⟩) (fun h => Or.inr ⟨hy, h⟩)
    have hint_le : intSet.ncard ≤ (S.filter (G.Adj L)).card := by
      let φ : intSet → ↥(S.filter (G.Adj L)) := fun y =>
        let y' := y.2.2.choose; have hy' := y.2.2.choose_spec
        ⟨ConnectedComponents.mk y', Finset.mem_filter.mpr ⟨hy'.2.2,
          (dualGraph_adj_iff B.val.curve L (ConnectedComponents.mk y')).mpr
            ⟨fun h => genusZero_no_self_node B.val.genus_eq ⟨hy'.1, hy'.2.1⟩ (y.2.1.1.trans h),
              y.1, y', ⟨hy'.1, hy'.2.1⟩, y.2.1.1, rfl⟩⟩⟩
      have hφ : Function.Injective φ := fun y₁ y₂ heq => Subtype.ext
        (genusZero_unique_node_between B.val.genus_eq ⟨y₁.2.2.choose_spec.1, y₁.2.2.choose_spec.2.1⟩
          ⟨y₂.2.2.choose_spec.1, y₂.2.2.choose_spec.2.1⟩ (y₁.2.1.1.trans y₂.2.1.1.symm)
          (congrArg Subtype.val heq)).1
      have hcard := Nat.card_le_card_of_injective φ hφ
      rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_coe] at hcard; exact hcard
    have hext_le : extSet.ncard ≤ (E.filter (fun y => ConnectedComponents.mk y = L)).card := by
      rw [← Set.ncard_coe_Finset]
      exact Set.ncard_le_ncard (fun y hy => Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hy.2, hy.1.1⟩))
        (Finset.finite_toSet _)
    have h1 := (Set.ncard_le_ncard hcov ((hfin.subset fun _ h => h.1).union
      (hfin.subset fun _ h => h.1))).trans (Set.ncard_union_le _ _)
    omega
  have hsum1 : 3 * S.card ≤ ∑ L ∈ S, ((S.filter (G.Adj L)).card +
      (E.filter (fun y => ConnectedComponents.mk y = L)).card) :=
    calc 3 * S.card = ∑ _L ∈ S, 3 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum hper
  rw [Finset.sum_add_distrib] at hsum1
  have hsumE : ∑ L ∈ S, (E.filter (fun y => ConnectedComponents.mk y = L)).card ≤ E.card := by
    rw [← Finset.card_biUnion (fun a _ b _ hab => Finset.disjoint_filter.mpr fun y _ h1 h2 =>
      hab (h1.symm.trans h2))]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
  have hpos : 1 ≤ S.card := Finset.one_le_card.mpr hS
  omega

theorem clutchInl_cont {r_a r_b : ℕ} (X : MarkedCurve 0 (2 + r_a)) (Y : MarkedCurve 0 (2 + r_b)) :
    Continuous (clutchInl X Y) := by
  refine X.curve.isQuotientMap.continuous_iff.mpr ?_
  have heq : clutchInl X Y ∘ X.curve.ν = Quotient.mk (clutchSetoid X Y) ∘ Sum.inl := funext (clutchInl_ν X Y)
  rw [heq]; exact continuous_quot_mk.comp continuous_inl

theorem clutchInr_cont {r_a r_b : ℕ} (X : MarkedCurve 0 (2 + r_a)) (Y : MarkedCurve 0 (2 + r_b)) :
    Continuous (clutchInr X Y) := by
  refine Y.curve.isQuotientMap.continuous_iff.mpr ?_
  have heq : clutchInr X Y ∘ Y.curve.ν = Quotient.mk (clutchSetoid X Y) ∘ Sum.inr := funext (clutchInr_ν X Y)
  rw [heq]; exact continuous_quot_mk.comp continuous_inr

/-- If a contraction `p` on `clutchNodalCurve X Y` identifies a point on the `X`-side with a
point on the `Y`-side, their common image must be `p (clutchNode X Y)`. -/
theorem cross_hits_qStar {r_a r_b : ℕ} {X : MarkedCurve 0 (2 + r_a)} {Y : MarkedCurve 0 (2 + r_b)}
    {B : NodalCurve} {p : (clutchNodalCurve X Y).C → B.C} (c : Contr (clutchNodalCurve X Y) B p)
    {zL zR : (clutchNodalCurve X Y).C}
    (hL : zL ∈ Set.range (clutchInl X Y)) (hR : zR ∈ Set.range (clutchInr X Y))
    (heq : p zL = p zR) : p zL = p (clutchNode X Y) := by
  by_contra hne
  haveI : T2Space (ClutchC X Y) := (clutchNodalCurve X Y).t2Space_C
  haveI := X.curve.compactSpace_C; haveI := Y.curve.compactSpace_C
  have hclL : IsClosed (Set.range (clutchInl X Y)) := (isCompact_range (clutchInl_cont X Y)).isClosed
  have hclR : IsClosed (Set.range (clutchInr X Y)) := (isCompact_range (clutchInr_cont X Y)).isClosed
  have hmeet : ∀ a b, clutchInl X Y a = clutchInr X Y b → clutchInl X Y a = clutchNode X Y := by
    intro a b hab
    obtain ⟨x, rfl⟩ := X.curve.ν_surjective a; obtain ⟨y, rfl⟩ := Y.curve.ν_surjective b
    rw [clutchInl_ν, clutchInr_ν] at hab
    have hrel : X.curve.ν x = X.mark ⟨1, by omega⟩ ∧ Y.curve.ν y = Y.mark ⟨0, by omega⟩ := Quotient.exact hab
    rw [hrel.1]; rfl
  have hcov : p ⁻¹' {p zL} ⊆ (Set.range (clutchInr X Y))ᶜ ∪ (Set.range (clutchInl X Y))ᶜ := fun z hz => by
    by_cases h1 : z ∈ Set.range (clutchInr X Y)
    · refine Or.inr fun h2 => hne ?_
      obtain ⟨a, rfl⟩ := h2; obtain ⟨b, hb⟩ := h1; rw [← hmeet a b hb.symm]; exact hz.symm
    · exact Or.inl h1
  have hzLU : zL ∈ p ⁻¹' {p zL} ∩ (Set.range (clutchInr X Y))ᶜ := ⟨rfl, fun h => hne (by
    obtain ⟨a, rfl⟩ := hL; obtain ⟨b, hb⟩ := h; rw [hmeet a b hb.symm])⟩
  have hzRV : zR ∈ p ⁻¹' {p zL} ∩ (Set.range (clutchInl X Y))ᶜ := ⟨heq.symm, fun h => hne (by
    obtain ⟨b, rfl⟩ := hR; obtain ⟨a, ha⟩ := h; rw [heq, ← ha, hmeet a b ha])⟩
  obtain ⟨z, _, hzU, hzV⟩ := c.conn (p zL) _ _ hclR.isOpen_compl hclL.isOpen_compl hcov ⟨zL, hzLU⟩ ⟨zR, hzRV⟩
  obtain ⟨p' | p', rfl⟩ := Quotient.exists_rep z
  · exact hzV ⟨X.curve.ν p', clutchInl_ν X Y p'⟩
  · exact hzU ⟨Y.curve.ν p', clutchInr_ν X Y p'⟩

/-- Canonical map collapsing the `Y`-side of `clutchNodalCurve X Y` onto `X.mark 1`. -/
def clutchCollapseLeft {r_a r_b : ℕ} (X : MarkedCurve 0 (2 + r_a)) (Y : MarkedCurve 0 (2 + r_b)) :
    (clutchNodalCurve X Y).C → X.curve.C :=
  Quotient.lift (Sum.elim X.curve.ν (fun _ => X.mark ⟨1, by omega⟩)) (by
    rintro (a | b) (a' | b') h; exacts [h, h.1, h.2.symm, rfl])

theorem clutchLeftContr {r_a r_b : ℕ} (X : MarkedCurve 0 (2 + r_a)) (Y : MarkedCurve 0 (2 + r_b)) :
    Contr (clutchNodalCurve X Y) X.curve (clutchCollapseLeft X Y) := by
  haveI := (clutchNodalCurve X Y).compactSpace_C; haveI := X.curve.t2Space_C
  haveI : ConnectedSpace Y.curve.C := Y.curve.connected
  have hcont : Continuous (clutchCollapseLeft X Y) :=
    continuous_quot_lift _ (continuous_sum_elim.mpr ⟨X.curve.isQuotientMap.continuous, continuous_const⟩)
  have hsurj : Function.Surjective (clutchCollapseLeft X Y) := fun c =>
    ⟨clutchInl X Y c, by obtain ⟨a, rfl⟩ := X.curve.ν_surjective c; rw [clutchInl_ν]; rfl⟩
  refine ⟨hcont.isClosedMap.isQuotientMap hcont hsurj, fun y => ?_, ?_⟩
  · by_cases hy : y = X.mark ⟨1, by omega⟩
    · subst hy
      have heq : clutchCollapseLeft X Y ⁻¹' {X.mark ⟨1, by omega⟩} = Set.range (clutchInr X Y) := by
        ext z; constructor
        · intro hz; obtain ⟨a | b, rfl⟩ := Quotient.exists_rep z
          · refine ⟨Y.mark ⟨0, by omega⟩, ?_⟩
            rw [← clutchNode_eq_inr X Y]
            obtain ⟨b₀, hb₀⟩ := Y.curve.ν_surjective (Y.mark ⟨0, by omega⟩)
            rw [clutchNode_eq_inr X Y, ← hb₀, clutchInr_ν]
            exact Quotient.sound (show Y.curve.ν b₀ = Y.mark ⟨0, by omega⟩ ∧ X.curve.ν a = X.mark ⟨1, by omega⟩ from ⟨hb₀, hz⟩)
          · exact ⟨Y.curve.ν b, clutchInr_ν X Y b⟩
        · rintro ⟨d, rfl⟩; obtain ⟨b, rfl⟩ := Y.curve.ν_surjective d; rw [clutchInr_ν]; rfl
      rw [heq, ← Set.image_univ]; exact isPreconnected_univ.image _ (clutchInr_cont X Y).continuousOn
    · have heq : clutchCollapseLeft X Y ⁻¹' {y} = {clutchInl X Y y} := by
        ext z; constructor
        · intro hz; obtain ⟨a | b, rfl⟩ := Quotient.exists_rep z
          · change X.curve.ν a = y at hz; rw [← hz, clutchInl_ν]; rfl
          · exact absurd hz.symm hy
        · rintro rfl; obtain ⟨a, rfl⟩ := X.curve.ν_surjective y; rw [clutchInl_ν]; rfl
      rw [heq]; exact isPreconnected_singleton
  · let x₀ : X.curve.N := (X.curve.ν_surjective (X.mark ⟨0, by omega⟩)).choose
    have hcl : IsClopen (Set.range (Sum.inr : Y.curve.N → X.curve.N ⊕ Y.curve.N)) :=
      ⟨isClosed_range_inr, isOpen_range_inr⟩
    refine ⟨Set.range Sum.inr, Sum.elim id (fun _ => x₀), Sum.inl, hcl, ?_,
      (contMDiff_sum_elim_complex contMDiff_id contMDiff_const).contMDiffOn,
      contMDiff_inl_complex, fun y => ⟨by simp, rfl⟩, ?_⟩
    · rintro _ ⟨b, rfl⟩ x' hx'
      obtain ⟨b', rfl⟩ := isPreconnected_connectedComponent.subset_isClopen hcl
        ⟨Sum.inr b, mem_connectedComponent, ⟨b, rfl⟩⟩ hx'
      rfl
    · rintro (a | b) hx; exacts [⟨rfl, rfl⟩, absurd ⟨b, rfl⟩ hx]

/-- Canonical map collapsing the `X`-side of `clutchNodalCurve X Y` onto `Y.mark 0`. -/
def clutchCollapseRight {r_a r_b : ℕ} (X : MarkedCurve 0 (2 + r_a)) (Y : MarkedCurve 0 (2 + r_b)) :
    (clutchNodalCurve X Y).C → Y.curve.C :=
  Quotient.lift (Sum.elim (fun _ => Y.mark ⟨0, by omega⟩) Y.curve.ν) (by
    rintro (a | b) (a' | b') h; exacts [rfl, h.2.symm, h.1, h])

theorem clutchRightContr {r_a r_b : ℕ} (X : MarkedCurve 0 (2 + r_a)) (Y : MarkedCurve 0 (2 + r_b)) :
    Contr (clutchNodalCurve X Y) Y.curve (clutchCollapseRight X Y) := by
  haveI := (clutchNodalCurve X Y).compactSpace_C; haveI := Y.curve.t2Space_C
  haveI : ConnectedSpace X.curve.C := X.curve.connected
  have hcont : Continuous (clutchCollapseRight X Y) :=
    continuous_quot_lift _ (continuous_sum_elim.mpr ⟨continuous_const, Y.curve.isQuotientMap.continuous⟩)
  have hsurj : Function.Surjective (clutchCollapseRight X Y) := fun c =>
    ⟨clutchInr X Y c, by obtain ⟨b, rfl⟩ := Y.curve.ν_surjective c; rw [clutchInr_ν]; rfl⟩
  refine ⟨hcont.isClosedMap.isQuotientMap hcont hsurj, fun y => ?_, ?_⟩
  · by_cases hy : y = Y.mark ⟨0, by omega⟩
    · subst hy
      have heq : clutchCollapseRight X Y ⁻¹' {Y.mark ⟨0, by omega⟩} = Set.range (clutchInl X Y) := by
        ext z; constructor
        · intro hz; obtain ⟨a | b, rfl⟩ := Quotient.exists_rep z
          · exact ⟨X.curve.ν a, clutchInl_ν X Y a⟩
          · refine ⟨X.mark ⟨1, by omega⟩, ?_⟩
            obtain ⟨a₀, ha₀⟩ := X.curve.ν_surjective (X.mark ⟨1, by omega⟩)
            rw [← ha₀, clutchInl_ν]
            exact Quotient.sound (show X.curve.ν a₀ = X.mark ⟨1, by omega⟩ ∧ Y.curve.ν b = Y.mark ⟨0, by omega⟩ from ⟨ha₀, hz⟩)
        · rintro ⟨c, rfl⟩; obtain ⟨a, rfl⟩ := X.curve.ν_surjective c; rw [clutchInl_ν]; rfl
      rw [heq, ← Set.image_univ]; exact isPreconnected_univ.image _ (clutchInl_cont X Y).continuousOn
    · have heq : clutchCollapseRight X Y ⁻¹' {y} = {clutchInr X Y y} := by
        ext z; constructor
        · intro hz; obtain ⟨a | b, rfl⟩ := Quotient.exists_rep z
          · exact absurd hz.symm hy
          · change Y.curve.ν b = y at hz; rw [← hz, clutchInr_ν]; rfl
        · rintro rfl; obtain ⟨b, rfl⟩ := Y.curve.ν_surjective y; rw [clutchInr_ν]; rfl
      rw [heq]; exact isPreconnected_singleton
  · let y₀ : Y.curve.N := (Y.curve.ν_surjective (Y.mark ⟨0, by omega⟩)).choose
    have hcl : IsClopen (Set.range (Sum.inl : X.curve.N → X.curve.N ⊕ Y.curve.N)) :=
      ⟨isClosed_range_inl, isOpen_range_inl⟩
    refine ⟨Set.range Sum.inl, Sum.elim (fun _ => y₀) id, Sum.inr, hcl, ?_,
      (contMDiff_sum_elim_complex contMDiff_const contMDiff_id).contMDiffOn,
      contMDiff_inr_complex, fun y => ⟨by simp, rfl⟩, ?_⟩
    · rintro _ ⟨a, rfl⟩ x' hx'
      obtain ⟨a', rfl⟩ := isPreconnected_connectedComponent.subset_isClopen hcl
        ⟨Sum.inl a, mem_connectedComponent, ⟨a, rfl⟩⟩ hx'
      rfl
    · rintro (a | b) hx; exacts [absurd ⟨a, rfl⟩ hx, ⟨rfl, rfl⟩]

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ClutchingContr
end

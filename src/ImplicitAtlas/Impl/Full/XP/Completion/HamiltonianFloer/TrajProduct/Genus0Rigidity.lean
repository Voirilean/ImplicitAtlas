import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.DualTree
import ImplicitAtlas.Impl.Full.DM.StableComponents.Basic
import ImplicitAtlas.Impl.Full.DM.Uniformization.Basic
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereRigidity.Basic

/-!
# Rigidity and stability of genus-0 marked nodal curves (`Genus0Rigidity`)
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Full.DM.Impl.StableComponents
open ImplicitAtlas.Full.DM.Impl.Uniformization
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.DualTree

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.Genus0Rigidity

/-- Every vertex of a finite tree lies on a simple path whose endpoints have degree `≤ 1`. -/
private theorem exists_path_leaves_of_tree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) (v : V) :
    ∃ (u w : V) (p : G.Walk u w), p.IsPath ∧ v ∈ p.support ∧ G.degree u ≤ 1 ∧ G.degree w ≤ 1 := by
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter fun m =>
    ∃ (u w : V) (p : G.Walk u w), p.IsPath ∧ v ∈ p.support ∧ p.length = m
  have hS0 : 0 ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), v, v, SimpleGraph.Walk.nil,
      SimpleGraph.Walk.IsPath.nil, by simp, rfl⟩
  let m := S.max' ⟨0, hS0⟩
  obtain ⟨u, w, p, hp, hv, hplen⟩ := (Finset.mem_filter.mp (Finset.max'_mem S ⟨0, hS0⟩)).2
  have hlen_le : ∀ (u' w' : V) (q : G.Walk u' w'), q.IsPath → v ∈ q.support → q.length ≤ m := by
    intro u' w' q hq hvq
    have hlt : q.length < Fintype.card V + 1 := by
      have hcard := List.Nodup.length_le_card hq.support_nodup
      rw [SimpleGraph.Walk.length_support] at hcard; omega
    exact Finset.le_max' S q.length (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, u', w', q, hq, hvq, rfl⟩)
  have hdeg_end : ∀ (a b : V) (q : G.Walk a b), q.IsPath → v ∈ q.support → q.length = m →
      G.degree a ≤ 1 := by
    intro a b q hq hvq hqlen
    by_contra hgt; push_neg at hgt
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hgt
    cases q with
    | nil =>
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset a).card)
      have hadj : G.Adj x a := ((SimpleGraph.mem_neighborFinset G a x).mp hx).symm
      let q' : G.Walk x a := SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil
      have hq' : q'.IsPath := SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hadj.ne])
      have hle := hlen_le x a q' hq' (List.mem_cons_of_mem x hvq)
      simp only [q', SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hle hqlen; omega
    | @cons _ c _ hac q' =>
      have hmem_c : c ∈ G.neighborFinset a := (SimpleGraph.mem_neighborFinset G a c).mpr hac
      have hpos : 0 < ((G.neighborFinset a).erase c).card := by rw [Finset.card_erase_of_mem hmem_c]; omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      have hxc : x ≠ c := (Finset.mem_erase.mp hx).1
      have hax : G.Adj a x := (SimpleGraph.mem_neighborFinset G a x).mp (Finset.mem_erase.mp hx).2
      have hx_not_mem : x ∉ (SimpleGraph.Walk.cons hac q').support := by
        intro hxmem
        rcases List.mem_cons.mp hxmem with rfl | hx_q'
        · exact hax.ne rfl
        · let hsub := q'.takeUntil x hx_q'
          have hsub_path : hsub.IsPath := (hq.of_cons).takeUntil hx_q'
          let cyc := SimpleGraph.Walk.cons hax.symm (SimpleGraph.Walk.cons hac hsub)
          have hcyc : cyc.IsCycle := by
            have h1 : (SimpleGraph.Walk.cons hac hsub).IsPath := by
              refine SimpleGraph.Walk.IsPath.cons hsub_path fun ha_sub =>
                ((SimpleGraph.Walk.cons_isPath_iff _ _).mp hq).2
                  (SimpleGraph.Walk.support_takeUntil_subset q' hx_q' ha_sub)
            have hne_edge : s(x, a) ∉ (SimpleGraph.Walk.cons hac hsub).edges := by
              intro hmem_e
              simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at hmem_e
              rcases hmem_e with heq | hmem_sub
              · rw [Sym2.eq_iff] at heq
                rcases heq with ⟨hx1, _⟩ | ⟨hx1, _⟩
                · exact hax.ne hx1.symm
                · exact hxc hx1
              · exact ((SimpleGraph.Walk.cons_isPath_iff _ _).mp hq).2
                  (SimpleGraph.Walk.support_takeUntil_subset q' hx_q'
                    (SimpleGraph.Walk.snd_mem_support_of_mem_edges hsub hmem_sub))
            exact {
              edges_nodup := by
                rw [show cyc.edges = s(x, a) :: (SimpleGraph.Walk.cons hac hsub).edges from rfl,
                  List.nodup_cons]
                exact ⟨hne_edge, h1.isTrail.edges_nodup⟩
              ne_nil := by simp [cyc]
              support_nodup := by simpa [cyc] using h1.support_nodup }
          exact hT.IsAcyclic cyc hcyc
      let q_ext := SimpleGraph.Walk.cons hax.symm (SimpleGraph.Walk.cons hac q')
      have hle := hlen_le x b q_ext (SimpleGraph.Walk.IsPath.cons hq hx_not_mem) (List.mem_cons_of_mem x hvq)
      simp only [q_ext, SimpleGraph.Walk.length_cons] at hle hqlen; omega
  exact ⟨u, w, p, hp, hv, hdeg_end u w p hp hv hplen,
    hdeg_end w u p.reverse hp.reverse (by simpa using hv) (by simpa using hplen)⟩

/-- A tree automorphism fixing every vertex of degree `≤ 1` is the identity. -/
private theorem tree_aut_fix_of_fix_leaves {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree)
    (f : G ≃g G) (hfix : ∀ u, G.degree u ≤ 1 → f u = u) (v : V) : f v = v := by
  obtain ⟨u, w, p, hp, hv, hdu, hdw⟩ := exists_path_leaves_of_tree G hT v
  have hfu : f u = u := hfix u hdu
  have hfw : f w = w := hfix w hdw
  let q : G.Walk u w := (p.map f.toHom).copy hfu hfw
  have hq : q.IsPath := by
    rw [SimpleGraph.Walk.isPath_copy, SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
    exact hp.support_nodup.map f.injective
  have heq : q = p := (hT.existsUnique_path u w).unique hq hp
  have hsupp : q.support = p.support.map f := by
    simp [q, SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map]
  have hmap : p.support.map f = p.support := hsupp.symm.trans (congrArg SimpleGraph.Walk.support heq)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have hget := congrArg (fun l : List V => l[i]?) hmap
  dsimp only at hget
  rw [List.getElem?_map, List.getElem?_eq_getElem hi] at hget
  exact Option.some.inj hget

/-- Every genus-0 marked nodal curve without unstable rational components has a trivial
automorphism group (`Subsingleton (MarkedCurve.Aut A)`). -/
theorem genusZero_aut_subsingleton_of_noUnstable {k : ℕ} (A : MarkedCurve 0 k)
    (hnu : ∀ K : ConnectedComponents A.curve.N, ¬ unstableRational A K) :
    Subsingleton (MarkedCurve.Aut A) := by
  haveI : Finite (ConnectedComponents A.curve.N) := finite_connectedComponents_N A.curve
  letI : Fintype (ConnectedComponents A.curve.N) := Fintype.ofFinite _
  obtain ⟨hgen, _, hnoself, _, htree⟩ := genusZero_tree_facts A.curve A.genus_eq
  have hid : ∀ φ : MarkedCurve.Aut A, φ = MarkedCurve.Iso.refl A := by
    intro φ
    let fFun : ConnectedComponents A.curve.N → ConnectedComponents A.curve.N :=
      Quotient.lift (fun x => ConnectedComponents.mk (φ.lift x)) fun x y hxy =>
        ConnectedComponents.coe_eq_coe'.mpr
          (φ.lift.continuous.mapsTo_connectedComponent y (hxy ▸ mem_connectedComponent))
    let fInv : ConnectedComponents A.curve.N → ConnectedComponents A.curve.N :=
      Quotient.lift (fun x => ConnectedComponents.mk (φ.lift.symm x)) fun x y hxy =>
        ConnectedComponents.coe_eq_coe'.mpr
          (φ.lift.symm.continuous.mapsTo_connectedComponent y (hxy ▸ mem_connectedComponent))
    let fEquiv : ConnectedComponents A.curve.N ≃ ConnectedComponents A.curve.N :=
      { toFun := fFun, invFun := fInv
        left_inv := fun K => by
          obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
          change ConnectedComponents.mk (φ.lift.symm (φ.lift x)) = _
          rw [φ.lift.symm_apply_apply]
        right_inv := fun K => by
          obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
          change ConnectedComponents.mk (φ.lift (φ.lift.symm x)) = _
          rw [φ.lift.apply_symm_apply] }
    have hpaired : ∀ a b : A.curve.N, A.curve.Paired a b → A.curve.Paired (φ.lift a) (φ.lift b) := by
      intro a b ⟨hne, hν⟩
      refine ⟨fun h => hne (φ.lift.toEquiv.injective h), ?_⟩
      apply φ.hom.symm.injective
      rw [← φ.hom_ν, ← φ.hom_ν, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hν]
    let fGraph : dualGraph A.curve ≃g dualGraph A.curve :=
      { toEquiv := fEquiv
        map_rel_iff' := by
          intro K₁ K₂; rw [dualGraph_adj_iff, dualGraph_adj_iff]; constructor
          · rintro ⟨hne, a, b, hp, ha, hb⟩
            refine ⟨fun h => hne (by rw [h]), φ.lift.symm a, φ.lift.symm b, ?_, ?_, ?_⟩
            · refine ⟨fun h => hp.1 (φ.lift.symm.toEquiv.injective h), ?_⟩
              apply φ.hom.injective
              rw [φ.hom_ν, φ.hom_ν, φ.lift.apply_symm_apply, φ.lift.apply_symm_apply, hp.2]
            · apply fEquiv.injective
              change ConnectedComponents.mk (φ.lift (φ.lift.symm a)) = _
              rw [φ.lift.apply_symm_apply, ha]
            · apply fEquiv.injective
              change ConnectedComponents.mk (φ.lift (φ.lift.symm b)) = _
              rw [φ.lift.apply_symm_apply, hb]
          · rintro ⟨hne, a, b, hp, ha, hb⟩
            exact ⟨fun h => hne (fEquiv.injective h), φ.lift a, φ.lift b, hpaired a b hp,
              by rw [← ha]; rfl, by rw [← hb]; rfl⟩ }
    have hfix_leaves : ∀ K, (dualGraph A.curve).degree K ≤ 1 → fGraph K = K := by
      intro K hdeg
      let brK : Set A.curve.N := {x | ConnectedComponents.mk x = K ∧ x ∈ A.curve.branchPoints}
      have hbr_fin : brK.Finite := A.curve.branchPoints_finite.subset fun _ h => h.2
      have hbr_le : brK.ncard ≤ (dualGraph A.curve).degree K := by
        let g : A.curve.N → ConnectedComponents A.curve.N := fun x =>
          ConnectedComponents.mk (A.curve.partner x)
        have hmaps : Set.MapsTo g brK ((dualGraph A.curve).neighborFinset K : Set _) := by
          intro x ⟨hxK, hxbr⟩
          have hp := A.curve.paired_partner hxbr
          rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset, dualGraph_adj_iff]
          exact ⟨hxK ▸ hnoself x (A.curve.partner x) hp, x, A.curve.partner x, hp, hxK, rfl⟩
        have hinj : Set.InjOn g brK := by
          intro x₁ ⟨hx₁K, hx₁br⟩ x₂ ⟨hx₂K, hx₂br⟩ hg
          exact (genusZero_unique_node_between A.genus_eq (A.curve.paired_partner hx₁br)
            (A.curve.paired_partner hx₂br) (hx₁K.trans hx₂K.symm) hg).1
        have hle := Set.ncard_le_ncard_of_injOn g hmaps hinj ((dualGraph A.curve).neighborFinset K).finite_toSet
        rwa [Set.ncard_coe_Finset] at hle
      have hsp_ge : 3 ≤ (specialOn A K).ncard := by
        have hfin : (specialOn A K).Finite := by
          have hmk : (A.curve.ν ⁻¹' Set.range A.mark).Finite := by
            have heq : A.curve.ν ⁻¹' Set.range A.mark = ⋃ i : Fin k, A.curve.ν ⁻¹' {A.mark i} := by
              ext y; simp [eq_comm]
            rw [heq]; exact Set.finite_iUnion fun i =>
              Set.finite_of_ncard_ne_zero (by rw [A.mark_fibre_ncard i]; decide)
          exact (A.curve.branchPoints_finite.union hmk).subset fun _ h => h.2
        by_contra hlt; exact hnu K ⟨hgen K, hfin, by omega⟩
      have hex_mark : ∃ x : A.curve.N, ConnectedComponents.mk x = K ∧ A.curve.ν x ∈ Set.range A.mark := by
        by_contra hnone; push_neg at hnone
        have hsub : specialOn A K ⊆ brK := fun x ⟨hxK, hsp⟩ => ⟨hxK, hsp.resolve_right (hnone x hxK)⟩
        have hle := (Set.ncard_le_ncard hsub hbr_fin).trans hbr_le; omega
      obtain ⟨x, hxK, i, hi⟩ := hex_mark
      have hfix_x : φ.lift x = x := by
        by_contra hne
        exact A.legal.2 i ⟨φ.lift x, x, hne, by rw [← φ.hom_ν, ← hi, φ.hom_mark], hi.symm⟩
      calc fGraph K = fGraph (ConnectedComponents.mk x) := by rw [← hxK]
        _ = ConnectedComponents.mk (φ.lift x) := rfl
        _ = K := by rw [hfix_x, hxK]
    have hfix_all : ∀ K, fGraph K = K :=
      tree_aut_fix_of_fix_leaves (dualGraph A.curve) htree fGraph hfix_leaves
    apply MarkedCurve.Iso.ext; intro x
    let K := ConnectedComponents.mk x
    let U : TopologicalSpace.Opens A.curve.N := ⟨E A K, (isClopen_E A K).2⟩
    haveI : CompactSpace U := isCompact_iff_compactSpace.1 (isClopen_E A K).1.isCompact
    haveI : ConnectedSpace U := isConnected_iff_connectedSpace.1
      (by show IsConnected (E A K); rw [E_eq_component A K rfl]; exact isConnected_connectedComponent)
    have hmaps : ∀ u : U, φ.lift u.val ∈ U := fun u => by
      change ConnectedComponents.mk (φ.lift u.val) = K
      exact (hfix_all (ConnectedComponents.mk u.val)).trans u.2
    have hmaps_inv : ∀ u : U, φ.lift.symm u.val ∈ U := fun u => by
      have h2 : fGraph.symm (ConnectedComponents.mk u.val) = ConnectedComponents.mk u.val := by
        apply fGraph.injective; rw [fGraph.apply_symm_apply, hfix_all]
      change ConnectedComponents.mk (φ.lift.symm u.val) = K
      exact h2.trans u.2
    let res : U ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ U :=
      { toFun := fun u => ⟨φ.lift u.val, hmaps u⟩
        invFun := fun u => ⟨φ.lift.symm u.val, hmaps_inv u⟩
        left_inv := fun u => Subtype.ext (φ.lift.symm_apply_apply u.val)
        right_inv := fun u => Subtype.ext (φ.lift.apply_symm_apply u.val)
        contMDiff_toFun := fun u => by
          rw [contMDiffAt_iff_target]
          exact ⟨((φ.lift.continuous.comp continuous_subtype_val).subtype_mk hmaps).continuousAt,
            (contMDiffAt_iff_target.mp ((φ.lift.contMDiff.comp contMDiff_subtype_val) u)).2⟩
        contMDiff_invFun := fun u => by
          rw [contMDiffAt_iff_target]
          exact ⟨((φ.lift.symm.continuous.comp continuous_subtype_val).subtype_mk hmaps_inv).continuousAt,
            (contMDiffAt_iff_target.mp ((φ.lift.symm.contMDiff.comp contMDiff_subtype_val) u)).2⟩ }
    have hfix_sp : ∀ u : U, u.val ∈ specialOn A K → res u = u := by
      intro u ⟨_, hsp⟩; apply Subtype.ext
      rcases hsp with hubr | ⟨i, hi⟩
      · have hp := A.curve.paired_partner hubr
        exact (genusZero_unique_node_between A.genus_eq (hpaired _ _ hp) hp
          (hfix_all (ConnectedComponents.mk u.val))
          (hfix_all (ConnectedComponents.mk (A.curve.partner u.val)))).1
      · by_contra hne
        exact A.legal.2 i ⟨φ.lift u.val, u.val, hne, by rw [← φ.hom_ν, ← hi, φ.hom_mark], hi.symm⟩
    have hsp_fin : (specialOn A K).Finite := by
      have hmk : (A.curve.ν ⁻¹' Set.range A.mark).Finite := by
        have heq : A.curve.ν ⁻¹' Set.range A.mark = ⋃ i : Fin k, A.curve.ν ⁻¹' {A.mark i} := by
          ext y; simp [eq_comm]
        rw [heq]; exact Set.finite_iUnion fun i =>
          Set.finite_of_ncard_ne_zero (by rw [A.mark_fibre_ncard i]; decide)
      exact (A.curve.branchPoints_finite.union hmk).subset fun _ h => h.2
    have hsp_ge : 2 < (specialOn A K).ncard := by
      by_contra hle; exact hnu K ⟨hgen K, hsp_fin, by omega⟩
    obtain ⟨s₁, hs₁, s₂, hs₂, s₃, hs₃, h12, h13, h23⟩ := (Set.two_lt_ncard hsp_fin).mp hsp_ge
    obtain ⟨ψ⟩ := genusZeroUniformization U (hgen K)
    let aut : AN.RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere := (ψ.symm.trans res).trans ψ
    have hfix_aut : ∀ u : U, u.val ∈ specialOn A K → aut (ψ u) = ψ u := fun u hu => by
      change ψ (res (ψ.symm (ψ u))) = ψ u; rw [ψ.symm_apply_apply, hfix_sp u hu]
    let u₁ : U := ⟨s₁, hs₁.1⟩; let u₂ : U := ⟨s₂, hs₂.1⟩; let u₃ : U := ⟨s₃, hs₃.1⟩
    have hid_aut := riemannSphere_aut_fix_three aut (ψ u₁) (ψ u₂) (ψ u₃)
      (fun h => h12 (congrArg Subtype.val (ψ.toEquiv.injective h)))
      (fun h => h23 (congrArg Subtype.val (ψ.toEquiv.injective h)))
      (fun h => h13 (congrArg Subtype.val (ψ.toEquiv.injective h)))
      (hfix_aut u₁ hs₁) (hfix_aut u₂ hs₂) (hfix_aut u₃ hs₃) (ψ ⟨x, rfl⟩)
    have hres_x : res ⟨x, rfl⟩ = ⟨x, rfl⟩ := by
      apply ψ.toEquiv.injective
      show ψ (res ⟨x, rfl⟩) = ψ ⟨x, rfl⟩
      have : aut (ψ ⟨x, rfl⟩) = ψ (res ⟨x, rfl⟩) := by
        change ψ (res (ψ.symm (ψ ⟨x, rfl⟩))) = _; rw [ψ.symm_apply_apply]
      rw [← this, hid_aut]
    exact congrArg Subtype.val hres_x
  exact ⟨fun φ₁ φ₂ => (hid φ₁).trans (hid φ₂).symm⟩

theorem genusZero_autGroup_subsingleton_of_noUnstable {k : ℕ} (A : MarkedCurve 0 k)
    (hnu : ∀ K : ConnectedComponents A.curve.N, ¬ unstableRational A K) :
    Subsingleton (DM.automorphismGroup (DM.markedRelation 0 k) A) := by
  have hsub := genusZero_aut_subsingleton_of_noUnstable A hnu
  refine ⟨fun σ τ => ?_⟩
  obtain ⟨e₁, he₁⟩ := Set.mem_range.1 σ.2.1; obtain ⟨e₂, he₂⟩ := Set.mem_range.1 τ.2.1
  exact Subtype.ext (he₁.symm.trans ((congrArg MarkedCurve.Iso.hom (@Subsingleton.elim _ hsub e₁ e₂)).trans he₂))

theorem genusZero_isStable_of_noUnstable {k : ℕ} (A : MarkedCurve 0 k)
    (hnu : ∀ K : ConnectedComponents A.curve.N, ¬ unstableRational A K) :
    DM.IsStable (DM.markedRelation 0 k) A :=
  @Finite.of_subsingleton _ (genusZero_autGroup_subsingleton_of_noUnstable A hnu)

theorem genusZero_aut_subsingleton {k : ℕ} (A : DM.StableMarked 0 k) :
    Subsingleton (MarkedCurve.Aut A.val) :=
  genusZero_aut_subsingleton_of_noUnstable A.val (noUnstableRational_of_isStable 0 k A.val A.property)

theorem genusZero_autGroup_subsingleton {k : ℕ} (A : DM.StableMarked 0 k) :
    Subsingleton (DM.automorphismGroup (DM.markedRelation 0 k) A.val) :=
  genusZero_autGroup_subsingleton_of_noUnstable A.val
    (noUnstableRational_of_isStable 0 k A.val A.property)

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.Genus0Rigidity
end

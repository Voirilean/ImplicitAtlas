import ImplicitAtlas.Impl.Full.FA.ResolutionExistence.Assembly
import ImplicitAtlas.Impl.Full.FA.KanEven.Rel.Lift

/-!
# Chain data extends to resolution data

Every chain layer `d : ResolutionChainData E A ω n R` (Definition 7.5.3 (i)–(iv)) is the chain
layer of some `ResolutionData`, provided all gradings are even or `2 = 0` in `R`.  Each item after
the system of chains `λ` is either determined by the pinning fields of `d` or exists for an
arbitrary choice of `d`.
-/

noncomputable section

namespace ImplicitAtlas.Full.FA.KanEven

open CategoryTheory MonoidalCategory
open ImplicitAtlas.Full.FA

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4000

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
  {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
  {ω : CornerAtlas.EquivariantCoherentOrientation E A} {n : ℕ} {R : Type} [CommRing R]

/-- Items (v)–(vi) of Definition 7.5.3 exist over any chain layer. -/
theorem chain_extends (hpar : (∀ g : H, Even (E.gen.gr g)) ∨ (2 : R) = 0)
    (d : ResolutionChainData E A ω n R) :
    ∃ τ : ResolutionData E A ω R n, τ.toResolutionChainData = d := by
  letI hfinS : ∀ t, Finite (d.subAtlasB.index t) :=
    Resolution.subAtlasBFinite d.B_finite d.subAtlasB_index
  let faces : ∀ {T X : FlowTriple (Generators.pullback d.toSemiMap.toHom P)}
      (x : FaceDatum T X),
      ResolutionPinning.FaceData d.augData d.augCoh d.augObsCoh d.augPushCoh x :=
    fun x => d.faceData x
  let prods : ∀ {T U V : FlowTriple (Generators.pullback d.toSemiMap.toHom P)}
      (x : ProdDatum T U V),
      ResolutionPinning.ProdData d.augData d.augCoh d.augObsCoh d.augPushCoh x :=
    fun x => d.prodData x
  have hv : ResolutionPinning.VirtualPinned d.augData d.augCoh d.augObsCoh d.augPushCoh
      d.relFModule d.relIso d.bdFModule d.bdIso @faces @prods := d.virtualPinned
  have ho := AugmentedCoherence.FM.obstruction d.augCoh d.augObsCoh d.augPushCoh
    @faces @prods
  let obsF := AugmentedCoherence.FM.obsF d.augCoh d.augObsCoh d.augPushCoh @faces @prods ho
  let obsIso : ∀ t, obsF.obj t ≅ AugmentedFlow.augObs (d.augObsCoh t) := fun _ => Iso.refl _
  have hobs : ResolutionPinning.ObstructionPinned d.augData d.augCoh d.augObsCoh d.augPushCoh
      obsF obsIso @faces @prods :=
    AugmentedCoherence.FM.obstructionPinned _ _ _ _ _ ho
  -- the push-forward `s_*`, starting from the chain layer's `relFModule`
  let sS : FModule.Hom d.relFModule obsF :=
    { app := fun t => (d.relIso t).hom ≫
        AugmentedCoherence.FM.push d.augCoh d.augObsCoh d.augPushCoh t
      comm_prod := by
        intro t k q hl hr
        let x : ProdDatum t (t.left k q hl) (t.right k q hr) := ⟨k, q, hl, hr, rfl, rfl⟩
        have e0 : ∀ W : FModule (SuperComplex R) (Generators.pullback d.toSemiMap.toHom P),
            W.toFModuleData.prodMap x = W.prod t k q hl hr := by
          intro W
          simp only [FModuleData.prodMap, x, eqToHom_refl, tensor_id, Category.id_comp]
        have e1 : obsF.toFModuleData.prodMap x =
            AugmentedCoherence.FM.op d.augCoh d.augObsCoh d.augPushCoh @prods x :=
          (AugmentedCoherence.FM.inner_prod _ _ _ ho x).trans (Category.comp_id _)
        have key : d.relFModule.toFModuleData.prodMap x ≫ (d.relIso t).hom =
            ((d.relIso (t.left k q hl)).hom ⊗ (d.relIso (t.right k q hr)).hom) ≫
              (AugmentedCoherence.FM.vp d.augCoh d.augObsCoh d.augPushCoh @prods x ≫
                AugmentedCoherence.FM.arrow d.augCoh t) := by
          rw [AugmentedCoherence.FM.vp_arrow d.augCoh d.augObsCoh d.augPushCoh @prods x]
          refine AugmentedCoherence.Act.monoidal_tensor_hom_ext _ _ fun m i j hij a b => ?_
          have hp := hv.rel_prod x i j m hij a b
          simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
            TwistedRelations.tensorElem_map, AugmentedCoherence.FM.compareTensor,
            AugmentedCoherence.FM.compareAt_apply]
          exact hp
        have h2 := AugmentedCoherence.FM.push_prod d.augCoh d.augObsCoh d.augPushCoh @prods x
        rw [← e0 obsF, ← e0 d.relFModule, e1, tensor_comp, Category.assoc, h2,
          ← Category.assoc, ← Category.assoc, ← Category.assoc, key]
        simp only [Category.assoc]
      comm_face := by
        intro t k h0 hn
        let x : FaceDatum t (t.omit k h0 hn) := ⟨k, h0, hn, rfl⟩
        have e0 : ∀ W : FModule (SuperComplex R) (Generators.pullback d.toSemiMap.toHom P),
            W.toFModuleData.faceMap x = W.face t k h0 hn := by
          intro W
          simp only [FModuleData.faceMap, x, eqToHom_refl, Category.id_comp]
        have e1 : obsF.toFModuleData.faceMap x =
            AugmentedCoherence.FM.ofc d.augCoh d.augObsCoh d.augPushCoh @faces x :=
          (AugmentedCoherence.FM.inner_face _ _ _ ho x).trans (Category.comp_id _)
        have key : d.relFModule.toFModuleData.faceMap x ≫ (d.relIso t).hom =
            (d.relIso (t.omit k h0 hn)).hom ≫
              (AugmentedCoherence.FM.vf d.augCoh d.augObsCoh d.augPushCoh @faces x ≫
                AugmentedCoherence.FM.arrow d.augCoh t) := by
          rw [AugmentedCoherence.FM.vf_arrow d.augCoh d.augObsCoh d.augPushCoh @faces x]
          exact hv.rel_face x
        have h2 := AugmentedCoherence.FM.push_face d.augCoh d.augObsCoh d.augPushCoh @faces x
        rw [← e0 obsF, ← e0 d.relFModule, e1, Category.assoc, h2,
          ← Category.assoc, ← Category.assoc, ← Category.assoc, key]
        simp only [Category.assoc] }
  have h_seed : ∀ (g : H) (t : FlowTriple (Generators.pullback d.toSemiMap.toHom P))
      (a : d.subAtlasB.index t)
      (a' : d.subAtlasB.index ((ResolutionPullback.diagram E d.toSemiMap.toHom).gen.triple g t)),
      (d.subAtlasB_index _ a').val =
        (ResolutionPullback.atlas A d.toSemiMap.toHom).barAct g t (d.subAtlasB_index t a).val →
      d.augData.baseLabel _ a' = d.augData.baseLabel t a ∧
        HEq (d.augData.seed _ a').val (d.augData.seed t a).val := by
    intro g t a a' h
    obtain ⟨a'', h1, h2, h3⟩ := d.augData_seed_act g t a
    obtain rfl : a'' = a' := (d.subAtlasB_index _).injective (Subtype.ext (h1.trans h.symm))
    exact ⟨h2, h3⟩
  obtain ⟨relA, obsA, hrPin, hoPin, -, -, -, -, ho1, hoMul, hoFace, hoProd, hSact⟩ :=
    @AugmentedCoherence.act _ _ H _ (ResolutionPullback.diagram E d.toSemiMap.toHom)
      (ResolutionPullback.atlas A d.toSemiMap.toHom) d.B d.B_invariant d.subAtlasB hfinS
      d.subAtlasB_index d.subAtlasB_chartHomeo d.subAtlasB_isRestriction d.subAtlasB_chartLevel
      R _ d.augData
      (fun t s u h I y hy hy' => d.augData_ident_restr t s u h I y hy hy')
      (fun {_ _} x s I y => d.augData_ident_face x s I y)
      (fun {_ _ _} x s u I J y => d.augData_ident_prod x s u I J y)
      h_seed d.augCoh d.augObsCoh d.augPushCoh @faces @prods
      d.relFModule d.relIso d.bdFModule d.bdIso obsF obsIso sS hv hobs
      (fun _ => Category.comp_id _)
  have hrel : ∀ g t, relA g t = d.relAct g t := fun g t =>
    d.relAct_pinned_unique g t _ (hrPin g t)
  have hci : ∀ g t, HEq (((relA g t).f (FreeResolution.cochainDegree t)).hom
      (d.chainSystem.chain t))
      (d.chainSystem.chain ((ResolutionPullback.diagram E d.toSemiMap.toHom).gen.triple g t)) := by
    intro g t
    rw [hrel g t]
    exact d.chain_invariant g t
  have hos : ∀ t, obsF.Supp t →
      (ResolutionPullback.diagram E d.toSemiMap.toHom).toFlowCategoryDiagram.X.Supp t :=
    AugmentedCoherence.FM.suppOfZero obsF fun t ht =>
      (AugmentedFlow.augmented_isZero_of_not_supp ht (d.augCoh t) (d.augObsCoh t)).2.2
  have hfin : ∀ t, Finite (FModule.Strata obsF t) :=
    AugmentedCoherence.FM.finiteStrata obsF hos
  have hcof : ∀ t, Cofibrant R (obsF.obj t) := fun t =>
    AugmentedCoherence.FM.obsCofibrant (d.augObsCoh t)
  obtain ⟨r, act', h1, hmul, hface, hprod, hπ⟩ :=
    CofibrantExists.exists_equivariant (ResolutionPullback.diagram E d.toSemiMap.toHom).gen
      obsF hcof hfin obsA ho1 hoMul hoFace hoProd
  obtain ⟨lift, -, hlift, hliftInv⟩ :=
    Rel.exists_lift_rel (ResolutionPullback.diagram E d.toSemiMap.toHom).gen r.Q obsF r.π
      r.surj r.qis (ResolutionExistence.finite_Q r hfin)
      (ResolutionExistence.push sS d.chainSystem) act' obsA h1 hmul hface hprod hπ
      (ResolutionExistence.push_inv (ResolutionPullback.diagram E d.toSemiMap.toHom).gen sS
        d.chainSystem relA obsA hSact hci)
      (fun _ => False) (fun _ _ => Iff.rfl) (fun _ _ _ _ h => h.elim) (fun _ _ _ h => h.elim)
      (fun _ => 0) (fun _ h => h.elim) (fun _ h => h.elim) (fun _ _ h => h.elim)
      (hpar.imp id Or.inl)
  obtain ⟨K, isoK, fc, fm, hK, hKprod, hKface, hfc, hcycle, hone, hfm⟩ :=
    @AugmentedCoherence.fundamental _ _ H _ (ResolutionPullback.diagram E d.toSemiMap.toHom)
      (ResolutionPullback.atlas A d.toSemiMap.toHom) d.B d.B_invariant d.subAtlasB hfinS
      d.subAtlasB_index d.subAtlasB_chartHomeo d.subAtlasB_isRestriction d.subAtlasB_chartLevel
      R _ d.augData
      (fun t s u h I y hy hy' => d.augData_ident_restr t s u h I y hy hy')
      (fun {_ _} x s I y => d.augData_ident_face x s I y)
      (fun {_ _ _} x s u I J y => d.augData_ident_prod x s u I J y)
      h_seed d.augCoh d.augObsCoh d.augPushCoh @faces @prods
      obsF obsIso obsA r act' hobs hos hcof hoPin h1 hmul hπ hface hprod
  refine ⟨{ d with
    obstruction := obsF
    obsIso := obsIso
    obstructionPinned := hobs
    obstruction_supp := hos
    obstruction_strata := hfin
    replacement := r
    sStarData := sS
    sStarData_eq := fun _ => Category.comp_id _
    lamSystem := lift
    pi_lamTilde := hlift
    replacementAct := act'
    replacementAct_one := h1
    replacementAct_mul := hmul
    replacementAct_face := hface
    replacementAct_prod := hprod
    replacementAct_π := ?_
    lamTilde_invariant := hliftInv
    const := K
    constIso := isoK
    const_vanish := hK
    const_prod := hKprod
    const_face := hKface
    fundamentalCycle := fc
    fundamentalCycle_closed := hfc
    fundamentalCycle_eq_cycleOn := hcycle
    fundamentalMap := fm
    fundamental_to_one := hone
    fundamental_invariant := hfm }, rfl⟩
  intro g t
  obtain ⟨φ, hφ, nat, he⟩ := hoPin g t
  refine ⟨φ, hφ, nat, ?_⟩
  rw [← he, ← Category.assoc, hπ, Category.assoc]

end ImplicitAtlas.Full.FA.KanEven

end

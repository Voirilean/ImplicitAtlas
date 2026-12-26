import ImplicitAtlas.Specs.Full.VA.VirtualFunctional
import ImplicitAtlas.Impl.Full.VA.VirtualPresheaves.Diagrams
import ImplicitAtlas.Impl.Full.VA.GlobalObstructionPush.RawPush
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.ShrinkFrames

/-!
# The virtual cochains of a shrunken atlas

The deformation spaces of a shrunken atlas include into those of the original atlas. The
inclusions preserve the support conditions, the actions, the structure maps and the obstruction
coordinate, hence induce a morphism of relative virtual cochains commuting with the obstruction
projection.
-/

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.VA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.Shc

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
  [Fintype ι] {d : ℤ} {B : GA.Atlas X ι d} (Sh : GA.Shrinking B) (hv : GA.ShrinkValid Sh)

theorem incl_mem (I J : Finset ι) (p : ↥(deform (B.shrink Sh hv) I J)) :
    ((p.val.1, p.val.2.1, p.val.2.2.val) :
      GA.E B.lab Finset.univ × (ι → ℝ) × B.charts.space J) ∈ deform B I J := by
  obtain ⟨hIJ, hreg, hpos, h0, hco, y, hy, hf⟩ := p.property
  exact ⟨hIJ, (Sh.reg_sub J hreg).1, hpos, h0, hco, y.val, (Sh.reg_sub _ hy).1,
    Functional.Shr.shrink_foot (Sh := Sh) _ _ _ _ hf⟩

/-- The inclusion of the deformation spaces. -/
def incl (I J : Finset ι) : C(↥(deform (B.shrink Sh hv) I J), ↥(deform B I J)) where
  toFun p := ⟨(p.val.1, p.val.2.1, p.val.2.2.val), incl_mem Sh hv I J p⟩
  continuous_toFun :=
    Continuous.subtype_mk
      (Continuous.prod_mk (continuous_fst.comp continuous_subtype_val)
        (Continuous.prod_mk (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
          (continuous_subtype_val.comp
            (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))) _

theorem incl_supp (I J : Finset ι) (K : KSet X) (p : ↥(deform (B.shrink Sh hv) I J))
    (h : incl Sh hv I J p ∈ supp B I J K) : p ∈ supp (B.shrink Sh hv) I J K := by
  obtain ⟨h0, x, hx, hf⟩ := h
  exact ⟨h0, x, hx, Functional.Shr.foot_of_shrink (Sh := Sh) ∅ J p.val.2.2
    ((B.shrink Sh hv).base x) hf⟩

theorem incl_mapsTo (I J : Finset ι) (K : KSet X) :
    Set.MapsTo (incl Sh hv I J) (supp (B.shrink Sh hv) I J K)ᶜ (supp B I J K)ᶜ :=
  fun p hp h => hp (incl_supp Sh hv I J K p h)

theorem incl_act (I J : Finset ι) (γ : GA.Gamma B.lab Finset.univ)
    (p : ↥(deform (B.shrink Sh hv) I J)) :
    incl Sh hv I J (deformAct (B.shrink Sh hv) I J γ p) =
      deformAct B I J γ (incl Sh hv I J p) := rfl

theorem incl_deformMap (I J : Finset ι) {I' J' : Finset ι} (a : I ⊆ I') (b : I' ⊆ J')
    (c : J' ⊆ J) (p : ↥(deform (B.shrink Sh hv) I J)) :
    incl Sh hv I' J' (deformMap (B.shrink Sh hv) I J a b c p) =
      deformMap B I J a b c (incl Sh hv I J p) := by
  refine Subtype.ext (Prod.ext rfl (Prod.ext rfl ?_))
  have h1 := Functional.Shr.shrink_foot (Sh := Sh) _ _ _ _
    (deform_foot_proj (B.shrink Sh hv) I J a b c p)
  have h2 := deform_foot_proj B I J a b c (incl Sh hv I J p)
  exact ImplicitAtlas.Full.VA.foot_unique B h1 h2

variable (R : Type) [CommRing R]

/-- The induced map of relative singular chains. -/
def raw (I J : Finset ι) (K : KSet X) :
    HA.singularPair R (supp (B.shrink Sh hv) I J K)ᶜ ⟶ HA.singularPair R (supp B I J K)ᶜ :=
  HA.pairMap R _ _ (incl Sh hv I J) (incl_mapsTo Sh hv I J K)

theorem raw_equivariant (I J : Finset ι) (K : KSet X) (γ : GA.Gamma B.lab Finset.univ) :
    deformChainAct (B.shrink Sh hv) R I J K γ ≫ raw Sh hv R I J K =
      raw Sh hv R I J K ≫ deformChainAct B R I J K γ := by
  unfold raw deformChainAct
  erw [HA.pairMap_comp, HA.pairMap_comp]
  exact ImplicitAtlas.Full.VA.RelativePartial.pairCongr fun p => incl_act Sh hv I J γ p

/-- The induced map of invariant twisted chains. -/
def twisted (I J : Finset ι) (K : KSet X) :
    twistedChains (B.shrink Sh hv) R I J K ⟶ twistedChains B R I J K :=
  fixedMap R B.lab Finset.univ _ (deformChainAct (B.shrink Sh hv) R I J K) _
    (deformChainAct B R I J K) (raw Sh hv R I J K) (raw_equivariant Sh hv R I J K)

/-- The induced map of partial virtual cochains. -/
def partialMap (I J : Finset ι) (K : KSet X) :
    (partialRel (B.shrink Sh hv) R I J).obj K ⟶ (partialRel B R I J).obj K :=
  (HA.regradeFunctor R (d + (GA.dimE B.lab Finset.univ : ℤ))).map (twisted Sh hv R I J K)

theorem twisted_restrict (I J : Finset ι) (K L : KSet X) (h : L.1 ⊆ K.1) :
    twistedRestrict (B.shrink Sh hv) R I J K L h ≫ twisted Sh hv R I J L =
      twisted Sh hv R I J K ≫ twistedRestrict B R I J K L h := by
  unfold twisted twistedRestrict
  erw [fixedMap_comp, fixedMap_comp]
  apply ImplicitAtlas.Full.VA.RelativePartial.fixedCongr
  unfold raw rawRestrict
  erw [HA.pairMap_comp, HA.pairMap_comp]
  exact ImplicitAtlas.Full.VA.RelativePartial.pairCongr fun _ => rfl

theorem twisted_transfer (I J : Finset ι) {I' J' : Finset ι} (a : I ⊆ I') (b : I' ⊆ J')
    (c : J' ⊆ J) (K : KSet X) :
    twistedTransfer (B.shrink Sh hv) R I J a b c K ≫ twisted Sh hv R I' J' K =
      twisted Sh hv R I J K ≫ twistedTransfer B R I J a b c K := by
  unfold twisted twistedTransfer
  erw [fixedMap_comp, fixedMap_comp]
  apply ImplicitAtlas.Full.VA.RelativePartial.fixedCongr
  unfold raw rawTransfer
  erw [HA.pairMap_comp, HA.pairMap_comp]
  exact ImplicitAtlas.Full.VA.RelativePartial.pairCongr fun p =>
    incl_deformMap Sh hv I J a b c p

theorem partial_restrict (I J : Finset ι) (K L : KSet X) (h : L.1 ⊆ K.1) :
    (partialRel (B.shrink Sh hv) R I J).res K L h ≫ partialMap Sh hv R I J L =
      partialMap Sh hv R I J K ≫ (partialRel B R I J).res K L h := by
  have e := congrArg (HA.regradeFunctor R (d + (GA.dimE B.lab Finset.univ : ℤ))).map
    (twisted_restrict Sh hv R I J K L h)
  rw [Functor.map_comp, Functor.map_comp] at e
  exact e

theorem partial_transfer (I J : Finset ι) {I' J' : Finset ι} (a : I ⊆ I') (b : I' ⊆ J')
    (c : J' ⊆ J) (K : KSet X) :
    (relTransfer (B.shrink Sh hv) R I J a b c).app K ≫ partialMap Sh hv R I' J' K =
      partialMap Sh hv R I J K ≫ (relTransfer B R I J a b c).app K := by
  have e := congrArg (HA.regradeFunctor R (d + (GA.dimE B.lab Finset.univ : ℤ))).map
    (twisted_transfer Sh hv R I J a b c K)
  rw [Functor.map_comp, Functor.map_comp] at e
  exact e

/-- The morphism of unweighted interval diagrams. -/
def rawDiagramHom (K : KSet X) :
    HA.DiagramHom (rawRelDiagram (B.shrink Sh hv) R K) (rawRelDiagram B R K) where
  app I J _ := partialMap Sh hv R I J K
  naturality {I J _ _} _ e' a b := partial_transfer Sh hv R I J a e' b K

variable (h : GA.UnitsAt B.lab R)

/-- The morphism of normalized interval diagrams. -/
def diagramHom (K : KSet X) :
    HA.DiagramHom (relDiagram (B.shrink Sh hv) R h K) (relDiagram B R h K) where
  app I J _ := partialMap Sh hv R I J K
  naturality {I J I' J'} e e' a b := by
    rw [relDiagram_map, relDiagram_map, Linear.smul_comp, Linear.comp_smul]
    exact congrArg (transitionWeight B.lab R h J J' • ·)
      (partial_transfer Sh hv R I J a e' b K)

/-- The morphism of relative virtual cochain presheaves. -/
def phi : HA.KArrow (virtualRel (B.shrink Sh hv) R h) (virtualRel B R h) where
  app K := HA.totalMap (diagramHom Sh hv R h K)
  naturality K L hKL := by
    change HA.totalMap (relDiagramRes (B.shrink Sh hv) R h K L hKL) ≫
        HA.totalMap (diagramHom Sh hv R h L) =
      HA.totalMap (diagramHom Sh hv R h K) ≫ HA.totalMap (relDiagramRes B R h K L hKL)
    rw [← HA.totalMap_comp, ← HA.totalMap_comp]
    exact congrArg HA.totalMap
      (HA.DiagramHom.ext _ _ fun I J _ => partial_restrict Sh hv R I J K L hKL)

theorem phi_vertex (K : KSet X) (I : Finset ι) :
    HA.vertexIncl (relDiagram (B.shrink Sh hv) R h K) I ≫ (phi Sh hv R h).app K =
      partialMap Sh hv R I I K ≫ HA.vertexIncl (relDiagram B R h K) I :=
  (HA.vertexIncl_naturality (diagramHom Sh hv R h K) I).symm

/-! ## The obstruction projection -/

theorem twisted_obstruction (I J : Finset ι) :
    twisted Sh hv R I J (fullSupport X) ≫ twistedObstruction B R I J =
      twistedObstruction (B.shrink Sh hv) R I J := by
  unfold twisted twistedObstruction
  erw [fixedMap_comp]
  apply ImplicitAtlas.Full.VA.RelativePartial.fixedCongr
  unfold raw rawObstruction
  erw [HA.pairMap_comp]
  exact ImplicitAtlas.Full.VA.RelativePartial.pairCongr fun _ => rfl

theorem partial_push (I J : Finset ι) :
    Offset.translateMap d (partialMap Sh hv R I J (fullSupport X)) ≫ ImplicitAtlas.Full.VA.partialPush B R I J =
      ImplicitAtlas.Full.VA.partialPush (B.shrink Sh hv) R I J := by
  refine (Offset.map_precomp d (GA.dimE B.lab Finset.univ : ℤ)
    (twisted Sh hv R I J (fullSupport X)) (twistedObstruction B R I J)).trans ?_
  rw [twisted_obstruction]
  rfl

theorem rawPush_natural (q : ℤ)
    (x : HA.flagSum (rawRelDiagram (B.shrink Sh hv) R (fullSupport X)) (d + q)) :
    rawPushLin B R q (d + q) rfl
        (HA.flagSumMap (rawDiagramHom Sh hv R (fullSupport X)) (d + q) x) =
      rawPushLin (B.shrink Sh hv) R q (d + q) rfl x := by
  refine flagSum_induction (rawRelDiagram (B.shrink Sh hv) R (fullSupport X)) (d + q)
    (P := fun x => rawPushLin B R q (d + q) rfl
        (HA.flagSumMap (rawDiagramHom Sh hv R (fullSupport X)) (d + q) x) =
      rawPushLin (B.shrink Sh hv) R q (d + q) rfl x) ?_ ?_ ?_ x
  · simp only [map_zero]
  · intro a b ha hb
    simp only [map_add, ha, hb]
  · intro p σ z
    rw [HA.flagSumMap_in, HA.flagColumnMap_in]
    match p, σ, z with
    | 0, σ, z =>
      rw [rawPushLin_zero, rawPushLin_zero, rawColumnZero_in, rawColumnZero_in]
      have key : ∀ (I J : Finset ι) (n : ℤ) (hn : n = d + q)
          (w : ((partialRel (B.shrink Sh hv) R I J).obj (fullSupport X)).X n),
          ((ImplicitAtlas.Full.VA.partialPush B R I J).f q).hom
              (HA.castX ((partialRel B R I J).obj (fullSupport X)) hn
                (((partialMap Sh hv R I J (fullSupport X)).f n).hom w)) =
            ((ImplicitAtlas.Full.VA.partialPush (B.shrink Sh hv) R I J).f q).hom
              (HA.castX ((partialRel (B.shrink Sh hv) R I J).obj (fullSupport X)) hn w) := by
        intro I J n hn w
        subst hn
        exact congrArg (fun f => (f.f q).hom w) (partial_push Sh hv R I J)
      exact key (σ 0) (σ (Fin.last 0)) _ _ z
    | p + 1, σ, z =>
      rw [rawPushLin_succ, rawPushLin_succ]

theorem push_phi :
    Offset.translateMap d ((phi Sh hv R h).app (fullSupport X)) ≫ ImplicitAtlas.Full.VA.virtualPush B R h =
      ImplicitAtlas.Full.VA.virtualPush (B.shrink Sh hv) R h := by
  have hcomm : HA.DiagramHom.comp (diagramHom Sh hv R h (fullSupport X))
        (toRawHom B R h (fullSupport X)) =
      HA.DiagramHom.comp (toRawHom (B.shrink Sh hv) R h (fullSupport X))
        (rawDiagramHom Sh hv R (fullSupport X)) := by
    refine HA.DiagramHom.ext _ _ fun I J e => ?_
    change partialMap Sh hv R I J (fullSupport X) ≫ (transitionWeight B.lab R h J ∅ • 𝟙 _) =
      (transitionWeight B.lab R h J ∅ • 𝟙 _) ≫ partialMap Sh hv R I J (fullSupport X)
    rw [Linear.comp_smul, Linear.smul_comp]
    exact congrArg (transitionWeight B.lab R h J ∅ • ·)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  have htot : (phi Sh hv R h).app (fullSupport X) ≫
        HA.totalMap (toRawHom B R h (fullSupport X)) =
      HA.totalMap (toRawHom (B.shrink Sh hv) R h (fullSupport X)) ≫
        HA.totalMap (rawDiagramHom Sh hv R (fullSupport X)) := by
    change HA.totalMap (diagramHom Sh hv R h (fullSupport X)) ≫ _ = _
    rw [← HA.totalMap_comp, ← HA.totalMap_comp, hcomm]
  have hraw : Offset.translateMap d (HA.totalMap (rawDiagramHom Sh hv R (fullSupport X))) ≫
      rawPush B R = rawPush (B.shrink Sh hv) R := by
    apply HomologicalComplex.Hom.ext
    funext q
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact rawPush_natural Sh hv R q x
  change Offset.translateMap d ((phi Sh hv R h).app (fullSupport X)) ≫
      Offset.translateMap d (HA.totalMap (toRawHom B R h (fullSupport X))) ≫ rawPush B R =
    Offset.translateMap d (HA.totalMap (toRawHom (B.shrink Sh hv) R h (fullSupport X))) ≫
      rawPush (B.shrink Sh hv) R
  rw [← Category.assoc, ← hraw]
  have hc : ∀ {K L M : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L) (g : L ⟶ M),
      Offset.translateMap d f ≫ Offset.translateMap d g = Offset.translateMap d (f ≫ g) :=
    fun _ _ => rfl
  rw [hc, htot, ← hc, Category.assoc]

theorem translate_natural {K L : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L) (d : ℤ) :
    HomologicalComplex.homologyMap (Offset.translateMap d f) 0 ≫ (translateHomologyIso L d).hom =
      (translateHomologyIso K d).hom ≫ HomologicalComplex.homologyMap f d := by
  have sc : ∀ {M N : CochainComplex (ModuleCat.{0} R) ℤ} (g : M ⟶ N) (i j k : ℤ)
      (hi : (ComplexShape.up ℤ).prev j = i) (hk : (ComplexShape.up ℤ).next j = k),
      HomologicalComplex.homologyMap g j ≫ (N.homologyIsoSc' i j k hi hk).hom =
        (M.homologyIsoSc' i j k hi hk).hom ≫ ShortComplex.homologyMap
          ((HomologicalComplex.shortComplexFunctor' (ModuleCat.{0} R) (ComplexShape.up ℤ)
            i j k).map g) := by
    intro M N g i j k hi hk
    change ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor (ModuleCat.{0} R)
          (ComplexShape.up ℤ) j).map g) ≫
        ShortComplex.homologyMap ((HomologicalComplex.natIsoSc' (ModuleCat.{0} R)
          (ComplexShape.up ℤ) i j k hi hk).hom.app N) =
      ShortComplex.homologyMap ((HomologicalComplex.natIsoSc' (ModuleCat.{0} R)
          (ComplexShape.up ℤ) i j k hi hk).hom.app M) ≫ _
    rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
    congr 1
    exact (HomologicalComplex.natIsoSc' (ModuleCat.{0} R)
      (ComplexShape.up ℤ) i j k hi hk).hom.naturality g
  have cst : ∀ (a b : ℤ) (h : a = b),
      HomologicalComplex.homologyMap f a ≫ eqToHom (congrArg (fun n => L.homology n) h) =
        eqToHom (congrArg (fun n => K.homology n) h) ≫ HomologicalComplex.homologyMap f b := by
    intro a b h
    subst h
    simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  have s2 : ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor' (ModuleCat.{0} R)
        (ComplexShape.up ℤ) (d + -1) (d + 0) (d + 1)).map f) ≫
        (L.homologyIsoSc' (d + -1) (d + 0) (d + 1) (by simp [sub_eq_add_neg]) (by simp)).inv =
      (K.homologyIsoSc' (d + -1) (d + 0) (d + 1) (by simp [sub_eq_add_neg]) (by simp)).inv ≫
        HomologicalComplex.homologyMap f (d + 0) := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (sc f _ _ _ _ _).symm
  unfold translateHomologyIso
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc]
  rw [← Category.assoc, sc (Offset.translateMap d f) (-1) 0 1 (by simp) (by simp),
    Category.assoc]
  refine congrArg _ ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (fun m => m ≫ eqToHom (congrArg (fun n => L.homology n) (add_zero d)))
    s2).trans ?_
  rw [Category.assoc, cst (d + 0) d (add_zero d)]

/-- The obstruction classes of the shrunken atlas are pushed forward as in the original one. -/
theorem virtualPushClass_phi
    (x : ((virtualRel (B.shrink Sh hv) R h).obj (fullSupport X)).homology d) :
    virtualPushClass (B.shrink Sh hv) R h x =
      virtualPushClass B R h
        ((HomologicalComplex.homologyMap ((phi Sh hv R h).app (fullSupport X)) d).hom x) := by
  have nat : ∀ {K L : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L),
      (translateHomologyIso K d).inv ≫
          HomologicalComplex.homologyMap (Offset.translateMap d f) 0 =
        HomologicalComplex.homologyMap f d ≫ (translateHomologyIso L d).inv := by
    intro K L f
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact translate_natural R f d
  unfold virtualPushClass
  have e := nat ((phi Sh hv R h).app (fullSupport X))
  have e' : HomologicalComplex.homologyMap (ImplicitAtlas.Full.VA.virtualPush (B.shrink Sh hv) R h) 0 =
      HomologicalComplex.homologyMap
          (Offset.translateMap d ((phi Sh hv R h).app (fullSupport X))) 0 ≫
        HomologicalComplex.homologyMap (ImplicitAtlas.Full.VA.virtualPush B R h) 0 := by
    rw [← HomologicalComplex.homologyMap_comp, push_phi]
  change ((translateHomologyIso ((virtualRel (B.shrink Sh hv) R h).obj (fullSupport X)) d).inv ≫
      HomologicalComplex.homologyMap (ImplicitAtlas.Full.VA.virtualPush (B.shrink Sh hv) R h) 0).hom x =
    (HomologicalComplex.homologyMap ((phi Sh hv R h).app (fullSupport X)) d ≫
      (translateHomologyIso ((virtualRel B R h).obj (fullSupport X)) d).inv ≫
        HomologicalComplex.homologyMap (ImplicitAtlas.Full.VA.virtualPush B R h) 0).hom x
  rw [e', ← Category.assoc, e, Category.assoc]
  rfl

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Functional.Shc

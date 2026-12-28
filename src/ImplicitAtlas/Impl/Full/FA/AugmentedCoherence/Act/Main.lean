import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Act.Helpers
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActChart.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActObs.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActRel.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActProd.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.ActSStar.Main

/-!
The action of `H` on the augmented relative virtual cochain complex `C_•vir(X rel ∂X)⁺`
and on the augmented obstruction complex `C_•(E)⁺` (Pardon, §7.3 and Remark 7.5.4).

The chart action is supplied by `actChart`; the naturality, unitality, multiplicativity and
face compatibility of the induced maps on the relative complexes and obstruction complexes
are `actRel` and `actObs`; product compatibility is `actProd`; compatibility with `s_*` is
`actSStar`.  This file assembles these into the pinned action and proves the remaining
compatibilities with the face and product maps using the pinnedness of those maps.
-/

noncomputable section
open CategoryTheory MonoidalCategory
open ImplicitAtlas.Full ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.FA.AugmentedFlow

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Full.FA.AugmentedCoherence

namespace ActMain

variable {C : Type*} [Category C]

theorem eqToHom_congr_path {X Y : C} (h h' : X = Y) : eqToHom h = eqToHom h' := by
  rw [Subsingleton.elim h h']

theorem eqToHom_trans_path {X Y Z : C} (h : X = Y) (h' : Y = Z) :
    eqToHom (h.trans h') = eqToHom h ≫ eqToHom h' := by
  cases h; cases h'; simp

theorem eq_of_comp_iso_hom_eq {X Y Z : C} (e : Y ≅ Z) (f g : X ⟶ Y)
    (h : f ≫ e.hom = g ≫ e.hom) : f = g := by
  calc f = f ≫ 𝟙 Y := (Category.comp_id f).symm
    _ = f ≫ e.hom ≫ e.inv := by rw [Iso.hom_inv_id]
    _ = (f ≫ e.hom) ≫ e.inv := by rw [Category.assoc]
    _ = (g ≫ e.hom) ≫ e.inv := by rw [h]
    _ = g ≫ e.hom ≫ e.inv := by rw [Category.assoc]
    _ = g ≫ 𝟙 Y := by rw [Iso.hom_inv_id]
    _ = g := Category.comp_id g

theorem eq_of_iso_hom_comp_eq {X Y Z : C} (e : X ≅ Y) (f g : Y ⟶ Z)
    (h : e.hom ≫ f = e.hom ≫ g) : f = g := by
  calc f = 𝟙 Y ≫ f := (Category.id_comp f).symm
    _ = (e.inv ≫ e.hom) ≫ f := by rw [Iso.inv_hom_id]
    _ = e.inv ≫ (e.hom ≫ f) := by rw [Category.assoc]
    _ = e.inv ≫ (e.hom ≫ g) := by rw [h]
    _ = (e.inv ≫ e.hom) ≫ g := by rw [Category.assoc]
    _ = 𝟙 Y ≫ g := by rw [Iso.inv_hom_id]
    _ = g := Category.id_comp g

theorem iso_inv_hom_comp_assoc {X Y Z : C} (e : X ≅ Y) (f : Y ⟶ Z) :
    e.inv ≫ e.hom ≫ f = f := by
  rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]

end ActMain

open Act ActMain

section Helpers

variable {R : Type} [CommRing R]

theorem comp_f_hom_apply {A B C : HA.ComplexOf R} (u : A ⟶ B) (v : B ⟶ C) (m : ℤ)
    (x : A.X m) :
    ((u ≫ v).f m).hom x = (v.f m).hom ((u.f m).hom x) := rfl

theorem shiftMap_eqToHom_comm' {C D : HA.ComplexOf R} (f : C ⟶ D) (k k' : ℤ) (h : k = k')
    (e1 : AugmentedFlow.shiftCx k C = AugmentedFlow.shiftCx k' C)
    (e2 : AugmentedFlow.shiftCx k D = AugmentedFlow.shiftCx k' D) :
    eqToHom e1 ≫ AugmentedFlow.shiftMap f k' =
      AugmentedFlow.shiftMap f k ≫ eqToHom e2 := by
  cases h
  have h1 : e1 = rfl := Subsingleton.elim _ _
  have h2 : e2 = rfl := Subsingleton.elim _ _
  rw [h1, h2]
  simp

theorem iso_inv_hom_apply {S T : SuperComplex R} (e : S ≅ T) (i : ℤ) (z : T.X i) :
    ((e.hom.f i).hom) (((e.inv.f i).hom) z) = z := by
  have h : ((e.inv ≫ e.hom).f i).hom z = z := by
    rw [e.inv_hom_id]
    rfl
  simpa only [HomologicalComplex.comp_f, ModuleCat.comp_apply] using h

end Helpers

/-- **XT3_FLOER_AUG_ACT**: the action of `H` on the augmented relative complex and on the
augmented obstruction complex, pinned to the chart action, is unital, multiplicative,
commutes with the face and product maps, and commutes with `s_*`. -/
theorem act :
  ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
    {F : EquivariantFlowCategoryDiagram Z P H} (Atl : EquivariantCornerAtlas F)
    (B : ∀ t : FlowTriple P, Set (Atl.index t))
    (hB : ∀ (g : H) (t : FlowTriple P), Atl.barAct g t '' B t = B (F.gen.triple g t))
    (subB : CornerAtlas F.toFlowCategoryDiagram) [∀ t, Finite (subB.index t)]
    (e : ∀ t, subB.index t ≃ ↥(B t))
    (hc : ∀ (t : FlowTriple P) (s : F.X.Strata t)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s)),
      (subB.atlas t s).atlas.charts.space I ≃ₜ
        (Atl.atlas t s).atlas.charts.space (I.image (Resolution.incIdx e t s)))
    (hrestr : ∀ (t : FlowTriple P) (s : F.X.Strata t),
      IsRestriction (subB.atlas t s).atlas.toPre (Atl.atlas t s).atlas.toPre
        (Resolution.incIdx e t s) (fun x y => x = y) (hc t s))
    (hlevel : ∀ (t : FlowTriple P) (s : F.X.Strata t)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s))
      (y : (subB.atlas t s).atlas.charts.space I),
      ((subB.atlas t s).chartLevel I y).1 =
        ((Atl.atlas t s).chartLevel _ (hc t s I y)).1)
    {R : Type} [CommRing R] (data : AugmentedFlow.AugmentationData subB R)
    (h_restr : ∀ (t : FlowTriple P) (s s' : F.X.Strata t) (h : s ≤ s')
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index t s'))
      (y : (subB.atlas t s').atlas.charts.space I)
      (hy : (subB.atlas t s').chartLevel I y ≤ ⟨s, h⟩)
      (hy' : (Atl.atlas t s').chartLevel _ (hc t s' I y) ≤ ⟨s, h⟩),
      HEq (hc t s _ (data.ident.restr t s s' h I ⟨y, hy⟩))
        (Atl.identification.restr t s s' h _ ⟨hc t s' I y, hy'⟩))
    (h_face : ∀ {T U : FlowTriple P} (d : FaceDatum T U) (s : F.X.Strata U)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index U s))
      (y : (subB.atlas U s).atlas.charts.space I),
      HEq (hc T (faceStratum F.X d s) _ (data.ident.face d s I y))
        (Atl.identification.face d s _ (hc U s I y)))
    (h_prod : ∀ {T U V : FlowTriple P} (d : ProdDatum T U V) (sU : F.X.Strata U) (sV : F.X.Strata V)
      (I : Finset (cornerIndex F.toFlowCategoryDiagram subB.index U sU))
      (J : Finset (cornerIndex F.toFlowCategoryDiagram subB.index V sV))
      (y : (subB.atlas U sU).atlas.charts.space I × (subB.atlas V sV).atlas.charts.space J),
      HEq (hc T (prodStratum F.X d sU sV) _ (data.ident.prod d sU sV I J y))
        (Atl.identification.prod d sU sV _ _ (hc U sU I y.1, hc V sV J y.2)))
    (h_seed : ∀ (g : H) (t : FlowTriple P) (a : subB.index t) (a' : subB.index (F.gen.triple g t)),
      (e _ a').val = Atl.barAct g t (e t a).val →
      data.baseLabel _ a' = data.baseLabel t a ∧ HEq (data.seed _ a').val (data.seed t a).val)
    (coh : ∀ t, AugmentedFlow.Coherent data t) (oc : ∀ t, AugmentedFlow.ObsCoherent data t)
    (pc : ∀ t, AugmentedFlow.PushCoherent data t)
    (faces : ∀ {T X : FlowTriple P} (d : FaceDatum T X),
      ResolutionPinning.FaceData data coh oc pc d)
    (prods : ∀ {T U V : FlowTriple P} (d : ProdDatum T U V),
      ResolutionPinning.ProdData data coh oc pc d)
    (relF : FModule (SuperComplex R) P)
    (relIso : ∀ t, relF.obj t ≅ AugmentedFlow.shiftCx (-t.vdim) (AugmentedFlow.augRel (coh t)))
    (bdF : FModule (SuperComplex R) P)
    (bdIso : ∀ t, bdF.obj t ≅ AugmentedFlow.shiftCx (-t.vdim) (AugmentedFlow.augBd (coh t)))
    (obsF : FModule (SuperComplex R) P)
    (obsIso : ∀ t, obsF.obj t ≅ AugmentedFlow.augObs (oc t))
    (sS : FModule.Hom relF obsF),
    (hv : ResolutionPinning.VirtualPinned data coh oc pc relF relIso bdF bdIso faces prods) →
    (ho : ResolutionPinning.ObstructionPinned data coh oc pc obsF obsIso faces prods) →
    (hsS : ∀ t, sS.app t ≫ (obsIso t).hom =
      (relIso t).hom ≫ AugmentedFlow.sStar (pc t) (coh t) (oc t)) →
    ∃ (relA : ∀ (g : H) (t : FlowTriple P), relF.obj t ⟶ relF.obj (F.gen.triple g t))
      (obsA : ∀ (g : H) (t : FlowTriple P), obsF.obj t ⟶ obsF.obj (F.gen.triple g t)),
      (∀ g t, ResolutionPinning.IsPinnedAct Atl (Resolution.incIdx e) hc data coh g t
        (relIso t) (relIso (F.gen.triple g t)) (relA g t)) ∧
      (∀ g t, ∃ φ : ResolutionPinning.ChartActFamily data g t,
        ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data g t φ ∧
        ∃ nat : ResolutionPinning.ObsActNatural data φ,
          obsA g t ≫ (obsIso (F.gen.triple g t)).hom =
            (obsIso t).hom ≫ ResolutionPinning.obsActOf Atl data oc φ nat) ∧
      (∀ t, HEq (relA 1 t) (𝟙 (relF.obj t))) ∧
      (∀ g h t, HEq (relA (g * h) t) (relA h t ≫ relA g (F.gen.triple h t))) ∧
      (∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
        (d' : FaceDatum (F.gen.triple g T) (F.gen.triple g U)), d'.k.val = d.k.val →
        relF.toFModuleData.faceMap d ≫ relA g T = relA g U ≫ relF.toFModuleData.faceMap d') ∧
      (∀ (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
        (d' : ProdDatum (F.gen.triple g T) (F.gen.triple g U) (F.gen.triple g V)),
        d'.k.val = d.k.val → HEq d'.q (F.gen.act _ g d.q) →
        relF.toFModuleData.prodMap d ≫ relA g T =
          (relA g U ⊗ relA g V) ≫ relF.toFModuleData.prodMap d') ∧
      (∀ t, HEq (obsA 1 t) (𝟙 (obsF.obj t))) ∧
      (∀ g h t, HEq (obsA (g * h) t) (obsA h t ≫ obsA g (F.gen.triple h t))) ∧
      (∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
        (d' : FaceDatum (F.gen.triple g T) (F.gen.triple g U)), d'.k.val = d.k.val →
        obsF.toFModuleData.faceMap d ≫ obsA g T = obsA g U ≫ obsF.toFModuleData.faceMap d') ∧
      (∀ (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
        (d' : ProdDatum (F.gen.triple g T) (F.gen.triple g U) (F.gen.triple g V)),
        d'.k.val = d.k.val → HEq d'.q (F.gen.act _ g d.q) →
        obsF.toFModuleData.prodMap d ≫ obsA g T =
          (obsA g U ⊗ obsA g V) ≫ obsF.toFModuleData.prodMap d') ∧
      (∀ g t, sS.app t ≫ obsA g t = relA g t ≫ sS.app (F.gen.triple g t)) := by
  intro Z P H hH F Atl B hB subB hFin e hc hrestr hlevel R hR data h_restr h_face h_prod h_seed
    coh oc pc faces prods relF relIso bdF bdIso obsF obsIso sS hv ho hsS
  classical
  -- chart actions for every `g` and `t`
  have hchart : ∀ (g : H) (t : FlowTriple P),
      ∃ φ : ResolutionPinning.ChartActFamily data g t,
        ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data g t φ := by
    intro g t
    exact actChart (R := R) Atl B hB subB e hc hrestr hlevel data g t
  choose φ hφ using hchart
  -- naturality, unitality, multiplicativity and face compatibility
  obtain ⟨natRall, oneR, mulR, faceR⟩ :=
    actRel (R := R) Atl B hB subB e hc hrestr hlevel data h_restr h_face h_prod h_seed coh
  obtain ⟨natOall, oneO, mulO, faceO, prodO⟩ :=
    actObs (R := R) Atl B hB subB e hc hrestr hlevel data h_restr h_face h_prod h_seed oc
  let natR : ∀ (g : H) (t : FlowTriple P), ResolutionPinning.RelActNatural Atl data (φ g t) :=
    fun g t => natRall g t (φ g t) (hφ g t)
  let natO : ∀ (g : H) (t : FlowTriple P), ResolutionPinning.ObsActNatural data (φ g t) :=
    fun g t => natOall g t (φ g t) (hφ g t)
  let relAct : ∀ (g : H) (t : FlowTriple P),
      AugmentedFlow.augRel (coh t) ⟶ AugmentedFlow.augRel (coh (F.gen.triple g t)) :=
    fun g t => ResolutionPinning.relActOf Atl data coh (φ g t) (natR g t)
  let obsAct : ∀ (g : H) (t : FlowTriple P),
      AugmentedFlow.augObs (oc t) ⟶ AugmentedFlow.augObs (oc (F.gen.triple g t)) :=
    fun g t => ResolutionPinning.obsActOf Atl data oc (φ g t) (natO g t)
  let K : FlowTriple P → HA.ComplexOf R := fun t =>
    AugmentedFlow.shiftCx (-t.vdim) (AugmentedFlow.augRel (coh t))
  let hshift : ∀ (g : H) (t : FlowTriple P),
      AugmentedFlow.shiftCx (-t.vdim) (AugmentedFlow.augRel (coh (F.gen.triple g t))) =
        K (F.gen.triple g t) :=
    fun g t => congrArg
      (fun k : ℤ => AugmentedFlow.shiftCx (-k) (AugmentedFlow.augRel (coh (F.gen.triple g t))))
      (ResolutionPinning.vdim_act g t).symm
  let actR : ∀ (g : H) (t : FlowTriple P), K t ⟶ K (F.gen.triple g t) :=
    fun g t => AugmentedFlow.shiftMap (relAct g t) (-t.vdim) ≫ eqToHom (hshift g t)
  let relA : ∀ (g : H) (t : FlowTriple P), relF.obj t ⟶ relF.obj (F.gen.triple g t) :=
    fun g t => (relIso t).hom ≫ actR g t ≫ (relIso (F.gen.triple g t)).inv
  let obsA : ∀ (g : H) (t : FlowTriple P), obsF.obj t ⟶ obsF.obj (F.gen.triple g t) :=
    fun g t => (obsIso t).hom ≫ obsAct g t ≫ (obsIso (F.gen.triple g t)).inv
  have relA_comp : ∀ (g : H) (t : FlowTriple P),
      relA g t ≫ (relIso (F.gen.triple g t)).hom = (relIso t).hom ≫ actR g t := by
    intro g t
    dsimp only [relA]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have obsA_comp : ∀ (g : H) (t : FlowTriple P),
      obsA g t ≫ (obsIso (F.gen.triple g t)).hom = (obsIso t).hom ≫ obsAct g t := by
    intro g t
    dsimp only [obsA]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have relA_apply : ∀ (g : H) (t : FlowTriple P) (i : ℤ) (z : (relF.obj t).X i),
      (((relIso (F.gen.triple g t)).hom.f i).hom (((relA g t).f i).hom z)) =
        ((actR g t).f i).hom (((relIso t).hom.f i).hom z) := by
    intro g t i z
    have h := congrArg (fun m : relF.obj t ⟶ K (F.gen.triple g t) => (m.f i).hom z)
      (relA_comp g t)
    simpa [comp_f_hom_apply] using h
  have obsA_apply : ∀ (g : H) (t : FlowTriple P) (i : ℤ) (z : (obsF.obj t).X i),
      (((obsIso (F.gen.triple g t)).hom.f i).hom (((obsA g t).f i).hom z)) =
        ((obsAct g t).f i).hom (((obsIso t).hom.f i).hom z) := by
    intro g t i z
    have h := congrArg (fun m : obsF.obj t ⟶ AugmentedFlow.augObs (oc (F.gen.triple g t)) =>
      (m.f i).hom z) (obsA_comp g t)
    simpa [comp_f_hom_apply] using h
  -- (1) pinnedness of the relative action
  have hpin : ∀ (g : H) (t : FlowTriple P),
      ResolutionPinning.IsPinnedAct Atl (Resolution.incIdx e) hc data coh g t
        (relIso t) (relIso (F.gen.triple g t)) (relA g t) := by
    intro g t
    refine ⟨φ g t, hφ g t, natR g t, ?_⟩
    exact relA_comp g t
  -- (2) the obstruction action is pinned by the chart family
  have hobsPin : ∀ (g : H) (t : FlowTriple P),
      ∃ φ : ResolutionPinning.ChartActFamily data g t,
        ResolutionPinning.IsChartAct Atl (Resolution.incIdx e) hc data g t φ ∧
        ∃ nat : ResolutionPinning.ObsActNatural data φ,
          obsA g t ≫ (obsIso (F.gen.triple g t)).hom =
            (obsIso t).hom ≫ ResolutionPinning.obsActOf Atl data oc φ nat := by
    intro g t
    exact ⟨φ g t, hφ g t, natO g t, obsA_comp g t⟩
  -- (3) unitality of `relA`
  have hrel_one : ∀ t : FlowTriple P, HEq (relA 1 t) (𝟙 (relF.obj t)) := by
    intro t
    let h1 : F.gen.triple 1 t = t := F.gen.triple_one t
    have hAug : AugmentedFlow.augRel (coh (F.gen.triple 1 t)) = AugmentedFlow.augRel (coh t) :=
      congrArg (fun s : FlowTriple P => AugmentedFlow.augRel (coh s)) h1
    have hK : K (F.gen.triple 1 t) = K t := congrArg K h1
    have hObj : relF.obj (F.gen.triple 1 t) = relF.obj t :=
      congrArg (fun s : FlowTriple P => relF.obj s) h1
    have hone := oneR t (φ 1 t) (hφ 1 t) (natR 1 t)
    have hR : relAct 1 t ≫ eqToHom hAug = 𝟙 (AugmentedFlow.augRel (coh t)) := by
      exact comp_eqToHom_eq_of_heq _ _ _ hone
    have hshiftR : AugmentedFlow.shiftMap (relAct 1 t) (-t.vdim) ≫
        eqToHom (congrArg (AugmentedFlow.shiftCx (-t.vdim)) hAug) =
        𝟙 (AugmentedFlow.shiftCx (-t.vdim) (AugmentedFlow.augRel (coh t))) := by
      calc
        AugmentedFlow.shiftMap (relAct 1 t) (-t.vdim) ≫
            eqToHom (congrArg (AugmentedFlow.shiftCx (-t.vdim)) hAug)
          = AugmentedFlow.shiftMap (relAct 1 t ≫ eqToHom hAug) (-t.vdim) := by
              rw [AugmentedFlow.shiftMap_comp, AugmentedFlow.shiftMap_eqToHom]
        _ = AugmentedFlow.shiftMap (𝟙 (AugmentedFlow.augRel (coh t))) (-t.vdim) := by rw [hR]
        _ = 𝟙 (AugmentedFlow.shiftCx (-t.vdim) (AugmentedFlow.augRel (coh t))) :=
              AugmentedFlow.shiftMap_id _ _
    have hpath : eqToHom (hshift 1 t) ≫ eqToHom (congrArg K h1) =
        eqToHom (congrArg (AugmentedFlow.shiftCx (-t.vdim)) hAug) := by
      rw [← eqToHom_trans_path]
    have hact1 : actR 1 t ≫ eqToHom (congrArg K h1) =
        𝟙 (AugmentedFlow.shiftCx (-t.vdim) (AugmentedFlow.augRel (coh t))) := by
      dsimp only [actR]
      rw [Category.assoc, hpath]
      exact hshiftR
    have hInv := iso_inv_eqToHom (X := fun s : FlowTriple P => relF.obj s)
      (Y := fun s : FlowTriple P => AugmentedFlow.shiftCx (-s.vdim) (AugmentedFlow.augRel (coh s)))
      relIso h1
    refine heq_of_comp_eqToHom (relA 1 t) (𝟙 (relF.obj t)) hObj ?_
    calc
      relA 1 t ≫ eqToHom hObj
        = (relIso t).hom ≫ actR 1 t ≫ (relIso (F.gen.triple 1 t)).inv ≫ eqToHom hObj := by
            dsimp only [relA]; simp only [Category.assoc]
      _ = (relIso t).hom ≫ actR 1 t ≫ eqToHom (congrArg K h1) ≫ (relIso t).inv := by
            rw [hInv]
      _ = (relIso t).hom ≫ (actR 1 t ≫ eqToHom (congrArg K h1)) ≫ (relIso t).inv := by
            simp only [Category.assoc]
      _ = (relIso t).hom ≫ (𝟙 _) ≫ (relIso t).inv := by rw [hact1]
      _ = 𝟙 (relF.obj t) := by simp
  -- (4) multiplicativity of `relA`
  have hrel_mul : ∀ (g h : H) (t : FlowTriple P),
      HEq (relA (g * h) t) (relA h t ≫ relA g (F.gen.triple h t)) := by
    intro g h t
    let hmul : F.gen.triple (g * h) t = F.gen.triple g (F.gen.triple h t) :=
      F.gen.triple_mul g h t
    have hAug : AugmentedFlow.augRel (coh (F.gen.triple (g * h) t)) =
        AugmentedFlow.augRel (coh (F.gen.triple g (F.gen.triple h t))) :=
      congrArg (fun s : FlowTriple P => AugmentedFlow.augRel (coh s)) hmul
    have hObj : relF.obj (F.gen.triple (g * h) t) =
        relF.obj (F.gen.triple g (F.gen.triple h t)) :=
      congrArg (fun s : FlowTriple P => relF.obj s) hmul
    have hmulAct := mulR g h t (φ h t) (hφ h t) (φ g (F.gen.triple h t))
      (hφ g (F.gen.triple h t)) (φ (g * h) t) (hφ (g * h) t)
      (natR h t) (natR g (F.gen.triple h t)) (natR (g * h) t)
    have hR : relAct (g * h) t ≫ eqToHom hAug =
        relAct h t ≫ relAct g (F.gen.triple h t) :=
      comp_eqToHom_eq_of_heq _ _ _ hmulAct
    have hShift : AugmentedFlow.shiftMap (relAct (g * h) t) (-t.vdim) ≫
          eqToHom (congrArg (AugmentedFlow.shiftCx (-t.vdim)) hAug) =
        AugmentedFlow.shiftMap (relAct h t) (-t.vdim) ≫
          AugmentedFlow.shiftMap (relAct g (F.gen.triple h t)) (-t.vdim) := by
      calc
        AugmentedFlow.shiftMap (relAct (g * h) t) (-t.vdim) ≫
            eqToHom (congrArg (AugmentedFlow.shiftCx (-t.vdim)) hAug)
          = AugmentedFlow.shiftMap (relAct (g * h) t ≫ eqToHom hAug) (-t.vdim) := by
              rw [AugmentedFlow.shiftMap_comp, AugmentedFlow.shiftMap_eqToHom]
        _ = AugmentedFlow.shiftMap (relAct h t ≫ relAct g (F.gen.triple h t)) (-t.vdim) := by
              rw [hR]
        _ = AugmentedFlow.shiftMap (relAct h t) (-t.vdim) ≫
              AugmentedFlow.shiftMap (relAct g (F.gen.triple h t)) (-t.vdim) := by
              rw [AugmentedFlow.shiftMap_comp]
    let D : HA.ComplexOf R :=
      AugmentedFlow.augRel (coh (F.gen.triple g (F.gen.triple h t)))
    let hk : -t.vdim = -(F.gen.triple h t).vdim :=
      (congrArg Neg.neg (ResolutionPinning.vdim_act h t)).symm
    let e2 : AugmentedFlow.shiftCx (-t.vdim) D =
        AugmentedFlow.shiftCx (-(F.gen.triple h t).vdim) D :=
      congrArg (fun k : ℤ => AugmentedFlow.shiftCx k D) hk
    let hk3 : -t.vdim = -(F.gen.triple g (F.gen.triple h t)).vdim :=
      congrArg Neg.neg
        ((ResolutionPinning.vdim_act g (F.gen.triple h t)).trans
          (ResolutionPinning.vdim_act h t)).symm
    let e3 : AugmentedFlow.shiftCx (-t.vdim) D = K (F.gen.triple g (F.gen.triple h t)) :=
      congrArg (fun k : ℤ => AugmentedFlow.shiftCx k D) hk3
    have hcomm := shiftMap_eqToHom_comm' (relAct g (F.gen.triple h t)) (-t.vdim)
      (-(F.gen.triple h t).vdim) hk (hshift h t) e2
    have hApath : eqToHom (hshift (g * h) t) ≫ eqToHom (congrArg K hmul) =
        eqToHom (congrArg (AugmentedFlow.shiftCx (-t.vdim)) hAug) ≫ eqToHom e3 := by
      simp only [← eqToHom_trans_path]
    have hBpath : eqToHom e2 ≫ eqToHom (hshift g (F.gen.triple h t)) = eqToHom e3 := by
      rw [← eqToHom_trans_path]
    have htail : (eqToHom (hshift h t) ≫
          AugmentedFlow.shiftMap (relAct g (F.gen.triple h t)) (-(F.gen.triple h t).vdim)) ≫
          eqToHom (hshift g (F.gen.triple h t)) =
        AugmentedFlow.shiftMap (relAct g (F.gen.triple h t)) (-t.vdim) ≫ eqToHom e3 := by
      rw [hcomm, Category.assoc, hBpath]
    have hAct : actR (g * h) t ≫ eqToHom (congrArg K hmul) =
        actR h t ≫ actR g (F.gen.triple h t) := by
      calc
        actR (g * h) t ≫ eqToHom (congrArg K hmul)
          = AugmentedFlow.shiftMap (relAct (g * h) t) (-t.vdim) ≫
              (eqToHom (hshift (g * h) t) ≫ eqToHom (congrArg K hmul)) := by
              dsimp only [actR]; rw [Category.assoc]
        _ = AugmentedFlow.shiftMap (relAct (g * h) t) (-t.vdim) ≫
              (eqToHom (congrArg (AugmentedFlow.shiftCx (-t.vdim)) hAug) ≫ eqToHom e3) := by
              rw [hApath]
        _ = (AugmentedFlow.shiftMap (relAct (g * h) t) (-t.vdim) ≫
              eqToHom (congrArg (AugmentedFlow.shiftCx (-t.vdim)) hAug)) ≫ eqToHom e3 := by
              rw [Category.assoc]
        _ = (AugmentedFlow.shiftMap (relAct h t) (-t.vdim) ≫
              AugmentedFlow.shiftMap (relAct g (F.gen.triple h t)) (-t.vdim)) ≫ eqToHom e3 := by
              rw [hShift]
        _ = AugmentedFlow.shiftMap (relAct h t) (-t.vdim) ≫
              (AugmentedFlow.shiftMap (relAct g (F.gen.triple h t)) (-t.vdim) ≫ eqToHom e3) := by
              rw [Category.assoc]
        _ = AugmentedFlow.shiftMap (relAct h t) (-t.vdim) ≫
              ((eqToHom (hshift h t) ≫
                AugmentedFlow.shiftMap (relAct g (F.gen.triple h t)) (-(F.gen.triple h t).vdim)) ≫
                eqToHom (hshift g (F.gen.triple h t))) := by
              rw [← htail]
        _ = actR h t ≫ actR g (F.gen.triple h t) := by
              dsimp only [actR]; simp only [Category.assoc]
    have hInv := iso_inv_eqToHom (X := fun s : FlowTriple P => relF.obj s)
      (Y := fun s : FlowTriple P => AugmentedFlow.shiftCx (-s.vdim) (AugmentedFlow.augRel (coh s)))
      relIso hmul
    refine heq_of_comp_eqToHom (relA (g * h) t) (relA h t ≫ relA g (F.gen.triple h t)) hObj ?_
    calc
      relA (g * h) t ≫ eqToHom hObj
        = (relIso t).hom ≫ actR (g * h) t ≫
            (relIso (F.gen.triple (g * h) t)).inv ≫ eqToHom hObj := by
            dsimp only [relA]; simp only [Category.assoc]
      _ = (relIso t).hom ≫ actR (g * h) t ≫
            eqToHom (congrArg K hmul) ≫
            (relIso (F.gen.triple g (F.gen.triple h t))).inv := by
            rw [hInv]
      _ = (relIso t).hom ≫ (actR (g * h) t ≫ eqToHom (congrArg K hmul)) ≫
            (relIso (F.gen.triple g (F.gen.triple h t))).inv := by
            simp only [Category.assoc]
      _ = (relIso t).hom ≫ (actR h t ≫ actR g (F.gen.triple h t)) ≫
            (relIso (F.gen.triple g (F.gen.triple h t))).inv := by rw [hAct]
      _ = relA h t ≫ relA g (F.gen.triple h t) := by
            dsimp only [relA]
            simp only [Category.assoc, iso_inv_hom_comp_assoc]
  -- (5) face compatibility of `relA`
  have hrel_face : ∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
      (d' : FaceDatum (F.gen.triple g T) (F.gen.triple g U)), d'.k.val = d.k.val →
      relF.toFModuleData.faceMap d ≫ relA g T =
        relA g U ≫ relF.toFModuleData.faceMap d' := by
    intro g T U d d' hk
    have hFd : relF.toFModuleData.faceMap d ≫ (relIso T).hom =
        (relIso U).hom ≫ ResolutionPinning.shiftedFace (-U.vdim) (-T.vdim)
          (by rw [AugmentedFlow.vdim_face d]; ring)
          (AugmentedFlow.facePush (faces d).face (coh U) (coh T)) :=
      hv.rel_face d
    have hFd' : relF.toFModuleData.faceMap d' ≫ (relIso (F.gen.triple g T)).hom =
        (relIso (F.gen.triple g U)).hom ≫
          ResolutionPinning.shiftedFace (-(F.gen.triple g U).vdim) (-(F.gen.triple g T).vdim)
            (by rw [AugmentedFlow.vdim_face d']; ring)
            (AugmentedFlow.facePush (faces d').face
              (coh (F.gen.triple g U)) (coh (F.gen.triple g T))) :=
      hv.rel_face d'
    have hq := faceR g T U d d' hk (faces d).face (faces d').face
      (φ g T) (hφ g T) (φ g U) (hφ g U) (natR g T) (natR g U)
    have hnat : ResolutionPinning.shiftedFace (-U.vdim) (-T.vdim)
          (by rw [AugmentedFlow.vdim_face d]; ring)
          (AugmentedFlow.facePush (faces d).face (coh U) (coh T)) ≫
          actR g T =
        actR g U ≫ ResolutionPinning.shiftedFace (-(F.gen.triple g U).vdim)
          (-(F.gen.triple g T).vdim)
          (by rw [AugmentedFlow.vdim_face d']; ring)
          (AugmentedFlow.facePush (faces d').face
            (coh (F.gen.triple g U)) (coh (F.gen.triple g T))) := by
      have h := shiftedFace_natural_cast (-U.vdim) (-T.vdim)
        (-(F.gen.triple g U).vdim) (-(F.gen.triple g T).vdim)
        (congrArg Neg.neg (ResolutionPinning.vdim_act g U))
        (congrArg Neg.neg (ResolutionPinning.vdim_act g T))
        (by rw [AugmentedFlow.vdim_face d]; ring)
        (by rw [AugmentedFlow.vdim_face d']; ring)
        (AugmentedFlow.facePush (faces d).face (coh U) (coh T))
        (AugmentedFlow.facePush (faces d').face
          (coh (F.gen.triple g U)) (coh (F.gen.triple g T)))
        (relAct g U) (relAct g T) hq (hshift g U) (hshift g T)
      simpa only [actR, Category.assoc] using h
    refine eq_of_comp_iso_hom_eq (relIso (F.gen.triple g T)) _ _ ?_
    calc
      (relF.toFModuleData.faceMap d ≫ relA g T) ≫ (relIso (F.gen.triple g T)).hom
        = relF.toFModuleData.faceMap d ≫ (relA g T ≫ (relIso (F.gen.triple g T)).hom) := by
            rw [Category.assoc]
      _ = relF.toFModuleData.faceMap d ≫ ((relIso T).hom ≫ actR g T) := by
            rw [relA_comp g T]
      _ = (relF.toFModuleData.faceMap d ≫ (relIso T).hom) ≫ actR g T := by
            rw [Category.assoc]
      _ = ((relIso U).hom ≫ ResolutionPinning.shiftedFace (-U.vdim) (-T.vdim)
            (by rw [AugmentedFlow.vdim_face d]; ring)
            (AugmentedFlow.facePush (faces d).face (coh U) (coh T))) ≫ actR g T := by
            rw [hFd]
      _ = (relIso U).hom ≫ (ResolutionPinning.shiftedFace (-U.vdim) (-T.vdim)
            (by rw [AugmentedFlow.vdim_face d]; ring)
            (AugmentedFlow.facePush (faces d).face (coh U) (coh T)) ≫ actR g T) := by
            rw [Category.assoc]
      _ = (relIso U).hom ≫ (actR g U ≫ ResolutionPinning.shiftedFace
            (-(F.gen.triple g U).vdim) (-(F.gen.triple g T).vdim)
            (by rw [AugmentedFlow.vdim_face d']; ring)
            (AugmentedFlow.facePush (faces d').face
              (coh (F.gen.triple g U)) (coh (F.gen.triple g T)))) := by
            rw [hnat]
      _ = ((relIso U).hom ≫ actR g U) ≫ ResolutionPinning.shiftedFace
            (-(F.gen.triple g U).vdim) (-(F.gen.triple g T).vdim)
            (by rw [AugmentedFlow.vdim_face d']; ring)
            (AugmentedFlow.facePush (faces d').face
              (coh (F.gen.triple g U)) (coh (F.gen.triple g T))) := by
            exact (Category.assoc _ _ _).symm
      _ = (relA g U ≫ (relIso (F.gen.triple g U)).hom) ≫ ResolutionPinning.shiftedFace
            (-(F.gen.triple g U).vdim) (-(F.gen.triple g T).vdim)
            (by rw [AugmentedFlow.vdim_face d']; ring)
            (AugmentedFlow.facePush (faces d').face
              (coh (F.gen.triple g U)) (coh (F.gen.triple g T))) := by
            rw [relA_comp g U]
      _ = relA g U ≫ ((relIso (F.gen.triple g U)).hom ≫ ResolutionPinning.shiftedFace
            (-(F.gen.triple g U).vdim) (-(F.gen.triple g T).vdim)
            (by rw [AugmentedFlow.vdim_face d']; ring)
            (AugmentedFlow.facePush (faces d').face
              (coh (F.gen.triple g U)) (coh (F.gen.triple g T)))) := by
            rw [Category.assoc]
      _ = relA g U ≫ (relF.toFModuleData.faceMap d' ≫ (relIso (F.gen.triple g T)).hom) := by
            rw [← hFd']
      _ = (relA g U ≫ relF.toFModuleData.faceMap d') ≫ (relIso (F.gen.triple g T)).hom := by
            dsimp only [relA]
            simp only [Category.assoc]
  -- (6) product compatibility of `relA`
  have hrel_prod : ∀ (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
      (d' : ProdDatum (F.gen.triple g T) (F.gen.triple g U) (F.gen.triple g V)),
      d'.k.val = d.k.val → HEq d'.q (F.gen.act _ g d.q) →
      relF.toFModuleData.prodMap d ≫ relA g T =
        (relA g U ⊗ relA g V) ≫ relF.toFModuleData.prodMap d' := by
    intro g T U V d d' hk hq
    let μd : HA.tensorCx (K U) (K V) ⟶ K T :=
      ResolutionPinning.shiftedProd (-U.vdim) (-V.vdim) (-T.vdim)
        (by rw [AugmentedFlow.vdim_prod d]; ring)
        (AugmentedFlow.prodPush (prods d).prod (coh U) (coh V) (coh T) (prods d).ez)
    let μd' : HA.tensorCx (K (F.gen.triple g U)) (K (F.gen.triple g V)) ⟶
        K (F.gen.triple g T) :=
      ResolutionPinning.shiftedProd (-(F.gen.triple g U).vdim)
        (-(F.gen.triple g V).vdim) (-(F.gen.triple g T).vdim)
        (by rw [AugmentedFlow.vdim_prod d']; ring)
        (AugmentedFlow.prodPush (prods d').prod (coh (F.gen.triple g U))
          (coh (F.gen.triple g V)) (coh (F.gen.triple g T)) (prods d').ez)
    have hpd : ResolutionPinning.IsPinnedProd relF relIso d μd := hv.rel_prod d
    have hpd' : ResolutionPinning.IsPinnedProd relF relIso d' μd' := hv.rel_prod d'
    have hpq := actProd (R := R) Atl B hB subB e hc hrestr hlevel data h_restr h_face h_prod
      h_seed coh g T U V d d' hk hq (prods d).input (prods d').input
      (prods d).prod (prods d').prod (prods d).ez (prods d').ez
      (φ g T) (hφ g T) (φ g U) (hφ g U) (φ g V) (hφ g V)
      (natR g T) (natR g U) (natR g V)
    have hμ := shiftedProd_natural_cast (-U.vdim) (-V.vdim) (-T.vdim)
      (-(F.gen.triple g U).vdim) (-(F.gen.triple g V).vdim) (-(F.gen.triple g T).vdim)
      (congrArg Neg.neg (ResolutionPinning.vdim_act g U))
      (congrArg Neg.neg (ResolutionPinning.vdim_act g V))
      (congrArg Neg.neg (ResolutionPinning.vdim_act g T))
      (by rw [AugmentedFlow.vdim_prod d]; ring)
      (by rw [AugmentedFlow.vdim_prod d']; ring)
      (AugmentedFlow.prodPush (prods d).prod (coh U) (coh V) (coh T) (prods d).ez)
      (AugmentedFlow.prodPush (prods d').prod (coh (F.gen.triple g U))
        (coh (F.gen.triple g V)) (coh (F.gen.triple g T)) (prods d').ez)
      (relAct g U) (relAct g V) (relAct g T) hpq
      (hshift g U) (hshift g V) (hshift g T)
    have hμ' : μd ≫ actR g T = HA.tensorMap (actR g U) (actR g V) ≫ μd' := by
      simpa only [μd, μd', actR, Category.assoc] using hμ
    have hL : (relF.toFModuleData.prodMap d ≫ relA g T) ≫ (relIso (F.gen.triple g T)).hom =
        (relF.toFModuleData.prodMap d ≫ (relIso T).hom) ≫ actR g T := by
      rw [Category.assoc, relA_comp g T, Category.assoc]
    have hR : ((relA g U ⊗ relA g V) ≫ relF.toFModuleData.prodMap d') ≫
          (relIso (F.gen.triple g T)).hom =
        (relA g U ⊗ relA g V) ≫
          (relF.toFModuleData.prodMap d' ≫ (relIso (F.gen.triple g T)).hom) := by
      rw [Category.assoc]
    refine eq_of_comp_iso_hom_eq (relIso (F.gen.triple g T)) _ _ ?_
    refine monoidal_tensor_hom_ext _ _ ?_
    intro n i j hij x y
    let s := FreeResolution.tensorElem (relF.obj U) (relF.obj V) i j n hij x y
    let eUx : (K U).X i := ((relIso U).hom.f i).hom x
    let eVy : (K V).X j := ((relIso V).hom.f j).hom y
    have hpd_val := hpd i j n hij x y
    have hpd'_val := hpd' i j n hij (((relA g U).f i).hom x) (((relA g V).f j).hom y)
    have hLval : (((relF.toFModuleData.prodMap d ≫ relA g T) ≫
        (relIso (F.gen.triple g T)).hom).f n).hom s =
        (μd'.f n).hom (HA.tensorIn (K (F.gen.triple g U)) (K (F.gen.triple g V)) n i j hij
          (((actR g U).f i).hom eUx ⊗ₜ[R] ((actR g V).f j).hom eVy)) := by
      rw [hL]
      simp only [comp_f_hom_apply]
      rw [hpd_val]
      rw [← comp_f_hom_apply (μd) (actR g T) n
        (HA.tensorIn (K U) (K V) n i j hij (eUx ⊗ₜ[R] eVy))]
      rw [hμ']
      simp only [comp_f_hom_apply]
      rw [tensorMap_apply_tensorIn]
    have hRval : ((((relA g U ⊗ relA g V) ≫ relF.toFModuleData.prodMap d') ≫
        (relIso (F.gen.triple g T)).hom).f n).hom s =
        (μd'.f n).hom (HA.tensorIn (K (F.gen.triple g U)) (K (F.gen.triple g V)) n i j hij
          (((actR g U).f i).hom eUx ⊗ₜ[R] ((actR g V).f j).hom eVy)) := by
      rw [hR]
      simp only [comp_f_hom_apply]
      rw [TwistedRelations.tensorElem_map]
      rw [hpd'_val]
      rw [relA_apply g U i x, relA_apply g V j y]
    rw [hLval, hRval]
  -- (7) unitality of `obsA`
  have hobs_one : ∀ t : FlowTriple P, HEq (obsA 1 t) (𝟙 (obsF.obj t)) := by
    intro t
    let h1 : F.gen.triple 1 t = t := F.gen.triple_one t
    have hAug : AugmentedFlow.augObs (oc (F.gen.triple 1 t)) = AugmentedFlow.augObs (oc t) :=
      congrArg (fun s : FlowTriple P => AugmentedFlow.augObs (oc s)) h1
    have hObj : obsF.obj (F.gen.triple 1 t) = obsF.obj t :=
      congrArg (fun s : FlowTriple P => obsF.obj s) h1
    have hone := oneO t (φ 1 t) (hφ 1 t) (natO 1 t)
    have hR : obsAct 1 t ≫ eqToHom hAug = 𝟙 (AugmentedFlow.augObs (oc t)) :=
      comp_eqToHom_eq_of_heq _ _ _ hone
    have hInv := iso_inv_eqToHom (X := fun s : FlowTriple P => obsF.obj s)
      (Y := fun s : FlowTriple P => AugmentedFlow.augObs (oc s)) obsIso h1
    refine heq_of_comp_eqToHom (obsA 1 t) (𝟙 (obsF.obj t)) hObj ?_
    calc
      obsA 1 t ≫ eqToHom hObj
        = (obsIso t).hom ≫ obsAct 1 t ≫ (obsIso (F.gen.triple 1 t)).inv ≫ eqToHom hObj := by
            dsimp only [obsA]; simp only [Category.assoc]
      _ = (obsIso t).hom ≫ obsAct 1 t ≫ eqToHom hAug ≫ (obsIso t).inv := by
            rw [hInv]
      _ = (obsIso t).hom ≫ (obsAct 1 t ≫ eqToHom hAug) ≫ (obsIso t).inv := by
            simp only [Category.assoc]
      _ = (obsIso t).hom ≫ (𝟙 _) ≫ (obsIso t).inv := by rw [hR]
      _ = 𝟙 (obsF.obj t) := by simp
  -- (8) multiplicativity of `obsA`
  have hobs_mul : ∀ (g h : H) (t : FlowTriple P),
      HEq (obsA (g * h) t) (obsA h t ≫ obsA g (F.gen.triple h t)) := by
    intro g h t
    let hmul : F.gen.triple (g * h) t = F.gen.triple g (F.gen.triple h t) :=
      F.gen.triple_mul g h t
    have hAug : AugmentedFlow.augObs (oc (F.gen.triple (g * h) t)) =
        AugmentedFlow.augObs (oc (F.gen.triple g (F.gen.triple h t))) :=
      congrArg (fun s : FlowTriple P => AugmentedFlow.augObs (oc s)) hmul
    have hObj : obsF.obj (F.gen.triple (g * h) t) =
        obsF.obj (F.gen.triple g (F.gen.triple h t)) :=
      congrArg (fun s : FlowTriple P => obsF.obj s) hmul
    have hmulAct := mulO g h t (φ h t) (hφ h t) (φ g (F.gen.triple h t))
      (hφ g (F.gen.triple h t)) (φ (g * h) t) (hφ (g * h) t)
      (natO h t) (natO g (F.gen.triple h t)) (natO (g * h) t)
    have hR : obsAct (g * h) t ≫ eqToHom hAug =
        obsAct h t ≫ obsAct g (F.gen.triple h t) :=
      comp_eqToHom_eq_of_heq _ _ _ hmulAct
    have hInv := iso_inv_eqToHom (X := fun s : FlowTriple P => obsF.obj s)
      (Y := fun s : FlowTriple P => AugmentedFlow.augObs (oc s)) obsIso hmul
    refine heq_of_comp_eqToHom (obsA (g * h) t) (obsA h t ≫ obsA g (F.gen.triple h t)) hObj ?_
    calc
      obsA (g * h) t ≫ eqToHom hObj
        = (obsIso t).hom ≫ obsAct (g * h) t ≫
            (obsIso (F.gen.triple (g * h) t)).inv ≫ eqToHom hObj := by
            dsimp only [obsA]; simp only [Category.assoc]
      _ = (obsIso t).hom ≫ obsAct (g * h) t ≫ eqToHom hAug ≫
            (obsIso (F.gen.triple g (F.gen.triple h t))).inv := by
            rw [hInv]
      _ = (obsIso t).hom ≫ (obsAct (g * h) t ≫ eqToHom hAug) ≫
            (obsIso (F.gen.triple g (F.gen.triple h t))).inv := by
            simp only [Category.assoc]
      _ = (obsIso t).hom ≫ (obsAct h t ≫ obsAct g (F.gen.triple h t)) ≫
            (obsIso (F.gen.triple g (F.gen.triple h t))).inv := by rw [hR]
      _ = obsA h t ≫ obsA g (F.gen.triple h t) := by
            dsimp only [obsA]
            simp only [Category.assoc, iso_inv_hom_comp_assoc]
  -- (9) face compatibility of `obsA`
  have hobs_face : ∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
      (d' : FaceDatum (F.gen.triple g T) (F.gen.triple g U)), d'.k.val = d.k.val →
      obsF.toFModuleData.faceMap d ≫ obsA g T =
        obsA g U ≫ obsF.toFModuleData.faceMap d' := by
    intro g T U d d' hk
    have hFd : obsF.toFModuleData.faceMap d ≫ (obsIso T).hom =
        (obsIso U).hom ≫ AugmentedFlow.obsFace (faces d).obsFace (oc U) (oc T) :=
      ho.face d
    have hFd' : obsF.toFModuleData.faceMap d' ≫ (obsIso (F.gen.triple g T)).hom =
        (obsIso (F.gen.triple g U)).hom ≫
          AugmentedFlow.obsFace (faces d').obsFace
            (oc (F.gen.triple g U)) (oc (F.gen.triple g T)) :=
      ho.face d'
    have hq := faceO g T U d d' hk (faces d).obsFace (faces d').obsFace
      (φ g T) (hφ g T) (φ g U) (hφ g U) (natO g T) (natO g U)
    refine eq_of_comp_iso_hom_eq (obsIso (F.gen.triple g T)) _ _ ?_
    calc
      (obsF.toFModuleData.faceMap d ≫ obsA g T) ≫ (obsIso (F.gen.triple g T)).hom
        = obsF.toFModuleData.faceMap d ≫ (obsA g T ≫ (obsIso (F.gen.triple g T)).hom) := by
            rw [Category.assoc]
      _ = obsF.toFModuleData.faceMap d ≫ ((obsIso T).hom ≫ obsAct g T) := by
            rw [obsA_comp g T]
      _ = (obsF.toFModuleData.faceMap d ≫ (obsIso T).hom) ≫ obsAct g T := by
            rw [Category.assoc]
      _ = ((obsIso U).hom ≫ AugmentedFlow.obsFace (faces d).obsFace (oc U) (oc T)) ≫
            obsAct g T := by rw [hFd]
      _ = (obsIso U).hom ≫ (AugmentedFlow.obsFace (faces d).obsFace (oc U) (oc T) ≫
            obsAct g T) := by rw [Category.assoc]
      _ = (obsIso U).hom ≫ (obsAct g U ≫
            AugmentedFlow.obsFace (faces d').obsFace
              (oc (F.gen.triple g U)) (oc (F.gen.triple g T))) := by
            rw [show AugmentedFlow.obsFace (faces d).obsFace (oc U) (oc T) ≫
                obsAct g T = _ from hq]
      _ = ((obsIso U).hom ≫ obsAct g U) ≫
            AugmentedFlow.obsFace (faces d').obsFace
              (oc (F.gen.triple g U)) (oc (F.gen.triple g T)) := by
            rw [Category.assoc]
      _ = (obsA g U ≫ (obsIso (F.gen.triple g U)).hom) ≫
            AugmentedFlow.obsFace (faces d').obsFace
              (oc (F.gen.triple g U)) (oc (F.gen.triple g T)) := by
            rw [obsA_comp g U]
      _ = obsA g U ≫ ((obsIso (F.gen.triple g U)).hom ≫
            AugmentedFlow.obsFace (faces d').obsFace
              (oc (F.gen.triple g U)) (oc (F.gen.triple g T))) := by
            rw [Category.assoc]
      _ = obsA g U ≫ (obsF.toFModuleData.faceMap d' ≫
            (obsIso (F.gen.triple g T)).hom) := by rw [← hFd']
      _ = (obsA g U ≫ obsF.toFModuleData.faceMap d') ≫
            (obsIso (F.gen.triple g T)).hom := by
            exact (Category.assoc _ _ _).symm
  -- (10) product compatibility of `obsA`
  have hobs_prod : ∀ (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
      (d' : ProdDatum (F.gen.triple g T) (F.gen.triple g U) (F.gen.triple g V)),
      d'.k.val = d.k.val → HEq d'.q (F.gen.act _ g d.q) →
      obsF.toFModuleData.prodMap d ≫ obsA g T =
        (obsA g U ⊗ obsA g V) ≫ obsF.toFModuleData.prodMap d' := by
    intro g T U V d d' hk hq
    let μd : HA.tensorCx (AugmentedFlow.augObs (oc U)) (AugmentedFlow.augObs (oc V)) ⟶
        AugmentedFlow.augObs (oc T) :=
      AugmentedFlow.obsProd (prods d).obs (oc U) (oc V) (oc T) (prods d).ezObs
    let μd' : HA.tensorCx (AugmentedFlow.augObs (oc (F.gen.triple g U)))
        (AugmentedFlow.augObs (oc (F.gen.triple g V))) ⟶
        AugmentedFlow.augObs (oc (F.gen.triple g T)) :=
      AugmentedFlow.obsProd (prods d').obs (oc (F.gen.triple g U))
        (oc (F.gen.triple g V)) (oc (F.gen.triple g T)) (prods d').ezObs
    have hpd : ResolutionPinning.IsPinnedProd obsF obsIso d μd := ho.prod d
    have hpd' : ResolutionPinning.IsPinnedProd obsF obsIso d' μd' := ho.prod d'
    have hpq := prodO g T U V d d' hk hq (prods d).input (prods d').input
      (prods d).obs (prods d').obs (prods d).ezObs (prods d').ezObs
      (φ g T) (hφ g T) (φ g U) (hφ g U) (φ g V) (hφ g V)
      (natO g T) (natO g U) (natO g V)
    have hμ' : μd ≫ obsAct g T =
        HA.tensorMap (obsAct g U) (obsAct g V) ≫ μd' := by
      simpa only [μd, μd'] using hpq
    have hL : (obsF.toFModuleData.prodMap d ≫ obsA g T) ≫
          (obsIso (F.gen.triple g T)).hom =
        (obsF.toFModuleData.prodMap d ≫ (obsIso T).hom) ≫ obsAct g T := by
      rw [Category.assoc, obsA_comp g T]
      exact (Category.assoc _ _ _).symm
    have hR : ((obsA g U ⊗ obsA g V) ≫ obsF.toFModuleData.prodMap d') ≫
          (obsIso (F.gen.triple g T)).hom =
        (obsA g U ⊗ obsA g V) ≫
          (obsF.toFModuleData.prodMap d' ≫ (obsIso (F.gen.triple g T)).hom) := by
      rw [Category.assoc]
    refine eq_of_comp_iso_hom_eq (obsIso (F.gen.triple g T)) _ _ ?_
    refine monoidal_tensor_hom_ext _ _ ?_
    intro n i j hij x y
    let s := FreeResolution.tensorElem (obsF.obj U) (obsF.obj V) i j n hij x y
    let eUx : (AugmentedFlow.augObs (oc U)).X i := ((obsIso U).hom.f i).hom x
    let eVy : (AugmentedFlow.augObs (oc V)).X j := ((obsIso V).hom.f j).hom y
    have hpd_val := hpd i j n hij x y
    have hpd'_val := hpd' i j n hij (((obsA g U).f i).hom x) (((obsA g V).f j).hom y)
    have hLval : (((obsF.toFModuleData.prodMap d ≫ obsA g T) ≫
        (obsIso (F.gen.triple g T)).hom).f n).hom s =
        (μd'.f n).hom (HA.tensorIn (AugmentedFlow.augObs (oc (F.gen.triple g U)))
          (AugmentedFlow.augObs (oc (F.gen.triple g V))) n i j hij
          (((obsAct g U).f i).hom eUx ⊗ₜ[R] ((obsAct g V).f j).hom eVy)) := by
      rw [hL]
      simp only [comp_f_hom_apply]
      rw [hpd_val]
      rw [← comp_f_hom_apply (μd) (obsAct g T) n
        (HA.tensorIn (AugmentedFlow.augObs (oc U)) (AugmentedFlow.augObs (oc V))
          n i j hij (eUx ⊗ₜ[R] eVy))]
      rw [hμ']
      simp only [comp_f_hom_apply]
      rw [tensorMap_apply_tensorIn]
    have hRval : ((((obsA g U ⊗ obsA g V) ≫ obsF.toFModuleData.prodMap d') ≫
        (obsIso (F.gen.triple g T)).hom).f n).hom s =
        (μd'.f n).hom (HA.tensorIn (AugmentedFlow.augObs (oc (F.gen.triple g U)))
          (AugmentedFlow.augObs (oc (F.gen.triple g V))) n i j hij
          (((obsAct g U).f i).hom eUx ⊗ₜ[R] ((obsAct g V).f j).hom eVy)) := by
      rw [hR]
      simp only [comp_f_hom_apply]
      rw [TwistedRelations.tensorElem_map]
      rw [hpd'_val]
      rw [obsA_apply g U i x, obsA_apply g V j y]
    rw [hLval, hRval]
  -- (11) compatibility with `s_*`
  have hsS_comm : ∀ (g : H) (t : FlowTriple P),
      sS.app t ≫ obsA g t = relA g t ≫ sS.app (F.gen.triple g t) := by
    intro g t
    have hst := hsS t
    have hsg := hsS (F.gen.triple g t)
    have hact := actSStar (R := R) Atl B hB subB e hc hrestr hlevel data h_restr h_face
      h_prod h_seed coh oc pc g t (φ g t) (hφ g t) (natR g t) (natO g t)
    have hact' : AugmentedFlow.sStar (pc t) (coh t) (oc t) ≫ obsAct g t =
        actR g t ≫ AugmentedFlow.sStar (pc (F.gen.triple g t))
          (coh (F.gen.triple g t)) (oc (F.gen.triple g t)) := by
      simpa only [actR, natR, natO, obsAct, relAct, Category.assoc] using hact
    refine eq_of_comp_iso_hom_eq (obsIso (F.gen.triple g t)) _ _ ?_
    calc
      (sS.app t ≫ obsA g t) ≫ (obsIso (F.gen.triple g t)).hom
        = sS.app t ≫ (obsA g t ≫ (obsIso (F.gen.triple g t)).hom) := by
            rw [Category.assoc]
      _ = sS.app t ≫ ((obsIso t).hom ≫ obsAct g t) := by rw [obsA_comp g t]
      _ = (sS.app t ≫ (obsIso t).hom) ≫ obsAct g t := by rw [Category.assoc]
      _ = ((relIso t).hom ≫ AugmentedFlow.sStar (pc t) (coh t) (oc t)) ≫ obsAct g t := by
            rw [hst]
      _ = (relIso t).hom ≫
            (AugmentedFlow.sStar (pc t) (coh t) (oc t) ≫ obsAct g t) := by
            rw [Category.assoc]
      _ = (relIso t).hom ≫
            (actR g t ≫ AugmentedFlow.sStar (pc (F.gen.triple g t))
              (coh (F.gen.triple g t)) (oc (F.gen.triple g t))) := by
            rw [hact']
      _ = ((relIso t).hom ≫ actR g t) ≫
            AugmentedFlow.sStar (pc (F.gen.triple g t))
              (coh (F.gen.triple g t)) (oc (F.gen.triple g t)) := by
            exact (Category.assoc _ _ _).symm
      _ = (relA g t ≫ (relIso (F.gen.triple g t)).hom) ≫
            AugmentedFlow.sStar (pc (F.gen.triple g t))
              (coh (F.gen.triple g t)) (oc (F.gen.triple g t)) := by
            rw [relA_comp g t]
      _ = relA g t ≫ ((relIso (F.gen.triple g t)).hom ≫
            AugmentedFlow.sStar (pc (F.gen.triple g t))
              (coh (F.gen.triple g t)) (oc (F.gen.triple g t))) := by
            rw [Category.assoc]
      _ = relA g t ≫ (sS.app (F.gen.triple g t) ≫ (obsIso (F.gen.triple g t)).hom) := by
            rw [← hsg]
      _ = (relA g t ≫ sS.app (F.gen.triple g t)) ≫ (obsIso (F.gen.triple g t)).hom := by
            exact (Category.assoc _ _ _).symm
  refine ⟨relA, obsA, ?_⟩
  exact ⟨hpin, hobsPin, hrel_one, hrel_mul, hrel_face, hrel_prod,
    hobs_one, hobs_mul, hobs_face, hobs_prod, hsS_comm⟩

end ImplicitAtlas.Full.FA.AugmentedCoherence

end

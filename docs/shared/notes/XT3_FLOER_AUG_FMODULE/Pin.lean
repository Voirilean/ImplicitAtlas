import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.Factor
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.Tensor
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.Support

/-! The maps (7.3.6)–(7.3.10) on the shifted complexes and their pins. -/
noncomputable section

open CategoryTheory MonoidalCategory
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM
open AugmentedFlow ResolutionPinning

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  {data : AugmentationData A R}

set_option maxHeartbeats 1200000

variable (coh : ∀ t, Coherent data t) (oc : ∀ t, ObsCoherent data t)
    (pc : ∀ t, PushCoherent data t)
    (faces : ∀ {T X : FlowTriple P} (d : FaceDatum T X), FaceData data coh oc pc d)
    (prods : ∀ {T U V : FlowTriple P} (d : ProdDatum T U V), ProdData data coh oc pc d)

abbrev rel (t : FlowTriple P) : SuperComplex R := shiftCx (-t.vdim) (augRel (coh t))
abbrev bd (t : FlowTriple P) : SuperComplex R := shiftCx (-t.vdim) (augBd (coh t))
abbrev obs (t : FlowTriple P) : SuperComplex R := augObs (oc t)
def arrow (t : FlowTriple P) : bd coh t ⟶ rel coh t := shiftMap (augArrow (coh t)) (-t.vdim)
def push (t : FlowTriple P) : rel coh t ⟶ obs oc t := sStar (pc t) (coh t) (oc t)

def vf : Faces (rel coh) (bd coh) := fun {T X} d =>
  shiftedFace (-X.vdim) (-T.vdim) (by rw [vdim_face d]; ring)
    (faceMap (faces d).face (coh X) (coh T))

def vp : Products (rel coh) (bd coh) := fun {T X Y} d =>
  compareTensor (rel coh X) (rel coh Y) ≫
    shiftedProd (-X.vdim) (-Y.vdim) (-T.vdim) (by rw [vdim_prod d]; ring)
      (prodMap (prods d).prod (coh X) (coh Y) (coh T) (prods d).ez)

def ofc : Faces (obs oc) (obs oc) := fun {T X} d =>
  obsFace (faces d).obsFace (oc X) (oc T)

def op : Products (obs oc) (obs oc) := fun {T X Y} d =>
  compareTensor (obs oc X) (obs oc Y) ≫
    obsProd (prods d).obs (oc X) (oc Y) (oc T) (prods d).ezObs

theorem unshift_natural {C E : HA.ComplexOf R} (f : C ⟶ E)
    (a b c : ℤ) (h : c = a + b) :
    unshiftCast a b c h C ≫ shiftMap f c =
      shiftMap (shiftMap f b) a ≫ unshiftCast a b c h E := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  change (C.XIsoOfEq (show n-a-b = n-c by omega)).hom ≫ f.f (n-c) =
    f.f (n-a-b) ≫ (E.XIsoOfEq _).hom
  have e : n-a-b = n-c := by omega
  generalize n-c = m at e ⊢
  subst m
  simp

theorem vf_arrow {T X : FlowTriple P} (d : FaceDatum T X) :
    vf coh oc pc faces d ≫ arrow coh T =
      shiftedFace (-X.vdim) (-T.vdim) (by rw [vdim_face d]; ring)
        (facePush (faces d).face (coh X) (coh T)) := by
  unfold vf arrow shiftedFace facePush
  rw [Category.assoc, unshift_natural, shiftMap_comp, Category.assoc]

theorem vp_arrow {T X Y : FlowTriple P} (d : ProdDatum T X Y) :
    vp coh oc pc prods d ≫ arrow coh T =
      compareTensor (rel coh X) (rel coh Y) ≫
        shiftedProd (-X.vdim) (-Y.vdim) (-T.vdim) (by rw [vdim_prod d]; ring)
          (prodPush (prods d).prod (coh X) (coh Y) (coh T) (prods d).ez) := by
  unfold vp arrow shiftedProd prodPush
  rw [Category.assoc, Category.assoc, Category.assoc, unshift_natural,
    shiftMap_comp, Category.assoc]

theorem push_face {T X : FlowTriple P} (d : FaceDatum T X) :
    push coh oc pc X ≫ ofc coh oc pc faces d =
      (vf coh oc pc faces d ≫ arrow coh T) ≫ push coh oc pc T := by
  rw [vf_arrow]
  unfold shiftedFace
  rw [Category.assoc]
  exact (faces d).sStar

theorem push_prod {T X Y : FlowTriple P} (d : ProdDatum T X Y) :
    (push coh oc pc X ⊗ push coh oc pc Y) ≫ op coh oc pc prods d =
      (vp coh oc pc prods d ≫ arrow coh T) ≫ push coh oc pc T := by
  rw [vp_arrow]
  unfold op shiftedProd
  rw [← Category.assoc, compareTensor_natural]
  simp only [Category.assoc]
  exact congrArg (fun g => compareTensor (rel coh X) (rel coh Y) ≫ g)
    (show _ = _ from (prods d).sStar)

abbrev virtualComparisons :=
  Compositions (vf coh oc pc faces) (vp coh oc pc prods) (arrow coh)
abbrev obstructionComparisons :=
  Compositions (ofc coh oc pc faces) (op coh oc pc prods) (fun _ => 𝟙 _)

abbrev relF (hv : virtualComparisons coh oc pc faces prods) :=
  inner (vf coh oc pc faces) (vp coh oc pc prods) (arrow coh) hv
abbrev bdF (hv : virtualComparisons coh oc pc faces prods) :=
  outer (vf coh oc pc faces) (vp coh oc pc prods) (arrow coh) hv
abbrev obsF (ho : obstructionComparisons coh oc pc faces prods) :=
  inner (ofc coh oc pc faces) (op coh oc pc prods) (fun _ => 𝟙 _) ho

def pushHom (hv : virtualComparisons coh oc pc faces prods)
    (ho : obstructionComparisons coh oc pc faces prods) :
    FModule.Hom (relF coh oc pc faces prods hv) (obsF coh oc pc faces prods ho) where
  app := push coh oc pc
  comm_prod t k q hl hr := by
    simpa only [obsF, relF, inner, factor, operations, factorP, tensor_id, Category.id_comp,
      Category.comp_id] using
      push_prod coh oc pc prods (T := t) ⟨k,q,hl,hr,rfl,rfl⟩
  comm_face t k h0 hn := by
    simpa only [obsF, relF, inner, factor, operations, factorF, Category.id_comp,
      Category.comp_id] using
      push_face coh oc pc faces (T := t) ⟨k,h0,hn,rfl⟩

theorem virtualPinned (hv : virtualComparisons coh oc pc faces prods) :
    VirtualPinned data coh oc pc (relF coh oc pc faces prods hv)
      (fun _ => Iso.refl _) (bdF coh oc pc faces prods hv)
      (fun _ => Iso.refl _) faces prods where
  rel_face d := by
    simp only [IsPinnedFace, relF, inner_face, Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact vf_arrow coh oc pc faces d
  bd_face d := by
    simp only [IsPinnedFace, bdF, outer_face, Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl
  rel_prod d i j n h x y := by
    rw [relF, inner_prod, vp_arrow]
    simp only [Iso.refl_hom, HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply,
      HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, compareTensor,
      compareAt_apply]
  bd_prod d i j n h x y := by
    rw [bdF, outer_prod]
    unfold vp
    rw [← Category.assoc, compareTensor_natural, Category.assoc]
    simp only [Iso.refl_hom, HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply,
      HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, compareTensor,
      compareAt_apply]
    rfl

theorem obstructionPinned (ho : obstructionComparisons coh oc pc faces prods) :
    ObstructionPinned data coh oc pc (obsF coh oc pc faces prods ho)
      (fun _ => Iso.refl _) faces prods where
  face d := by
    simp only [IsPinnedFace, obsF, inner_face, Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl
  prod d i j n h x y := by
    rw [obsF, inner_prod, Category.comp_id]
    simp only [op, Iso.refl_hom, HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply,
      HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, compareTensor,
      compareAt_apply]
end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end

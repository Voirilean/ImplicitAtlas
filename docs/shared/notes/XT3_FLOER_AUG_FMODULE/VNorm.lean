import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.VShift
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.FModule.Pull
noncomputable section

open CategoryTheory MonoidalCategory
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.FM
open AugmentedFlow ResolutionPinning

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  {data : AugmentationData A R}

set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 700000

def shiftedHom {S : Type} [PartialOrder S] [Fintype S] {F G : HA.Diagram R S}
    (k : ℤ) (f : HA.DiagramHom F G) : HA.DiagramHom (shiftDiagram k F) (shiftDiagram k G) where
  app a b h := shiftMap (f.app a b h) k
  naturality e i l r := by
    change shiftMap _ _ ≫ shiftMap _ _ = shiftMap _ _ ≫ shiftMap _ _
    rw [← shiftMap_comp, ← shiftMap_comp, f.naturality]

private theorem totalMap_f_in {S : Type} [PartialOrder S] [Fintype S] {F G : HA.Diagram R S}
    (φ : HA.DiagramHom F G) (q : ℤ) (p : ℕ) (σ : HA.BarFlag S p)
    (y : (HA.flagValue F σ).X (q + (p : ℤ))) :
    ((HA.totalMap φ).f q).hom (HA.flagSumIn F p q (HA.flagIn F p (q + (p : ℤ)) σ y)) =
      HA.flagSumIn G p q (HA.flagIn G p (q + (p : ℤ)) σ
        (((φ.app (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).f (q + (p : ℤ))).hom y)) := by
  change HA.flagSumMap φ q (HA.flagSumIn F p q (HA.flagIn F p (q + (p : ℤ)) σ y)) = _
  rw [HA.flagSumMap_in, HA.flagColumnMap_in]


theorem unshift_map {S : Type} [PartialOrder S] [Fintype S] {F G : HA.Diagram R S}
    (k : ℤ) (f : HA.DiagramHom F G) :
    shiftMap (HA.totalMap f) k ≫ totalUnshift k G =
      totalUnshift k F ≫ HA.totalMap (shiftedHom k f) := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  refine flagSum_ext F (q-k) _ _ fun p σ y => ?_
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply, shiftMap]
  erw [totalMap_f_in f (q-k) p σ y, FaceShift.totalUnshift_f_in k G q p σ,
    FaceShift.totalUnshift_f_in k F q p σ y, totalMap_f_in (shiftedHom k f) q p σ]
  have aux {C E : HA.ComplexOf R} {i j : ℤ} (g : C ⟶ E) (e : i = j) (z : C.X i) :
      HA.castX E e ((g.f i).hom z) = (g.f j).hom (HA.castX C e z) := by subst j; rfl
  exact congrArg (fun z => HA.flagSumIn (shiftDiagram k G) p q
    (HA.flagIn (shiftDiagram k G) p (q+p) σ z)) (aux (f.app (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _)))
      (show q-k+p=q+p-k by omega) y)

variable (coh : ∀ t, Coherent data t) (oc : ∀ t, ObsCoherent data t)
    (pc : ∀ t, PushCoherent data t)
    (faces : ∀ {T X : FlowTriple P} (d : FaceDatum T X), FaceData data coh oc pc d)
    (prods : ∀ {T U V : FlowTriple P} (d : ProdDatum T U V), ProdData data coh oc pc d)


abbrev rd (t : FlowTriple P) := shiftDiagram (-t.vdim) (relDiag (coh t))
abbrev bdg (t : FlowTriple P) := shiftDiagram (-t.vdim) (bdDiag (coh t))
abbrev rk (t : FlowTriple P) : SuperComplex R := HA.totalDiagram (rd coh t)
abbrev bk (t : FlowTriple P) : SuperComplex R := HA.totalDiagram (bdg coh t)
abbrev rho (t : FlowTriple P) : rel coh t ⟶ rk coh t :=
  totalUnshift (-t.vdim) (relDiag (coh t))
abbrev beta (t : FlowTriple P) : bd coh t ⟶ bk coh t :=
  totalUnshift (-t.vdim) (bdDiag (coh t))

def bdApp (t : FlowTriple P) := shiftedHom (-t.vdim) (bdArrow (coh t))
def bf {T X : FlowTriple P} (d : FaceDatum T X) :
    HA.DiagramHom (rd coh X)
      (comapDiagram (faceStratum D.X d) (faceStratum_strictMono d) (bdg coh T)) :=
  diagFace _ _ (-X.vdim) (-T.vdim) (by rw [vdim_face d]; ring) (relDiag (coh X))
    (bdDiag (coh T)) (faceHom (faces d).face (coh X) (coh T))
def bp {T X Y : FlowTriple P} (d : ProdDatum T X Y) :
    HA.DiagramHom ((rd coh X).tensor (rd coh Y))
      (comapDiagram (fun z : D.X.Strata X × D.X.Strata Y => prodStratum D.X d z.1 z.2) (prodStratum_strictMono d) (bdg coh T)) :=
  diagProd _ _ (-X.vdim) (-Y.vdim) (-T.vdim) (by rw [vdim_prod d]; ring)
    (relDiag (coh X)) (relDiag (coh Y)) (bdDiag (coh T))
    (prodHom (prods d).prod (coh X) (coh Y) (coh T))

theorem ezR (X Y : FlowTriple P) : HA.EZCommutes (rd coh X) (rd coh Y) :=
  XP.diagram_ez_commutes_proved R _ _ _ _

def nf : Faces (rk coh) (bk coh) := fun {T _X} d =>
  HA.totalMap (bf coh oc pc faces d) ≫
    reindexTotal (faceStratum D.X d) (faceStratum_strictMono d) (bdg coh T)
def np : Products (rk coh) (bk coh) := fun {T X Y} d =>
  compareTensor (rk coh X) (rk coh Y) ≫ HA.ezArrow (ezR coh X Y) ≫
    HA.totalMap (bp coh oc pc prods d) ≫
      reindexTotal (fun z : D.X.Strata X × D.X.Strata Y => prodStratum D.X d z.1 z.2) (prodStratum_strictMono d) (bdg coh T)
def nu (t : FlowTriple P) : bk coh t ⟶ rk coh t := HA.totalMap (bdApp coh t)

theorem normalized
    (h : Compositions (nf coh oc pc faces) (np coh oc pc prods) (nu coh)) :
    virtualComparisons coh oc pc faces prods := by
  refine pullLaws (vf coh oc pc faces) (vp coh oc pc prods) (arrow coh)
    (nf coh oc pc faces) (np coh oc pc prods) (nu coh) (rho coh) (beta coh) (fun t => totalShift (-t.vdim) (bdDiag (coh t)))
    (fun t => unshift_split _ _) ?_ ?_ (fun t => unshift_map _ (bdArrow (coh t))) h
  · intro T X e
    exact (diagFace_eq (faceStratum D.X e) (faceStratum_strictMono e) (-X.vdim) (-T.vdim)
      (by rw [vdim_face e]; ring) (relDiag (coh X)) (bdDiag (coh T))
      (faceHom (faces e).face (coh X) (coh T))).symm
  · intro T X Y d
    unfold vp np
    rw [Category.assoc, ← Category.assoc (rho coh X ⊗ rho coh Y), compareTensor_natural,
      Category.assoc]
    exact congrArg (compareTensor (rel coh X) (rel coh Y) ≫ ·)
      (diagProd_eq (fun z : D.X.Strata X × D.X.Strata Y => prodStratum D.X d z.1 z.2) (prodStratum_strictMono d)
        X.vdim Y.vdim T.vdim (by rw [vdim_prod d]; ring)
        (relDiag (coh X)) (relDiag (coh Y)) (bdDiag (coh T))
        (prodHom (prods d).prod (coh X) (coh Y) (coh T)) (prods d).ez (ezR coh X Y)).symm

end ImplicitAtlas.Full.FA.AugmentedCoherence.FM
end

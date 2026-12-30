import ImplicitAtlas.Impl.Full.FA.ResolutionExistence.Ident
/-! The coherence diagrams of Definition 7.2.4 descend to the finite
subatlas. In each composite, remove the transports at the inner edge
before using the corresponding diagram of the ambient atlas. -/
noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4000

namespace ImplicitAtlas.Full.FA.ResolutionExistence
open ResolutionPullback SystemLift
open scoped Classical

variable {Z : SemiBase.{0}} {P : Generators.{0,0} Z} {H : Type} [Group H]
  {E : EquivariantFlowCategoryDiagram Z P H} (A : EquivariantCornerAtlas E)

open ResolutionPullback.Atlas
variable (B : ∀ t, Set (A.index t))
variable {T U V : FlowTriple P}

theorem rPost (t : FlowTriple P) (s u : E.X.Strata t) (h : s ≤ u)
    (I : Finset (SmallIdx A B t u)) {J : Finset (CIdx A t u)}
    (e : J = I.image (inc A B t u))
    {y : (A.atlas t u).atlas.charts.space (I.image (inc A B t u))}
    {z : (A.atlas t u).atlas.charts.space J} (hyz : HEq y z)
    (hy : (A.atlas t u).chartLevel _ y ≤ ⟨s,h⟩)
    (hz : (A.atlas t u).chartLevel _ z ≤ ⟨s,h⟩) :
    HEq (rC A B t s u h I ⟨y,hy⟩) (A.identification.restr t s u h J ⟨z,hz⟩) :=
  (rH A B t s u h I ⟨y,hy⟩).trans (restr_congr A t rfl rfl h h (heq_of_eq e.symm) hyz hy hz)

theorem fPost (d : FaceDatum T U) (s : E.X.Strata U)
    (I : Finset (SmallIdx A B U s)) {J : Finset (CIdx A U s)}
    (e : J = I.image (inc A B U s))
    {y : (A.atlas U s).atlas.charts.space (I.image (inc A B U s))}
    {z : (A.atlas U s).atlas.charts.space J} (hyz : HEq y z) :
    HEq (fC A B d s I y) (A.identification.face d s J z) :=
  (fH A B d s I y).trans (face_congr A d rfl (heq_of_eq e.symm) hyz)

theorem pPost (d : ProdDatum T U V) (s : E.X.Strata U) (t : E.X.Strata V)
    (I : Finset (SmallIdx A B U s)) (J : Finset (SmallIdx A B V t))
    {I' : Finset (CIdx A U s)} {J' : Finset (CIdx A V t)}
    (e : I' = I.image (inc A B U s)) (e' : J' = J.image (inc A B V t))
    {x : (A.atlas U s).atlas.charts.space (I.image (inc A B U s))}
    {x' : (A.atlas U s).atlas.charts.space I'}
    {y : (A.atlas V t).atlas.charts.space (J.image (inc A B V t))}
    {y' : (A.atlas V t).atlas.charts.space J'} (hx : HEq x x') (hy : HEq y y') :
    HEq (pC A B d s t I J (x,y)) (A.identification.prod d s t I' J' (x',y')) :=
  (pH A B d s t I J (x,y)).trans
    (prod_congr A d rfl rfl (heq_of_eq e.symm) (heq_of_eq e'.symm) hx hy)

def smallIdent (hB : ∀ t, Good A t (B t)) : CornerIdentification (smallA A B hB) where
  restr := rC A B
  face := fun d s I => fC A B d s I
  prod := fun d s t I J => pC A B d s t I J
  restr_isRestriction := rR A B hB
  face_isRestriction := fun d s => fR A B hB d s
  prod_isRestrictionOfProd := fun d s t => pR A B hB d s t
  restr_level := rL A B
  face_level := fun d s I y => fL A B d s I y
  prod_level := fun d s t I J y => pL A B d s t I J y
  restr_trans t s u v h k I y hy hy' hz := by
    have hz' : (A.atlas t u).chartLevel _
        (A.identification.restr t u v k (I.image (inc A B t v)) ⟨y,hy'⟩) ≤ ⟨s,h⟩ := by
      rw [← level_congr (A.atlas t u).atlas.charts (A.atlas t u).chartLevel
        (imR A B t u v k I).symm (rH A B t u v k I ⟨y,hy'⟩)]
      exact hz
    exact (rH A B t s v _ I ⟨y,hy⟩).trans
      ((A.identification.restr_trans t s u v h k _ y hy hy' hz').trans
        (rPost A B t s u h _ (imR A B t u v k I) (rH A B t u v k I ⟨y,hy'⟩) hz hz').symm)
  face_restr d s u h I y hy hz := by
    have hz' : (A.atlas _ (faceStratum E.X d u)).chartLevel _
        (A.identification.face d u (I.image (inc A B _ u)) y) ≤
          ⟨faceStratum E.X d s, faceStratum_mono E.X d h⟩ := by
      rw [← level_congr (A.atlas _ (faceStratum E.X d u)).atlas.charts
        (A.atlas _ (faceStratum E.X d u)).chartLevel (imF A B d u I).symm (fH A B d u I y)]
      exact hz
    exact (fPost A B d s _ (imR A B _ s u h I) (rH A B _ s u h I ⟨y,hy⟩)).trans
      ((A.identification.face_restr d s u h _ y hy hz').trans
        (rPost A B _ _ _ (faceStratum_mono E.X d h) _ (imF A B d u I) (fH A B d u I y) hz hz').symm)
  prod_restr d s u t v h k I J y hy hy' hz := by
    have hz' : (A.atlas _ (prodStratum E.X d u v)).chartLevel _
        (A.identification.prod d u v (I.image (inc A B _ u)) (J.image (inc A B _ v)) y) ≤
          ⟨prodStratum E.X d s t, prodStratum_mono E.X d h k⟩ := by
      rw [← level_congr (A.atlas _ (prodStratum E.X d u v)).atlas.charts
        (A.atlas _ (prodStratum E.X d u v)).chartLevel (imP A B d u v I J).symm (pH A B d u v I J y)]
      exact hz
    exact (pPost A B d s t _ _ (imR A B _ s u h I) (imR A B _ t v k J)
      (rH A B _ s u h I ⟨y.1,hy⟩) (rH A B _ t v k J ⟨y.2,hy'⟩)).trans
      ((A.identification.prod_restr d s u t v h k _ _ y hy hy' hz').trans
        (rPost A B _ _ _ (prodStratum_mono E.X d h k) _ (imP A B d u v I J)
          (pH A B d u v I J y) hz hz').symm)
  face_face a b c e h k l s I y :=
    (fPost A B a _ _ (imF A B c s I) (fH A B c s I y)).trans
      ((A.identification.face_face a b c e h k l s _ y).trans
        (fPost A B b _ _ (imF A B e s I) (fH A B e s I y)).symm)
  prod_face_left d e d' e' h k s t I J y :=
    (pPost A B d _ t _ J (imF A B e s I) rfl (fH A B e s I y.1) (HEq.refl y.2)).trans
      ((A.identification.prod_face_left d e d' e' h k s t _ _ y).trans
        (fPost A B e' _ _ (imP A B d' s t I J) (pH A B d' s t I J y)).symm)
  prod_face_right d e d' e' h k s t I J y :=
    (pPost A B d s _ I _ rfl (imF A B e t J) (HEq.refl y.1) (fH A B e t J y.2)).trans
      ((A.identification.prod_face_right d e d' e' h k s t _ _ y).trans
        (fPost A B e' _ _ (imP A B d' s t I J) (pH A B d' s t I J y)).symm)
  prod_assoc a b c d s t u I J K x y z :=
    (pPost A B b _ u _ K (imP A B a s t I J) rfl (pH A B a s t I J (x,y)) (HEq.refl z)).trans
      ((A.identification.prod_assoc a b c d s t u _ _ _ x y z).trans
        (pPost A B d s _ I _ rfl (imP A B c t u J K) (HEq.refl x) (pH A B c t u J K (y,z))).symm)

end ImplicitAtlas.Full.FA.ResolutionExistence
end

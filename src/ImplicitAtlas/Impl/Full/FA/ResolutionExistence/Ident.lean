import ImplicitAtlas.Impl.Full.FA.ResolutionExistence.Cover
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Atlas.Ident

/-! Pardon Definition 7.2.4. Restrict the three identifications by the
commuting squares of index inclusions. Chart spaces are definitionally
those of the original atlas on the image finsets. -/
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
variable (B : ∀ t, Set (A.index t)) (hB : ∀ t, Good A t (B t))

abbrev smallA (hB : ∀ t, Good A t (B t)) : CornerAtlas E.toFlowCategoryDiagram where
  index t := ↥(B t)
  atlas t s := sub (A.atlas t s) _ (inc_inj A B t s) (covers_corner A B hB t s)
  baseStrata_eq t s := A.baseStrata_eq t s

def hc (hB : ∀ t, Good A t (B t)) (t : FlowTriple P) (s : E.X.Strata t)
    (I : Finset (SmallIdx A B t s)) :
    ((smallA A B hB).atlas t s).atlas.charts.space I ≃ₜ
      (A.atlas t s).atlas.charts.space (I.image (inc A B t s)) :=
  Homeomorph.refl ((A.atlas t s).atlas.charts.space (I.image (inc A B t s)))

theorem subR (hB : ∀ t, Good A t (B t)) (t : FlowTriple P) (s : E.X.Strata t) :
    IsRestriction ((smallA A B hB).atlas t s).atlas.toPre (A.atlas t s).atlas.toPre
      (inc A B t s) (fun x y => y = x) (hc A B hB t s) :=
  sub_restriction (A.atlas t s) _ (inc_inj A B t s) (covers_corner A B hB t s)

theorem val_cast {s t : FlowTriple P} (e : s = t) (a : ↥(B s)) :
    (cast (congrArg (fun u => ↥(B u)) e) a).val = cast (congrArg A.index e) a.val := by
  subst e
  rfl


variable {T U V : FlowTriple P}

theorem incF (d : FaceDatum T U) (s : E.X.Strata U) (a : SmallIdx A B U s) :
    inc A B T _ (faceIdx (fun u => ↥(B u)) d s a) = faceIdx A.index d s (inc A B U s a) :=
  congrArg (Sigma.mk _) (val_cast A B (a.1.1.triple_ofFace d).symm a.2)

theorem incP (d : ProdDatum T U V) (s : E.X.Strata U) (t : E.X.Strata V)
    (a : SmallIdx A B U s ⊕ SmallIdx A B V t) :
    inc A B T _ (prodIdx (fun u => ↥(B u)) d s t a) =
      prodIdx A.index d s t (Sum.map (inc A B U s) (inc A B V t) a) := by
  cases a with
  | inl a => exact congrArg (Sigma.mk _) (val_cast A B (a.1.1.triple_ofLeft d).symm a.2)
  | inr a => exact congrArg (Sigma.mk _) (val_cast A B (a.1.1.triple_ofRight d).symm a.2)

theorem imR (t : FlowTriple P) (s u : E.X.Strata t) (h : s ≤ u) (I : Finset (SmallIdx A B t u)) :
    (I.image (inc A B t u)).image (restrIdx A.index h) =
      (I.image (restrIdx (fun u => ↥(B u)) h)).image (inc A B t s) := by
  rw [Finset.image_image, Finset.image_image]
  rfl

theorem imF (d : FaceDatum T U) (s : E.X.Strata U) (I : Finset (SmallIdx A B U s)) :
    (I.image (inc A B U s)).image (faceIdx A.index d s) =
      (I.image (faceIdx (fun u => ↥(B u)) d s)).image (inc A B T _) := by
  rw [Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun a _ => (incF A B d s a).symm

theorem imP (d : ProdDatum T U V) (s : E.X.Strata U) (t : E.X.Strata V)
    (I : Finset (SmallIdx A B U s)) (J : Finset (SmallIdx A B V t)) :
    ((I.image (inc A B U s)).disjSum (J.image (inc A B V t))).image (prodIdx A.index d s t) =
      ((I.disjSum J).image (prodIdx (fun u => ↥(B u)) d s t)).image (inc A B T _) := by
  rw [disjSum_image_map, Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun a _ => (incP A B d s t a).symm

def rC (t : FlowTriple P) (s u : E.X.Strata t) (h : s ≤ u) (I : Finset (SmallIdx A B t u)) :=
  (A.identification.restr t s u h (I.image (inc A B t u))).trans
    (spaceCongr (A.atlas t s).atlas.charts (imR A B t s u h I))

def fC (d : FaceDatum T U) (s : E.X.Strata U) (I : Finset (SmallIdx A B U s)) :=
  (A.identification.face d s (I.image (inc A B U s))).trans
    (spaceCongr (A.atlas T _).atlas.charts (imF A B d s I))

def pC (d : ProdDatum T U V) (s : E.X.Strata U) (t : E.X.Strata V)
    (I : Finset (SmallIdx A B U s)) (J : Finset (SmallIdx A B V t)) :=
  (A.identification.prod d s t (I.image (inc A B U s)) (J.image (inc A B V t))).trans
    (spaceCongr (A.atlas T _).atlas.charts (imP A B d s t I J))

theorem rH (t : FlowTriple P) (s u : E.X.Strata t) (h : s ≤ u) (I : Finset (SmallIdx A B t u)) (y) :
    HEq (rC A B t s u h I y) (A.identification.restr t s u h (I.image (inc A B t u)) y) :=
  spaceCongr_heq (A.atlas t s).atlas.charts (imR A B t s u h I) _

theorem fH (d : FaceDatum T U) (s : E.X.Strata U) (I : Finset (SmallIdx A B U s)) (y) :
    HEq (fC A B d s I y) (A.identification.face d s (I.image (inc A B U s)) y) :=
  spaceCongr_heq (A.atlas T _).atlas.charts (imF A B d s I) _

theorem pH (d : ProdDatum T U V) (s : E.X.Strata U) (t : E.X.Strata V)
    (I : Finset (SmallIdx A B U s)) (J : Finset (SmallIdx A B V t)) (y) :
    HEq (pC A B d s t I J y)
      (A.identification.prod d s t (I.image (inc A B U s)) (J.image (inc A B V t)) y) :=
  spaceCongr_heq (A.atlas T _).atlas.charts (imP A B d s t I J) _

theorem rL (t : FlowTriple P) (s u : E.X.Strata t) (h : s ≤ u) (I : Finset (SmallIdx A B t u)) (y) :
    ((A.atlas t s).chartLevel _ (rC A B t s u h I y)).1 =
      ((A.atlas t u).chartLevel _ y.1).1 := by
  rw [level_congr (A.atlas t s).atlas.charts (A.atlas t s).chartLevel (imR A B t s u h I).symm (rH A B t s u h I y)]
  exact A.identification.restr_level _ _ _ _ _ _

theorem fL (d : FaceDatum T U) (s : E.X.Strata U) (I : Finset (SmallIdx A B U s)) (y) :
    ((A.atlas T (faceStratum E.X d s)).chartLevel _ (fC A B d s I y)).1 =
      faceStratum E.X d ((A.atlas U s).chartLevel _ y).1 := by
  rw [level_congr (A.atlas T (faceStratum E.X d s)).atlas.charts (A.atlas T (faceStratum E.X d s)).chartLevel (imF A B d s I).symm (fH A B d s I y)]
  exact A.identification.face_level _ _ _ _

theorem pL (d : ProdDatum T U V) (s : E.X.Strata U) (t : E.X.Strata V)
    (I : Finset (SmallIdx A B U s)) (J : Finset (SmallIdx A B V t)) (y) :
    ((A.atlas T (prodStratum E.X d s t)).chartLevel _ (pC A B d s t I J y)).1 =
      prodStratum E.X d ((A.atlas U s).chartLevel _ y.1).1 ((A.atlas V t).chartLevel _ y.2).1 := by
  rw [level_congr (A.atlas T (prodStratum E.X d s t)).atlas.charts (A.atlas T (prodStratum E.X d s t)).chartLevel (imP A B d s t I J).symm (pH A B d s t I J y)]
  exact A.identification.prod_level _ _ _ _ _ _

include hB in
theorem rR (t : FlowTriple P) (s u : E.X.Strata t) (h : s ≤ u) :
    IsRestriction (((smallA A B hB).atlas t u).closedStratumPre ⟨s, h⟩)
      ((smallA A B hB).atlas t s).atlas.toPre (restrIdx (fun u => ↥(B u)) h)
      (fun x y => y.1 = x.1.1) (rC A B t s u h) := by
  have cl := isRestriction_closedStratum ((smallA A B hB).atlas t u) (A.atlas t u)
    (Homeomorph.refl _) (hc A B hB t u) (subR A B hB t u) ⟨s,h⟩ ⟨s,h⟩
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (Equiv.refl _) (fun _ => rfl)
  exact isRestriction_sandwich (Equiv.refl _) (Equiv.refl _) cl
    (subR A B hB t s) (A.identification.restr_isRestriction t s u h) (fun _ => rfl)
    (fun I y => rH A B t s u h I y) (fun _ _ => Iff.rfl)

include hB in
theorem fR (d : FaceDatum T U) (s : E.X.Strata U) :
    IsRestriction ((smallA A B hB).atlas U s).atlas.toPre
      ((smallA A B hB).atlas T (faceStratum E.X d s)).atlas.toPre (faceIdx (fun u => ↥(B u)) d s)
      (fun x y => y.1 = E.X.toFModuleData.faceMap d x.1) (fC A B d s) :=
  isRestriction_sandwich (Equiv.refl _) (Equiv.refl _) (subR A B hB U s)
    (subR A B hB T _) (A.identification.face_isRestriction d s) (incF A B d s)
    (fun I y => fH A B d s I y) (fun _ _ => Iff.rfl)

include hB in
theorem pR (d : ProdDatum T U V) (s : E.X.Strata U) (t : E.X.Strata V) :
    IsRestrictionOfProd ((smallA A B hB).atlas U s).atlas.toPre
      ((smallA A B hB).atlas V t).atlas.toPre
      ((smallA A B hB).atlas T (prodStratum E.X d s t)).atlas.toPre (prodIdx (fun u => ↥(B u)) d s t)
      (fun x y => y.1 = E.X.toFModuleData.prodMap d
        ((TopCat.tensorHomeo (E.X.obj U) (E.X.obj V)).symm (x.1.1,x.2.1)))
      (pC A B d s t) :=
  isRestrictionOfProd_sandwich (Equiv.refl _) (Equiv.refl _) (Equiv.refl _)
    (subR A B hB U s) (subR A B hB V t) (subR A B hB T _)
    (A.identification.prod_isRestrictionOfProd d s t) (incP A B d s t)
    (fun I J y => pH A B d s t I J y) (fun _ _ => Iff.rfl)

end ImplicitAtlas.Full.FA.ResolutionExistence
end

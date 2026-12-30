import ImplicitAtlas.Impl.Full.SA.LiftedBoundary.Comparisons
import ImplicitAtlas.Impl.Full.SA.LiftedBoundary.Sections

/-!
# The lifted boundary formula for the Steenrod virtual class

Pardon, Lemma 5.2.4, with Proposition 4.4.2 and the observation following
Definition 5.4.2. We compare the two triangles at chain level, before applying
the obstruction traces. The connecting morphism into the fibre in the present
convention contributes one extra minus sign.
-/
open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.BoundaryId
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair
open ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.BdStalk
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.ClassExist
noncomputable section
namespace ImplicitAtlas.Full.SA.LiftedBoundary
open HA.CompactCech VA
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

theorem liftedBoundary :
    ∀ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
      {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
      (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R)
      (hb : GA.BoundaryRestrictionValid A)
      (Obd : GA.OrientationSystem ↥A.boundary R)
      (e : GA.OrientationIdentification A R O) (he : GA.CompatibleIdentification A R O e)
      (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb) R Obd)
      (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb)
      [CompactSpace ↥A.boundary] [CompactSpace ↥(GA.boundaryAtlas A hb).boundary],
      LiftedBoundaryStatement A R h O hb Obd e he eb heb := by
  intro R _ X _ _ _ ι _ _ d A h O hb Obd e he eb heb _ _
  apply of_diagram
  intro hlo I J hi hj W Z
  subst e
  subst eb
  obtain ⟨ja, hja⟩ := (ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.proved
    X ι d A R h O hlo I.u I.e he).2.exists
  obtain ⟨jb, hjb, hjbK⟩ := ident A R h O hb Obd I.e he J.e heb hlo I.u J.u J.j J.identifies
  obtain ⟨⟨φ⟩, _⟩ := ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact.proved A R h
  obtain ⟨hl, hr⟩ := Squares.proved
    A R h O hb Obd I.e he J.e heb hlo I.u I.j ja I.identifies hja φ jb hjb
  let F := virtualAbs A R h
  let G := virtualRel (dA A) R h
  let B := virtualRel A R h
  let K := fullSupport X
  let u := vincl A R h
  let f := GA.boundaryInclusion A
  let q := projection A R h φ
  let p := comparisonMap f q
  let a : HA.cone u ⟶ T F := (φ.iso K).inv ≫ eta F
  let y : HA.shiftComplex ((virtualBd A R h).obj K) 1 ⟶ T G := (bdIso A R h K).hom ≫ eta G
  have ha : IsIso (kMap ja) := kMap_isIso ja fun L => single_isIso _ (hja.1 L)
  have hy : IsIso (kMap J.j) := kMap_isIso J.j fun L => single_isIso _ (J.identifies.1 L)
  let l : DR.compactCech (orientationSections O ∅) ⟶ T F := inv (kMap ja) ≫ kMap (zeroArrow F)
  let k : DR.compactCech (orientationSections Obd ∅) ⟶ T G := inv (kMap J.j) ≫ kMap (zeroArrow G)
  have el : kMap ja ≫ l = kMap (zeroArrow F) := IsIso.hom_inv_id_assoc _ _
  have ek : kMap J.j ≫ k = kMap (zeroArrow G) := IsIso.hom_inv_id_assoc _ _
  have hv : HA.coneProj u ≫ y = a ≫ p := by
    have eq : ((φ.iso K).hom ≫ HA.coneProj u ≫ (bdIso A R h K).hom) ≫ eta G =
        eta F ≫ p := by
      rw [← Category.assoc (φ.iso K).hom]
      exact comparison_aug f q
    unfold a y
    rw [Category.assoc, ← eq, Category.assoc, Iso.inv_hom_id_assoc, Category.assoc]
  let θ := theta A R O hb Obd I.e he J.e heb
  have hc : DR.closedRestriction I.pair ≫ kMap (singleMap θ) ≫ k = l ≫ p := by
    rw [← Category.assoc, restriction_comp A R h O hb Obd I.e he J.e heb I]
    exact comparison_coeff f q _ ja J.j ha
      (projection_coeff A R h O hb Obd I.e he J.e heb φ J.j ja jb hjbK hr) l k el ek
  refine ⟨T F, T G, p, a, y, l, k, hv, hc, ?_, ?_, ?_, ?_⟩
  · have hf : HA.pureK F :=
      (ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.proved X ι d A R h hlo).1
    exact DR.CompactDual.RelativeDuality.quasi_comp (quasi_iso (φ.iso K).inv) (trunc_aug_quasi F hf)
  · have hg : HA.pureK G := (ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.proved
      ↥A.boundary ι (d-1) (dA A) R h (dA_locallyOrientable A hlo)).2.1
    exact DR.CompactDual.RelativeDuality.quasi_comp (quasi_iso (bdIso A R h K).hom)
      (trunc_aug_quasi G hg)
  · let i := virtualIncl A R h
    let t := kMap (truncKMap i)
    have hz : t ≫ p = 0 := by
      have e0 : ∀ L, i.app L ≫ q.app L = 0 := by
        intro L
        change (virtualIncl A R h).app L ≫ (Connect.projArrow A R h φ).app L ≫
          (bdMapK A R h).app L = 0
        rw [← Category.assoc, Connect.incl_proj, zero_comp]
      unfold p comparisonMap t
      rw [← Category.assoc, trunc_composite_zero i q e0, zero_comp]
    have hs : HA.coneIncl u ≫ a = eta B ≫ t := by
      have es : i.app K ≫ (φ.iso K).hom = HA.coneIncl u := φ.incl K
      unfold a
      rw [← es, Category.assoc, Iso.hom_inv_id_assoc]
      exact eta_natural i
    refine left_homotopy W p a y hv l _ hc t hz hs ?_
    let S := orientationShortComplex A R O hb Obd I.e he J.e heb
    exact comparison_left i (moduleKArrow S.u) I.j ja
      (PairConnect.comp_identification i S.u I.j ja hl) l el
  · unfold y
    rw [Iso.inv_hom_id_assoc]
    exact right_homotopy Z k ek

end ImplicitAtlas.Full.SA.LiftedBoundary

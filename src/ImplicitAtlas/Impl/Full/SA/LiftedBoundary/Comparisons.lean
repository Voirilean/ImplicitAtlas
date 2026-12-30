import ImplicitAtlas.Impl.Full.SA.LiftedBoundary.Assembly

/-! Lift the ordinary comparison squares to the two required homotopies of resolutions. -/
open CategoryTheory
noncomputable section
namespace ImplicitAtlas.Full.SA.LiftedBoundary
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 1000000
open HA.CompactCech

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} {A : GA.Atlas X ι d}
  {h : GA.UnitsAt A.lab R} {O : GA.OrientationSystem X R}
  {hb : GA.BoundaryRestrictionValid A} {Obd : GA.OrientationSystem ↥A.boundary R}
  [CompactSpace ↥A.boundary] [CompactSpace ↥(GA.boundaryAtlas A hb).boundary]
  {I : VirtualInput A R h O} {J : VirtualInput (GA.boundaryAtlas A hb) R h Obd}

theorem right_homotopy (Z : VirtualResolution J)
    (k : DR.compactCech (VA.orientationSections Obd ∅) ⟶ T (VA.virtualRel (GA.boundaryAtlas A hb) R h))
    (hk : kMap J.j ≫ k = kMap (zeroArrow (VA.virtualRel (GA.boundaryAtlas A hb) R h))) :
    DR.Homotopic (Z.μ ≫ eta (VA.virtualRel (GA.boundaryAtlas A hb) R h))
      (Z.φ ≫ DR.fiberProj (DR.closedRestriction J.pair) ≫ k) := by
  have H := post Z.lifts (DR.fiberProj (DR.closedRestriction J.pair) ≫ k)
  have hi : kMap (singleMap (HA.alphaToCompactMap
      (VA.coeffInclusion Obd (Set.empty_subset (GA.boundaryAtlas A hb).boundary)))) =
      𝟙 (DR.compactCech (VA.orientationSections Obd ∅)) := empty_coeff Obd
  simp only [Category.assoc] at H
  rw [← Category.assoc (toFiber _ _ _), fiber_first, hi] at H
  erw [Category.id_comp, hk] at H
  exact hsymm (htrans H Z.augments)

theorem left_homotopy (W : VirtualResolution I)
    {M N : DR.Cochains R} (p : M ⟶ N) (a : HA.cone (vincl A R h) ⟶ M)
    (y : HA.shiftComplex ((VA.virtualBd A R h).obj (VA.fullSupport X)) 1 ⟶ N)
    (hv : HA.coneProj (vincl A R h) ≫ y = a ≫ p)
    (l : DR.compactCech (VA.orientationSections O ∅) ⟶ M)
    (g : DR.compactCech I.pair.source ⟶ N)
    (hr : DR.closedRestriction I.pair ≫ g = l ≫ p)
    (t : T (VA.virtualRel A R h) ⟶ M) (ht : t ≫ p = 0)
    (hs : HA.coneIncl (vincl A R h) ≫ a = eta (VA.virtualRel A R h) ≫ t)
    (hc : kMap I.j ≫ kMap (singleMap (HA.alphaToCompactMap
      (VA.coeffInclusion O (Set.empty_subset A.boundary)))) ≫ l =
        kMap (zeroArrow (VA.virtualRel A R h)) ≫ t) :
    DR.Homotopic ((W.μ ≫ intoCone (vincl A R h)) ≫ DR.fiberMap _ p a y hv)
      (W.φ ≫ DR.fiberMap _ p l g hr) := by
  have H₁ := fiber_compatibility _ p a y hv _ (HA.coneIncl_comp_coneProj (vincl A R h))
    (𝟙 _) (eta (VA.virtualRel A R h)) t ht ((Category.id_comp _).trans hs)
  rw [Category.id_comp] at H₁
  have H₂ := fiber_compatibility _ p l g hr _ W.vanishes (kMap I.j)
    (kMap (zeroArrow (VA.virtualRel A R h))) t ht hc
  have H := post W.lifts (DR.fiberMap _ p l g hr)
  simp only [Category.assoc] at H
  rw [H₂] at H
  have H' := post W.augments (toFiber p t ht)
  change DR.Homotopic ((_ ≫ _) ≫ _) ((W.μ ≫ eta (VA.virtualRel A R h)) ≫ _) at H'
  rw [Category.assoc, Category.assoc] at H'
  unfold intoCone
  rw [Category.assoc, H₁]
  exact hsymm (htrans H H')

end ImplicitAtlas.Full.SA.LiftedBoundary

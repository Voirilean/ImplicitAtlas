import ImplicitAtlas.Specs.Full.SA.DerivedVirtualClass
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.BoundaryId.Sections

/-! The coefficient arrow in (4.4.2), viewed on the boundary itself. -/
open CategoryTheory Opposite
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.BoundaryId
noncomputable section
namespace ImplicitAtlas.Full.SA.LiftedBoundary
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (O : GA.OrientationSystem X R)
  (hb : GA.BoundaryRestrictionValid A) (Obd : GA.OrientationSystem ↥A.boundary R)
  (e : GA.OrientationIdentification A R O) (he : GA.CompatibleIdentification A R O e)
  (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb) R Obd)
  (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb)

omit [Fintype ι] in
theorem empty_boundary : (GA.boundaryAtlas A hb).boundary = ∅ := by
  ext x
  exact Iff.rfl

/-- Trace compact sections from the image of a compact set back to that set. -/
def traceSections (F : HA.OpenModule R X) (G : HA.OpenModule R ↥A.boundary)
    (u : F.Hom (HA.directOpen (GA.boundaryInclusion A) G)) :
    (DR.onSubspace (HA.alphaToCompact F) A.boundary).Hom (HA.alphaToCompact G) where
  app K := HA.aroundStalkMap u (DR.subspaceMap A.boundary K.unop).1 ≫
    VA.aroundPreimage (GA.boundaryInclusion A) G (DR.subspaceMap A.boundary K.unop).1 ≫
    HA.aroundRes G (show K.unop.1 ⊆ GA.boundaryInclusion A ⁻¹'
      (DR.subspaceMap A.boundary K.unop).1 from fun x hx => ⟨x, hx, rfl⟩)
  naturality K L i := by
    let S := (DR.subspaceMap A.boundary K.unop).1
    let T := (DR.subspaceMap A.boundary L.unop).1
    have h : L.unop.1 ⊆ K.unop.1 := leOfHom i.unop
    have h' : T ⊆ S := Set.image_mono h
    have hK : K.unop.1 ⊆ GA.boundaryInclusion A ⁻¹' S := fun x hx => ⟨x, hx, rfl⟩
    have hL : L.unop.1 ⊆ GA.boundaryInclusion A ⁻¹' T := fun x hx => ⟨x, hx, rfl⟩
    change HA.aroundRes F h' ≫ HA.aroundStalkMap u T ≫
        VA.aroundPreimage (GA.boundaryInclusion A) G T ≫ HA.aroundRes G hL =
      (HA.aroundStalkMap u S ≫ VA.aroundPreimage (GA.boundaryInclusion A) G S ≫
        HA.aroundRes G hK) ≫ HA.aroundRes G h
    rw [← Category.assoc, HA.aroundRes_stalkMap, Category.assoc,
      ← Category.assoc (HA.aroundRes _ h'), aroundPreimage_res, Category.assoc,
      HA.aroundRes_comp, Category.assoc, Category.assoc, HA.aroundRes_comp]

/-- The boundary restriction on the two absolute orientation systems. -/
def theta : (DR.onSubspace (VA.orientationSections O ∅) A.boundary).Hom
    (VA.orientationSections Obd ∅) :=
  traceSections A R (VA.vanishingOpen O ∅) Obd.openModule (VA.vanishingIncl O ∅ ≫
    GA.boundaryRestriction A hb O Obd e he eb heb) ≫
    HA.alphaToCompactMap (vanishingRetract Obd)

theorem theta_spec : IsBoundaryArrow A R O hb Obd e he eb heb
    (theta A R O hb Obd e he eb heb) := by
  intro K
  let t := traceSections A R (VA.vanishingOpen O ∅) Obd.openModule (VA.vanishingIncl O ∅ ≫
    GA.boundaryRestriction A hb O Obd e he eb heb)
  have inv : vanishingRetract Obd ≫ VA.vanishingIncl Obd ∅ = 𝟙 _ := by
    apply NatTrans.ext
    funext U
    rfl
  change (t.app (op K) ≫ HA.aroundStalkMap (vanishingRetract Obd) K.1) ≫
    HA.aroundStalkMap (VA.vanishingIncl Obd ∅) K.1 = t.app (op K)
  rw [Category.assoc, ← HA.aroundStalkMap_comp, inv, HA.aroundStalkMap_id]
  exact Category.comp_id _

end ImplicitAtlas.Full.SA.LiftedBoundary

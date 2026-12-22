import ImplicitAtlas.Impl.Full.DR.RelativePairing.Fiber
import ImplicitAtlas.Specs.Full.SA.RigidCech

/-! Pardon A.9.12. Apply SA01 to the compact sheaf on the space and its trace. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace ImplicitAtlas.Full.DR
open SA SA.RigidCech

variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {F : HA.OnCompacts R X} (p : ClosedPair F)

def ClosedPair.incl : C(↥p.Y, X) := ⟨Subtype.val, continuous_subtype_val⟩

abbrev compactCech (F : HA.OnCompacts R X) : Cochains R := kCech (singleK F)

section Restricted
variable [CompactSpace ↥p.Y]

def traceFace (V : RigidCover X) (S : Finset (RigidIndex ↥p.Y)) :
    subspaceMap p.Y (rigidFace (rigidPull p.incl V) S) ≤ rigidFace V (imageLabels p.incl S) := by
  rintro _ ⟨y,hy,rfl⟩
  exact RigidCech.rigidFace_inverse_le p.incl V S hy

def traceDatum (V : RigidCover X) :
    PullDatum (rigidIndexMap p.incl) (kSystem (singleK p.source) (rigidPull p.incl V))
      (kSystem (singleK F) V) where
  app S := (singleK F).res _ _ (traceFace p V S)
  naturality S T h := by
    change (singleK F).res _ _ _ ≫ (singleK F).res _ _ _ =
      (singleK F).res _ _ _ ≫ (singleK F).res _ _ _
    rw [(singleK F).res_comp, (singleK F).res_comp]

theorem trace_refine {V W : RigidCover X} (h : V ≤ W) :
    (kRefine (singleK F) h).total ≫ (traceDatum p W).pullback =
    (traceDatum p V).pullback ≫ (kRefine (singleK p.source) (rigidPull_mono p.incl h)).total := by
  apply PullDatum.pullback_natural
  intro S
  change (singleK F).res _ _ _ ≫ (singleK F).res _ _ _ =
    (singleK F).res _ _ _ ≫ (singleK F).res _ _ _
  rw [(singleK F).res_comp, (singleK F).res_comp]

def closedRestriction : compactCech F ⟶ compactCech p.source :=
  colimit.desc (kCechFunctor (singleK F))
    { pt := compactCech p.source
      ι := { app := fun V => (traceDatum p V).pullback ≫
               kCechIn (singleK p.source) (rigidPull p.incl V)
             naturality := by
               intro V W i
               change (kRefine (singleK F) (leOfHom i)).total ≫
                 (traceDatum p W).pullback ≫ kCechIn (singleK p.source) (rigidPull p.incl W) =
                 ((traceDatum p V).pullback ≫ kCechIn (singleK p.source) (rigidPull p.incl V)) ≫ 𝟙 _
               rw [Category.comp_id, ← Category.assoc, trace_refine, Category.assoc, RigidCech.kCechIn_refine] } }

theorem closedRestriction_ι (V : RigidCover X) :
    kCechIn (singleK F) V ≫ closedRestriction p =
    (traceDatum p V).pullback ≫ kCechIn (singleK p.source) (rigidPull p.incl V) :=
  colimit.ι_desc _ _

end Restricted

def relativeCech : Cochains R :=
  letI : CompactSpace ↥p.Y := isCompact_iff_compactSpace.mp p.closed.isCompact
  relativeFiber (closedRestriction p)

end ImplicitAtlas.Full.DR
end

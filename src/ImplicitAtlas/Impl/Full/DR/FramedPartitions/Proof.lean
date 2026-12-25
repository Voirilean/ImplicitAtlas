import ImplicitAtlas.Impl.Full.DR.FramedPartitions.Exist
import ImplicitAtlas.Impl.Full.DR.FramedPartitions.Compare

/-!
# Proof of Pardon A.9.11--12: framed partitions

Assembly of the existence and comparison of framed partitions for the coefficient diagram
`HA.OnCompacts R X` on a compact Hausdorff space.
-/
noncomputable section
namespace ImplicitAtlas.Full.DR.FramedPartitions

variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]

theorem proved :
    ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
      (F : ImplicitAtlas.Full.HA.OnCompacts R X),
      ImplicitAtlas.Full.DR.frameExistence F ∧ ImplicitAtlas.Full.DR.frameComparison F := by
  intro R _ X _ _ _ F
  exact ⟨ImplicitAtlas.Full.DR.frameExistence_proof (F := F),
    ImplicitAtlas.Full.DR.frameComparison_proof (F := F)⟩

end ImplicitAtlas.Full.DR.FramedPartitions
end

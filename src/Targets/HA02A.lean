import ImplicitAtlas.Specs.Full.HA.SheafComparison

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.HA
variable {R X Y : Type} [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
example (F : OpenModule R X) : F.Hom (alphaToOpen (alphaToCompact F)) := alphaUnit F
example (G : CompactModule R X) : shKThree G ↔ ∀ K : KSet X, IsIso ((alphaCounit G).app (op K)) := Iff.rfl
example (G : CompactModule R X) : CompactSheafCondition G ↔ shKOne G ∧ shKTwo G ∧ shKThree G := Iff.rfl
example [T2Space X] [LocallyCompactSpace X] : Prop := SheafEquivalenceStatement R X

end ImplicitAtlas.Full.HA
end

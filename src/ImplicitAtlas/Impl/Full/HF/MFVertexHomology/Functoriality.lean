import ImplicitAtlas.Specs.Full.HF.MFVertexHomology

noncomputable section
namespace ImplicitAtlas.Full.HF
open FA

universe u
variable {S : Type} [Ring S] {G : GradedRingStr S}
  {C B A : DgModule.{0,u} S G}

theorem hfHomologyMap_id (C : DgModule.{0,u} S G) :
    hfHomologyMap (DgModule.ChainMap.id C) = LinearMap.id := by
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := (hfBoundaries C).mkQ_surjective z
  rfl

theorem hfHomologyMap_comp (g : DgModule.ChainMap B A) (f : DgModule.ChainMap C B) :
    hfHomologyMap (g.comp f) = (hfHomologyMap g).comp (hfHomologyMap f) := by
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := (hfBoundaries C).mkQ_surjective z
  rfl

/-- The induced linear map depends only on the morphism in the homotopy category. -/
def hfH0Map (f : DgModule.H0Hom C B) :
    HF08VertexHomology C →ₗ[S] HF08VertexHomology B :=
  Quotient.lift (fun g : DgModule.ChainMap C B => hfHomologyMap g)
    (fun _ _ h => hfHomotopyInvariant h) f

end ImplicitAtlas.Full.HF
end

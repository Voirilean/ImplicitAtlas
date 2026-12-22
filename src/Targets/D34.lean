import ImplicitAtlas.Specs.PresheafTruncation

open CategoryTheory
noncomputable section
namespace ImplicitAtlas
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable (F : KPresheaf X)

theorem verify_d34_obj (K : KSet X) : (truncPresheaf F).obj K = (F.obj K).truncGE 0 := rfl
theorem verify_d34_res (K L : KSet X) (h : L.1 ⊆ K.1) :
    (truncPresheaf F).res K L h = CochainComplex.truncGEMap (F.res K L h) 0 := rfl
theorem verify_d34_proj (K : KSet X) :
    (truncProjection F).app K = (F.obj K).πTruncGE 0 := rfl

end ImplicitAtlas
end

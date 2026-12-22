import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.GW.VerticalRegularity
import ImplicitAtlas.Specs.Full.VA.AtlasProduct
import ImplicitAtlas.Specs.Full.GW.AtlasCoverage

noncomputable section
namespace ImplicitAtlas.Full.GW

example {U E Y : Type} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup E] [Module ℝ E] [AddCommGroup Y] [Module ℝ Y]
    (D : U →ₗ[ℝ] Y) (L : E →ₗ[ℝ] Y) :
    hitsCokernel D L ↔ Function.Surjective (fun p : U × E => D p.1 + L p.2) :=
  hitsCokernel_iff D L
example {A M : Type} {Z : Finset A → Type}
    (forget : ∀ I, Z I → M) (reg : ∀ I, Set (Z I)) :
    regularImage forget reg = ⋃ I : Finset A, forget I '' reg I := rfl

end ImplicitAtlas.Full.GW
end

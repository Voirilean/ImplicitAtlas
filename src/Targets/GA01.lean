import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.GA.Labels

noncomputable section
namespace ImplicitAtlas.Full.GA

variable {ι : Type} (L : Labels ι) (I : Finset ι)
example : dimE L I = ∑ a ∈ I, L.dim a := rfl
example (g : Gamma L I) (e : E L I) (a : ↥I) :
    obsAction L I g e a = L.ρ a.val (g a) (e a) := rfl
example {J : Finset ι} (h : I ⊆ J) (g : Gamma L J) (a : ↥I) :
    gammaRes L h g a = g ⟨a.val, h a.property⟩ := rfl
example (R : Type) [CommRing R] : UnitsAt L R ↔
    ∀ a : ι, IsUnit ((@Fintype.card (L.Γ a) (L.finiteGroup a) : ℕ) : R) := Iff.rfl

end ImplicitAtlas.Full.GA
end

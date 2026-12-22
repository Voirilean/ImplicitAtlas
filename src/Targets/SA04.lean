import Mathlib
import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.Full.SA.DerivedLimit
import ImplicitAtlas.Specs.Full.SA.PartitionNerve
import ImplicitAtlas.Specs.Full.SA.SteenrodChains

noncomputable section
namespace ImplicitAtlas.Full.SA

variable (R X : Type) [CommRing R] [TopologicalSpace X]
example (P : Pieces X) (p : ℕ) :
    ((nerveSystem R X).obj P).X (-(p : ℤ)) ≃ₗ[R] (nerveFaces P p →₀ R) := nerveBasis R X P p
example (d : ℤ) : SteenrodH R X d = (derivedLimit (nerveSystem R X)).homology (-d) := rfl

end ImplicitAtlas.Full.SA
end

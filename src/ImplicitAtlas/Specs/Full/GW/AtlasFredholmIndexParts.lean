import ImplicitAtlas.Specs.Full.GW.AtlasFredholmParts

/-! Pardon arXiv:1309.2370v6, B.5.1-2 and B.5.5-9. The two independent halves
of the index step (`FredholmParts.NearbyIndex`): the weighted linearization is
Fredholm, and, once it is, its index is that of the ordinary operator on the
normalization with node matching and tip constraints. -/
noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasRegularityStages
open Set Topology Filter
namespace ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index
open AN EL DM

/-- The linearization at every nearby parameter is Fredholm. -/
def NearbyFredholm : Prop :=
  ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good →
    ∀ᶠ p in 𝓝 (0 : g.D.P), IsFredholmOperator (w.f p).D

/-- The index of a nearby linearization, assuming it is Fredholm. -/
def NearbyIndexFormula : Prop :=
  ∀ (I : Context) (g : G I) (w : W g), g.Good → w.Good →
    ∀ᶠ p in 𝓝 (0 : g.D.P), IsFredholmOperator (w.f p).D →
      operatorIndex (w.f p).D =
        (1 - (I.g : ℤ)) * Module.finrank ℝ I.V + 2 * I.c +
          Module.finrank ℝ g.D.S.E - 2 * g.D.S.stab.ℓ

end ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index

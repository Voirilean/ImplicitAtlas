import ImplicitAtlas.Specs.Full.AN.GWModuli
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassBiholo.Basic
open ImplicitAtlas.Full
open scoped Manifold ContDiff
theorem verify_XT3_GROMOV_WITTEN_COMPACT_BUBBLE_CLASS_BIHOLO :
    ∀ (S₁ S₂ : AN.NormalizingSurface)
      (φ : S₁.carrier ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ S₂.carrier)
      {c : AN.SingHom.Homology 2 S₁.carrier},
      AN.IsFundamentalClass S₁ c →
      AN.IsFundamentalClass S₂
        (AN.SingHom.homologyMap ⟨φ, φ.continuous⟩ 2 c) :=
  @ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassBiholo.Basic.proved

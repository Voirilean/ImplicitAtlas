import ImplicitAtlas.Specs.Full.AN.GWModuli
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseSurface.Basic
open ImplicitAtlas.Full ImplicitAtlas.Full.AN
open scoped Manifold ContDiff
theorem verify_XT3_GROMOV_WITTEN_COMPACT_BUBBLE_CLASS_COLLAPSE_SURFACE :
    ∀ S : AN.NormalizingSurface,
    (∃ c : AN.SingHom.Homology 2 S.carrier, AN.IsFundamentalClass S c) ∧
    (∀ z : S.carrier, (AN.localOrientationClasses S z).Subsingleton) ∧
    (∀ P : Set S.carrier, (∀ x : S.carrier, ∃ p ∈ P, p ∈ connectedComponent x) →
      ∀ c : AN.SingHom.Homology 2 S.carrier,
        (∀ p ∈ P, AN.SingHom.absToRel ({p}ᶜ : Set S.carrier) 2 c = 0) → c = 0) :=
  @ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseSurface.Basic.proved

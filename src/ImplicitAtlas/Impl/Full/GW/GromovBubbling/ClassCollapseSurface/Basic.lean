import ImplicitAtlas.Specs.Full.AN.GWModuli
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseSurfaceExist.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseSurfaceLocal.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseSurfaceDetect.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.AN
open scoped Manifold ContDiff

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseSurface.Basic

theorem proved :
    ∀ S : AN.NormalizingSurface,
    (∃ c : AN.SingHom.Homology 2 S.carrier, AN.IsFundamentalClass S c) ∧
    (∀ z : S.carrier, (AN.localOrientationClasses S z).Subsingleton) ∧
    (∀ P : Set S.carrier, (∀ x : S.carrier, ∃ p ∈ P, p ∈ connectedComponent x) →
      ∀ c : AN.SingHom.Homology 2 S.carrier,
        (∀ p ∈ P, AN.SingHom.absToRel ({p}ᶜ : Set S.carrier) 2 c = 0) → c = 0) :=
  fun S =>
    ⟨ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseSurfaceExist.Basic.proved S,
     ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseSurfaceLocal.Basic.proved S,
     ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseSurfaceDetect.Basic.proved S⟩

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseSurface.Basic

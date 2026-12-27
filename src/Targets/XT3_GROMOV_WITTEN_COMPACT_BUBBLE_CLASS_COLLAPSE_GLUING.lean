import ImplicitAtlas.Specs.Full.AN.GWModuli
import ImplicitAtlas.Specs.Full.GW.MarkedNodes
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseGluing.Basic
open ImplicitAtlas.Full ImplicitAtlas.Full.GW
open scoped Manifold ContDiff
theorem verify_XT3_GROMOV_WITTEN_COMPACT_BUBBLE_CLASS_COLLAPSE_GLUING :
    ∀ Γ : GW.NodalCurve,
    Function.Bijective (AN.SingHom.homologyMap (⟨Γ.ν, Γ.isQuotientMap.continuous⟩ : C(Γ.N, Γ.C)) 2) ∧
    ∀ p : Γ.N, p ∉ Γ.branchPoints →
      ∀ h : (∀ y ∈ ({p}ᶜ : Set Γ.N), Γ.ν y ∈ ({Γ.ν p}ᶜ : Set Γ.C)),
        Function.Injective
          (AN.SingHom.relMap (⟨Γ.ν, Γ.isQuotientMap.continuous⟩ : C(Γ.N, Γ.C)) h 2) :=
  @ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseGluing.Basic.proved

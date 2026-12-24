import ImplicitAtlas.Specs.Full.HA.CompactCechComparison
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedHyperSpectral.Pages

/-!
# The next page is the homology of the previous one
-/

open CategoryTheory ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.CompactCech
open scoped Classical DirectSum

noncomputable section
namespace ImplicitAtlas.Full.HA.CompactCech.HyperSS

namespace FSys

variable {R : Type} [CommRing R] {I : Type} {Hom : I → I → Type} (D : FSys R I Hom)

/-- Transport of a subquotient along equalities of submodules. -/
def subquotCongr {M : Type} [AddCommGroup M] [Module R M] {P P' Q Q' : Submodule R M}
    (h1 : P = P') (h2 : Q = Q') :
    (P ⧸ Q.comap P.subtype) ≃ₗ[R] (P' ⧸ Q'.comap P'.subtype) := by
  subst h1 h2
  exact LinearEquiv.refl _ _

section Page
variable (k s₀ s s₁ m₀ m m₁ : ℤ) (hk : 1 ≤ k) (hs : s = s₀ + k) (hs₁ : s₁ = s + k)
  (hm : m = m₀ + 1) (hm₁ : m₁ = m + 1)

abbrev HQ : Type :=
  LinearMap.ker (D.dSys k s m s₁ m₁ hk hs₁ hm₁) ⧸
    (LinearMap.range (D.dSys k s₀ m₀ s m hk hs hm)).comap
      (LinearMap.ker (D.dSys k s m s₁ m₁ hk hs₁ hm₁)).subtype

def homEquiv : (D.ES (k + 1) s m (by omega)).Colim ≃ₗ[R]
    D.HQ k s₀ s s₁ m₀ m m₁ hk hs hs₁ hm hm₁ :=
  have hdout : ∀ (a b : I) (f : Hom a b) (x : (D.A a).Ek k s m),
      (D.ES k s₁ m₁ hk).T a b f ((D.A a).dE k s m s₁ m₁ hs₁ hm₁ x) =
        (D.A b).dE k s m s₁ m₁ hs₁ hm₁ ((D.ES k s m hk).T a b f x) :=
    fun a b f x => (D.φ a b f).mapE_dE k s m s₁ m₁ hs₁ hm₁ x
  have hdin : ∀ (a b : I) (f : Hom a b) (x : (D.A a).Ek k s₀ m₀),
      (D.ES k s m hk).T a b f ((D.A a).dE k s₀ m₀ s m hs hm x) =
        (D.A b).dE k s₀ m₀ s m hs hm ((D.ES k s₀ m₀ hk).T a b f x) :=
    fun a b f x => (D.φ a b f).mapE_dE k s₀ m₀ s m hs hm x
  have hP : ∀ (a b : I) (f : Hom a b) (x : (D.A a).Ek k s m),
      x ∈ LinearMap.ker ((D.A a).dE k s m s₁ m₁ hs₁ hm₁) →
        (D.ES k s m hk).T a b f x ∈ LinearMap.ker ((D.A b).dE k s m s₁ m₁ hs₁ hm₁) :=
    fun a b f x hx => by
      rw [LinearMap.mem_ker, ← hdout, LinearMap.mem_ker.1 hx, map_zero]
  have hQ : ∀ (a b : I) (f : Hom a b) (x : (D.A a).Ek k s m),
      x ∈ LinearMap.range ((D.A a).dE k s₀ m₀ s m hs hm) →
        (D.ES k s m hk).T a b f x ∈ LinearMap.range ((D.A b).dE k s₀ m₀ s m hs hm) := by
    rintro a b f _ ⟨u, rfl⟩
    exact ⟨_, (hdin a b f u).symm⟩
  ((D.ES k s m hk).subquot (D.ES (k + 1) s m (by omega))
    (fun a => LinearMap.ker ((D.A a).dE k s m s₁ m₁ hs₁ hm₁))
    (fun a => LinearMap.range ((D.A a).dE k s₀ m₀ s m hs hm)) hP hQ
    (fun a => (D.A a).pageEquiv k s₀ s s₁ m₀ m m₁ hs hs₁ hm hm₁)
    (fun a b f w z h => (D.A a).pageEquiv_map k s₀ s s₁ m₀ m m₁ hs hs₁ hm hm₁ (D.φ a b f) w z h
      (hP a b f z.1 z.2))).trans
    (subquotCongr
      ((D.ES k s m hk).sub_ker (D.ES k s₁ m₁ hk) _ hdout hP)
      ((D.ES k s m hk).sub_range (D.ES k s₀ m₀ hk) _ hdin hQ))

end Page
end FSys
end ImplicitAtlas.Full.HA.CompactCech.HyperSS
end

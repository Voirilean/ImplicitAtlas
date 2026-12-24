import ImplicitAtlas.Specs.Full.HA.CompactCechComparison
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedHyperSpectral.PageIso

/-!
# The spectral sequence of a directed family
-/

open CategoryTheory ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.CompactCech
open scoped Classical DirectSum

noncomputable section
namespace ImplicitAtlas.Full.HA.CompactCech.HyperSS

namespace FSys

attribute [local irreducible] Sys.ι Sys.lift Sys.map FC.cl FC.dE FC.Mor.mapE FSys.dSys

variable {R : Type} [CommRing R] {I : Type} {Hom : I → I → Type} (D : FSys R I Hom)

theorem range_toCycles (S : ShortComplex (ModuleCat.{0} R)) :
    (LinearMap.range S.f.hom).comap (LinearMap.ker S.g.hom).subtype =
      LinearMap.range S.moduleCatToCycles := by
  ext x
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, Subtype.ext hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, congrArg Subtype.val hy⟩

/-- A module isomorphic to cycles modulo boundaries is the homology of the short complex. -/
def isoHomology {A B C E : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup E] [Module R E] (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (h : ModuleCat.ofHom f ≫ ModuleCat.ofHom g = 0)
    (e : E ≃ₗ[R] (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype)) :
    ModuleCat.of R E ≅ (ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) h).homology :=
  e.toModuleIso ≪≫
    (Submodule.quotEquivOfEq _ _ (range_toCycles (ShortComplex.mk (ModuleCat.ofHom f)
      (ModuleCat.ofHom g) h))).toModuleIso ≪≫
    (ShortComplex.moduleCatHomologyIso _).symm

def castE {k k' : ℤ} (e : k = k') (s m : ℤ) (hk : 1 ≤ k) (hk' : 1 ≤ k') :
    (D.ES k s m hk).Colim ≃ₗ[R] (D.ES k' s m hk').Colim := by
  subst e
  exact LinearEquiv.refl _ _

theorem ofHom_dSys (k s m s' m' s'' m'' : ℤ) (hk : 1 ≤ k) (hs : s' = s + k) (hm : m' = m + 1)
    (hs' : s'' = s' + k) (hm' : m'' = m' + 1) :
    ModuleCat.ofHom (D.dSys k s m s' m' hk hs hm) ≫
      ModuleCat.ofHom (D.dSys k s' m' s'' m'' hk hs' hm') = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact D.dSys_dSys k s m s' m' s'' m'' hk hs hm hs' hm' x

/-- The spectral sequence. -/
def SS : SpectralSequence R where
  E r p q := ModuleCat.of R (D.ES ((r : ℤ) + 1) p (p + q) (by omega)).Colim
  d r p q p' q' h₁ h₂ := ModuleCat.ofHom
    (D.dSys ((r : ℤ) + 1) p (p + q) p' (p' + q') (by omega) (by omega) (by omega))
  d_sq r p q p' q' p'' q'' h₁ h₂ h₃ h₄ := D.ofHom_dSys _ _ _ _ _ _ _ _ _ _ _ _
  pageIso r p q p₀ q₀ p₁ q₁ h₁ h₂ h₃ h₄ :=
    isoHomology _ _ _
      ((D.castE (show (((r + 1 : ℕ)) : ℤ) + 1 = ((r : ℤ) + 1) + 1 by push_cast; ring) p (p + q)
          (by omega) (by omega)).trans
        (D.homEquiv ((r : ℤ) + 1) p₀ p p₁ (p₀ + q₀) (p + q) (p₁ + q₁) (by omega) (by omega)
          (by omega) (by omega) (by omega)))

end FSys
end ImplicitAtlas.Full.HA.CompactCech.HyperSS
end

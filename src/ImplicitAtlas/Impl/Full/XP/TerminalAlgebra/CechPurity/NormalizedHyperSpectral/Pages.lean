import ImplicitAtlas.Specs.Full.HA.CompactCechComparison
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedHyperSpectral.Filtered
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedHyperSpectral.Colimit

/-!
# The spectral sequence of a directed family of filtered complexes

For a family of filtered cochain complexes, directed by filtered maps which are unique up to
filtration preserving homotopy, the colimits of the pages form a spectral sequence.  If the
filtrations are uniformly bounded, it converges to the colimit of the cohomology groups.
-/

open CategoryTheory ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.CompactCech
open scoped Classical DirectSum

noncomputable section
namespace ImplicitAtlas.Full.HA.CompactCech.HyperSS

/-- A directed family of filtered complexes. -/
structure FSys (R : Type) [CommRing R] (I : Type) (Hom : I → I → Type) where
  A : I → FC R
  φ : ∀ i j, Hom i j → FC.Mor (A i) (A j)
  ne : Nonempty I
  dir : ∀ i j : I, ∃ k, Nonempty (Hom i k) ∧ Nonempty (Hom j k)
  htp : ∀ i j (f g : Hom i j), Nonempty (FC.Htp (φ i j f) (φ i j g))
  comp : ∀ i j k (f : Hom i j) (g : Hom j k), ∃ h : Hom i k,
    ∀ (m : ℤ) (z : (A i).K.X m), (φ i k h).app m z = (φ j k g).app m ((φ i j f).app m z)
  idn : ∀ i, ∃ e : Hom i i, ∀ (m : ℤ) (z : (A i).K.X m), (φ i i e).app m z = z

namespace FSys

variable {R : Type} [CommRing R] {I : Type} {Hom : I → I → Type} (D : FSys R I Hom)

/-- The terms of page `k`. -/
def ES (k s m : ℤ) (hk : 1 ≤ k) : Sys R I Hom (fun a => (D.A a).Ek k s m) where
  T a b f := (D.φ a b f).mapE k s m
  ne := D.ne
  dir := D.dir
  indep a b f g := by
    obtain ⟨H⟩ := D.htp a b f g
    exact H.mapE_eq hk s m
  comp a b c f g := by
    obtain ⟨h, hh⟩ := D.comp a b c f g
    refine ⟨h, LinearMap.ext fun e => ?_⟩
    obtain ⟨z, rfl⟩ := (D.A a).cl_surjective k s m e
    rw [LinearMap.comp_apply, FC.Mor.mapE_cl, FC.Mor.mapE_cl, FC.Mor.mapE_cl]
    exact congrArg _ (Subtype.ext (hh m z.1))
  idn a := by
    obtain ⟨e, he⟩ := D.idn a
    refine ⟨e, LinearMap.ext fun x => ?_⟩
    obtain ⟨z, rfl⟩ := (D.A a).cl_surjective k s m x
    rw [FC.Mor.mapE_cl]
    exact congrArg _ (Subtype.ext (he m z.1))

/-- The cohomology groups. -/
def HS (n : ℤ) : Sys R I Hom (fun a => ((D.A a).K.homology n : Type)) where
  T a b f := (HomologicalComplex.homologyMap (D.φ a b f).f n).hom
  ne := D.ne
  dir := D.dir
  indep a b f g := by
    obtain ⟨H⟩ := D.htp a b f g
    exact H.homologyMap_eq n
  comp a b c f g := by
    obtain ⟨h, hh⟩ := D.comp a b c f g
    refine ⟨h, ?_⟩
    have e : (D.φ a c h).f = (D.φ a b f).f ≫ (D.φ b c g).f := by
      apply HomologicalComplex.hom_ext
      intro m
      apply ModuleCat.hom_ext
      exact LinearMap.ext (hh m)
    have h' := congrArg (fun ψ : (D.A a).K ⟶ (D.A c).K =>
      (HomologicalComplex.homologyMap ψ n).hom) e
    simp only [HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp] at h'
    exact h'
  idn a := by
    obtain ⟨e, he⟩ := D.idn a
    refine ⟨e, ?_⟩
    have h0 : (D.φ a a e).f = 𝟙 (D.A a).K := by
      apply HomologicalComplex.hom_ext
      intro m
      apply ModuleCat.hom_ext
      exact LinearMap.ext (he m)
    have h' := congrArg (fun ψ : (D.A a).K ⟶ (D.A a).K =>
      (HomologicalComplex.homologyMap ψ n).hom) h0
    exact h'.trans (congrArg ModuleCat.Hom.hom
      (HomologicalComplex.homologyMap_id (D.A a).K n))

/-! ## Differentials -/

def dSys (k s m s' m' : ℤ) (hk : 1 ≤ k) (hs : s' = s + k) (hm : m' = m + 1) :
    (D.ES k s m hk).Colim →ₗ[R] (D.ES k s' m' hk).Colim :=
  (D.ES k s m hk).map (D.ES k s' m' hk) (fun a => (D.A a).dE k s m s' m' hs hm)
    (fun a b f x => (D.φ a b f).mapE_dE k s m s' m' hs hm x)

theorem dSys_ι (k s m s' m' : ℤ) (hk : 1 ≤ k) (hs : s' = s + k) (hm : m' = m + 1)
    (a : I) (x : (D.A a).Ek k s m) :
    D.dSys k s m s' m' hk hs hm ((D.ES k s m hk).ι a x) =
      (D.ES k s' m' hk).ι a ((D.A a).dE k s m s' m' hs hm x) :=
  Sys.map_ι _ _ _ _ _ _

theorem dSys_dSys (k s m s' m' s'' m'' : ℤ) (hk : 1 ≤ k) (hs : s' = s + k) (hm : m' = m + 1)
    (hs' : s'' = s' + k) (hm' : m'' = m' + 1) (x : (D.ES k s m hk).Colim) :
    D.dSys k s' m' s'' m'' hk hs' hm' (D.dSys k s m s' m' hk hs hm x) = 0 := by
  obtain ⟨a, y, rfl⟩ := (D.ES k s m hk).exists_rep x
  rw [dSys_ι, dSys_ι, FC.dE_dE, map_zero]

end FSys
end ImplicitAtlas.Full.HA.CompactCech.HyperSS
end

import ImplicitAtlas.Specs.Full.GW.AtlasFamily

/-! The domain of a solution, identified with the nodal fibre of the gluing parameter. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.ADomain

open Set Filter Topology
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.DM

variable {I : Context} {g : G I} (w : W g)

/-- Unfold `Slice.Same` at a solution whose tuple is `w.tuple p ξ`. -/
theorem exists_adomain (p : g.D.P) (ξ : (w.f p).X) (t : g.D.S.Solutions)
    (ht : t.val = w.tuple p ξ) (x : I.Mod) (hS : g.D.S.Same t x) :
    ∃ a : StableThickened I.J I.β (FinFam I.data I.B), a.classOf = x ∧
    ∃ e : MarkedCurve.Iso a.val.domain (dropAux (n := I.n) (r := g.D.S.stab.ℓ)
        (g.D.S.P.obj (g.D.base p)).val),
      a.val.param = g.D.S.coeff (g.D.S.center.param + w.coeff p ξ) ∧
      (∀ z, a.val.u z = g.tube.exp (g.u p (g.D.S.P.realise (g.D.base p) (e.hom z)))
        (w.fld p ξ (g.D.S.P.realise (g.D.base p) (e.hom z)))) ∧
      (∀ i, (g.D.base p, fun j => (w.pts p ξ (g.D.S.index ⟨i, j⟩)).val) ∈
        (g.D.S.lift i).domain) ∧
      (∀ i z, g.D.S.lifting (fun j => (w.pts p ξ j).val) i
        (g.D.S.P.realise (g.D.base p) (e.hom z)).val = a.val.φ i z) := by
  obtain ⟨a, ha, e, hcoeff, hmap, hφ, hlift⟩ := hS
  generalize t.val = T at ht e hcoeff hmap hφ hlift
  subst ht
  exact ⟨a, ha, e, hcoeff.symm, fun z => (hmap z).symm, hφ, hlift⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.ADomain

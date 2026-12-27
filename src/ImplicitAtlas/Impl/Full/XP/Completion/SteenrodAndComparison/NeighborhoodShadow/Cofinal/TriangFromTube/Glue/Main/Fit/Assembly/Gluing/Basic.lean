import ImplicitAtlas.Specs.Full.XP.TrfFitting
import ImplicitAtlas.Specs.Full.XP.TrfFittingGluing
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Gluing.Push.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Gluing.InjSmooth.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Gluing.Lower.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Gluing.Cover.Basic

open scoped Classical Manifold ContDiff Topology BigOperators
open ImplicitAtlas.Specs.Full.XP.TrfFitting
open ImplicitAtlas.Specs.Full.XP.TrfFittingGluing

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Gluing

/-- Assembly of one chart-simplex gluing step from the four flat substeps. -/
theorem proved : PLPushout → GlueStep := by
  intro hp B _ _ _ _ n _ _ V _ F g hg C hC hCsub e he r hr hrsub p F₁ hF₁ hF₁sub hF₁aff hF₁cap D hD hDsub
  let hi : GlueInput B n V F g :=
    { good := hg, C := C, C_compact := hC, C_sub := hCsub, e := e, e_mem := he,
      r := r, r_ind := hr, r_sub := hrsub, p := p, F₁ := F₁, F₁_complex := hF₁,
      F₁_sub := hF₁sub, F₁_affine := hF₁aff, F₁_capture := hF₁cap,
      D := D, D_compact := hD, D_sub := hDsub }
  obtain ⟨W, hW, ⟨P⟩⟩ := ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Gluing.Push.pushout_step hp B n V F g hi
  letI : Fintype W := hW
  refine ⟨W, inferInstance, gluedComplex P, gluedMap P g hi.e, ?_, ?_⟩
  · refine ⟨?_, (ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Gluing.InjSmooth.inj_smooth_step B n V F g hi W P).1,
      (ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Gluing.InjSmooth.inj_smooth_step B n V F g hi W P).2,
      ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Gluing.Lower.lower_step B n V F g hi W P⟩
    intro A hA B' hB'
    simp only [gluedComplex, Finset.mem_union] at hA ⊢
    rcases hA with hA | hA
    · exact Or.inl (P.complex_a A hA B' hB')
    · exact Or.inr (P.complex_b A hA B' hB')
  · exact ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Gluing.Cover.cover_step B n V F g hi W P

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Gluing

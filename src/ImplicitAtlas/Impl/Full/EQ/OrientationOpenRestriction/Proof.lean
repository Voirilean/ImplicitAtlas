import ImplicitAtlas.Impl.Full.EQ.FAOpenRestriction.Atlas
import ImplicitAtlas.Impl.Full.EQ.OrientationOpenRestriction.Basic
import ImplicitAtlas.Specs.Full.EQ.OpenOrientationPieces
import ImplicitAtlas.Impl.Full.EQ.OpenOrientationIdentification.Proof
import ImplicitAtlas.Impl.Full.EQ.OpenOrientationGermTransfer.Proof
import ImplicitAtlas.Impl.Full.EQ.OpenOrientationCore.Proof
import ImplicitAtlas.Impl.Full.EQ.OpenOrientationGeometry.Proof

noncomputable section
namespace ImplicitAtlas.Full.EQ
open OpenOrientation FA.CornerAtlas
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000
set_option maxRecDepth 4096

private theorem open_corner
    {Z : FA.SimpBase.{0}} {P : FA.Generators.{0,0} Z.toSemiBase}
    {H : Type} [Group H] {E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
    {A : FA.EquivariantCornerAtlas E} {C : CircleFlowStructure E A}
    {B : ClosedFlowPartition C} {V : CornerDomains A} (L : EquivariantCornerRestriction B V)
    (t : FA.FlowTriple P) (s : L.diagram.X.Strata t) :
    Topology.IsOpenEmbedding (L.inclusion.cornerJ t s) := by
  have hc : Continuous (L.inclusion.cornerJ t s) :=
    (continuous_subtype_val.comp ((L.inclusion.incl t).continuous.comp
      continuous_subtype_val)).subtype_mk _
  have hi : Function.Injective (L.inclusion.cornerJ t s) :=
    fun _ _ h => Subtype.ext ((L.inclusion.incl t).injective
      (Subtype.ext (congrArg (fun z : FA.CornerSpace E.toFlowCategoryDiagram t (L.inclusion.stratum t s) => z.val) h)))
  refine ⟨(hc.isClosedEmbedding hi).isEmbedding, ?_⟩
  rw [OpenCorner.jRange]
  have hop : IsOpen {x | (B.pieces t).side x = false} := by
    simpa only [Set.compl_setOf, Bool.not_eq_true] using (B.pieces t).closed_one.isOpen_compl
  exact hop.preimage continuous_subtype_val

/-- Select the chart comparisons once. Their systems and stalk maps are fixed by
the layer equality in Core, then used verbatim in Geometry and in the result. -/
theorem orientation_from_open_pieces
    (charts : Identification) (germs : GermTransfer) (build : Core) (pin : Geometry) :
    EquivariantOrientationOpenRestrictStatement := by
  intro Z P H inst E A C B V L sq ω
  have h : ∀ t s, ∃ D : Layer (L.atlas.atlas t s).atlas (L.inclusion.cornerJ t s)
      (ω.O t (L.inclusion.stratum t s)),
      D.Good (r := L.cmp.r t s) (L.cmp.geo t s)
        (ω.isOrientation t (L.inclusion.stratum t s)) := by
    intro t s
    obtain ⟨hd, _⟩ := L.cmp.strat t s
    exact charts (A.atlas t (L.inclusion.stratum t s)).atlas (L.atlas.atlas t s).atlas
      (L.cmp.r t s) (L.inclusion.cornerJ t s) (V t (L.inclusion.stratum t s)) (L.cmp.geo t s)
      _ (ω.isOrientation t (L.inclusion.stratum t s)) hd (open_corner L t s)
      (ω.locallyOrientable t _) (ω.orientationCompatible t _)
  let D : Layers L ω := fun t s => Classical.choose (h t s)
  have good : Valid L ω D := fun t s => Classical.choose_spec (h t s)
  obtain ⟨c, β, θ, hD, hc, hi, hs, hv⟩ := build L sq ω D good
  have hg : Valid L ω (coreLayers L ω c β) := hD.symm ▸ good
  obtain ⟨hp, ht⟩ := pin germs L sq ω c β θ hg hv
  let ω₀ : EquivariantCoherentOrientation L.diagram L.atlas :=
    ⟨⟨⟨c, L.atlas.identification, hp, hc⟩, θ, hi⟩, rfl, ⟨ht, hs⟩⟩
  exact ⟨ω₀, β, fun t s => (hg t s).2.2.1, fun t s => (hg t s).2.2.2, hv⟩

/-- Pardon 7.2.6, restriction to the fixed lift of Theorem 8.7.13, Part I. -/
theorem equivariant_orientation_open_restrict : EquivariantOrientationOpenRestrictStatement :=
  orientation_from_open_pieces
    @ImplicitAtlas.Impl.Full.EQ.OpenOrientationIdentification.Proof.proved
    @ImplicitAtlas.Impl.Full.EQ.OpenOrientationGermTransfer.Proof.proved
    @ImplicitAtlas.Impl.Full.EQ.OpenOrientationCore.Proof.proved
    @ImplicitAtlas.Impl.Full.EQ.OpenOrientationGeometry.Proof.proved

end ImplicitAtlas.Full.EQ
end

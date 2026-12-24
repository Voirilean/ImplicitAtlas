import Mathlib
import ImplicitAtlas.Specs.Full.GA.OrientationExistence
import ImplicitAtlas.Specs.Full.GA.RelativeExtension
import ImplicitAtlas.Specs.Full.GA.BoundaryRestriction
import ImplicitAtlas.Impl.Full.GA.Restriction.Boundary
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeOrbit

/-!
# Restricting the normal model to the boundary (Pardon 3.2.1–3, Def. 4.1.3)

The normal model `c` of the ambient atlas `A` over the footprint of a boundary point
derives the actual edge chart `(c.edgeAt hz) : ∂(X_J) → ∂(X_I) × E_{J \ I}`, defined on the regular
boundary `∂X_J^reg` and compatible with `c.chart` by `(c.edgeAt hz)Eq`.  The boundary atlas
`boundaryAtlas A h` is the same footprint with empty boundary, so their boundary-restricted normal models require no total edge chart.  This file reads `(c.edgeAt hz)` through the swapping homeomorphisms
`edgeSwap I : ∂X_I^reg ≃ (boundaryAtlas A h).Regular I` and verifies the `NormalModel`
fields of the boundary atlas one by one; the local projection is the lift supplied by the
boundary atlas itself.
-/

open CategoryTheory TopologicalSpace
open scoped TensorProduct

noncomputable section
namespace ImplicitAtlas.Full.GA
namespace Impl.BoundaryExact

set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 2000000

variable {X : Type} [TopologicalSpace X]

section RestrictEdgeModel

variable {ι : Type} [DecidableEq ι] [CompactSpace X] [T2Space X] {d : ℤ}

/-- The edge chart of the ambient normal model, read on the regular locus of the boundary
atlas: a point of `(boundaryAtlas A h).Regular J` is swapped back to `∂X_J^reg`, sent by
`(c.edgeAt hz)`, and the first component is swapped by `edgeSwap I` while the added coordinate is
untouched. -/
def restrictEdgeChart (A : Atlas X ι d) (h : BoundaryRestrictionValid A) {I J : Finset ι}
    {y : A.Regular I} {z : A.Regular J} (c : NormalModel A I J y z) (hz : z.val ∈ A.charts.bd J) :
    PartialHomeomorph ((boundaryAtlas A h).Regular J)
      ((boundaryAtlas A h).Regular I × E A.lab (J \ I)) :=
  ((edgeSwap A h J).symm.transPartialHomeomorph (c.edgeAt hz)).transHomeomorph
    ((edgeSwap A h I).prodCongr (Homeomorph.refl (E A.lab (J \ I))))

theorem restrictEdgeChart_apply (A : Atlas X ι d) (h : BoundaryRestrictionValid A)
    {I J : Finset ι} {y : A.Regular I} {z : A.Regular J} (c : NormalModel A I J y z) (hz : z.val ∈ A.charts.bd J)
    (w : (boundaryAtlas A h).Regular J) :
    restrictEdgeChart A h c hz w =
      (edgeSwap A h I ((c.edgeAt hz) ((edgeSwap A h J).symm w)).1, ((c.edgeAt hz) ((edgeSwap A h J).symm w)).2) :=
  rfl

theorem restrictEdgeChart_source (A : Atlas X ι d) (h : BoundaryRestrictionValid A)
    {I J : Finset ι} {y : A.Regular I} {z : A.Regular J} (c : NormalModel A I J y z) (hz : z.val ∈ A.charts.bd J)
    (w : (boundaryAtlas A h).Regular J) :
    w ∈ (restrictEdgeChart A h c hz).source ↔ (edgeSwap A h J).symm w ∈ (c.edgeAt hz).source :=
  Iff.rfl

/-- **Pardon 3.2.1–3, Def. 4.1.3** (p. 35).  The normal model of `A` over the footprint of a
boundary point, restricted to the boundary atlas: there is a normal model `cb` of
`boundaryAtlas A h` at the same footprint whose chart is `c.edge` read through `edgeSwap`.
Only existence is asserted; no global product is produced. -/
theorem restrictEdgeModel (A : Atlas X ι d) (h : BoundaryRestrictionValid A) (I J : Finset ι)
    (hIJ : I ⊆ J) (y : (boundaryAtlas A h).Regular I) (z : (boundaryAtlas A h).Regular J)
    (r : Foot (boundaryAtlas A h).transitions I J z.val y.val)
    (c : NormalModel A I J ⟨y.val.val, y.property⟩ ⟨z.val.val, z.property⟩) :
    ∃ cb : NormalModel (boundaryAtlas A h) I J y z,
      (∀ w, w ∈ (c.edgeAt z.val.property).source ↔ edgeSwap A h J w ∈ cb.chart.source) ∧
      (∀ w ∈ (c.edgeAt z.val.property).source, cb.chart (edgeSwap A h J w) =
        (edgeSwap A h I ((c.edgeAt z.val.property) w).1, ((c.edgeAt z.val.property) w).2)) := by
  -- the boundary atlas has no boundary
  have hb (K : Finset ι) : (boundaryAtlas A h).charts.bd K = ∅ := rfl
  -- the local projection of the boundary atlas at `z`
  have hL := (boundaryAtlas A h).lifts I J hIJ z.val y.val r y.property
  have hproj : LocalProjection (boundaryAtlas A h).charts (d - 1) I J z.val := hL.2.1
  refine ⟨{ projection := hproj,
             chart := restrictEdgeChart A h c z.val.property,
             atSource := by
               rw [restrictEdgeChart_source]
               exact (c.edgeAtSource z.val.property _).2 c.atSource,
             atPoint := by
               have hw : (edgeSwap A h J).symm z ∈ (c.edgeAt z.val.property).source := (c.edgeAtSource z.val.property _).2 c.atSource
               have hE := c.edgeAtEq z.val.property _ hw
               rw [restrictEdgeChart_apply]
               have h1 : ((c.edgeAt z.val.property) ((edgeSwap A h J).symm z)).1.val = ⟨y.val.val, y.property⟩ :=
                 congrArg Prod.fst (hE.trans c.atPoint)
               have h2 : ((c.edgeAt z.val.property) ((edgeSwap A h J).symm z)).2 = (0 : E A.lab (J \ I)) :=
                 congrArg Prod.snd (hE.trans c.atPoint)
               have h3 : edgeSwap A h I ((c.edgeAt z.val.property) ((edgeSwap A h J).symm z)).1 = y := by
                 apply Subtype.ext
                 apply Subtype.ext
                 have h1' := congrArg Subtype.val h1
                 exact h1'
               rw [h2, h3],
             normal := by
               intro w hw
               rw [restrictEdgeChart_source] at hw
               have hE := c.edgeAtEq z.val.property _ hw
               have h1 : ((c.edgeAt z.val.property) ((edgeSwap A h J).symm w)).2 =
                   added A.charts I J ((edgeSwap A h J).symm w).val.val :=
                 (congrArg Prod.snd hE).trans (c.normal _ ((c.edgeAtSource z.val.property _).1 hw))
               rw [restrictEdgeChart_apply]
               exact h1,
             slice := by
               intro w hw hz
               rw [restrictEdgeChart_source] at hw
               have hE := c.edgeAtEq z.val.property _ hw
               have hz' : ((edgeSwap A h J).symm w).val.val ∈ extraZero A.charts I J := hz
               have hs := c.slice _ ((c.edgeAtSource z.val.property _).1 hw) hz'
               have h1 : (c.chart ((edgeSwap A h J).symm w).val).1 =
                   ((c.edgeAt z.val.property) ((edgeSwap A h J).symm w)).1.val := (congrArg Prod.fst hE).symm
               rw [h1] at hs
               rw [restrictEdgeChart_apply]
               exact (foot_boundary_iff A _ _).2 hs,
             boundary := by
               intro w _
               rw [hb, hb]
               exact Iff.rfl
 }, ?_, ?_⟩
  · intro w
    rw [restrictEdgeChart_source, Homeomorph.symm_apply_apply]
  · intro w hw
    rw [restrictEdgeChart_apply, Homeomorph.symm_apply_apply]

end RestrictEdgeModel

end Impl.BoundaryExact
end ImplicitAtlas.Full.GA
end

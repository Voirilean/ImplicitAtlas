import ImplicitAtlas.Specs.Full.GA.StabilizerOrientation

/-! Pardon 3.1.1 (v), (ix), 3.2.1 and 4.1.3. A local product coordinate over
a regular footprint. The boundary chart is derived by restricting this actual
local chart to its open boundary subtypes; these may both be empty. A total
partial-homeomorphism encoding is available only when an actual local boundary
point supplies witnesses. No global section of the quotient is imposed. -/
open Set
noncomputable section
namespace ImplicitAtlas.Full.GA

variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X]
  [CompactSpace X] [T2Space X] {d : ℤ} (A : Atlas X ι d)

/-- Local product chart whose zero-slice is the footprint and whose normal coordinate
is prescribed on its whole source. The boundary law controls actual restrictions. -/
structure NormalModel (I J : Finset ι) (y : A.Regular I) (z : A.Regular J) where
  projection : LocalProjection A.charts d I J z.val
  chart : PartialHomeomorph (A.Regular J) (A.Regular I × E A.lab (J \ I))
  atSource : z ∈ chart.source
  atPoint : chart z = (y, 0)
  normal : ∀ w ∈ chart.source, (chart w).2 = added A.charts I J w.val
  slice : ∀ w ∈ chart.source, w.val ∈ extraZero A.charts I J →
    Foot A.transitions I J w.val (chart w).1.val
  boundary : ∀ w ∈ chart.source, w.val ∈ A.charts.bd J ↔ (chart w).1.val ∈ A.charts.bd I

namespace NormalModel
variable {A} {I J : Finset ι} {y : A.Regular I} {z : A.Regular J}
  (c : NormalModel A I J y z)

/-- The actual boundary part of the source of the regular chart. -/
def edgeSourceSet : Set (BoundaryRegular A J) := Subtype.val ⁻¹' c.chart.source

/-- The actual boundary part of the target. -/
def edgeTargetSet : Set (BoundaryRegular A I × E A.lab (J \ I)) :=
  (fun v => (v.1.val, v.2)) ⁻¹' c.chart.target

theorem edgeSourceOpen : IsOpen c.edgeSourceSet :=
  c.chart.open_source.preimage continuous_subtype_val

theorem edgeTargetOpen : IsOpen c.edgeTargetSet :=
  c.chart.open_target.preimage ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd)

def edgeForward (w : ↥c.edgeSourceSet) : ↥c.edgeTargetSet :=
  ⟨(⟨(c.chart w.val.val).1, (c.boundary _ w.property).mp w.val.property⟩,
    (c.chart w.val.val).2), c.chart.map_source w.property⟩

def edgeBackward (v : ↥c.edgeTargetSet) : ↥c.edgeSourceSet := by
  let p : A.Regular I × E A.lab (J \ I) := (v.val.1.val, v.val.2)
  have hp : p ∈ c.chart.target := v.property
  have hs := c.chart.map_target hp
  have hbd : (c.chart.symm p).val ∈ A.charts.bd J := by
    apply (c.boundary _ hs).mpr
    rw [c.chart.right_inv hp]
    exact v.val.1.property
  exact ⟨⟨c.chart.symm p, hbd⟩, hs⟩

/-- Restriction as a homeomorphism of open subtypes. Unlike a total function on
the ambient boundary types, it exists even if either boundary is empty, because
the actual source and target of the restricted chart then both are empty. -/
def edgeHomeomorph : ↥c.edgeSourceSet ≃ₜ ↥c.edgeTargetSet where
  toFun := c.edgeForward
  invFun := c.edgeBackward
  left_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    change c.chart.symm (c.chart w.val.val) = w.val.val
    exact c.chart.left_inv w.property
  right_inv v := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg Prod.fst (c.chart.right_inv v.property)
    · change (c.chart (c.chart.symm (v.val.1.val, v.val.2))).2 = v.val.2
      exact congrArg Prod.snd (c.chart.right_inv v.property)
  continuous_toFun := by
    have h : Continuous (fun w : ↥c.edgeSourceSet => c.chart w.val.val) :=
      c.chart.continuousOn.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
        (fun w => w.property)
    refine Continuous.subtype_mk ?_ _
    exact (Continuous.subtype_mk (continuous_fst.comp h) _).prod_mk (continuous_snd.comp h)
  continuous_invFun := by
    have h : Continuous (fun v : ↥c.edgeTargetSet =>
        c.chart.symm (v.val.1.val, v.val.2)) :=
      c.chart.continuousOn_symm.comp_continuous
        (((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd).comp
          continuous_subtype_val) (fun v => v.property)
    exact Continuous.subtype_mk (Continuous.subtype_mk h _) _

theorem edgeHomeomorph_eq (w : ↥c.edgeSourceSet) :
    ((c.edgeHomeomorph w).val.1.val, (c.edgeHomeomorph w).val.2) = c.chart w.val.val := by
  rfl

/-- When a boundary source point is actually present, extend the restricted
homeomorphism to a partial homeomorphism with the usual total-function
encoding. Values off source/target are irrelevant, and use actual witnesses. -/
def edge (h : Nonempty ↥c.edgeSourceSet) :
    PartialHomeomorph (BoundaryRegular A J) (BoundaryRegular A I × E A.lab (J \ I)) := by
  classical
  let w₀ : ↥c.edgeSourceSet := Classical.choice h
  let v₀ : ↥c.edgeTargetSet := c.edgeHomeomorph w₀
  let f := fun w : BoundaryRegular A J =>
    if hw : w ∈ c.edgeSourceSet then (c.edgeHomeomorph ⟨w, hw⟩).val else v₀.val
  let g := fun v : BoundaryRegular A I × E A.lab (J \ I) =>
    if hv : v ∈ c.edgeTargetSet then (c.edgeHomeomorph.symm ⟨v, hv⟩).val else w₀.val
  have hf (w : BoundaryRegular A J) (hw : w ∈ c.edgeSourceSet) :
      f w = (c.edgeHomeomorph ⟨w, hw⟩).val := dif_pos hw
  have hg (v : BoundaryRegular A I × E A.lab (J \ I)) (hv : v ∈ c.edgeTargetSet) :
      g v = (c.edgeHomeomorph.symm ⟨v, hv⟩).val := dif_pos hv
  have fs (w : BoundaryRegular A J) (hw : w ∈ c.edgeSourceSet) :
      f w ∈ c.edgeTargetSet := by rw [hf w hw]; exact (c.edgeHomeomorph ⟨w, hw⟩).property
  have gs (v : BoundaryRegular A I × E A.lab (J \ I)) (hv : v ∈ c.edgeTargetSet) :
      g v ∈ c.edgeSourceSet := by rw [hg v hv]; exact (c.edgeHomeomorph.symm ⟨v, hv⟩).property
  exact
    { toFun := f
      invFun := g
      source := c.edgeSourceSet
      target := c.edgeTargetSet
      map_source' := fs
      map_target' := gs
      left_inv' := by
        intro w hw
        have he : (⟨f w, fs w hw⟩ : ↥c.edgeTargetSet) = c.edgeHomeomorph ⟨w, hw⟩ :=
          Subtype.ext (hf w hw)
        rw [hg _ (fs w hw), he]
        exact congrArg Subtype.val (c.edgeHomeomorph.symm_apply_apply ⟨w, hw⟩)
      right_inv' := by
        intro v hv
        have he : (⟨g v, gs v hv⟩ : ↥c.edgeSourceSet) = c.edgeHomeomorph.symm ⟨v, hv⟩ :=
          Subtype.ext (hg v hv)
        rw [hf _ (gs v hv), he]
        exact congrArg Subtype.val (c.edgeHomeomorph.apply_symm_apply ⟨v, hv⟩)
      open_source := c.edgeSourceOpen
      open_target := c.edgeTargetOpen
      continuousOn_toFun := by
        rw [continuousOn_iff_continuous_restrict]
        have H : c.edgeSourceSet.restrict f = fun w => (c.edgeHomeomorph w).val :=
          funext fun w => hf w.val w.property
        rw [H]
        exact continuous_subtype_val.comp c.edgeHomeomorph.continuous
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_restrict]
        have H : c.edgeTargetSet.restrict g = fun v => (c.edgeHomeomorph.symm v).val :=
          funext fun v => hg v.val v.property
        rw [H]
        exact continuous_subtype_val.comp c.edgeHomeomorph.symm.continuous }

theorem edgeSource (h : Nonempty ↥c.edgeSourceSet) (w : BoundaryRegular A J) :
    w ∈ (c.edge h).source ↔ w.val ∈ c.chart.source := Iff.rfl

theorem edgeTarget (h : Nonempty ↥c.edgeSourceSet) (v : BoundaryRegular A I × E A.lab (J \ I)) :
    v ∈ (c.edge h).target ↔ (v.1.val, v.2) ∈ c.chart.target := Iff.rfl

theorem edgeEq (h : Nonempty ↥c.edgeSourceSet) (w : BoundaryRegular A J)
    (hw : w ∈ (c.edge h).source) :
    (((c.edge h) w).1.val, ((c.edge h) w).2) = c.chart w.val := by
  classical
  change ((if hw' : w ∈ c.edgeSourceSet then (c.edgeHomeomorph ⟨w, hw'⟩).val
    else (c.edgeHomeomorph (Classical.choice h)).val).1.val,
    (if hw' : w ∈ c.edgeSourceSet then (c.edgeHomeomorph ⟨w, hw'⟩).val
    else (c.edgeHomeomorph (Classical.choice h)).val).2) = c.chart w.val
  have hw' : w ∈ c.edgeSourceSet := hw
  rw [dif_pos hw']
  exact c.edgeHomeomorph_eq ⟨w, hw⟩

def edgeAt (hz : z.val ∈ A.charts.bd J) :
    PartialHomeomorph (BoundaryRegular A J) (BoundaryRegular A I × E A.lab (J \ I)) :=
  c.edge ⟨⟨⟨z, hz⟩, c.atSource⟩⟩

theorem edgeAtSource (hz : z.val ∈ A.charts.bd J) (w : BoundaryRegular A J) :
    w ∈ (c.edgeAt hz).source ↔ w.val ∈ c.chart.source := Iff.rfl

theorem edgeAtTarget (hz : z.val ∈ A.charts.bd J) (v : BoundaryRegular A I × E A.lab (J \ I)) :
    v ∈ (c.edgeAt hz).target ↔ (v.1.val, v.2) ∈ c.chart.target := Iff.rfl

theorem edgeAtEq (hz : z.val ∈ A.charts.bd J) (w : BoundaryRegular A J)
    (hw : w ∈ (c.edgeAt hz).source) :
    (((c.edgeAt hz) w).1.val, ((c.edgeAt hz) w).2) = c.chart w.val :=
  c.edgeEq _ w hw

end NormalModel

/-- The local model is a statement to prove by shrinking a projection chart
and a free quotient slice. It is not an extra field imposed on the atlas. -/
def NormalModelExistence : Prop :=
  ∀ (I J : Finset ι), I ⊆ J → ∀ (y : A.Regular I) (z : A.Regular J),
    Foot A.transitions I J z.val y.val → Nonempty (NormalModel A I J y z)

end ImplicitAtlas.Full.GA

end

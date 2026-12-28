import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Defs
import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Basic
import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Sheaf

/-!
# The boundary germ of a point of a face stratum

The face atlas of a codimension one face is identified with the boundary of the atlas of the
upper stratum.  At an interior point of the face, the pinned boundary orientation reads the
value of `dν` as the boundary germ of the value of `ν`.
-/

noncomputable section

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA
open scoped Classical

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value

open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass

theorem germ_face (c : GeomContext) (t : FlowTriple c.P) (τ0 τ1 : c.F.X.Strata t)
    (hfi : CornerAtlas.FaceIncidence (D := c.F.toFlowCategoryDiagram) t τ0 τ1)
    (x : c.F.X.obj t) (hx : (c.F.toFlowCategoryDiagram.stratification t).level x ≤ τ0)
    (I' : Finset (cornerIndex c.F.toFlowCategoryDiagram c.Atl.index t τ1))
    (y0 : (c.Atl.atlas t τ0).atlas.Regular (I'.image (restrIdx c.Atl.index hfi.1)))
    (hy0 : y0.val ∉ (c.Atl.atlas t τ0).atlas.charts.bd (I'.image (restrIdx c.Atl.index hfi.1)))
    (foot0 : GA.Foot (c.Atl.atlas t τ0).atlas.transitions ∅ (I'.image (restrIdx c.Atl.index hfi.1))
      y0.val ((c.Atl.atlas t τ0).atlas.base ⟨x, hx⟩)) :
    ∃ (j : C((c.Atl.atlas t τ0).atlas.Regular (I'.image (restrIdx c.Atl.index hfi.1)),
        GA.BoundaryRegular (c.Atl.atlas t τ1).atlas I'))
      (_ : Function.Injective j)
      (_ : ∀ z, (j z).val.val =
        ((c.Atl.identification.restr t τ0 τ1 hfi.1 I').symm z.val).val)
      (foot1 : GA.Foot (c.Atl.atlas t τ1).atlas.transitions ∅ I' (j y0).val.val
        ((c.Atl.atlas t τ1).atlas.base ⟨x, hx.trans hfi.1⟩)),
      ∀ (φ : C(GA.E (c.Atl.atlas t τ1).atlas.lab I',
          GA.E (c.Atl.atlas t τ0).atlas.lab (I'.image (restrIdx c.Atl.index hfi.1))))
        (_ : ObsMatches (c.Atl.atlas t τ1).atlas.lab (c.Atl.atlas t τ0).atlas.lab
          (restrIdx c.Atl.index hfi.1) I' φ)
        (g : ↥((c.ω.O t τ1).fiber ⟨x, hx.trans hfi.1⟩))
        (w1 : ↥(GA.ObsLine (c.Atl.atlas t τ1).atlas.lab I' ℤ))
        (w0 : ↥(GA.ObsLine (c.Atl.atlas t τ0).atlas.lab
          (I'.image (restrIdx c.Atl.index hfi.1)) ℤ)),
        PushesTo φ 0 0 (n := GA.dimE (c.Atl.atlas t τ1).atlas.lab I')
          (m := GA.dimE (c.Atl.atlas t τ0).atlas.lab (I'.image (restrIdx c.Atl.index hfi.1)))
          w1 w0 →
        PushesTo j y0 (j y0)
          (intPart y0 hy0 (c.ω.isOrientation t τ0 _ ⟨x, hx⟩ y0 foot0
            (c.ω.boundaryIso t τ1 τ0 hfi x hx g) w0))
          (bdPart (j y0).val (j y0).property
            (c.ω.isOrientation t τ1 I' ⟨x, hx.trans hfi.1⟩ (j y0).val foot1 g w1)) := by
  let SA1 := (c.Atl.atlas t τ1)
  let SA0 := (c.Atl.atlas t τ0)
  let K := I'.image (restrIdx c.Atl.index hfi.1)
  let e := c.Atl.identification.restr t τ0 τ1 hfi.1 I'
  have hr := c.Atl.identification.restr_isRestriction t τ0 τ1 hfi.1
  have hlt : τ0 < τ1 := lt_of_le_of_ne hfi.1 (fun h => by
    have := hfi.2.2
    rw [h] at this
    omega)
  have hreg : ∀ z : SA0.atlas.Regular K, (e.symm z.val).val ∈ SA1.atlas.charts.reg I' := by
    intro z
    have h := (hr.2.2.2.2.2.1 I' (e.symm z.val)).2
      (show e (e.symm z.val) ∈ SA0.atlas.charts.reg K by
        rw [e.apply_symm_apply]; exact z.property)
    exact h
  have hbd : ∀ z : SA0.atlas.Regular K, (e.symm z.val).val ∈ SA1.atlas.charts.bd I' := by
    intro z
    rw [← SA1.chart_bd I']
    show SA1.chartLevel I' (e.symm z.val).val ∈ SA1.baseStrata.boundary
    rw [show SA1.baseStrata.boundary = {u | u.val < τ1} by
      simp only [SA1]
      rw [c.Atl.baseStrata_eq t τ1]
      rfl]
    exact lt_of_le_of_lt (show (SA1.chartLevel I' (e.symm z.val).val).val ≤ τ0 from
      (e.symm z.val).property) hlt
  let j : C(SA0.atlas.Regular K, GA.BoundaryRegular SA1.atlas I') :=
    ⟨fun z => ⟨⟨(e.symm z.val).val, hreg z⟩, hbd z⟩,
      Continuous.subtype_mk (Continuous.subtype_mk (continuous_subtype_val.comp
        (e.symm.continuous.comp continuous_subtype_val)) _) _⟩
  have jinj : Function.Injective j := by
    intro a b h
    have h1 : (e.symm a.val).val = (e.symm b.val).val :=
      congrArg (fun z : GA.BoundaryRegular SA1.atlas I' => z.val.val) h
    exact Subtype.ext (e.symm.injective (Subtype.ext h1))
  have hxc : (c.F.toFlowCategoryDiagram.stratification t).level x ≤ τ1 := hx.trans hfi.1
  have hclosed : SA1.baseStrata.level ⟨x, hxc⟩ ≤ ⟨τ0, hfi.1⟩ := by
    have h : SA1.baseStrata = (c.F.toFlowCategoryDiagram.stratification t).restrictClosed τ1 :=
      c.Atl.baseStrata_eq t τ1
    rw [h]
    exact hx
  let xc : ↥(VA.closedStratum SA1.baseStrata ⟨τ0, hfi.1⟩) := ⟨⟨x, hxc⟩, hclosed⟩
  have foot1 : GA.Foot SA1.atlas.transitions ∅ I' (j y0).val.val
      (SA1.atlas.base ⟨x, hxc⟩) := by
    have hrel : (⟨x, hx⟩ : CornerSpace c.F.toFlowCategoryDiagram t τ0).1 = xc.1.1 := rfl
    have hbase := hr.2.2.2.2.2.2.2.2.2.2 xc ⟨x, hx⟩ hrel
    have transport : ∀ (K1 : Finset (cornerIndex c.F.toFlowCategoryDiagram c.Atl.index t τ0))
        (_ : K1 = ∅) (a : SA0.atlas.charts.space K1) (b : SA0.atlas.charts.space ∅),
        HEq a b → GA.Foot SA0.atlas.transitions ∅ K y0.val b →
          GA.Foot SA0.atlas.transitions K1 K y0.val a := by
      intro K1 hK1 a b hab hf
      subst hK1
      rw [eq_of_heq hab]
      exact hf
    have f0 := transport (Finset.image (restrIdx c.Atl.index hfi.1) ∅) (Finset.image_empty _)
      _ _ hbase foot0
    have f1 : GA.Foot (SA1.closedStratumPre ⟨τ0, hfi.1⟩).transitions ∅ I' (e.symm y0.val)
        ((SA1.closedStratumPre ⟨τ0, hfi.1⟩).base xc) := by
      refine (hr.2.2.2.2.2.2.2.1 ∅ I' (e.symm y0.val) _).2 ?_
      erw [e.apply_symm_apply]
      exact f0
    obtain ⟨h, z, hz⟩ := f1
    exact ⟨h, z, congrArg Subtype.val hz⟩
  refine ⟨j, jinj, fun _ => rfl, foot1, fun φ hφ g w1 w0 hpush => ?_⟩
  have hj : ∀ y', (j y').val.val =
      ((c.ω.identification.restr t τ0 τ1 hfi.1 I').symm y'.val).val := by
    intro y'
    rw [c.ω.identification_eq]
    rfl
  have H := c.ω.pinned.boundary_value t τ1 τ0 hfi x hx I' y0 foot0 j jinj hj foot1 φ hφ
    g w1 w0 hpush
  set v1 := c.ω.isOrientation t τ0 _ ⟨x, hx⟩ y0 foot0
    (c.ω.boundaryIso t τ1 τ0 hfi x hx g) w0
  set v2 := c.ω.isOrientation t τ1 I' ⟨x, hxc⟩ (j y0).val foot1 g w1
  obtain ⟨Φ₁, hsec₁, -⟩ := ImplicitAtlas.Full.GA.Impl.ReliefStalk.stalkByRelief _ _ _
    SA0.atlas ℤ K
  obtain ⟨Φ₂, hsec₂, -⟩ := ImplicitAtlas.Full.GA.Impl.ReliefStalk.stalkByRelief _ _ _
    SA1.atlas ℤ I'
  obtain ⟨U₁, hy₁, a₁, ha₁⟩ := ImplicitAtlas.Full.GA.Impl.ReliefStalk.germ_surj
    (GA.regularOrientation SA0.atlas K ℤ) y0 ((Φ₁ y0).inv v1)
  obtain ⟨U₂, hy₂, a₂, ha₂⟩ := ImplicitAtlas.Full.GA.Impl.ReliefStalk.germ_surj
    (GA.regularOrientation SA1.atlas I' ℤ) (j y0).val ((Φ₂ (j y0).val).inv v2)
  have e₁ : (Φ₁ y0).hom (HA.openGerm (GA.regularOrientation SA0.atlas K ℤ) U₁ y0 hy₁ a₁) =
      v1 := by
    rw [ha₁]
    exact (Φ₁ y0).inv_hom_id_apply v1
  have e₂ : (Φ₂ (j y0).val).hom
      (HA.openGerm (GA.regularOrientation SA1.atlas I' ℤ) U₂ (j y0).val hy₂ a₂) = v2 := by
    rw [ha₂]
    exact (Φ₂ (j y0).val).inv_hom_id_apply v2
  obtain ⟨K₁, hK₁, hKU₁, c₁, hc₁⟩ := hsec₁ U₁ a₁ y0 hy₁
  obtain ⟨K₂, hK₂, hKU₂, c₂, hc₂⟩ := hsec₂ U₂ a₂ (j y0).val hy₂
  have r₁ : c₁.Represents y0 (interior_subset hK₁) v1 := by
    have h := hc₁ y0 (interior_subset hK₁)
    rwa [e₁] at h
  have r₂ : c₂.Represents (j y0).val (interior_subset hK₂) v2 := by
    have h := hc₂ (j y0).val (interior_subset hK₂)
    rwa [e₂] at h
  exact (H K₁ hK₁ c₁ r₁ K₂ hK₂ c₂ r₂).self_of_nhds (interior_subset hK₁)
    (interior_subset hK₂) hy0 v1 v2 r₁ r₂

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.P1Value

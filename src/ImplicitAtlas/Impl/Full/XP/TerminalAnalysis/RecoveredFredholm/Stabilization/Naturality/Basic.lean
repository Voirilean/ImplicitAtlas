import ImplicitAtlas.Specs.Full.EL.StabilizationCharts
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Core.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Chart.Basic

/-!
# Naturality of stabilization charts

Pardon, Appendix B.13 and (C.13.2), (C.13.21): functoriality of the stabilized determinant line
under isomorphisms of the four term exact sequence.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Naturality

open ImplicitAtlas.Full.EL DetFrame
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Core
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Chart

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 800000

theorem chartNaturality_spec {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : Type} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] (D : W →L[ℝ] Y) (L : F →ₗ[ℝ] Y) (h : fredholmCondition D)
    (hs : Function.Surjective (stabilizedValue D L))
    {V Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {G : Type} [AddCommGroup G] [Module ℝ G] [FiniteDimensional ℝ G]
    (D' : V →L[ℝ] Z) (M : G →ₗ[ℝ] Z) (h' : fredholmCondition D')
    (ht : Function.Surjective (stabilizedValue D' M)) : chartNaturality D L D' M h h' hs ht := by
  intro u v w z hu hw hz a k f c x
  letI : FiniteDimensional ℝ (operatorKernel D) := h.2.1
  letI : FiniteDimensional ℝ (operatorCokernel D) := h.2.2
  letI : FiniteDimensional ℝ (operatorKernel D') := h'.2.1
  letI : FiniteDimensional ℝ (operatorCokernel D') := h'.2.2
  letI := stabilized_finite D L h
  letI := stabilized_finite D' M h'
  have hmap : ∀ β ∈ LinearMap.range (stabilizationProjection D L),
      w β ∈ LinearMap.range (stabilizationProjection D' M) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨v y, (hw y).symm⟩
  let g : stabilizationImage D L →ₗ[ℝ] stabilizationImage D' M :=
    (w.toLinearMap.domRestrict _).codRestrict _ (fun β => hmap β.1 β.2)
  have hg : Function.Bijective g := by
    constructor
    · intro p q hpq
      exact Subtype.ext (w.injective (congrArg Subtype.val hpq))
    · rintro ⟨_, k', rfl⟩
      refine ⟨⟨stabilizationProjection D L (v.symm k'), _, rfl⟩, Subtype.ext ?_⟩
      change w (stabilizationProjection D L (v.symm k')) = stabilizationProjection D' M k'
      rw [hw, v.apply_symm_apply]
  let vB := LinearEquiv.ofBijective g hg
  have hvB : ∀ β : stabilizationImage D L, ((vB β : stabilizationImage D' M) : G) = w β :=
    fun β => rfl
  have hvB' : ∀ β' : stabilizationImage D' M,
      w ((vB.symm β' : stabilizationImage D L) : F) = β' := by
    intro β'
    rw [← hvB, vB.apply_symm_apply]
  let s := projectionLift D L
  let t := boundaryLift D L hs
  let s' : Lift (projectImage D' M) := ⟨v.toLinearMap ∘ₗ s.val ∘ₗ vB.symm.toLinearMap, by
    apply LinearMap.ext
    intro β'
    apply Subtype.ext
    change stabilizationProjection D' M (v (s.val (vB.symm β'))) = (β' : G)
    rw [← hw]
    have h1 : stabilizationProjection D L (s.val (vB.symm β')) =
        ((vB.symm β' : stabilizationImage D L) : F) :=
      congrArg Subtype.val (LinearMap.congr_fun s.property (vB.symm β'))
    rw [h1, hvB']⟩
  let t' : Lift (stabilizationBoundary D' M) := ⟨w.toLinearMap ∘ₗ t.val ∘ₗ z.symm.toLinearMap, by
    apply LinearMap.ext
    intro γ'
    change stabilizationBoundary D' M (w (t.val (z.symm γ'))) = γ'
    rw [← hz]
    have h1 : stabilizationBoundary D L (t.val (z.symm γ')) = z.symm γ' :=
      LinearMap.congr_fun t.property (z.symm γ')
    rw [h1, z.apply_symm_apply]⟩
  let b : Frame (stabilizationImage D L) := Module.finBasis ℝ _
  have hK : push (append b a (kernelSplit D L s)) v =
      append (push b vB) (push a u) (kernelSplit D' M s') :=
    push_append_compat (kernelSplit D L s) (kernelSplit D' M s') vB u v b a (fun p => by
      change v (s.val p.1 + stabilizationInclusion D L p.2) =
        v (s.val (vB.symm (vB p.1))) + stabilizationInclusion D' M (u p.2)
      rw [map_add, hu, vB.symm_apply_apply])
  have hF : push (append b c (auxiliarySplit D L t)) w =
      append (push b vB) (push c z) (auxiliarySplit D' M t') :=
    push_append_compat (auxiliarySplit D L t) (auxiliarySplit D' M t') vB z w b c (fun p => by
      change w (t.val p.2 + (p.1 : F)) =
        w (t.val (z.symm (z p.2))) + ((vB p.1 : stabilizationImage D' M) : G)
      rw [map_add, z.symm_apply_apply, hvB])
  have ht0 : coord (push a u) (push c z) (DetFrame.transport a c u z x) = coord a c x := by
    simp only [DetFrame.transport, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  have hR : ∀ y, coord (push k v) (push f w) (DetFrame.transport k f v w y) = coord k f y := by
    intro y
    simp only [DetFrame.transport, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rw [chartChoices_spec D' M h' ht (push a u) (push b vB) (push c z) s' t',
    chartChoices_spec D L h hs a b c s t]
  apply (coord (push k v) (push f w)).injective
  rw [hR,
    coord_frameChange (append (push b vB) (push a u) (kernelSplit D' M s')) (push k v)
      (append (push b vB) (push c z) (auxiliarySplit D' M t')) (push f w),
    adaptedChart_coordinate D' M h' (push a u) (push b vB) (push c z) s' t', ht0,
    coord_frameChange (append b a (kernelSplit D L s)) k
      (append b c (auxiliarySplit D L t)) f (adaptedChart D L h a b c s t x),
    adaptedChart_coordinate D L h a b c s t x, ← hK, ← hF, det_push, det_push]

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Naturality

import ImplicitAtlas.Specs.Full.EL.StabilizationCharts
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Core.Basic

/-!
# Stabilization charts: independence of choices, permutation sign, surjective case

Pardon, Appendix B.13 and (C.13.2)–(C.13.3), (C.13.21).
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Chart

open ImplicitAtlas.Full.EL DetFrame
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Core

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 800000

variable {W Y : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : Type} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] (D : W →L[ℝ] Y) (L : F →ₗ[ℝ] Y)

omit [FiniteDimensional ℝ F] in
theorem projectImage_kernelSplit (s : Lift (projectImage D L))
    (p : stabilizationImage D L × operatorKernel D) :
    projectImage D L (kernelSplit D L s p) = p.1 := by
  change projectImage D L (s.val p.1 + stabilizationInclusion D L p.2) = p.1
  rw [map_add]
  have h1 : projectImage D L (s.val p.1) = p.1 := LinearMap.congr_fun s.property p.1
  have h2 : projectImage D L (stabilizationInclusion D L p.2) = 0 := Subtype.ext rfl
  rw [h1, h2, add_zero]

omit [FiniteDimensional ℝ F] in
theorem kernelSplit_inr (s : Lift (projectImage D L)) (α : operatorKernel D) :
    kernelSplit D L s (0, α) = stabilizationInclusion D L α := by
  change s.val 0 + stabilizationInclusion D L α = stabilizationInclusion D L α
  rw [map_zero, zero_add]

omit [FiniteDimensional ℝ F] in
theorem boundary_auxiliarySplit (t : Lift (stabilizationBoundary D L))
    (p : stabilizationImage D L × operatorCokernel D) :
    stabilizationBoundary D L (auxiliarySplit D L t p) = p.2 := by
  change stabilizationBoundary D L (t.val p.2 + (p.1 : F)) = p.2
  have h1 : stabilizationBoundary D L (t.val p.2) = p.2 := LinearMap.congr_fun t.property p.2
  have h2 : (p.1 : F) ∈ LinearMap.ker (stabilizationBoundary D L) := by
    rw [← stabilization_exact_aux]
    exact p.1.2
  rw [map_add, h1, LinearMap.mem_ker.mp h2, add_zero]

omit [FiniteDimensional ℝ F] in
theorem auxiliarySplit_inl (t : Lift (stabilizationBoundary D L)) (β : stabilizationImage D L) :
    auxiliarySplit D L t (β, 0) = (β : F) := by
  change t.val 0 + (β : F) = (β : F)
  rw [map_zero, zero_add]

theorem adaptedChart_eq (h : fredholmCondition D)
    (a a' : Frame (operatorKernel D)) (b b' : Frame (stabilizationImage D L))
    (c c' : Frame (operatorCokernel D)) (s s' : Lift (projectImage D L))
    (t t' : Lift (stabilizationBoundary D L)) :
    adaptedChart D L h a b c s t = adaptedChart D L h a' b' c' s' t' := by
  letI : FiniteDimensional ℝ (operatorKernel D) := h.2.1
  letI : FiniteDimensional ℝ (operatorCokernel D) := h.2.2
  letI := stabilized_finite D L h
  apply LinearEquiv.ext
  intro x
  apply (coord (append b' a' (kernelSplit D L s'))
    (append b' c' (auxiliarySplit D L t'))).injective
  rw [adaptedChart_coordinate D L h a' b' c' s' t' x,
    coord_frameChange (append b a (kernelSplit D L s)) (append b' a' (kernelSplit D L s'))
      (append b c (auxiliarySplit D L t)) (append b' c' (auxiliarySplit D L t')),
    adaptedChart_coordinate D L h a b c s t x,
    coord_frameChange a a' c c' x]
  congr 1
  rw [det_append_block (projectImage D L) (kernelSplit D L s) (kernelSplit D L s')
      (projectImage_kernelSplit D L s) (projectImage_kernelSplit D L s')
      (fun η => by rw [kernelSplit_inr, kernelSplit_inr]) b b' a a',
    det_append_block_upper (stabilizationBoundary D L) (auxiliarySplit D L t')
      (auxiliarySplit D L t) (boundary_auxiliarySplit D L t') (boundary_auxiliarySplit D L t)
      (fun ξ => by rw [auxiliarySplit_inl, auxiliarySplit_inl]) b' b c' c]
  have hb := det_frame_swap b' b
  linear_combination (a'.det a * c.det c') * hb

theorem chartChoices_spec (h : fredholmCondition D)
    (hs : Function.Surjective (stabilizedValue D L)) : chartChoices D L h hs := by
  intro a b c s t
  letI : FiniteDimensional ℝ (operatorKernel D) := h.2.1
  letI : FiniteDimensional ℝ (operatorCokernel D) := h.2.2
  exact adaptedChart_eq D L h _ a _ b _ c _ s _ t

theorem chartPermutation_spec (h : fredholmCondition D)
    (hs : Function.Surjective (stabilizedValue D L)) : chartPermutation D L h hs := by
  letI : FiniteDimensional ℝ (operatorKernel D) := h.2.1
  letI : FiniteDimensional ℝ (operatorCokernel D) := h.2.2
  letI := stabilized_finite D L h
  unfold chartPermutation
  intro a b c s t x
  rw [chartChoices_spec D L h hs a b c s t,
    coord_frameChange (append b a (kernelSplit D L s))
      (append a b ((LinearEquiv.prodComm ℝ _ _).trans (kernelSplit D L s)))
      (append b c (auxiliarySplit D L t)) (append b c (auxiliarySplit D L t)),
    adaptedChart_coordinate D L h a b c s t x, Basis.det_self, mul_one,
    det_append_swap b a (kernelSplit D L s), smul_eq_mul]
  unfold kernelFirstSign
  rw [Nat.mul_comm]

theorem push_refl_frame {V : Type} [AddCommGroup V] [Module ℝ V] (x : Frame V) :
    push x (LinearEquiv.refl ℝ V) = x := by
  refine Basis.eq_of_apply_eq fun i => ?_
  simp [push]

theorem push_symm_push {V V' : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup V']
    [Module ℝ V'] (x : Frame V') (u : V ≃ₗ[ℝ] V') : push (push x u.symm) u = x := by
  refine Basis.eq_of_apply_eq fun i => ?_
  simp [push]

theorem chartOnto_spec (h : fredholmCondition D)
    (hs : Function.Surjective (stabilizedValue D L)) : chartOnto D L h hs := by
  letI : FiniteDimensional ℝ (operatorKernel D) := h.2.1
  letI : FiniteDimensional ℝ (operatorCokernel D) := h.2.2
  letI := stabilized_finite D L h
  unfold chartOnto
  intro hd
  have hp := stabilizationProjection_onto D L hd
  have hc : Module.finrank ℝ (operatorCokernel D) = 0 := by
    have h1 : LinearMap.range D.toLinearMap = ⊤ := LinearMap.range_eq_top.2 hd
    have : Subsingleton (operatorCokernel D) := ⟨fun x y => by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      rw [Submodule.Quotient.eq, h1]
      trivial⟩
    exact Module.finrank_zero_of_subsingleton
  refine ⟨hp, hc, fun a f c s x => ?_⟩
  have hr : LinearMap.range (stabilizationProjection D L) = ⊤ := LinearMap.range_eq_top.2 hp
  let v : stabilizationImage D L ≃ₗ[ℝ] F := LinearEquiv.ofTop _ hr
  let s' : Lift (projectImage D L) := ⟨s.val ∘ₗ v.toLinearMap, by
    apply LinearMap.ext
    intro β
    apply Subtype.ext
    exact LinearMap.congr_fun s.property (v β)⟩
  let b : Frame (stabilizationImage D L) := push f v.symm
  let t := boundaryLift D L hs
  have hK : append b a (kernelSplit D L s') = append f a
      (DetFrame.split (stabilizationInclusion D L) (stabilizationProjection D L)
        (stabilizationInclusion_injective D L) (stabilization_exact_kernel D L) s) := by
    have h1 := push_append_compat (kernelSplit D L s')
      (DetFrame.split (stabilizationInclusion D L) (stabilizationProjection D L)
        (stabilizationInclusion_injective D L) (stabilization_exact_kernel D L) s)
      v (LinearEquiv.refl ℝ _) (LinearEquiv.refl ℝ _) b a (fun p => rfl)
    rw [push_refl_frame, push_refl_frame] at h1
    rw [show push b v = f from push_symm_push f v] at h1
    exact h1
  have hF : append b c (auxiliarySplit D L t) = f := by
    refine Basis.eq_of_apply_eq fun i => ?_
    obtain ⟨k, rfl⟩ := (appendIndex (auxiliarySplit D L t)).surjective i
    cases k with
    | inl j =>
      rw [append_apply_inl, auxiliarySplit_inl]
      change v (b j) = _
      simp only [b, push, Basis.reindex_apply, Basis.map_apply, LinearEquiv.apply_symm_apply]
      exact congrArg f (Fin.ext (by simp [appendIndex]))
    | inr k => exact (Fin.cast hc k).elim0
  rw [← hK, chartChoices_spec D L h hs a b c s' t,
    coord_frameChange (append b a (kernelSplit D L s')) (append b a (kernelSplit D L s'))
      (append b c (auxiliarySplit D L t)) f,
    adaptedChart_coordinate D L h a b c s' t x, Basis.det_self, hF, Basis.det_self, one_mul,
    one_smul]

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Stabilization.Chart

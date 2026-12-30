import Mathlib

/-! Holomorphic coordinates for a submersion, with identity derivative.
The transverse part of the base is left unchanged. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Smoothing
variable {E T : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup T] [NormedSpace ℂ T] [FiniteDimensional ℂ T]

theorem straighten (f : E → T) (hf : ContDiffAt ℂ ω f 0) (hf0 : f 0 = 0)
    (hs : Function.Surjective (fderiv ℂ f 0)) :
    let L := fderiv ℂ f 0
    ∃ (R : T →L[ℂ] E) (H : PartialHomeomorph E E),
      (∀ t, L (R t) = t) ∧ 0 ∈ H.source ∧ 0 ∈ H.target ∧ H 0 = 0 ∧
      ContDiffAt ℂ ω H 0 ∧ ContDiffAt ℂ ω H.symm 0 ∧
      HasFDerivAt H (ContinuousLinearMap.id ℂ E) 0 ∧
      (∀ v, H v = v + R (f v - L v)) ∧ (∀ v, L (H v) = f v) := by
  intro L
  obtain ⟨r,hr⟩ := LinearMap.exists_rightInverse_of_surjective L.toLinearMap
    (LinearMap.range_eq_top.mpr hs)
  let R := r.toContinuousLinearMap
  have hR : ∀ t, L (R t) = t := fun t => DFunLike.congr_fun hr t
  let g := fun v => v + R (f v - L v)
  have hg : ContDiffAt ℂ ω g 0 :=
    contDiffAt_id.add (R.contDiff.contDiffAt.comp 0 (hf.sub L.contDiff.contDiffAt))
  have h0 : g 0 = 0 := by simp [g,hf0]
  have hd : HasFDerivAt g (ContinuousLinearEquiv.refl ℂ E).toContinuousLinearMap 0 := by
    have hL : HasFDerivAt f L 0 := (hf.differentiableAt le_top).hasFDerivAt
    refine ((hasFDerivAt_id (𝕜 := ℂ) (0 : E)).add
      (R.hasFDerivAt.comp 0 (hL.sub L.hasFDerivAt))).congr_fderiv ?_
    ext x
    simp
  let H := hg.toPartialHomeomorph g hd le_top
  have hx : 0 ∈ H.source := hg.mem_toPartialHomeomorph_source hd le_top
  have hy : 0 ∈ H.target := by
    have h : g 0 ∈ H.target := H.map_source hx
    rwa [h0] at h
  have hi : ContDiffAt ℂ ω H.symm (g 0) := hg.to_localInverse hd le_top
  rw [h0] at hi
  refine ⟨R,H,hR,hx,hy,h0,hg,hi,hd,fun _ => rfl,?_⟩
  intro v
  change L (v + R (f v - L v)) = _
  rw [map_add,hR,add_comm,sub_add_cancel]

/-- Adjust any approximate base map to have the prescribed smoothing
parameters, retaining its transverse coordinates and, when compatible,
its entire first jet. -/
theorem adjustment (f : E → T) (hf : ContDiffAt ℂ ω f 0) (hf0 : f 0 = 0)
    (hs : Function.Surjective (fderiv ℂ f 0)) :
    let L := fderiv ℂ f 0
    ∃ (R : T →L[ℂ] E) (a : E × T → E), (∀ t, L (R t) = t) ∧
      a 0 = 0 ∧ ContDiffAt ℂ ω a 0 ∧
      (∀ᶠ p in 𝓝 (0 : E × T), f (a p) = p.2 ∧
        a p - R (L (a p)) = p.1 - R (L p.1)) ∧
      ∀ v w, fderiv ℂ a 0 (v,w) = v + R (w - L v) := by
  intro L
  obtain ⟨R,H,hR,hx,hy,h0,hg,hi,hd,he,hl⟩ := straighten f hf hf0 hs
  let W : E × T →L[ℂ] E := ContinuousLinearMap.fst ℂ E T +
    R.comp (ContinuousLinearMap.snd ℂ E T - L.comp (ContinuousLinearMap.fst ℂ E T))
  let a := H.symm ∘ W
  have ha : a 0 = 0 := by
    change H.symm (W 0) = _
    rw [map_zero]
    exact (congrArg H.symm h0.symm).trans (H.left_inv hx)
  have ha' : ContDiffAt ℂ ω a 0 :=
    (show ContDiffAt ℂ ω H.symm (W 0) by rwa [map_zero]).comp 0 W.contDiff.contDiffAt
  have hmain : ∀ᶠ p in 𝓝 (0 : E × T), H (a p) = W p := by
    have ht : H.target ∈ 𝓝 (W 0) := by rw [map_zero]; exact H.open_target.mem_nhds hy
    filter_upwards [W.continuous.continuousAt ht] with p hp
    exact H.right_inv hp
  refine ⟨R,a,hR,ha,ha',hmain.mono ?_,?_⟩
  · intro p hp
    change H (a p) = p.1 + R (p.2 - L p.1) at hp
    have h : f (a p) = p.2 := by
      rw [← hl,hp,map_add,hR,add_comm,sub_add_cancel]
    refine ⟨h,?_⟩
    rw [he,h,map_sub,map_sub] at hp
    exact (show a p - R (L (a p)) = p.1 - R (L p.1) by
      linear_combination (norm := abel) hp)
  intro v w
  have hd' : HasFDerivAt H (ContinuousLinearMap.id ℂ E) (a 0) := by rwa [ha]
  have hcomp := (hd'.comp 0 (ha'.differentiableAt le_top).hasFDerivAt).congr_of_eventuallyEq
    (show (W : E × T → E) =ᶠ[𝓝 0] H ∘ a from hmain.mono (fun _ h => h.symm))
  exact DFunLike.congr_fun (hcomp.unique W.hasFDerivAt) (v,w)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Smoothing

import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.AnalyticFrame

/-! Centre a complex disc at the moving old section, on an open subset of base coordinates. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.AN.RiemannSphere
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Blowup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (U : Opens E) (f : E → ℂ) (hf : ContDiffOn ℂ ω f U)

def shear : PartialHomeomorph (E × ℂ) (E × ℂ) where
  toFun p := (p.1,p.2 - f p.1)
  invFun p := (p.1,p.2 + f p.1)
  source := Prod.fst ⁻¹' (U : Set E)
  target := Prod.fst ⁻¹' (U : Set E)
  map_source' _ h := h
  map_target' _ h := h
  left_inv' _ _ := Prod.ext rfl (sub_add_cancel _ _)
  right_inv' _ _ := Prod.ext rfl (add_sub_cancel_right _ _)
  open_source := U.isOpen.preimage continuous_fst
  open_target := U.isOpen.preimage continuous_fst
  continuousOn_toFun := (contDiff_fst.contDiffOn.prod (contDiff_snd.contDiffOn.sub
    (hf.comp contDiff_fst.contDiffOn (fun _ h => h)))).continuousOn
  continuousOn_invFun := (contDiff_fst.contDiffOn.prod (contDiff_snd.contDiffOn.add
    (hf.comp contDiff_fst.contDiffOn (fun _ h => h)))).continuousOn

theorem shear_hol : ContDiffOn ℂ ω (shear U f hf) (shear U f hf).source :=
  contDiff_fst.contDiffOn.prod (contDiff_snd.contDiffOn.sub
    (hf.comp contDiff_fst.contDiffOn (fun _ h => h)))

theorem shear_inv : ContDiffOn ℂ ω (shear U f hf).symm (shear U f hf).target :=
  contDiff_fst.contDiffOn.prod (contDiff_snd.contDiffOn.add
    (hf.comp contDiff_fst.contDiffOn (fun _ h => h)))

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Blowup

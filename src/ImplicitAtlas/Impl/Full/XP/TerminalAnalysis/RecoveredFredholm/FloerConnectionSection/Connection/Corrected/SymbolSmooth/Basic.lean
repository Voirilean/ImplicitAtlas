import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection.Corrected.JSmooth.Basic

/-!
Pardon, arXiv:1309.2370, C.13.2 (p. 193): joint smoothness of the corrected Christoffel symbols
`1/2 (A - J (dJ + A ∘ J))` in the axial parameter and the chart point. Here `A` is the
Levi-Civita symbol, `J` the coordinate almost complex structure and `dJ` its spatial derivative,
which is the joint derivative restricted to the second factor.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN Set Filter
open scoped Manifold ContDiff Topology

/-- The corrected connection has jointly smooth symbols in every chart. -/
theorem corrected_symbols_smooth :
    ∀ (F : FloerCylinderInput) (C : FloerConnectionData F), F.SmoothSymbols C.corrected := by
  intro F C a
  haveI : F.target.I.Boundaryless := ⟨F.target.boundaryless⟩
  have hVo : IsOpen ((Set.univ : Set ℝ) ×ˢ (F.localChart a).target) :=
    isOpen_univ.prod (isOpen_extChartAt_target a)
  have hJ : ContDiffOn ℝ ∞ (fun p : ℝ × F.target.E => F.complexAt p.1 a p.2)
      (Set.univ ×ˢ (F.localChart a).target) := corrected_complex_joint_smooth F a
  have hA : ContDiffOn ℝ ∞ (fun p : ℝ × F.target.E => C.lc p.1 a p.2)
      (Set.univ ×ˢ (F.localChart a).target) := C.smooth a
  have hdJ : ContDiffOn ℝ ∞ (fun p : ℝ × F.target.E => fderiv ℝ (F.complexAt p.1 a) p.2)
      (Set.univ ×ˢ (F.localChart a).target) := by
    have h1 := hJ.fderiv_of_isOpen hVo (m := ∞) (by exact_mod_cast le_top)
    have h2 := h1.clm_comp (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ F.target.E))
    refine h2.congr fun p hp => ?_
    have hd : DifferentiableAt ℝ (fun q : ℝ × F.target.E => F.complexAt q.1 a q.2) p :=
      (hJ.contDiffAt (hVo.mem_nhds hp)).differentiableAt (by exact_mod_cast le_top)
    have hin : HasFDerivAt (fun y : F.target.E => (p.1, y))
        (ContinuousLinearMap.inr ℝ ℝ F.target.E) p.2 := hasFDerivAt_prod_mk_right p.1 p.2
    exact (hd.hasFDerivAt.comp p.2 hin).fderiv
  haveI : FiniteDimensional ℝ F.target.E := F.target.σ.finite
  refine contDiffOn_clm_apply.2 fun v => contDiffOn_clm_apply.2 fun w => ?_
  have hlcv := (hA.clm_apply (contDiffOn_const (c := v)))
  have hJw := hJ.clm_apply (contDiffOn_const (c := w))
  have hinner := ((hdJ.clm_apply (contDiffOn_const (c := v))).clm_apply
    (contDiffOn_const (c := w))).add (hlcv.clm_apply hJw)
  exact ((hlcv.clm_apply (contDiffOn_const (c := w))).sub
    (hJ.clm_apply hinner)).const_smul (1 / 2 : ℝ)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection

end

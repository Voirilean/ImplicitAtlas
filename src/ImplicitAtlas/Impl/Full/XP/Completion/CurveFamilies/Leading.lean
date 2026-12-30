import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Residual

/-! The leading residual of a family of corrected coordinate maps,
in a smooth chart or either coordinate of a plumbing chart. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin
open BufferedCousin CousinLinear.SolveAux CousinNonlinear.Solver
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Higher
open Transport Principal
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)
variable {S : Type*} (P : Fin D.m → ℂ × ℂ → S) (φ : Fin D.m → S → ℂ)
    (a : ℂ → BaseModel g n) (U : Fin D.m → ℂ × ℂ → ℂ)

theorem leading {i j : Fin D.m} {z : ℂ} (hz : z ∈ D.Ov i j)
    (T : F.T → ℂ) (V : S → ℂ → ℂ) {d : ℕ} (hd : 0 < d)
    (hP : ∀ᶠ t in 𝓝 (0 : ℂ), P j (φ j (P i (z,t)),t) = P i (z,t))
    (hw : AnalyticAt ℂ (fun t => φ j (P i (z,t))) 0)
    (hw0 : φ j (P i (z,0)) = D.G i j z)
    (ha : AnalyticAt ℂ a 0) (ha0 : a 0 = 0)
    (hU : AnalyticAt ℂ (U i) (z,0)) (hU0 : U i (z,0) = z)
    (hU' : AnalyticAt ℂ (U j) (D.G i j z,0)) (hU0' : U j (D.G i j z,0) = D.G i j z)
    (ht : AnalyticAt ℂ (target D T j) (D.G i j z,0))
    (hr : good d (residual D P a U (D.φ j) (smoothRead D φ U j) i) z)
    (hR : ∀ᶠ y in 𝓝 (D.G i j z), good d (residual D P a U T V j) y)
    (he : deriv (core D T i) z = deriv (core D T j) (D.G i j z) * deriv (D.G i j) z)
    (hn : deriv (core D T j) (D.G i j z) ≠ 0) :
    term D P a U d T V i z = term D P a U d (D.φ j) (smoothRead D φ U j) i z +
      term D P a U d T V j (D.G i j z) / deriv (D.G i j) z := by
  let w := fun t : ℂ => φ j (P i (z,t))
  let u := fun t : ℂ => U j (w t,t)
  let r := fun t => residual D P a U (D.φ j) (smoothRead D φ U j) i (z,t)
  let s := fun t => residual D P a U T V i (z,t)
  have hw' : w 0 = D.G i j z := hw0
  have hu : AnalyticAt ℂ u 0 :=
    (show AnalyticAt ℂ (U j) (w 0,0) by rwa [hw']).comp (f := fun t => (w t,t))
      (hw.prod analyticAt_id)
  have hu0 : u 0 = D.G i j z := by unfold u;rw [hw',hU0']
  have hr' : AnalyticAt ℂ r 0 := hr.1.comp (analyticAt_const.prod analyticAt_id)
  have hr0 : r 0 = 0 := by
    rw [← cf_zero r]
    exact hr.2 0 hd
  have e := Principal.obstruction (s := s) (w := w) (r := r) (u := u) (a := a)
    (R := residual D P a U T V j) (n := d) ht (Eventually.of_forall (centre D T j))
    hu hr' ha hu0 hr0 ha0 hr.2 hR.self_of_nhds.1 (hR.mono fun _ h => h.2) hw hw'
    (compatibility D P φ a U hz T V hP ha ha0 hU hU0)
  have hn' := D.G_deriv_ne hz
  change -cf d s / deriv (core D T i) z = -cf d r / deriv (D.G i j) z +
    (-cf d (fun t => residual D P a U T V j (D.G i j z,t)) /
    deriv (core D T j) (D.G i j z)) / deriv (D.G i j) z
  rw [e,he]
  field_simp
  ring

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Higher

import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Oscillation
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.FirstCocycle

/-! Transformation law for the obstruction in every degree, for
smooth transitions and for either branch of a node. -/
noncomputable section
open Set Metric Filter
open scoped Topology
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Principal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {n : ℕ} {f : ℂ × E → ℂ} {g : ℂ → ℂ} {y : ℂ}
    {u r : ℂ → ℂ} {a : ℂ → E}

theorem vertical (hf : AnalyticAt ℂ f (y,0)) (hg : ∀ᶠ z in 𝓝 y, f (z,0) = g z)
    (hu : AnalyticAt ℂ u 0) (hr : AnalyticAt ℂ r 0) (ha : AnalyticAt ℂ a 0)
    (hu0 : u 0 = y) (hr0 : r 0 = 0) (ha0 : a 0 = 0) (hz : flat n r) :
    cf n (fun t => f (u t + r t,a t) - f (u t,a t)) = deriv g y * cf n r := by
  let L := ContinuousLinearMap.inl ℂ ℂ E
  let U := fun t => (u t + r t,a t)
  let V := fun t => (u t,a t)
  have hU : AnalyticAt ℂ U 0 := (hu.add hr).prod ha
  have hV : AnalyticAt ℂ V 0 := hu.prod ha
  have hU0 : U 0 = (y,0) := by simp [U,hu0,hr0,ha0]
  have hV0 : V 0 = (y,0) := by simp [V,hu0,ha0]
  have he : (fun t => U t - V t) = fun t => L (r t) := by
    funext t
    simp [U,V,L,Prod.mk_sub_mk]
  have hz' : flat n (fun t => U t - V t) := by
    intro k hk
    rw [he,cf_clm L hr,hz k hk,map_zero]
  have e := compose hf hU hV hU0 hV0 hz' n le_rfl
  rw [he,cf_clm L hr] at e
  refine e.trans ?_
  change fderiv ℂ f (y,0) (cf n r,0) = _
  rw [Transport.vertical hf.differentiableAt hg]
  simp [Transport.partialBase]

theorem obstruction {R : ℂ × ℂ → ℂ} {s w : ℂ → ℂ}
    (hf : AnalyticAt ℂ f (y,0)) (hg : ∀ᶠ z in 𝓝 y, f (z,0) = g z)
    (hu : AnalyticAt ℂ u 0) (hr : AnalyticAt ℂ r 0) (ha : AnalyticAt ℂ a 0)
    (hu0 : u 0 = y) (hr0 : r 0 = 0) (ha0 : a 0 = 0) (hz : flat n r)
    (hR : AnalyticAt ℂ R (y,0)) (hR0 : ∀ᶠ z in 𝓝 y, flat n (fun t => R (z,t)))
    (hw : AnalyticAt ℂ w 0) (hw0 : w 0 = y)
    (he : ∀ᶠ t in 𝓝 0, s t = f (u t + r t,a t) - f (u t,a t) + R (w t,t)) :
    cf n s = deriv g y * cf n r + cf n (fun t => R (y,t)) := by
  have h₁ : AnalyticAt ℂ (fun t => f (u t + r t,a t)) 0 := by
    have h : AnalyticAt ℂ f (u 0 + r 0,a 0) := by rwa [hu0,hr0,ha0,add_zero]
    exact h.comp (f := fun t => (u t + r t,a t)) ((hu.add hr).prod ha)
  have h₂ : AnalyticAt ℂ (fun t => f (u t,a t)) 0 := by
    have h : AnalyticAt ℂ f (u 0,a 0) := by rwa [hu0,ha0]
    exact h.comp (f := fun t => (u t,a t)) (hu.prod ha)
  have h₃ : AnalyticAt ℂ (fun t => R (w t,t)) 0 :=
    (show AnalyticAt ℂ R (w 0,0) by rwa [hw0]).comp (f := fun t => (w t,t)) (hw.prod analyticAt_id)
  have h₄ : AnalyticAt ℂ (fun t => f (u t + r t,a t) - f (u t,a t)) 0 := h₁.sub h₂
  rw [cf_congr (g := fun t => f (u t + r t,a t) - f (u t,a t) + R (w t,t)) he n,
    cf_add h₄ h₃,vertical hf hg hu hr ha hu0 hr0 ha0 hz,motion hR hR0 hw hw0 n le_rfl]

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Principal

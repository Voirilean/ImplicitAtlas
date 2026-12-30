import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Principal

/-! An auxiliary perturbation parameter turns the degree-d correction
into a first derivative calculation on the central fibre. -/
noncomputable section
open Set Metric Filter
open scoped Topology
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Principal
variable {d : ℕ} {f : ℂ × ℂ → ℂ} {v : ℂ}

theorem power (hd : 0 < d) (hf : AnalyticAt ℂ f (0,0))
    (hv : HasDerivAt (fun s => f (0,s)) v 0) :
    ∀ k ≤ d, cf k (fun t => f (t,t^d)) =
      cf k (fun t => f (t,0)) + if k = d then v else 0 := by
  let u := fun t : ℂ => (t,t^d)
  let w := fun t : ℂ => (t,(0 : ℂ))
  let b := ((0 : ℂ),(1 : ℂ))
  have hu : AnalyticAt ℂ u 0 := analyticAt_id.prod (analyticAt_id.pow d)
  have hw : AnalyticAt ℂ w 0 := analyticAt_id.prod analyticAt_const
  have hu0 : u 0 = (0,0) := by simp [u,zero_pow hd.ne']
  have hw0 : w 0 = (0,0) := rfl
  have he (k : ℕ) : cf k (fun t => u t - w t) = if k = d then b else 0 := by
    have e : (fun t => u t - w t) = (fun t : ℂ => t^d • b) := by
      funext t
      simp [u,w,b,Prod.mk_sub_mk]
    rw [e,cf_pow_smul]
  have hz : flat d (fun t => u t - w t) := fun k hk => by rw [he,if_neg hk.ne]
  have h₁ : AnalyticAt ℂ (fun t => f (u t)) 0 :=
    (show AnalyticAt ℂ f (u 0) by rwa [hu0]).comp (f := u) hu
  have h₂ : AnalyticAt ℂ (fun t => f (w t)) 0 := hf.comp (f := w) hw
  have h₃ : HasDerivAt (fun s : ℂ => ((0 : ℂ),s)) b 0 :=
    (hasDerivAt_const (0 : ℂ) (0 : ℂ)).prod (hasDerivAt_id _)
  have h₄ : fderiv ℂ f (0,0) b = v :=
    (hf.differentiableAt.hasFDerivAt.comp_hasDerivAt _ h₃).unique hv
  intro k hk
  have h := compose hf hu hw hu0 hw0 hz k hk
  rw [cf_sub h₁ h₂,he] at h
  rw [add_comm]
  apply sub_eq_iff_eq_add.mp
  split_ifs at h ⊢
  · exact h.trans h₄
  · exact h.trans (map_zero _)

theorem cancel (hd : 0 < d) (hf : AnalyticAt ℂ f (0,0))
    (hz : flat d (fun t => f (t,0)))
    (hv : HasDerivAt (fun s => f (0,s)) (-cf d (fun t => f (t,0))) 0) :
    flat (d+1) (fun t => f (t,t^d)) := by
  intro k hk
  rw [power hd hf hv k (Nat.le_of_lt_succ hk)]
  split_ifs with e
  · subst k
    exact add_neg_cancel _
  rw [hz k (lt_of_le_of_ne (Nat.le_of_lt_succ hk) e),add_zero]

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Principal

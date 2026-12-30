import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Principal

/-! Holomorphic dependence on auxiliary variables for coefficients of
analytic germs, with the radius of convergence allowed to vary. -/
noncomputable section
open Set Metric Filter
open scoped Topology Nat
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.Cousin
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Principal

theorem coefficient_hol {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {F : E × ℂ → ℂ} {x : E} (hf : AnalyticAt ℂ F (x,0)) (n : ℕ) :
    AnalyticAt ℂ (fun z => cf n (fun t => F (z,t))) x := by
  obtain ⟨s,hs,ho,hx⟩ := _root_.mem_nhds_iff.mp hf.eventually_analyticAt
  have key : ∀ k, ∃ G : E × ℂ → ℂ, AnalyticOnNhd ℂ G s ∧
      ∀ z t, (z,t) ∈ s → iteratedDeriv k (fun u => F (z,u)) t = G (z,t) := by
    intro k
    induction k with
    | zero => exact ⟨F,fun _ hp => hs hp,fun _ _ _ => by simp⟩
    | succ k ih =>
      obtain ⟨G,hG,he⟩ := ih
      refine ⟨fun p => fderiv ℂ G p (0,1),?_,?_⟩
      · intro p hp
        refine analyticAt_of_differentiableOn ho ?_ hp
        exact fun q hq => ((hG.fderiv q hq).differentiableAt.clm_apply
          (differentiableAt_const _)).differentiableWithinAt
      intro z t ht
      have hh : HasDerivAt (fun u : ℂ => (z,u)) ((0 : E),(1 : ℂ)) t :=
        (hasDerivAt_const t z).prod (hasDerivAt_id t)
      have hev : iteratedDeriv k (fun u => F (z,u)) =ᶠ[𝓝 t] fun u => G (z,u) := by
        filter_upwards [hh.continuousAt.eventually (ho.mem_nhds ht)] with u hu using he z u hu
      rw [iteratedDeriv_succ,hev.deriv_eq]
      exact ((hG _ ht).differentiableAt.hasFDerivAt.comp_hasDerivAt t hh).deriv
  obtain ⟨G,hG,he⟩ := key n
  have ha : AnalyticAt ℂ (fun z : E => (z,(0 : ℂ))) x := analyticAt_id.prod analyticAt_const
  have hg : AnalyticAt ℂ (fun z => G (z,0)) x := (hG _ hx).comp (f := fun z => (z,0)) ha
  have h : AnalyticAt ℂ (fun z => ((n ! : ℂ))⁻¹ * G (z,0)) x := analyticAt_const.mul hg
  apply h.congr
  filter_upwards [ha.continuousAt.eventually (ho.mem_nhds hx)] with z hz
  simp only [cf,he z 0 hz,smul_eq_mul]

def negative (n : ℕ) (f : ℂ × ℂ → ℂ) (g : ℂ → ℂ) (z : ℂ) :=
  -cf n (fun t => f (z,t)) / deriv g z

theorem negative_hol {U : Set ℂ} {f : ℂ × ℂ → ℂ} {g : ℂ → ℂ} (n : ℕ)
    (hf : ∀ z ∈ U, AnalyticAt ℂ f (z,0)) (hg : ∀ z ∈ U, AnalyticAt ℂ g z)
    (hn : ∀ z ∈ U, deriv g z ≠ 0) :
    DifferentiableOn ℂ (negative n f g) U := by
  intro z hz
  obtain ⟨V,hV,ho,hzV⟩ := _root_.mem_nhds_iff.mp (hg z hz).eventually_analyticAt
  have hd := AnalyticOnNhd.deriv (s := V) (fun x hx => hV hx) z hzV
  exact (((coefficient_hol (hf z hz) n).differentiableAt.neg).div
    hd.differentiableAt (hn z hz)).differentiableWithinAt

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Principal

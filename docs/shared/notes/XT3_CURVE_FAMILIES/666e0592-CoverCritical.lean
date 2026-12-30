import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverLaurent

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Full.DM.Impl.Deformation.SchifferPoints
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ,ℂ) ω M] [CompactSpace M] [ConnectedSpace M]

open RiemannRoch
variable {p : M} {f : M → ℂ} {d : ℕ}

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
theorem Pole.df_pole (hf : Pole f p d) :
    ∃ v : ℂ → ℂ, AnalyticAt ℂ v (chartAt ℂ p p) ∧ v (chartAt ℂ p p) ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
        coeff 1 (df f) p z = (z-chartAt ℂ p p)^(-((d+1:ℕ):ℤ)) * v z := by
  obtain ⟨u,hu,hu0,he⟩ := hf.2.1
  refine ⟨fun z => (z - chartAt ℂ p p) * deriv u z - d * u z,
    ((analyticAt_id.sub analyticAt_const).mul (analytic_derivative hu)).sub (analyticAt_const.mul hu),?_,?_⟩
  · have h0 : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hf.1.ne'
    simpa only [sub_self,zero_mul,zero_sub,ne_eq,neg_eq_zero] using mul_ne_zero h0 hu0
  filter_upwards [target_punct p,eventually_symm_ne p,
    differentiate (f := localFunc f p) hf.1 hu he] with z hz hz' h
  rw [hf.coeff_df hz hz'.1]
  exact h

theorem Pole.critical (hf : Pole f p d) (g : ℕ)
    (hg : Module.finrank ℂ (diffSpace M 1 0) = g) :
    ∃ S : Finset M, (∀ x, x ∈ S ↔ x ≠ p ∧ df f x = 0) ∧ S.card ≤ 2*g+d-1 := by
  classical
  obtain ⟨v,hv,hv0,he⟩ := hf.df_pole
  have hm : Mer 1 (Finsupp.single p ((d+1:ℕ):ℤ)) (df f) := by
    intro x
    by_cases hx : x = p
    · subst x
      exact ⟨v,hv,by simpa only [Finsupp.single_eq_same] using he⟩
    refine ⟨_,hf.df_regular x hx,?_⟩
    simp [Finsupp.single_apply,hx,Ne.symm hx]
  obtain ⟨K,hK⟩ := mer_div (k := 1) hm (p := p) (coeff_ne_of_div hv hv0 he)
  have hp := order_bound (k := 1) hK hm p
  rw [Finsupp.single_eq_same] at hp
  have hr := fun x (hx : x ≠ p) => order_regular (k := 1) hK x (hf.df_regular x hx)
  obtain ⟨S,hs,hc,_⟩ := count_divisor K p (fun x hx => (hr x hx).1)
  have hdeg := degree_one_form hK
  refine ⟨S,fun x => ?_,by omega⟩
  rw [hs]
  exact and_congr_right fun hx => (hr x hx).2

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

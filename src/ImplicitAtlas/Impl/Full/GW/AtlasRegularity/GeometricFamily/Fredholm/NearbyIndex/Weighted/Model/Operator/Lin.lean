import ImplicitAtlas.Specs.Full.GW.AtlasFredholmWeightedOperatorParts

/-! The linearisation identity on the frozen subspace: the marked points do not move along the ray
`s • ξ`, so the derivative in `EquationAt` is the derivative of the residual at fixed marks. -/

noncomputable section
open scoped Manifold ContDiff
open Set Topology Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model.OperatorParts

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Lin

variable {I : Context} {g : G I}

theorem locResidual_congr (p : g.D.P) {e e' : g.D.S.E} {a b : Fin I.r → g.D.C p}
    {ha : ∀ i, (a i).val ∈ g.D.reg} {hb : ∀ i, (b i).val ∈ g.D.reg}
    {f f' : g.D.Riem p → I.V} (he : e = e') (hab : a = b) (hf : f = f')
    (z : g.D.Riem p) (v : ℂ) :
    locResidual p e a ha f z v = locResidual p e' b hb f' z v := by
  subst he hab hf
  rfl

theorem lin_of (w : W g) {p : g.D.P} (heq : w.EquationAt p) {r : ℝ}
    (hr : 0 < r) (hemb : ∀ ξ : (w.f p).X, ‖ξ‖ ≤ r → ξ ∈ w.dom p) : Lin w p := by
  have h0 : (0 : (w.f p).X) ∈ w.dom p := hemb 0 (by simpa using hr.le)
  obtain ⟨hx0, hpts0, _⟩ := heq.1 0 h0
  refine ⟨hx0, fun i => (hpts0 i).1, fun ξ hξ z hz v => ?_⟩
  have hsmall : ∀ᶠ s : ℝ in 𝓝 0, s • ξ ∈ w.dom p := by
    have ht : Tendsto (fun s : ℝ => ‖s • ξ‖) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ => ‖s • ξ‖) := by fun_prop
      simpa using hc.tendsto 0
    filter_upwards [ht.eventually (gt_mem_nhds hr)] with s hs
    exact hemb _ hs.le
  refine (heq.2.2.2 ξ z hz v).congr_of_eventuallyEq ?_
  filter_upwards [hsmall] with s hs
  obtain ⟨hxs, hptss, hres⟩ := heq.1 (s • ξ) hs
  have hmarks : w.pts p (s • ξ) = w.pts p 0 := by
    funext i
    refine (hs.2.2.2 i).unique ⟨(hptss i).1, (hptss i).2.1⟩ ⟨(hpts0 i).1, ?_⟩
    have hv : w.fld p (s • ξ) (w.pts p 0 i) = w.fld p 0 (w.pts p 0 i) := by
      rw [map_smul, map_zero, Pi.smul_apply, hξ.2 i, smul_zero, Pi.zero_apply]
    have h := (hpts0 i).2.1
    change g.tube.exp (g.u p (w.pts p 0 i)) (w.fld p (s • ξ) (w.pts p 0 i)) ∈ _
    rw [hv]
    exact h
  have hpar : g.D.S.center.param + w.coeff p (s • ξ) = g.D.S.center.param := by
    rw [map_smul, hξ.1, smul_zero, add_zero]
  have hfld : (fun l => w.fld p (s • ξ) ((g.D.norm p).ν l)) =
      s • fun l => w.fld p ξ ((g.D.norm p).ν l) := by
    funext l
    rw [map_smul]
    rfl
  have hres' : w.form p ((w.f p).F (s • ξ)) z v =
      locResidual p (g.D.S.center.param + w.coeff p (s • ξ)) (w.pts p (s • ξ)) hxs
        (fun l => w.fld p (s • ξ) ((g.D.norm p).ν l)) z v := hres z hz v
  show locResidual p g.D.S.center.param (w.pts p 0) hx0
      (s • fun l => w.fld p ξ ((g.D.norm p).ν l)) z v = w.form p ((w.f p).F (s • ξ)) z v
  rw [hres']
  exact locResidual_congr p hpar.symm hmarks.symm hfld.symm z v

theorem linStatement : LinStatement := by
  intro I _ g w _ hw
  obtain ⟨_, _, _, _, hemb, hev⟩ := hw
  obtain ⟨C, r, _, hr, hemb'⟩ := hemb
  filter_upwards [hev, hemb'] with p hp1 hp2 _
  exact lin_of w hp1.2.1 hr fun ξ => (hp2 ξ).1

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Operator.Lin

import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.Readings

/-! Product coordinates on the pullback of a smooth fibre disc. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.SmoothOrient
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.HighOrder.Lift
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts

variable {g k m : ℕ} (P : CurvePatch g k)

set_option maxHeartbeats 900000 in
theorem pullback_disc (hP : CurvePatchHolomorphic P) (b : Par m → P.B) (x : Par m)
    (hb : ContMDiffAt 𝓘(ℝ, Par m) 𝓘(ℝ, BaseModel g k) 1 b x)
    (hn : (P.obj (b x)).val.curve.nodes = ∅) (p : P.T) (hp : P.F.proj p = b x) :
    ∃ (u : Par m × ℂ → P.T) (w : P.T → ℂ),
      u (x,0) = p ∧ w p = 0 ∧
      ContMDiffAt 𝓘(ℝ, Par m × ℂ) 𝓘(ℝ, TotalModel g k) 1 u (x,0) ∧
      ContMDiffAt 𝓘(ℝ, TotalModel g k) 𝓘(ℝ, ℂ) 1 w p ∧
      (∀ᶠ q in 𝓝 (x,(0 : ℂ)), P.F.proj (u q) = b q.1 ∧ w (u q) = q.2) ∧
      ∀ᶠ t in 𝓝 p, ∀ v, P.F.proj t = b v → u (v,w t) = t := by
  letI := P.geom.base
  let F := P.toData hP
  have hs : p ∈ Sm F := by
    let y := (P.realise (b x)).symm ⟨p,hp⟩
    have h := (mem_smoothLocus_iff_not_mem_nodes F (b x) y).mpr
      (show y ∉ (P.obj (b x)).val.curve.nodes by simp [hn])
    have he : (F.realise (b x) y).val = p := congrArg Subtype.val ((P.realise (b x)).apply_symm_apply _)
    rw [he] at h
    exact h
  obtain ⟨φ,hpφ,hφ0,hφ,hψ,hover⟩ := exists_disc F (b x) hp hs
  let a := chartAt (BaseModel g k) (b x)
  let q : Par m × ℂ → BaseModel g k × ℂ := fun t => (a (b t.1),t.2)
  have he : φ p = q (x,0) := hφ0
  have ht : q (x,0) ∈ φ.target := he ▸ φ.map_source hpφ
  have ha : ContMDiffAt 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, BaseModel g k) ∞ a (b x) :=
    (contMDiffOn_chart (x := b x)).contMDiffAt (a.open_source.mem_nhds (mem_chart_source _ _))
  have hbq : ContMDiffAt 𝓘(ℝ, Par m × ℂ) 𝓘(ℝ, BaseModel g k) 1
      (fun t : Par m × ℂ => b t.1) (x,0) := hb.comp _ contDiffAt_fst.contMDiffAt
  have hq : ContMDiffAt 𝓘(ℝ, Par m × ℂ) 𝓘(ℝ, BaseModel g k × ℂ) 1 q (x,0) :=
    ((ha.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).comp (x,0) hbq).prod_mk_space
      contDiffAt_snd.contMDiffAt
  have hφ' := (contMDiffOn_real_of_complex hφ).contMDiffAt (φ.open_source.mem_nhds hpφ)
  have hψ' := (contMDiffOn_real_of_complex hψ).contMDiffAt (φ.open_target.mem_nhds ht)
  refine ⟨φ.symm ∘ q,fun t => (φ t).2,
    (congrArg φ.symm he.symm).trans (φ.left_inv hpφ),congrArg Prod.snd he,
    (hψ'.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).comp _ hq,
    contDiffAt_snd.contMDiffAt.comp p (hφ'.of_le (by simp)),?_,?_⟩
  · filter_upwards [hbq.continuousAt.eventually (a.open_source.eventually_mem (mem_chart_source _ _)),
      hq.continuousAt.eventually (φ.open_target.eventually_mem ht)] with t ha' h
    exact ⟨disc_proj F hover ha' h,congrArg Prod.snd (φ.right_inv h)⟩
  · filter_upwards [φ.open_source.mem_nhds hpφ] with t h
    intro v hv
    have hfst : (φ t).1 = a (b v) := ((hover t h).2).trans (congrArg a hv)
    exact (congrArg φ.symm (show q (v,(φ t).2) = φ t from Prod.ext hfst.symm rfl)).trans
      (φ.left_inv h)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts

import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core.Expression
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core.Analytic

/-! The compact disk pieces of the pregluing error (Pardon Lemma B.6.1). -/
noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyResidual
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
open AN EL Set Filter Topology
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Disk
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

local instance modTop (I : Context) : TopologicalSpace I.Mod := I.τ I.B
local instance zTop (I : Context) : TopologicalSpace I.Z :=
  paramTopology (FinFam I.data (I.B \ I.A))
variable {I : Context} {g : G I} {w : W g} {σ : Sites w}

theorem core_bound (hg : g.Good) (hw : w.Good) (hi : Indexed σ) (i : Fin g.c.m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ a : ℝ,
      CompactSq (g.D.k-1) (g.coreForm p (w.form p ((w.f p).F 0)) i) a → a ≤ C * ‖p‖ ^ 2 := by
  obtain ⟨m,hm⟩ := moving hg hw hi (0 : w.K)
  choose R hR using fun l => disk_expression I g w σ hg hw hi (0 : w.K) i m hm l
  have hΩ : ∀ᶠ p in 𝓝 (0 : g.D.P), p ∈ g.D.Ω := omega_nhds hg
  obtain ⟨U,hU,hUo,h0U⟩ := eventually_nhds_iff.mp
    ((eventually_all.mpr hR).and (hΩ.and (line_domains hw)))
  let F := fun p : g.D.P => g.coreForm p (w.form p ((w.f p).F 0)) i
  have heq : ∀ p ∈ U, ∀ z ∈ disk 2, ∀ l, F p z l = R l ((p,z),0) := by
    intro p hp z hz l
    have hr : w.ResidueAt p ((0:ℝ) • w.pre p 0) ((w.f p).F 0) := by
      have h := ((hU p hp).2.2 (w.pre p 0)).self_of_nhds.2
      rw [zero_smul] at h ⊢
      exact h
    exact ((((hU p hp).1 l z hz).2.self_of_nhds) ((w.f p).F 0) hr).symm
  have hsm (l) : ContDiffOn ℝ ∞ (fun a : g.D.P × PlaneCoord => F a.1 a.2 l) (U ×ˢ disk 2) := by
    intro a ha
    have ho : IsOpen (U ×ˢ disk 2) := hUo.prod Metric.isOpen_ball
    have hR' := ((hU a.1 ha.1).1 l a.2 ha.2).1
    have hc : ContDiffAt ℝ ∞ (fun b : g.D.P × PlaneCoord => R l (b,(0:ℝ))) a :=
      ContDiffAt.comp a (f := fun b : g.D.P × PlaneCoord => (b,(0:ℝ))) hR'
        (contDiffAt_id.prod contDiffAt_const)
    refine (hc.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [ho.mem_nhds ha] with b hb
    exact heq b.1 hb.1 b.2 hb.2 l
  have hzero : F 0 = 0 := by
    funext z l
    simp only [F, G.coreForm, hw.2.1, map_zero, Pi.zero_apply]
  exact compact_estimate hUo h0U (f := F) hsm hzero (g.D.k-1)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Disk

import Mathlib
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin.Lift
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomRigid.Kill.Basic
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomRigid.Kill.Basic

theorem homogeneous_unique {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)
    (hg : stableRange g n) (hKS : KSInjective F b) (x : Sol D) (hadm : D.Adm x) (hh : D.Hom x) :
    D.ZeroSol x := by
  obtain ⟨⟨ξ,hξc,hproj,hprod,hn,hm,hnorm⟩,hv⟩ := global_lift_facts D x hadm hh
  have hv0 : x.v = 0 := hv hKS
  have hzNorm : ∀ z : (F.geom.norm b).surface.carrier, ξ ((F.geom.norm b).ν z).val = 0 := by
    apply vertical_field_zero_nodal g n hg F b (fun z => ξ ((F.geom.norm b).ν z).val) hnorm
    · intro z z' hz
      exact congrArg ξ (congrArg Subtype.val hz)
    · intro z
      exact (hproj _ ((F.geom.norm b).ν z).2).trans hv0
    · intro k z hz
      rw [hz, hm k, hv0, map_zero]
  have hzero (y : F.T) (hy : F.F.proj y = b) : ξ y = 0 := by
    obtain ⟨z,hz⟩ := (F.geom.norm b).onto ⟨y,hy⟩
    have h := hzNorm z
    rwa [congrArg Subtype.val hz] at h
  refine ⟨hv0, ?_, ?_⟩
  · intro i z hz
    have hz1 := D.ball_sub hz
    have hψ := D.psi_mem i hz1
    have hlift : D.liftAt x i z = 0 := (D.liftAt_raw x i hz).trans ((hprod i z hz).symm.trans (hzero _ hψ.2.1))
    have hmD : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.φ i) (D.ψ i z b) :=
      ((D.hW i).2.2.1.contMDiffAt ((D.hW i).1.mem_nhds hψ.1)).mdifferentiableAt le_top
    have hevent : (fun p : ℂ × BaseModel g n => D.φ i (D.Ψ i p)) =ᶠ[𝓝 (z,D.s0)] Prod.fst := by
      filter_upwards [D.isOpen_good.mem_nhds (D.mem_good hz1)] with p hp
      exact ((D.hW i).2.2.2.2.1 p.1 hp.1 _ hp.2.2).2.2
    have heq := D.fderiv_comp_eq i hz1 hmD (-(x.w i z),x.v)
    rw [hevent.fderiv_eq, fderiv_fst] at heq
    change -(x.w i z) = (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) (D.φ i) (D.ψ i z b)) (D.liftAt x i z) at heq
    rw [hlift,map_zero] at heq
    exact neg_eq_zero.mp heq
  · intro j ζ hζ
    have hr := mem_ball_zero_iff.1 hζ
    have h0 : ‖(0 : ℂ)‖ < D.δr := by simpa using D.hδr
    constructor
    · obtain ⟨hy,hb,hX,hY⟩ := D.work_inverse j b D.hbVn ζ 0 hr h0 (by rw [mul_zero,D.hτb])
      have he := (hn j _ hy hb).2.1
      rw [hzero _ hb, map_zero,hX] at he
      exact neg_eq_zero.mp he.symm
    · obtain ⟨hy,hb,hX,hY⟩ := D.work_inverse j b D.hbVn 0 ζ h0 hr (by rw [zero_mul,D.hτb])
      have he := (hn j _ hy hb).2.2
      rw [hzero _ hb,map_zero,hY] at he
      exact neg_eq_zero.mp he.symm
end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin

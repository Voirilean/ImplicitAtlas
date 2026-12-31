import ImplicitAtlas.Specs.Full.GW.AtlasFamilyLinearNeck
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.NeckGeom

/-!
# Smoothness of Central Map and Kernel Field on Nodal Branches (`NodeBranchSmooth`)

Proves `ImplicitAtlas.Full.GW.AtlasFamilyLinearNeck.NodeBranchSmooth`:
at `p = 0`, for every kernel element `x : w.K` and node `j : Fin g.D.N`, both the
tubular-log pullback of `g.u 0` and the parallel-transported kernel vector field
`w.fld 0 x.val` are `C^∞` on the unit disk `Metric.ball (0 : ℂ) 1` of each nodal branch.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyResidual
open ImplicitAtlas.Full.GW.AtlasFamilyLinearNeck
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.NeckGeom
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.Smooth.Basic

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

local instance modTop (I : Context) : TopologicalSpace I.Mod := I.τ I.B
local instance zTop (I : Context) : TopologicalSpace I.Z :=
  paramTopology (FinFam I.data (I.B \ I.A))

private lemma inc_eq (b : Bool) (z : ℂ) :
    AtlasFamilyLinearNeck.inc b z = Preglue.Basic.inc b z := by
  cases b <;> rfl

/-- Local smooth section of the normalization `(g.D.norm 0).ν` along branch `b` of node `j`
around any point `t ∈ Metric.ball (0 : ℂ) 1`. -/
private lemma branch_local_lift {I : Context} {g : G I} (hg : g.Good)
    (j : Fin g.D.N) (b : Bool) {t : ℂ} (ht : ‖t‖ < 1) :
    ∃ k : ℂ → g.D.Riem 0,
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ k t ∧
      (g.D.norm 0).ν (k t) = g.c.pair 0 j (Preglue.Basic.inc b t) ∧
      ∀ᶠ s in 𝓝 t, (g.D.norm 0).ν (k s) = g.c.pair 0 j (Preglue.Basic.inc b s) := by
  have h0 := mem_of_mem_nhds (omega_nhds hg)
  have ht2 : ‖t‖ < 2 := lt_trans ht one_lt_two
  have h01 : (0 : g.D.P).1 j = 0 := rfl
  haveI : T2Space g.D.S.P.T := g.D.S.P.geom.total_hausdorff
  let N0 := g.D.norm 0
  have hN := hg.2.2.1.2 0 h0
  have hQ : IsOpen (g.c.pair 0 j '' ann 0 2) := (hN.2.2 j).2.1
  have hgP : ∀ w ∈ ann 0 2, g.c.xy j (g.c.pair 0 j w).val = w := (hN.2.2 j).2.2.1
  have hg' : ContinuousOn (fun q : g.D.C 0 => g.c.xy j q.val) (g.c.pair 0 j '' ann 0 2) :=
    (hg.2.2.1.1 j).1.continuousOn.comp continuous_subtype_val.continuousOn
      (by rintro q ⟨w, hw', rfl⟩; exact ⟨0, h0, w, hw', rfl⟩)
  have hP0 : ContinuousOn (g.c.pair 0 j) (ann 0 2) := by
    have h1 : Continuous (fun w : ℂ × ℂ => ((0 : g.D.P), w)) :=
      (continuous_const : Continuous fun _ : ℂ × ℂ => (0 : g.D.P)).prod_mk continuous_id
    have h2 : ContinuousOn (fun w : ℂ × ℂ => (g.c.pair 0 j w).val) (ann 0 2) :=
      (hg.2.2.1.1 j).2.continuousOn.comp h1.continuousOn (fun w hw => ⟨h0, hw⟩)
    exact continuousOn_iff_continuous_restrict.mpr
      (continuous_induced_rng.mpr (continuousOn_iff_continuous_restrict.mp h2))
  have hfib : (N0.ν ⁻¹' {g.c.pair 0 j 0}).Finite := by
    have hns : (g.c.pair 0 j 0).val ∉ g.D.reg := (hN.1 (g.c.pair 0 j 0)).mpr ⟨j, h01, rfl⟩
    obtain ⟨z1, z2, _, hz12⟩ := N0.two_lifts _ hns
    exact (Set.toFinite {z1, z2}).subset (fun q hq => (hz12 q).mp hq)
  obtain ⟨ζ, hζ, haxis⟩ := Preglue.Basic.one_axis N0.ν N0.continuous N0.onto (g.c.pair 0 j)
    (fun q => g.c.xy j q.val) hQ hg' hgP hP0 hfib b t ht2
  set O : Set N0.surface.carrier := N0.ν ⁻¹' (g.c.pair 0 j '' ann 0 2)
  have hO : IsOpen O := hQ.preimage N0.continuous
  have hm : Preglue.Basic.inc b t ∈ ann 0 2 := Preglue.Basic.inc_mem ht2
  have hζO : ζ ∈ O := ⟨_, hm, hζ.symm⟩
  have hgzs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (fun z => g.c.xy j (N0.ν z).val) O :=
    (hg.2.2.1.1 j).1.comp N0.smooth.contMDiffOn (by
      rintro z ⟨w, hw', e⟩; exact ⟨0, h0, w, hw', congrArg Subtype.val e⟩)
  set f : N0.surface.carrier → ℂ := fun z => Preglue.Basic.cmp b (g.c.xy j (N0.ν z).val)
  have hfs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f O :=
    (Preglue.Basic.contDiff_cmp b).contMDiff.comp_contMDiffOn hgzs
  have hfζ : f ζ = t := by
    change Preglue.Basic.cmp b (g.c.xy j (N0.ν ζ).val) = t
    rw [hζ, hgP _ hm, Preglue.Basic.cmp_inc]
  have hPb : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ)) ∞
      (fun s => (g.c.pair 0 j (Preglue.Basic.inc b s)).val) (Metric.ball 0 2) := by
    have h1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, g.D.P × (ℂ × ℂ)) ∞
        (fun s : ℂ => ((0 : g.D.P), Preglue.Basic.inc b s)) :=
      (contDiff_const.prod (Preglue.Basic.contDiff_inc b)).contMDiff
    exact (hg.2.2.1.1 j).2.comp h1.contMDiffOn
      (fun s hs => ⟨h0, Preglue.Basic.inc_mem (mem_ball_zero_iff.mp hs)⟩)
  have heq : (fun z => (N0.ν z).val) =ᶠ[𝓝 ζ]
      (fun s => (g.c.pair 0 j (Preglue.Basic.inc b s)).val) ∘ f := by
    filter_upwards [hO.mem_nhds hζO, haxis] with z hzO hz0
    obtain ⟨w, hw', e⟩ := hzO
    have hgw : g.c.xy j (N0.ν z).val = w := by rw [← e]; exact hgP w hw'
    have hzero : Preglue.Basic.cmp (!b) w = 0 := by rw [← hgw]; exact hz0
    change (N0.ν z).val = (g.c.pair 0 j
      (Preglue.Basic.inc b (Preglue.Basic.cmp b (g.c.xy j (N0.ν z).val)))).val
    rw [hgw, Preglue.Basic.inc_cmp hzero, e]
  have hfd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f ζ :=
    (hfs.contMDiffAt (hO.mem_nhds hζO)).mdifferentiableAt (by exact_mod_cast le_top)
  have hPd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ))
      (fun s => (g.c.pair 0 j (Preglue.Basic.inc b s)).val) (f ζ) := by
    have hmem : f ζ ∈ Metric.ball (0 : ℂ) 2 := by
      rw [hfζ]; exact mem_ball_zero_iff.mpr ht2
    exact (hPb.contMDiffAt (Metric.isOpen_ball.mem_nhds hmem)).mdifferentiableAt
      (by exact_mod_cast le_top)
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f ζ) := by
    intro v w e
    apply N0.immersion ζ
    have e1 := heq.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ)))
    have e2 := mfderiv_comp ζ hPd hfd
    rw [e2] at e1
    have ev := DFunLike.congr_fun e1 v
    have ew := DFunLike.congr_fun e1 w
    exact ev.trans ((congrArg _ e).trans ew.symm)
  have hbij : Function.Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f ζ) := by
    refine ⟨hinj, ?_⟩
    have key : ∀ F' : ℂ →L[ℝ] ℂ, Function.Injective F' → Function.Surjective F' :=
      fun F' h => LinearMap.surjective_of_injective (f := F'.toLinearMap) h
    exact key (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f ζ) hinj
  obtain ⟨k, hk, hkx, hfk, _⟩ :=
    Preglue.Basic.local_inverse (E := ℂ) (F := ℂ) hO hζO hfs hbij
  rw [hfζ] at hk hkx hfk
  refine ⟨k, hk, by rw [hkx, hζ], ?_⟩
  have hkO : ∀ᶠ s in 𝓝 t, k s ∈ O ∧ Preglue.Basic.cmp (!b) (g.c.xy j (N0.ν (k s)).val) = 0 := by
    have h1 : Tendsto k (𝓝 t) (𝓝 ζ) := by
      have := hk.continuousAt.tendsto
      rwa [hkx] at this
    exact h1.eventually
      (Filter.Eventually.and (show ∀ᶠ z in 𝓝 ζ, z ∈ O from hO.mem_nhds hζO) haxis)
  filter_upwards [hkO, hfk] with s hs hfs'
  obtain ⟨⟨w, hw', e⟩, hz0⟩ := hs
  have hgw : g.c.xy j (N0.ν (k s)).val = w := by rw [← e]; exact hgP w hw'
  have hzero : Preglue.Basic.cmp (!b) w = 0 := by rw [← hgw]; exact hz0
  have hcs : Preglue.Basic.cmp b w = s := by rw [← hgw]; exact hfs'
  have hinc : Preglue.Basic.inc b s = w := by
    rw [← hcs]; exact Preglue.Basic.inc_cmp hzero
  rw [hinc]
  exact e.symm

/-- Parallel-transported central kernel vector field is `C^∞` on each unit-disk nodal branch. -/
private lemma branch_field_smooth {I : Context} {g : G I} {w : W g} {σ : Sites w}
    (hg : g.Good) (hi : Indexed σ) (x : w.K) (j : Fin g.D.N) (b : Bool)
    {t : ℂ} (ht : ‖t‖ < 1) :
    letI := I.J.ac.manifold
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞
      (fun z : ℂ =>
        g.tube.pt (g.u 0 (g.c.pair 0 j (AtlasFamilyLinearNeck.inc b z))) (g.node j)
          (w.fld 0 x.val (g.c.pair 0 j (AtlasFamilyLinearNeck.inc b z)))) t := by
  letI := I.J.ac.manifold
  let N0 := g.D.norm 0
  obtain ⟨k, hk, hkt, hν⟩ := branch_local_lift hg j b ht
  have hlin : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent ∞
      (fun z : g.D.Riem 0 =>
        (⟨g.u 0 (N0.ν z), w.fld 0 x.val (N0.ν z)⟩ : I.TX)) := hi.2.1.1 x
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent ∞
      (fun s : ℂ => (⟨g.u 0 (N0.ν (k s)), w.fld 0 x.val (N0.ν (k s))⟩ : I.TX)) t :=
    (hlin.contMDiffAt (x := k t)).comp t hk
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, I.V).tangent.prod 𝓘(ℝ, I.V)) ∞
      (fun s : ℂ => ((⟨g.u 0 (N0.ν (k s)), w.fld 0 x.val (N0.ν (k s))⟩ : I.TX), g.node j)) t :=
    h1.prod_mk contMDiffAt_const
  have htar0 : (g.node j, g.u 0 (N0.ν (k t))) ∈ g.tube.target := by
    rw [hkt]; exact branch_target hg j b ht
  have htar : (g.u 0 (N0.ν (k t)), g.node j) ∈ g.tube.target :=
    (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htar0).1
  have hpt_open : IsOpen {p : I.TX × I.X | (p.1.1, p.2) ∈ g.tube.target} := by
    have hproj : Continuous (fun v : I.TX => v.1) :=
      FiberBundle.continuous_proj I.V (TangentSpace 𝓘(ℝ, I.V) (M := I.X))
    have hcont : Continuous (fun p : I.TX × I.X => (p.1.1, p.2)) :=
      (hproj.comp continuous_fst).prod_mk continuous_snd
    exact hg.2.2.2.1.2.1.preimage hcont
  have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V).tangent ∞
      (fun s : ℂ =>
        (⟨g.node j, g.tube.pt (g.u 0 (N0.ν (k s))) (g.node j)
          (w.fld 0 x.val (N0.ν (k s)))⟩ : I.TX)) t :=
    (hg.2.2.2.1.2.2.2.2.1.contMDiffAt (hpt_open.mem_nhds htar)).comp t h2
  have hsmooth : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞
      (fun s : ℂ =>
        g.tube.pt (g.u 0 (N0.ν (k s))) (g.node j) (w.fld 0 x.val (N0.ν (k s)))) t :=
    (Preglue.Basic.fibre_iff (E := ℂ) (V := I.V) (X := I.X) (g.node j)
      (fun s => g.tube.pt (g.u 0 (N0.ν (k s))) (g.node j)
        (w.fld 0 x.val (N0.ν (k s)))) t).mp h3
  refine hsmooth.congr_of_eventuallyEq ?_
  filter_upwards [hν] with s hs
  rw [inc_eq, hs]

theorem proved : NodeBranchSmooth := by
  intro I g w σ hg _hw hi x j b
  letI := I.J.ac.manifold
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have hbr : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ (branch g j b) t :=
      (branch_smooth hg j b (mem_ball_zero_iff.mp ht)).contMDiffAt
    have heq : (fun z : ℂ => g.tube.log (g.node j) (g.u 0 (g.c.pair 0 j (AtlasFamilyLinearNeck.inc b z)))) =
        branch g j b := by
      funext z; simp only [branch, inc_eq]
    rw [heq]
    exact hbr.contMDiffWithinAt
  · exact (branch_field_smooth hg hi x j b (mem_ball_zero_iff.mp ht)).contMDiffWithinAt

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.Smooth.Basic
end

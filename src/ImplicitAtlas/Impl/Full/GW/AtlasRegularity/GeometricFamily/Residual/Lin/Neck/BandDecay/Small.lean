import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.BandDecay.Model

/-!
# Smoothness, Vanishing at `ε = 0`, Periodicity, and `O(|ε|)` Smallness (`BandDecay.Small`)

Builds `Nb` (nonlinear neck residual of the `t`-perturbed shifted model `vt`) and `Lb`
(its `t = 0` derivative), proves `Lb` is `C^∞` near `{0} × PlaneCoord`, vanishes identically
at `ε = 0`, is `ℤ`-periodic in `z 0`, and satisfies `|∂^w Lb(ε, z)| ≤ C * |ε|` on
`Metric.closedBall 0 3` via `Residual.Zero.Analytic.smallness`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyResidual
open ImplicitAtlas.Full.GW.AtlasFamilyLinearNeck ImplicitAtlas.Full.GW.AtlasFamilyLinearNeckV2
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.NeckGeom
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Analytic
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.Neck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.NeckBound
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.BandDecay.Model

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.BandDecay.Small

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

local instance modTop (I : Context) : TopologicalSpace I.Mod := I.τ I.B
local instance zTop (I : Context) : TopologicalSpace I.Z :=
  paramTopology (FinFam I.data (I.B \ I.A))

variable {I : Context} {g : G I} {w : W g}

theorem tξb_tangent_smooth (hg : g.Good) (hSmooth : NodeBranchSmoothAt g w x j) (b : Bool) :
    letI := I.J.ac.manifold
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
      (fun q : (ℝ × ℝ) × PlaneCoord =>
        (⟨g.tube.exp (g.node j) (vb g j b (q.1.1, q.2)),
          q.1.2 • ξb g w x j b (q.1.1, q.2)⟩ : I.TX))
      {q | (q.1.1, q.2) ∈ ξdom g j b} := by
  letI := I.J.ac.manifold
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  intro q hq
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hdo := ξdom_open hg j b
  have hproj : ContDiff ℝ ∞ (fun a : (ℝ × ℝ) × PlaneCoord => (a.1.1, a.2)) :=
    (contDiff_fst.comp contDiff_fst).prod contDiff_snd
  have hξt : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
      (fun a : (ℝ × ℝ) × PlaneCoord =>
        (⟨g.tube.exp (g.node j) (vb g j b (a.1.1, a.2)),
          ξb g w x j b (a.1.1, a.2)⟩ : I.TX)) q :=
    ((ξb_tangent_smooth hg hSmooth b).contMDiffAt (hdo.mem_nhds hq)).comp q hproj.contMDiff.contMDiffAt
  have hpt_open : IsOpen {p : I.TX × I.X | (p.1.1, p.2) ∈ g.tube.target} := by
    have hprojT : Continuous (fun v : I.TX => v.1) :=
      FiberBundle.continuous_proj I.V (TangentSpace 𝓘(ℝ, I.V) (M := I.X))
    exact hg.2.2.2.1.2.1.preimage ((hprojT.comp continuous_fst).prod_mk continuous_snd)
  have htar_back : (g.tube.exp (g.node j) (vb g j b (q.1.1, q.2)), g.node j) ∈ g.tube.target :=
    (hg.2.2.2.1.2.2.2.2.2.2.2 _ _
      (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, vb g j b (q.1.1, q.2)⟩ hq.2.2.1).1).1
  have hconst_n : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × PlaneCoord) 𝓘(ℝ, I.V) ∞
      (fun _ : (ℝ × ℝ) × PlaneCoord => g.node j) q := contMDiffAt_const
  have hback : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
      (fun a : (ℝ × ℝ) × PlaneCoord =>
        (⟨g.node j, g.tube.pt (g.tube.exp (g.node j) (vb g j b (a.1.1, a.2))) (g.node j)
          (ξb g w x j b (a.1.1, a.2))⟩ : I.TX)) q :=
    (hg.2.2.2.1.2.2.2.2.1.contMDiffAt (hpt_open.mem_nhds htar_back)).comp q
      (hξt.prod_mk hconst_n)
  have hback_v : ContDiffAt ℝ ∞
      (fun a : (ℝ × ℝ) × PlaneCoord =>
        g.tube.pt (g.tube.exp (g.node j) (vb g j b (a.1.1, a.2))) (g.node j)
          (ξb g w x j b (a.1.1, a.2))) q := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact (Preglue.Basic.fibre_iff (E := (ℝ × ℝ) × PlaneCoord) (V := I.V) (X := I.X)
      (g.node j) _ q).mp hback
  have hscaled_v : ContDiffAt ℝ ∞
      (fun a : (ℝ × ℝ) × PlaneCoord =>
        a.1.2 • g.tube.pt (g.tube.exp (g.node j) (vb g j b (a.1.1, a.2))) (g.node j)
          (ξb g w x j b (a.1.1, a.2))) q :=
    (contDiff_snd.comp contDiff_fst).contDiffAt.smul hback_v
  have hscaled_t : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
      (fun a : (ℝ × ℝ) × PlaneCoord =>
        (⟨g.node j, a.1.2 • g.tube.pt (g.tube.exp (g.node j) (vb g j b (a.1.1, a.2))) (g.node j)
          (ξb g w x j b (a.1.1, a.2))⟩ : I.TX)) q :=
    (Preglue.Basic.fibre_iff (E := (ℝ × ℝ) × PlaneCoord) (V := I.V) (X := I.X)
      (g.node j) _ q).mpr hscaled_v.contMDiffAt
  have hvb_q : ContDiffAt ℝ ∞ (fun a : (ℝ × ℝ) × PlaneCoord => vb g j b (a.1.1, a.2)) q :=
    ContDiffAt.comp (g := vb g j b) (f := fun a : (ℝ × ℝ) × PlaneCoord => (a.1.1, a.2)) q
      (vb_smooth_at hg j b hq.1) hproj.contDiffAt
  have hexpU : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × PlaneCoord) 𝓘(ℝ, I.V) ∞
      (fun a : (ℝ × ℝ) × PlaneCoord => g.tube.exp (g.node j) (vb g j b (a.1.1, a.2))) q :=
    ((exp_smooth hg (g.node j)).contMDiffAt ((expDom_open hg (g.node j)).mem_nhds hq.2.2.1)).comp q
      hvb_q.contMDiffAt
  have htar_fwd : (g.node j, g.tube.exp (g.node j) (vb g j b (q.1.1, q.2))) ∈ g.tube.target :=
    (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, vb g j b (q.1.1, q.2)⟩ hq.2.2.1).1
  have hpush : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
      (fun a : (ℝ × ℝ) × PlaneCoord =>
        (⟨g.tube.exp (g.node j) (vb g j b (a.1.1, a.2)),
          g.tube.pt (g.node j) (g.tube.exp (g.node j) (vb g j b (a.1.1, a.2)))
            (a.1.2 • g.tube.pt (g.tube.exp (g.node j) (vb g j b (a.1.1, a.2))) (g.node j)
              (ξb g w x j b (a.1.1, a.2)))⟩ : I.TX)) q :=
    (hg.2.2.2.1.2.2.2.2.1.contMDiffAt (hpt_open.mem_nhds htar_fwd)).comp q
      (hscaled_t.prod_mk hexpU)
  refine hpush.congr_of_eventuallyEq ?_
  filter_upwards [(hdo.preimage hproj.continuous).mem_nhds hq] with a ha
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  symm
  rw [_root_.map_smul]
  have htar_a := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, vb g j b (a.1.1, a.2)⟩ ha.2.2.1).1
  have htar_a' := (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htar_a).1
  rw [((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htar_a').2.2.2 _).1]

theorem tdom_open (hg : g.Good) (hSmooth : NodeBranchSmoothAt g w x j) (b : Bool) :
    IsOpen (tdom g w x j b) := by
  letI := I.J.ac.manifold
  have hproj : Continuous (fun a : (ℝ × ℝ) × PlaneCoord => (a.1.1, a.2)) :=
    (continuous_fst.comp continuous_fst).prod_mk continuous_snd
  have hproj_cd : ContDiff ℝ ∞ (fun a : (ℝ × ℝ) × PlaneCoord => (a.1.1, a.2)) :=
    (contDiff_fst.comp contDiff_fst).prod contDiff_snd
  have h0 : IsOpen {q : (ℝ × ℝ) × PlaneCoord | (q.1.1, q.2) ∈ ξdom g j b} :=
    (ξdom_open hg j b).preimage hproj
  have htξ := (tξb_tangent_smooth hg hSmooth b).continuousOn
  have h1 : IsOpen ({q : (ℝ × ℝ) × PlaneCoord | (q.1.1, q.2) ∈ ξdom g j b} ∩
      (fun q => (⟨g.tube.exp (g.node j) (vb g j b (q.1.1, q.2)),
        q.1.2 • ξb g w x j b (q.1.1, q.2)⟩ : I.TX)) ⁻¹' g.tube.source) :=
    htξ.isOpen_inter_preimage h0 hg.2.2.2.1.1
  have hexp_cont : ContinuousOn (fun q : (ℝ × ℝ) × PlaneCoord =>
      g.tube.exp (g.tube.exp (g.node j) (vb g j b (q.1.1, q.2)))
        (q.1.2 • ξb g w x j b (q.1.1, q.2)))
      ({q | (q.1.1, q.2) ∈ ξdom g j b} ∩
        (fun q => (⟨g.tube.exp (g.node j) (vb g j b (q.1.1, q.2)),
          q.1.2 • ξb g w x j b (q.1.1, q.2)⟩ : I.TX)) ⁻¹' g.tube.source) :=
    hg.2.2.2.1.2.2.1.continuousOn.comp (htξ.mono inter_subset_left) (fun _ hq => hq.2)
  have h2 : IsOpen (({q : (ℝ × ℝ) × PlaneCoord | (q.1.1, q.2) ∈ ξdom g j b} ∩
      (fun q => (⟨g.tube.exp (g.node j) (vb g j b (q.1.1, q.2)),
        q.1.2 • ξb g w x j b (q.1.1, q.2)⟩ : I.TX)) ⁻¹' g.tube.source) ∩
      (fun q => (g.node j, g.tube.exp (g.tube.exp (g.node j) (vb g j b (q.1.1, q.2)))
        (q.1.2 • ξb g w x j b (q.1.1, q.2)))) ⁻¹' g.tube.target) :=
    (continuousOn_const.prod hexp_cont).isOpen_inter_preimage h1 hg.2.2.2.1.2.1
  have hvt_cont : ContinuousOn (vt g w x j b)
      (({q | (q.1.1, q.2) ∈ ξdom g j b} ∩
        (fun q => (⟨g.tube.exp (g.node j) (vb g j b (q.1.1, q.2)),
          q.1.2 • ξb g w x j b (q.1.1, q.2)⟩ : I.TX)) ⁻¹' g.tube.source) ∩
        (fun q => (g.node j, g.tube.exp (g.tube.exp (g.node j) (vb g j b (q.1.1, q.2)))
          (q.1.2 • ξb g w x j b (q.1.1, q.2)))) ⁻¹' g.tube.target) := by
    intro q hq
    have hexp_at : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × PlaneCoord) 𝓘(ℝ, I.V) ∞
        (fun a : (ℝ × ℝ) × PlaneCoord =>
          g.tube.exp (g.tube.exp (g.node j) (vb g j b (a.1.1, a.2)))
            (a.1.2 • ξb g w x j b (a.1.1, a.2))) q :=
      (hg.2.2.2.1.2.2.1.contMDiffAt (hg.2.2.2.1.1.mem_nhds hq.1.2)).comp q
        ((tξb_tangent_smooth hg hSmooth b).contMDiffAt (h0.mem_nhds hq.1.1))
    have hpair : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × PlaneCoord) (𝓘(ℝ, I.V).prod 𝓘(ℝ, I.V)) ∞
        (fun a : (ℝ × ℝ) × PlaneCoord =>
          (g.node j, g.tube.exp (g.tube.exp (g.node j) (vb g j b (a.1.1, a.2)))
            (a.1.2 • ξb g w x j b (a.1.1, a.2)))) q :=
      contMDiffAt_const.prod_mk hexp_at
    have hlog := (hg.2.2.2.1.2.2.2.1.contMDiffAt (hg.2.2.2.1.2.1.mem_nhds hq.2)).comp q hpair
    exact ((Preglue.Basic.fibre_iff (E := (ℝ × ℝ) × PlaneCoord) (V := I.V) (X := I.X)
      (g.node j) (vt g w x j b) q).mp hlog).continuousAt.continuousWithinAt
  have h3 := hvt_cont.isOpen_inter_preimage h2 (expDom_open hg (g.node j))
  have hvb_cont : ContinuousOn (fun q : (ℝ × ℝ) × PlaneCoord => vb g j b (q.1.1, q.2))
      {q | (q.1.1, q.2) ∈ ξdom g j b} := fun q hq =>
    (ContDiffAt.comp (g := vb g j b) (f := fun a : (ℝ × ℝ) × PlaneCoord => (a.1.1, a.2)) q
      (vb_smooth_at hg j b hq.1) hproj_cd.contDiffAt).continuousAt.continuousWithinAt
  have hpair2 : ContinuousOn (fun q : (ℝ × ℝ) × PlaneCoord =>
      (g.tube.exp (g.node j) (vt g w x j b q),
        g.tube.exp (g.node j) (vb g j b (q.1.1, q.2))))
      (((({q | (q.1.1, q.2) ∈ ξdom g j b} ∩
        (fun q => (⟨g.tube.exp (g.node j) (vb g j b (q.1.1, q.2)),
          q.1.2 • ξb g w x j b (q.1.1, q.2)⟩ : I.TX)) ⁻¹' g.tube.source) ∩
        (fun q => (g.node j, g.tube.exp (g.tube.exp (g.node j) (vb g j b (q.1.1, q.2)))
          (q.1.2 • ξb g w x j b (q.1.1, q.2)))) ⁻¹' g.tube.target) ∩
        (vt g w x j b) ⁻¹' expDom g (g.node j))) := by
    refine ContinuousOn.prod ?_ ?_
    · exact (exp_smooth hg (g.node j)).continuousOn.comp
        (hvt_cont.mono inter_subset_left) (fun _ hq => hq.2)
    · exact (exp_smooth hg (g.node j)).continuousOn.comp
        (hvb_cont.mono (inter_subset_left.trans (inter_subset_left.trans inter_subset_left)))
        (fun _ hq => hq.1.1.1.2.2.1)
  have h4 := hpair2.isOpen_inter_preimage h3 hg.2.2.2.1.2.1
  convert h4 using 1
  ext q
  simp [tdom, and_assoc]

theorem zero_mem_tdom (hg : g.Good) (w : W g) (x : w.K) (j : Fin g.D.N) (b : Bool)
    (z : PlaneCoord) : ((0, 0), z) ∈ tdom g w x j b := by
  have hvb0 : vb g j b (0, z) = 0 := vb_zero hg j b z
  have hexp0 : g.tube.exp (g.node j) 0 = g.node j := (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).2.1
  have hlog0 : g.tube.log (g.node j) (g.node j) = 0 := by
    have h := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, 0⟩ (zero_dom hg _)).2
    change g.tube.log (g.node j) (g.tube.exp (g.node j) 0) = 0 at h
    rwa [hexp0] at h
  have hvt0 : vt g w x j b ((0, 0), z) = 0 := by
    unfold vt
    rw [hvb0, hexp0, zero_smul, hexp0, hlog0]
  refine ⟨zero_mem_ξdom hg j b z, ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [hvb0, hexp0, zero_smul]
    exact (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).1
  · dsimp only
    rw [hvb0, hexp0, zero_smul, hexp0]
    exact tube_diag hg (g.node j)
  · rw [hvt0]; exact zero_dom hg _
  · dsimp only
    rw [hvt0, hvb0, hexp0]
    exact tube_diag hg (g.node j)

theorem vt_smooth (hg : g.Good) (hSmooth : NodeBranchSmoothAt g w x j) (b : Bool) :
    ContDiffOn ℝ ∞ (vt g w x j b) (tdom g w x j b) := by
  letI := I.J.ac.manifold
  intro q hq
  refine ContDiffAt.contDiffWithinAt ?_
  have h0 : IsOpen {a : (ℝ × ℝ) × PlaneCoord | (a.1.1, a.2) ∈ ξdom g j b} :=
    (ξdom_open hg j b).preimage ((continuous_fst.comp continuous_fst).prod_mk continuous_snd)
  have hexp_at : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × PlaneCoord) 𝓘(ℝ, I.V) ∞
      (fun a : (ℝ × ℝ) × PlaneCoord =>
        g.tube.exp (g.tube.exp (g.node j) (vb g j b (a.1.1, a.2)))
          (a.1.2 • ξb g w x j b (a.1.1, a.2))) q :=
    (hg.2.2.2.1.2.2.1.contMDiffAt (hg.2.2.2.1.1.mem_nhds hq.2.1)).comp q
      ((tξb_tangent_smooth hg hSmooth b).contMDiffAt (h0.mem_nhds hq.1))
  have hpair : ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × PlaneCoord) (𝓘(ℝ, I.V).prod 𝓘(ℝ, I.V)) ∞
      (fun a : (ℝ × ℝ) × PlaneCoord =>
        (g.node j, g.tube.exp (g.tube.exp (g.node j) (vb g j b (a.1.1, a.2)))
          (a.1.2 • ξb g w x j b (a.1.1, a.2)))) q :=
    contMDiffAt_const.prod_mk hexp_at
  have hlog := (hg.2.2.2.1.2.2.2.1.contMDiffAt (hg.2.2.2.1.2.1.mem_nhds hq.2.2.1)).comp q hpair
  rw [← contMDiffAt_iff_contDiffAt]
  exact (Preglue.Basic.fibre_iff (E := (ℝ × ℝ) × PlaneCoord) (V := I.V) (X := I.X)
    (g.node j) (vt g w x j b) q).mp hlog

theorem vt_eps_zero (hg : g.Good) (w : W g) (x : w.K) (j : Fin g.D.N) (b : Bool)
    (t : ℝ) (z : PlaneCoord) :
    vt g w x j b ((0, t), z) =
      g.tube.log (g.node j) (g.tube.exp (g.node j) (t • w.fld 0 x.val (g.c.pair 0 j 0))) := by
  unfold vt
  rw [vb_zero hg, ξb_zero hg, (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).2.1]

/-- Nonlinear neck residual of the `t`-perturbed shifted model `vt`. -/
def Nb (g : G I) (w : W g) (x : w.K) (j : Fin g.D.N) (b : Bool) (a : Fin 2) (c : ℝ)
    (i : Fin (Module.finrank ℝ I.V)) (q : (ℝ × ℝ) × PlaneCoord) : ℝ :=
  let u0 := vb g j b (q.1.1, q.2)
  let ut := vt g w x j b q
  let da := fderiv ℝ (fun y => vt g w x j b (q.1, y)) q.2 (planeDir a)
  let d1a := fderiv ℝ (fun y => vt g w x j b (q.1, y)) q.2 (planeDir (1 - a))
  nform2 g j c i (u0, ut, da, d1a)

/-- Linearized (`t = 0` derivative) shifted neck residual. -/
def Lb (g : G I) (w : W g) (x : w.K) (j : Fin g.D.N) (b : Bool) (a : Fin 2) (c : ℝ)
    (i : Fin (Module.finrank ℝ I.V)) (q : ℝ × PlaneCoord) : ℝ :=
  fderiv ℝ (Nb g w x j b a c i) ((q.1, 0), q.2) ((0, 1), 0)

/-- Open domain for `Lb` in `ℝ × PlaneCoord`. -/
def ldom (g : G I) (w : W g) (x : w.K) (j : Fin g.D.N) (b : Bool) : Set (ℝ × PlaneCoord) :=
  {q | ((q.1, 0), q.2) ∈ tdom g w x j b}

theorem ldom_open (hg : g.Good) (hSmooth : NodeBranchSmoothAt g w x j) (b : Bool) :
    IsOpen (ldom g w x j b) :=
  (tdom_open hg hSmooth b).preimage
    ((continuous_fst.prod_mk continuous_const).prod_mk continuous_snd)

theorem zero_mem_ldom (hg : g.Good) (w : W g) (x : w.K) (j : Fin g.D.N) (b : Bool)
    (z : PlaneCoord) : ((0 : ℝ), z) ∈ ldom g w x j b :=
  zero_mem_tdom hg w x j b z

private theorem slice_fderiv_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E × PlaneCoord → F} {Ω : Set (E × PlaneCoord)}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) (a : Fin 2) {q : E × PlaneCoord} (hq : q ∈ Ω) :
    fderiv ℝ (fun y => f (q.1, y)) q.2 (planeDir a) = fderiv ℝ f q (0, planeDir a) := by
  have hd : DifferentiableAt ℝ f q := (hf.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp)
  have hcomp : HasFDerivAt (fun y : PlaneCoord => f (q.1, y))
      ((fderiv ℝ f q).comp (ContinuousLinearMap.inr ℝ E PlaneCoord)) q.2 :=
    hd.hasFDerivAt.comp q.2 ((hasFDerivAt_const q.1 q.2).prod (hasFDerivAt_id q.2))
  rw [hcomp.fderiv]
  rfl

theorem Nb_smooth (hg : g.Good) (hSmooth : NodeBranchSmoothAt g w x j) (b : Bool)
    (a : Fin 2) (c : ℝ) (i : Fin (Module.finrank ℝ I.V)) :
    ContDiffOn ℝ ∞ (Nb g w x j b a c i) (tdom g w x j b) := by
  have hΩ := tdom_open hg hSmooth b
  have hvt := vt_smooth hg hSmooth b
  have hvb : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × PlaneCoord => vb g j b (q.1.1, q.2))
      (tdom g w x j b) := fun q hq =>
    (ContDiffAt.comp (g := vb g j b) (f := fun a : (ℝ × ℝ) × PlaneCoord => (a.1.1, a.2)) q
      (vb_smooth_at hg j b hq.1.1)
      ((contDiff_fst.comp contDiff_fst).prod contDiff_snd).contDiffAt).contDiffWithinAt
  have hfd : ∀ k : Fin 2, ContDiffOn ℝ ∞
      (fun q : (ℝ × ℝ) × PlaneCoord => fderiv ℝ (vt g w x j b) q (0, planeDir k))
      (tdom g w x j b) := fun k q hq =>
    (((hvt.contDiffAt (hΩ.mem_nhds hq)).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).contDiffWithinAt
  have harg : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × PlaneCoord =>
      (vb g j b (q.1.1, q.2), vt g w x j b q,
        fderiv ℝ (vt g w x j b) q (0, planeDir a),
        fderiv ℝ (vt g w x j b) q (0, planeDir (1 - a)))) (tdom g w x j b) :=
    hvb.prod (hvt.prod ((hfd a).prod (hfd (1 - a))))
  have hnf : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × PlaneCoord =>
      nform2 g j c i (vb g j b (q.1.1, q.2), vt g w x j b q,
        fderiv ℝ (vt g w x j b) q (0, planeDir a),
        fderiv ℝ (vt g w x j b) q (0, planeDir (1 - a)))) (tdom g w x j b) :=
    (nform2_smooth hg j c i).comp harg (fun q hq => ⟨hq.1.2.2.1, hq.2.2.2.1, hq.2.2.2.2⟩)
  refine hnf.congr fun q hq => ?_
  unfold Nb
  rw [slice_fderiv_eq hΩ hvt a hq, slice_fderiv_eq hΩ hvt (1 - a) hq]

theorem Lb_smooth (hg : g.Good) (hSmooth : NodeBranchSmoothAt g w x j) (b : Bool)
    (a : Fin 2) (c : ℝ) (i : Fin (Module.finrank ℝ I.V)) :
    ContDiffOn ℝ ∞ (Lb g w x j b a c i) (ldom g w x j b) := by
  have hΩ := tdom_open hg hSmooth b
  have hNb := Nb_smooth hg hSmooth b a c i
  have hfd : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × PlaneCoord =>
      fderiv ℝ (Nb g w x j b a c i) q ((0, 1), 0)) (tdom g w x j b) := fun q hq =>
    (((hNb.contDiffAt (hΩ.mem_nhds hq)).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).contDiffWithinAt
  have hinj : ContDiff ℝ ∞ (fun q : ℝ × PlaneCoord => (((q.1, (0 : ℝ)), q.2) : (ℝ × ℝ) × PlaneCoord)) :=
    (contDiff_fst.prod contDiff_const).prod contDiff_snd
  exact hfd.comp hinj.contDiffOn (fun _ hq => hq)

theorem Lb_zero (hg : g.Good) (hSmooth : NodeBranchSmoothAt g w x j) (b : Bool)
    (a : Fin 2) (c : ℝ) (i : Fin (Module.finrank ℝ I.V)) (z : PlaneCoord) :
    Lb g w x j b a c i (0, z) = 0 := by
  have hΩ := tdom_open hg hSmooth b
  have h0 : ((0, 0), z) ∈ tdom g w x j b := zero_mem_tdom hg w x j b z
  have hd : DifferentiableAt ℝ (Nb g w x j b a c i) ((0, 0), z) :=
    ((Nb_smooth hg hSmooth b a c i).contDiffAt (hΩ.mem_nhds h0)).differentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ => Nb g w x j b a c i ((0, t), z))
      (Lb g w x j b a c i (0, z)) 0 := by
    have hmap : HasDerivAt (fun t : ℝ => (((0 : ℝ), t), z)) (((0 : ℝ), (1 : ℝ)), (0 : PlaneCoord)) 0 :=
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prod (hasDerivAt_id (0 : ℝ))).prod
        (hasDerivAt_const (0 : ℝ) z)
    simpa [Lb] using hd.hasFDerivAt.comp_hasDerivAt 0 hmap
  have hzero : (fun t : ℝ => Nb g w x j b a c i ((0, t), z)) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
    refine Filter.Eventually.of_forall fun t => ?_
    unfold Nb
    dsimp only
    have hconst : (fun y : PlaneCoord => vt g w x j b ((0, t), y)) =
        fun _ => g.tube.log (g.node j) (g.tube.exp (g.node j) (t • w.fld 0 x.val (g.c.pair 0 j 0))) := by
      ext y; exact vt_eps_zero hg w x j b t y
    rw [hconst]
    simp only [fderiv_const_apply]
    exact nform2_zero g j c i _ _
  have hderiv0 : HasDerivAt (fun t : ℝ => Nb g w x j b a c i ((0, t), z)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero
  exact hline.unique hderiv0

private lemma disc_sub_int (y : PlaneCoord) (n : ℤ) :
    disc (y - (n : ℝ) • planeDir 0) = disc y := by
  rw [disc_eq_exp, disc_eq_exp]
  have h0 : (y - (n : ℝ) • planeDir 0) 0 = y 0 - (n : ℝ) := by
    simp [planeDir, EuclideanSpace.single_apply]
  have h1 : (y - (n : ℝ) • planeDir 0) 1 = y 1 := by
    simp [planeDir, EuclideanSpace.single_apply]
  rw [h0, h1]
  have hexp : (-(y 1 : ℂ) + -(2 * Real.pi * ((y 0 - (n : ℝ) : ℝ) : ℂ)) * Complex.I) =
      (-(y 1 : ℂ) + -(2 * Real.pi * (y 0 : ℂ)) * Complex.I) +
        (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem Lb_period (hg : g.Good) (hSmooth : NodeBranchSmoothAt g w x j) (b : Bool)
    (a : Fin 2) (c : ℝ) (i : Fin (Module.finrank ℝ I.V)) {ε : ℝ} {z : PlaneCoord}
    (n : ℤ) (hz : (ε, z) ∈ ldom g w x j b) :
    Lb g w x j b a c i (ε, z - (n : ℝ) • planeDir 0) = Lb g w x j b a c i (ε, z) := by
  have hshift_z1 : ∀ y : PlaneCoord, (y - (n : ℝ) • planeDir 0) 1 = y 1 := fun y => by
    simp [planeDir, EuclideanSpace.single_apply]
  have hξ_shift : ∀ ε' y, ξb g w x j b (ε', y - (n : ℝ) • planeDir 0) = ξb g w x j b (ε', y) := by
    intro ε' y
    unfold ξb
    dsimp only
    rw [disc_sub_int, vb_period, hshift_z1]
  have hvt_shift : ∀ q : (ℝ × ℝ) × PlaneCoord,
      vt g w x j b (q.1, q.2 - (n : ℝ) • planeDir 0) = vt g w x j b q := by
    intro q
    unfold vt
    dsimp only
    rw [vb_period, hξ_shift]
  have hNb_shift : ∀ q : (ℝ × ℝ) × PlaneCoord,
      Nb g w x j b a c i (q.1, q.2 - (n : ℝ) • planeDir 0) = Nb g w x j b a c i q := by
    intro q
    unfold Nb
    dsimp only
    have hfun : (fun y => vt g w x j b (q.1, y)) =
        (fun y => vt g w x j b (q.1, y - (n : ℝ) • planeDir 0)) := by
      ext y; exact (hvt_shift (q.1, y)).symm
    have hd : ∀ k : Fin 2, fderiv ℝ (fun y => vt g w x j b (q.1, y)) (q.2 - (n : ℝ) • planeDir 0) (planeDir k) =
        fderiv ℝ (fun y => vt g w x j b (q.1, y)) q.2 (planeDir k) := by
      intro k
      have h1 : fderiv ℝ (fun y => vt g w x j b (q.1, y)) (q.2 - (n : ℝ) • planeDir 0) =
          fderiv ℝ (fun y => vt g w x j b (q.1, y - (n : ℝ) • planeDir 0)) q.2 := by
        simp only [sub_eq_add_neg]
        exact (fderiv_comp_add_right (f := fun y => vt g w x j b (q.1, y)) (-((n : ℝ) • planeDir 0))).symm
      rw [h1, ← hfun]
    rw [vb_period, hvt_shift, hd a, hd (1 - a)]
  have hΩ := tdom_open hg hSmooth b
  have hdom_shift : ((ε, 0), z - (n : ℝ) • planeDir 0) ∈ tdom g w x j b := by
    have hmem : ((ε, 0), z) ∈ tdom g w x j b := hz
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨by simpa [disc_sub_int] using hmem.1.1,
        by simpa [disc_sub_int] using hmem.1.2.1,
        by simpa [vb_period] using hmem.1.2.2.1,
        by simpa [disc_sub_int, vb_period] using hmem.1.2.2.2⟩
    · dsimp only; rw [vb_period, hξ_shift]; exact hmem.2.1
    · dsimp only; rw [vb_period, hξ_shift]; exact hmem.2.2.1
    · dsimp only; rw [hvt_shift ((ε, 0), z)]; exact hmem.2.2.2.1
    · dsimp only; rw [hvt_shift ((ε, 0), z), vb_period]; exact hmem.2.2.2.2
  have hd1 := ((Nb_smooth hg hSmooth b a c i).contDiffAt (hΩ.mem_nhds hz)).differentiableAt (by simp)
  have hd2 := ((Nb_smooth hg hSmooth b a c i).contDiffAt (hΩ.mem_nhds hdom_shift)).differentiableAt (by simp)
  have hl1 : HasDerivAt (fun t : ℝ => Nb g w x j b a c i ((ε, t), z))
      (Lb g w x j b a c i (ε, z)) 0 := by
    have hmap : HasDerivAt (fun t : ℝ => ((ε, t), z)) (((0 : ℝ), (1 : ℝ)), (0 : PlaneCoord)) 0 :=
      ((hasDerivAt_const (0 : ℝ) ε).prod (hasDerivAt_id (0 : ℝ))).prod (hasDerivAt_const (0 : ℝ) z)
    simpa [Lb] using hd1.hasFDerivAt.comp_hasDerivAt 0 hmap
  have hl2 : HasDerivAt (fun t : ℝ => Nb g w x j b a c i ((ε, t), z - (n : ℝ) • planeDir 0))
      (Lb g w x j b a c i (ε, z - (n : ℝ) • planeDir 0)) 0 := by
    have hmap : HasDerivAt (fun t : ℝ => ((ε, t), z - (n : ℝ) • planeDir 0))
        (((0 : ℝ), (1 : ℝ)), (0 : PlaneCoord)) 0 :=
      ((hasDerivAt_const (0 : ℝ) ε).prod (hasDerivAt_id (0 : ℝ))).prod
        (hasDerivAt_const (0 : ℝ) (z - (n : ℝ) • planeDir 0))
    simpa [Lb] using hd2.hasFDerivAt.comp_hasDerivAt 0 hmap
  have heq : (fun t : ℝ => Nb g w x j b a c i ((ε, t), z - (n : ℝ) • planeDir 0)) =
      fun t : ℝ => Nb g w x j b a c i ((ε, t), z) := by
    ext t; exact hNb_shift ((ε, t), z)
  rw [heq] at hl2
  exact hl2.unique hl1

/-- Uniform `O(|ε|)` smallness of `Lb` and all spatial derivatives up to order `m` on
`Metric.closedBall (0 : PlaneCoord) 3`. -/
theorem Lb_small (hg : g.Good) (hSmooth : NodeBranchSmoothAt g w x j) (b : Bool)
    (a : Fin 2) (c : ℝ) (i : Fin (Module.finrank ℝ I.V)) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in 𝓝 (0 : ℝ),
      ∀ z ∈ Metric.closedBall (0 : PlaneCoord) 3,
      ∀ word : List (Fin 2), word.length ≤ m →
        |dirDerivWord word (fun y => Lb g w x j b a c i (ε, y)) z| ≤ C * |ε| := by
  have h := smallness (ldom_open hg hSmooth b) (Lb_smooth hg hSmooth b a c i)
    (isCompact_closedBall (0 : PlaneCoord) 3) isOpen_univ (subset_univ _)
    (fun z _ => zero_mem_ldom hg w x j b z)
    (fun z _ => Lb_zero hg hSmooth b a c i z) m
  rcases h with ⟨C, hC0, hEv⟩
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hEv] with ε hε z hz word hw
  simpa [Real.norm_eq_abs] using hε z hz word hw

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.BandDecay.Small
end

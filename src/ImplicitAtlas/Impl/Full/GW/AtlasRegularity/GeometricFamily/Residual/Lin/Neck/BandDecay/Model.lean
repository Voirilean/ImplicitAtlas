import ImplicitAtlas.Specs.Full.GW.AtlasFamilyLinearNeckV2
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.NeckBound

/-!
# Smooth Shifted Model for the Linearized Neck Residual (`BandDecay.Model`)

In shifted coordinates `z = y - (0, S)` with `ε = exp(-S)`, we express the preglued map `vb`,
the preglued kernel field `ξb`, the `t`-perturbed tube-log map `vt(ε, t, z)`, the nonlinear
neck residual `Nb(ε, t, z)`, and its `t = 0` derivative `Lb(ε, z)`. At `ε = 0`, `vt(0, t, z)`
is independent of `z`, so `Lb(0, z) = 0`, and `Residual.Zero.Analytic.smallness` yields `O(|ε|)`
bounds for all spatial derivatives on `z 1 ∈ [-1, 1]`.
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

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.BandDecay.Model

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

local instance modTop (I : Context) : TopologicalSpace I.Mod := I.τ I.B
local instance zTop (I : Context) : TopologicalSpace I.Z :=
  paramTopology (FinFam I.data (I.B \ I.A))

variable {I : Context} {g : G I} {w : W g}

/-- Smoothness helper: parallel transport from `exp n u1` to `exp n u2` applied to `pt n (exp n u1) v`,
all as a function on `I.V × I.V × I.V` (values in `T_{exp n u2} X = I.V`). -/
def ptVia (g : G I) (n : I.X) (q : I.V × I.V × I.V) : I.V :=
  g.tube.pt (g.tube.exp n q.1) (g.tube.exp n q.2.1)
    (g.tube.pt n (g.tube.exp n q.1) q.2.2)

/-- Open domain for `ptVia g n`. -/
def ptViaDom (g : G I) (n : I.X) : Set (I.V × I.V × I.V) :=
  {q | q.1 ∈ expDom g n ∧ q.2.1 ∈ expDom g n ∧
    (g.tube.exp n q.1, g.tube.exp n q.2.1) ∈ g.tube.target}

/-- Open domain for the three-step transport loop `n → exp n ut → exp n u0 → n`. -/
def ptLoop (g : G I) (n : I.X) (q : I.V × I.V × I.V) : I.V :=
  g.tube.pt (g.tube.exp n q.1) n
    (g.tube.pt (g.tube.exp n q.2.1) (g.tube.exp n q.1)
      (g.tube.pt n (g.tube.exp n q.2.1) q.2.2))

def ptLoopDom (g : G I) (n : I.X) : Set (I.V × I.V × I.V) :=
  {q | q.1 ∈ expDom g n ∧ q.2.1 ∈ expDom g n ∧
    (g.tube.exp n q.2.1, g.tube.exp n q.1) ∈ g.tube.target}

theorem ptLoopDom_open (hg : g.Good) (n : I.X) : IsOpen (ptLoopDom g n) := by
  letI := I.J.ac.manifold
  have ho := expDom_open hg n
  have h1 : IsOpen {q : I.V × I.V × I.V | q.1 ∈ expDom g n} := ho.preimage continuous_fst
  have h2 : IsOpen {q : I.V × I.V × I.V | q.2.1 ∈ expDom g n} :=
    ho.preimage (continuous_fst.comp continuous_snd)
  have hcont : ContinuousOn (fun q : I.V × I.V × I.V =>
      (g.tube.exp n q.2.1, g.tube.exp n q.1))
      ({q | q.1 ∈ expDom g n} ∩ {q | q.2.1 ∈ expDom g n}) := by
    refine ContinuousOn.prod ?_ ?_
    · exact (exp_smooth hg n).continuousOn.comp
        (continuous_fst.comp continuous_snd).continuousOn (fun q hq => hq.2)
    · exact (exp_smooth hg n).continuousOn.comp continuous_fst.continuousOn (fun q hq => hq.1)
  have h3 := hcont.isOpen_inter_preimage (h1.inter h2) hg.2.2.2.1.2.1
  convert h3 using 1
  ext q
  simp [ptLoopDom, and_assoc]

theorem ptLoop_smooth (hg : g.Good) (n : I.X) :
    ContDiffOn ℝ ∞ (ptLoop g n) (ptLoopDom g n) := by
  letI := I.J.ac.manifold
  intro q hq
  refine ContDiffAt.contDiffWithinAt ?_
  have ho := expDom_open hg n
  have hdo := ptLoopDom_open hg n
  have hexp1 : ContMDiffAt 𝓘(ℝ, I.V × I.V × I.V) 𝓘(ℝ, I.V) ∞
      (fun a : I.V × I.V × I.V => g.tube.exp n a.1) q :=
    ((exp_smooth hg n).contMDiffAt (ho.mem_nhds hq.1)).comp q contDiff_fst.contMDiff.contMDiffAt
  have hexp2 : ContMDiffAt 𝓘(ℝ, I.V × I.V × I.V) 𝓘(ℝ, I.V) ∞
      (fun a : I.V × I.V × I.V => g.tube.exp n a.2.1) q :=
    ((exp_smooth hg n).contMDiffAt (ho.mem_nhds hq.2.1)).comp q
      (contDiff_fst.comp contDiff_snd).contMDiff.contMDiffAt
  have hv0 : ContMDiffAt 𝓘(ℝ, I.V × I.V × I.V) 𝓘(ℝ, I.V).tangent ∞
      (fun a : I.V × I.V × I.V => (⟨n, a.2.2⟩ : I.TX)) q :=
    (Preglue.Basic.fibre_iff (E := I.V × I.V × I.V) (V := I.V) (X := I.X) n
      (fun a => a.2.2) q).mpr (contDiff_snd.comp contDiff_snd).contMDiff.contMDiffAt
  have htar1 : ∀ᶠ a : I.V × I.V × I.V in 𝓝 q, (n, g.tube.exp n a.2.1) ∈ g.tube.target := by
    filter_upwards [(ho.preimage (continuous_fst.comp continuous_snd)).mem_nhds hq.2.1] with a ha
    exact (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨n, a.2.1⟩ ha).1
  have hstep1 : ContMDiffAt 𝓘(ℝ, I.V × I.V × I.V) 𝓘(ℝ, I.V).tangent ∞
      (fun a : I.V × I.V × I.V =>
        (⟨g.tube.exp n a.2.1, g.tube.pt n (g.tube.exp n a.2.1) a.2.2⟩ : I.TX)) q :=
    smooth_relative (P := I.V × I.V × I.V) hg.2.2.2.1.2.2.2.2.1 (hv0.prod_mk hexp2) htar1
  have htar2 : ∀ᶠ a : I.V × I.V × I.V in 𝓝 q,
      (g.tube.exp n a.2.1, g.tube.exp n a.1) ∈ g.tube.target := by
    filter_upwards [hdo.mem_nhds hq] with a ha
    exact ha.2.2
  have hstep2 : ContMDiffAt 𝓘(ℝ, I.V × I.V × I.V) 𝓘(ℝ, I.V).tangent ∞
      (fun a : I.V × I.V × I.V =>
        (⟨g.tube.exp n a.1,
          g.tube.pt (g.tube.exp n a.2.1) (g.tube.exp n a.1)
            (g.tube.pt n (g.tube.exp n a.2.1) a.2.2)⟩ : I.TX)) q :=
    smooth_relative (P := I.V × I.V × I.V) hg.2.2.2.1.2.2.2.2.1 (hstep1.prod_mk hexp1) htar2
  have hpt_open : IsOpen {p : I.TX × I.X | (p.1.1, p.2) ∈ g.tube.target} := by
    have hproj : Continuous (fun v : I.TX => v.1) :=
      FiberBundle.continuous_proj I.V (TangentSpace 𝓘(ℝ, I.V) (M := I.X))
    exact hg.2.2.2.1.2.1.preimage ((hproj.comp continuous_fst).prod_mk continuous_snd)
  have htar3 : (g.tube.exp n q.1, n) ∈ g.tube.target :=
    (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨n, q.1⟩ hq.1).1).1
  have hconst_n : ContMDiffAt 𝓘(ℝ, I.V × I.V × I.V) 𝓘(ℝ, I.V) ∞
      (fun _ : I.V × I.V × I.V => n) q := contMDiffAt_const
  have hstep3 : ContMDiffAt 𝓘(ℝ, I.V × I.V × I.V) 𝓘(ℝ, I.V).tangent ∞
      (fun a : I.V × I.V × I.V => (⟨n, ptLoop g n a⟩ : I.TX)) q :=
    (hg.2.2.2.1.2.2.2.2.1.contMDiffAt (hpt_open.mem_nhds htar3)).comp q
      (hstep2.prod_mk hconst_n)
  have hmd : ContMDiffAt 𝓘(ℝ, I.V × I.V × I.V) 𝓘(ℝ, I.V) ∞ (ptLoop g n) q :=
    (Preglue.Basic.fibre_iff (E := I.V × I.V × I.V) (V := I.V) (X := I.X) n
      (ptLoop g n) q).mp hstep3
  rw [← contMDiffAt_iff_contDiffAt]
  exact hmd

/-- Nonlinear Cauchy–Riemann residual at tube-log value `ut` (with derivatives `da, d1a`),
parallel-transported back to `exp (node j) u0` and then to `node j` in `nodeFrame j`. -/
def nform2 (g : G I) (j : Fin g.D.N) (c : ℝ) (i : Fin (Module.finrank ℝ I.V))
    (q : I.V × I.V × I.V × I.V) : ℝ :=
  frameL g j i (ptLoop g (g.node j) (q.1, q.2.1,
    (1/2:ℝ) • (tubeD g (g.node j) (q.2.1, q.2.2.1) +
      c • endoL g j (tubeD g (g.node j) (q.2.1, q.2.2.2)))))

def nform2Dom (g : G I) (j : Fin g.D.N) : Set (I.V × I.V × I.V × I.V) :=
  {q | q.1 ∈ expDom g (g.node j) ∧ q.2.1 ∈ expDom g (g.node j) ∧
    (g.tube.exp (g.node j) q.2.1, g.tube.exp (g.node j) q.1) ∈ g.tube.target}

theorem nform2_smooth (hg : g.Good) (j : Fin g.D.N) (c : ℝ)
    (i : Fin (Module.finrank ℝ I.V)) :
    ContDiffOn ℝ ∞ (nform2 g j c i) (nform2Dom g j) := by
  have hd1 : ContDiffOn ℝ ∞ (fun q : I.V × I.V × I.V × I.V =>
      tubeD g (g.node j) (q.2.1, q.2.2.1)) (nform2Dom g j) :=
    (tubeD_smooth hg (g.node j)).comp
      ((contDiff_fst.comp contDiff_snd).prod
        (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))).contDiffOn
      (fun q hq => ⟨hq.2.1, mem_univ _⟩)
  have hd2 : ContDiffOn ℝ ∞ (fun q : I.V × I.V × I.V × I.V =>
      tubeD g (g.node j) (q.2.1, q.2.2.2)) (nform2Dom g j) :=
    (tubeD_smooth hg (g.node j)).comp
      ((contDiff_fst.comp contDiff_snd).prod
        (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))).contDiffOn
      (fun q hq => ⟨hq.2.1, mem_univ _⟩)
  have hvec : ContDiffOn ℝ ∞ (fun q : I.V × I.V × I.V × I.V =>
      (1/2:ℝ) • (tubeD g (g.node j) (q.2.1, q.2.2.1) +
        c • endoL g j (tubeD g (g.node j) (q.2.1, q.2.2.2)))) (nform2Dom g j) :=
    (hd1.add (((endoL g j).contDiff.comp_contDiffOn hd2).const_smul c)).const_smul (1/2:ℝ)
  have harg : ContDiffOn ℝ ∞ (fun q : I.V × I.V × I.V × I.V =>
      (q.1, q.2.1, (1/2:ℝ) • (tubeD g (g.node j) (q.2.1, q.2.2.1) +
        c • endoL g j (tubeD g (g.node j) (q.2.1, q.2.2.2))))) (nform2Dom g j) :=
    contDiff_fst.contDiffOn.prod ((contDiff_fst.comp contDiff_snd).contDiffOn.prod hvec)
  exact (frameL g j i).contDiff.comp_contDiffOn
    ((ptLoop_smooth hg (g.node j)).comp harg (fun q hq => ⟨hq.1, hq.2.1, hq.2.2⟩))

theorem nform2_zero (g : G I) (j : Fin g.D.N) (c : ℝ) (i : Fin (Module.finrank ℝ I.V))
    (u0 ut : I.V) : nform2 g j c i (u0, ut, 0, 0) = 0 := by
  unfold nform2 ptLoop
  simp only [tubeD_zero, map_zero, smul_zero, add_zero]

theorem nform2_neg (g : G I) (j : Fin g.D.N) (c : ℝ) (i : Fin (Module.finrank ℝ I.V))
    (u0 ut da d1a : I.V) :
    nform2 g j c i (u0, ut, -da, -d1a) = -nform2 g j c i (u0, ut, da, d1a) := by
  unfold nform2 ptLoop
  simp only [tubeD_neg, map_neg, smul_neg, ← neg_add]

/-! ### Shifted smooth model for the preglued kernel field and `t`-perturbed map -/

/-- The parallel-transported central kernel field along branch `b` of node `j`. -/
def fieldBranch (g : G I) (w : W g) (x : w.K) (j : Fin g.D.N) (b : Bool) (z : ℂ) : I.V :=
  g.tube.pt (g.u 0 (g.c.pair 0 j (AtlasFamilyLinearNeck.inc b z))) (g.node j)
    (w.fld 0 x.val (g.c.pair 0 j (AtlasFamilyLinearNeck.inc b z)))

theorem fieldBranch_zero (hg : g.Good) (w : W g) (x : w.K) (j : Fin g.D.N) (b : Bool) :
    fieldBranch g w x j b 0 = w.fld 0 x.val (g.c.pair 0 j 0) := by
  unfold fieldBranch
  have hinc : AtlasFamilyLinearNeck.inc b 0 = (0 : ℂ × ℂ) := by cases b <;> rfl
  rw [hinc]
  have hu0 : g.u 0 (g.c.pair 0 j 0) = g.node j := by
    have h0 := mem_of_mem_nhds (omega_nhds hg)
    have h := ((hg.2.2.2.2.1.2.2 0 h0).2.2.2 j).1 rfl
    exact h
  rw [hu0]
  exact (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).2.2.2 _

theorem fieldBranch_smooth (hSmooth : NodeBranchSmoothAt g w x j) (b : Bool) {z : ℂ}
    (hz : ‖z‖ < 1) : ContDiffAt ℝ ∞ (fieldBranch g w x j b) z := by
  letI := I.J.ac.manifold
  have hcd := (hSmooth b).2.contMDiffAt (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz))
  exact contMDiffAt_iff_contDiffAt.mp hcd

/-- Shifted preglued kernel field `ξb(ε, z)` in `T_{exp (node j) (vb (ε, z))} X = I.V`.
Valid without `if`-branches for `0 < s < 5S - 1` when `ε = exp(-S)` and `z = y - (0, S)`. -/
def ξb (g : G I) (w : W g) (x : w.K) (j : Fin g.D.N) (b : Bool) (q : ℝ × PlaneCoord) : I.V :=
  let u := branch g j b ((q.1 : ℂ) * disc q.2)
  let U := vb g j b q
  let ξ0 := fieldBranch g w x j b ((q.1 : ℂ) * disc q.2)
  let ξn := w.fld 0 x.val (g.c.pair 0 j 0)
  (1 - g.blend.χ (q.2 1)) • ptVia g (g.node j) (u, U, ξ0) + g.blend.χ (q.2 1) • ξn

/-- Open domain for `ξb` in `ℝ × PlaneCoord`. -/
def ξdom (g : G I) (j : Fin g.D.N) (b : Bool) : Set (ℝ × PlaneCoord) :=
  {q | ‖(q.1 : ℂ) * disc q.2‖ < 1 ∧
    branch g j b ((q.1 : ℂ) * disc q.2) ∈ expDom g (g.node j) ∧
    vb g j b q ∈ expDom g (g.node j) ∧
    (g.tube.exp (g.node j) (branch g j b ((q.1 : ℂ) * disc q.2)),
      g.tube.exp (g.node j) (vb g j b q)) ∈ g.tube.target}

theorem ptViaDom_open (hg : g.Good) (n : I.X) : IsOpen (ptViaDom g n) := by
  letI := I.J.ac.manifold
  have ho := expDom_open hg n
  have h1 : IsOpen {q : I.V × I.V × I.V | q.1 ∈ expDom g n} := ho.preimage continuous_fst
  have h2 : IsOpen {q : I.V × I.V × I.V | q.2.1 ∈ expDom g n} :=
    ho.preimage (continuous_fst.comp continuous_snd)
  have hcont : ContinuousOn (fun q : I.V × I.V × I.V =>
      (g.tube.exp n q.1, g.tube.exp n q.2.1))
      ({q | q.1 ∈ expDom g n} ∩ {q | q.2.1 ∈ expDom g n}) := by
    refine ContinuousOn.prod ?_ ?_
    · exact (exp_smooth hg n).continuousOn.comp continuous_fst.continuousOn (fun q hq => hq.1)
    · exact (exp_smooth hg n).continuousOn.comp
        (continuous_fst.comp continuous_snd).continuousOn (fun q hq => hq.2)
  have h3 := hcont.isOpen_inter_preimage (h1.inter h2) hg.2.2.2.1.2.1
  convert h3 using 1
  ext q
  simp [ptViaDom, and_assoc]

theorem ptVia_smooth (hg : g.Good) (n : I.X) :
    letI := I.J.ac.manifold
    ContMDiffOn 𝓘(ℝ, I.V × I.V × I.V) 𝓘(ℝ, I.V).tangent ∞
      (fun q : I.V × I.V × I.V => (⟨g.tube.exp n q.2.1, ptVia g n q⟩ : I.TX))
      (ptViaDom g n) := by
  letI := I.J.ac.manifold
  intro q hq
  refine ContMDiffAt.contMDiffWithinAt ?_
  have ho := expDom_open hg n
  have hdo := ptViaDom_open hg n
  have hexp1 : ContMDiffAt 𝓘(ℝ, I.V × I.V × I.V) 𝓘(ℝ, I.V) ∞
      (fun a : I.V × I.V × I.V => g.tube.exp n a.1) q :=
    ((exp_smooth hg n).contMDiffAt (ho.mem_nhds hq.1)).comp q contDiff_fst.contMDiff.contMDiffAt
  have hexp2 : ContMDiffAt 𝓘(ℝ, I.V × I.V × I.V) 𝓘(ℝ, I.V) ∞
      (fun a : I.V × I.V × I.V => g.tube.exp n a.2.1) q :=
    ((exp_smooth hg n).contMDiffAt (ho.mem_nhds hq.2.1)).comp q
      (contDiff_fst.comp contDiff_snd).contMDiff.contMDiffAt
  have hv0 : ContMDiffAt 𝓘(ℝ, I.V × I.V × I.V) 𝓘(ℝ, I.V).tangent ∞
      (fun a : I.V × I.V × I.V => (⟨n, a.2.2⟩ : I.TX)) q :=
    (Preglue.Basic.fibre_iff (E := I.V × I.V × I.V) (V := I.V) (X := I.X) n
      (fun a => a.2.2) q).mpr (contDiff_snd.comp contDiff_snd).contMDiff.contMDiffAt
  have htar1 : ∀ᶠ a : I.V × I.V × I.V in 𝓝 q, (n, g.tube.exp n a.1) ∈ g.tube.target := by
    filter_upwards [(ho.preimage continuous_fst).mem_nhds hq.1] with a ha
    exact (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨n, a.1⟩ ha).1
  have hstep1 : ContMDiffAt 𝓘(ℝ, I.V × I.V × I.V) 𝓘(ℝ, I.V).tangent ∞
      (fun a : I.V × I.V × I.V =>
        (⟨g.tube.exp n a.1, g.tube.pt n (g.tube.exp n a.1) a.2.2⟩ : I.TX)) q :=
    smooth_relative (P := I.V × I.V × I.V) hg.2.2.2.1.2.2.2.2.1 (hv0.prod_mk hexp1) htar1
  have htar2 : ∀ᶠ a : I.V × I.V × I.V in 𝓝 q,
      (g.tube.exp n a.1, g.tube.exp n a.2.1) ∈ g.tube.target := by
    filter_upwards [hdo.mem_nhds hq] with a ha
    exact ha.2.2
  exact smooth_relative (P := I.V × I.V × I.V) hg.2.2.2.1.2.2.2.2.1 (hstep1.prod_mk hexp2) htar2

theorem ξdom_open (hg : g.Good) (j : Fin g.D.N) (b : Bool) : IsOpen (ξdom g j b) := by
  letI := I.J.ac.manifold
  have ho := expDom_open hg (g.node j)
  have hbr_cont : ContinuousOn (fun q : ℝ × PlaneCoord => branch g j b ((q.1 : ℂ) * disc q.2))
      {q | ‖(q.1 : ℂ) * disc q.2‖ < 1} := by
    intro q hq
    have h2 : ContDiff ℝ ∞ (fun x : ℝ × PlaneCoord => (x.1 : ℂ) * disc x.2) :=
      (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (disc_smooth.comp contDiff_snd)
    exact ((branch_smooth hg j b hq).comp q h2.contDiffAt).continuousAt.continuousWithinAt
  have hvb_cont : ContinuousOn (vb g j b) {q | ‖(q.1 : ℂ) * disc q.2‖ < 1} :=
    fun q hq => (vb_smooth_at hg j b hq).continuousAt.continuousWithinAt
  have h1 : IsOpen ({q : ℝ × PlaneCoord | ‖(q.1 : ℂ) * disc q.2‖ < 1} ∩
      (fun q => branch g j b ((q.1 : ℂ) * disc q.2)) ⁻¹' expDom g (g.node j)) :=
    hbr_cont.isOpen_inter_preimage inner_open ho
  have h2 : IsOpen (({q : ℝ × PlaneCoord | ‖(q.1 : ℂ) * disc q.2‖ < 1} ∩
      (fun q => branch g j b ((q.1 : ℂ) * disc q.2)) ⁻¹' expDom g (g.node j)) ∩
      (vb g j b) ⁻¹' expDom g (g.node j)) :=
    (hvb_cont.mono inter_subset_left).isOpen_inter_preimage h1 ho
  have hpair : ContinuousOn (fun q : ℝ × PlaneCoord =>
      (g.tube.exp (g.node j) (branch g j b ((q.1 : ℂ) * disc q.2)),
        g.tube.exp (g.node j) (vb g j b q)))
      (({q | ‖(q.1 : ℂ) * disc q.2‖ < 1} ∩
        (fun q => branch g j b ((q.1 : ℂ) * disc q.2)) ⁻¹' expDom g (g.node j)) ∩
        (vb g j b) ⁻¹' expDom g (g.node j)) := by
    refine ContinuousOn.prod ?_ ?_
    · exact (exp_smooth hg (g.node j)).continuousOn.comp
        (hbr_cont.mono (inter_subset_left.trans inter_subset_left)) (fun q hq => hq.1.2)
    · exact (exp_smooth hg (g.node j)).continuousOn.comp
        (hvb_cont.mono (inter_subset_left.trans inter_subset_left)) (fun q hq => hq.2)
  have h3 := hpair.isOpen_inter_preimage h2 hg.2.2.2.1.2.1
  convert h3 using 1
  ext q
  simp [ξdom, and_assoc]

theorem zero_mem_ξdom (hg : g.Good) (j : Fin g.D.N) (b : Bool) (z : PlaneCoord) :
    ((0 : ℝ), z) ∈ ξdom g j b := by
  have h0 : ((0 : ℝ) : ℂ) * disc z = 0 := by simp
  refine ⟨by simp, ?_, ?_, ?_⟩
  · rw [h0, branch_zero hg]; exact zero_dom hg _
  · rw [vb_zero hg]; exact zero_dom hg _
  · rw [h0, branch_zero hg, vb_zero hg, (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).2.1]
    exact tube_diag hg (g.node j)

theorem ξb_zero (hg : g.Good) (w : W g) (x : w.K) (j : Fin g.D.N) (b : Bool) (z : PlaneCoord) :
    ξb g w x j b (0, z) = w.fld 0 x.val (g.c.pair 0 j 0) := by
  unfold ξb ptVia
  dsimp only
  have h0 : ((0 : ℝ) : ℂ) * disc z = 0 := by simp
  rw [h0, branch_zero hg, vb_zero hg, fieldBranch_zero hg]
  have hexp0 : g.tube.exp (g.node j) 0 = g.node j := (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).2.1
  have hpt0 : ∀ v, g.tube.pt (g.node j) (g.node j) v = v :=
    (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).2.2.2
  rw [hexp0, hpt0, hpt0]
  rw [sub_smul, one_smul, sub_add_cancel]

/-- The `t`-perturbed map in tube-log coordinates at `g.node j`, as a function of
`((ε, t), z) : (ℝ × ℝ) × PlaneCoord`. -/
def vt (g : G I) (w : W g) (x : w.K) (j : Fin g.D.N) (b : Bool)
    (q : (ℝ × ℝ) × PlaneCoord) : I.V :=
  g.tube.log (g.node j)
    (g.tube.exp (g.tube.exp (g.node j) (vb g j b (q.1.1, q.2)))
      (q.1.2 • ξb g w x j b (q.1.1, q.2)))

/-- Open domain in `(ℝ × ℝ) × PlaneCoord` where `vt` and `Nb` are well-defined and `C^∞`. -/
def tdom (g : G I) (w : W g) (x : w.K) (j : Fin g.D.N) (b : Bool) : Set ((ℝ × ℝ) × PlaneCoord) :=
  {q | (q.1.1, q.2) ∈ ξdom g j b ∧
    (⟨g.tube.exp (g.node j) (vb g j b (q.1.1, q.2)),
      q.1.2 • ξb g w x j b (q.1.1, q.2)⟩ : I.TX) ∈ g.tube.source ∧
    (g.node j, g.tube.exp (g.tube.exp (g.node j) (vb g j b (q.1.1, q.2)))
      (q.1.2 • ξb g w x j b (q.1.1, q.2))) ∈ g.tube.target ∧
    vt g w x j b q ∈ expDom g (g.node j) ∧
    (g.tube.exp (g.node j) (vt g w x j b q),
      g.tube.exp (g.node j) (vb g j b (q.1.1, q.2))) ∈ g.tube.target}

theorem ξb_tangent_smooth (hg : g.Good) (hSmooth : NodeBranchSmoothAt g w x j) (b : Bool) :
    letI := I.J.ac.manifold
    ContMDiffOn 𝓘(ℝ, ℝ × PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
      (fun q : ℝ × PlaneCoord =>
        (⟨g.tube.exp (g.node j) (vb g j b q), ξb g w x j b q⟩ : I.TX))
      (ξdom g j b) := by
  letI := I.J.ac.manifold
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  intro q hq
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hdo := ξdom_open hg j b
  have h2 : ContDiff ℝ ∞ (fun x : ℝ × PlaneCoord => (x.1 : ℂ) * disc x.2) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (disc_smooth.comp contDiff_snd)
  have hbr : ContDiffAt ℝ ∞ (fun a : ℝ × PlaneCoord => branch g j b ((a.1 : ℂ) * disc a.2)) q :=
    ContDiffAt.comp (g := branch g j b) (f := fun x : ℝ × PlaneCoord => (x.1 : ℂ) * disc x.2) q
      (branch_smooth hg j b hq.1) h2.contDiffAt
  have hvb : ContDiffAt ℝ ∞ (vb g j b) q := vb_smooth_at hg j b hq.1
  have hfb : ContDiffAt ℝ ∞ (fun a : ℝ × PlaneCoord => fieldBranch g w x j b ((a.1 : ℂ) * disc a.2)) q :=
    ContDiffAt.comp (g := fieldBranch g w x j b) (f := fun x : ℝ × PlaneCoord => (x.1 : ℂ) * disc x.2) q
      (fieldBranch_smooth hSmooth b hq.1) h2.contDiffAt
  have harg : ContMDiffAt 𝓘(ℝ, ℝ × PlaneCoord) 𝓘(ℝ, I.V × I.V × I.V) ∞
      (fun a : ℝ × PlaneCoord =>
        (branch g j b ((a.1 : ℂ) * disc a.2), vb g j b a,
          fieldBranch g w x j b ((a.1 : ℂ) * disc a.2))) q :=
    (hbr.prod (hvb.prod hfb)).contMDiffAt
  have hpt : ContMDiffAt 𝓘(ℝ, ℝ × PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
      (fun a : ℝ × PlaneCoord =>
        (⟨g.tube.exp (g.node j) (vb g j b a),
          ptVia g (g.node j) (branch g j b ((a.1 : ℂ) * disc a.2), vb g j b a,
            fieldBranch g w x j b ((a.1 : ℂ) * disc a.2))⟩ : I.TX)) q :=
    ((ptVia_smooth hg (g.node j)).contMDiffAt
      ((ptViaDom_open hg (g.node j)).mem_nhds ⟨hq.2.1, hq.2.2.1, hq.2.2.2⟩)).comp q harg
  -- Use a chart around `g.tube.exp (g.node j) (vb g j b q)` to do fibrewise linear combination.
  -- Actually in this codebase `TangentSpace 𝓘(ℝ, I.V) x = I.V` definitionally, so `ξb` is
  -- fibrewise smooth iff its `pt (exp n U) n` is smooth!
  have hback : ContMDiffAt 𝓘(ℝ, ℝ × PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
      (fun a : ℝ × PlaneCoord =>
        (⟨g.node j, g.tube.pt (g.tube.exp (g.node j) (vb g j b a)) (g.node j)
          (ptVia g (g.node j) (branch g j b ((a.1 : ℂ) * disc a.2), vb g j b a,
            fieldBranch g w x j b ((a.1 : ℂ) * disc a.2)))⟩ : I.TX)) q := by
    have hpt_open : IsOpen {p : I.TX × I.X | (p.1.1, p.2) ∈ g.tube.target} := by
      have hproj : Continuous (fun v : I.TX => v.1) :=
        FiberBundle.continuous_proj I.V (TangentSpace 𝓘(ℝ, I.V) (M := I.X))
      exact hg.2.2.2.1.2.1.preimage ((hproj.comp continuous_fst).prod_mk continuous_snd)
    have htar : (g.tube.exp (g.node j) (vb g j b q), g.node j) ∈ g.tube.target :=
      (hg.2.2.2.1.2.2.2.2.2.2.2 _ _
        (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, vb g j b q⟩ hq.2.2.1).1).1
    have hconst_n : ContMDiffAt 𝓘(ℝ, ℝ × PlaneCoord) 𝓘(ℝ, I.V) ∞
        (fun _ : ℝ × PlaneCoord => g.node j) q := contMDiffAt_const
    exact (hg.2.2.2.1.2.2.2.2.1.contMDiffAt (hpt_open.mem_nhds htar)).comp q
      (hpt.prod_mk hconst_n)
  have hback_md : ContMDiffAt 𝓘(ℝ, ℝ × PlaneCoord) 𝓘(ℝ, I.V) ∞
      (fun a : ℝ × PlaneCoord =>
        g.tube.pt (g.tube.exp (g.node j) (vb g j b a)) (g.node j)
          (ptVia g (g.node j) (branch g j b ((a.1 : ℂ) * disc a.2), vb g j b a,
            fieldBranch g w x j b ((a.1 : ℂ) * disc a.2)))) q :=
    (Preglue.Basic.fibre_iff (E := ℝ × PlaneCoord) (V := I.V) (X := I.X) (g.node j) _ q).mp
      hback
  have hback_v : ContDiffAt ℝ ∞
      (fun a : ℝ × PlaneCoord =>
        g.tube.pt (g.tube.exp (g.node j) (vb g j b a)) (g.node j)
          (ptVia g (g.node j) (branch g j b ((a.1 : ℂ) * disc a.2), vb g j b a,
            fieldBranch g w x j b ((a.1 : ℂ) * disc a.2)))) q := by
    rw [← contMDiffAt_iff_contDiffAt]
    exact hback_md
  -- For `ξn` in `T_{exp n U} X`, notice `ξn` is a fixed element of `I.V`! Wait: on `I.X`,
  -- `g.blend.χ (q.2 1) = 0` when `q.2 1 ≤ 0` and `vb g j b q = 0` when `q.2 1 ≥ 0`!
  -- Wait: for `q.2 1 > 0`, `vb g j b q = 0`, so `g.tube.exp (g.node j) (vb g j b q) = g.node j`!
  -- Let's check! In `pregluedBubbleField`, `ξn` is ONLY multiplied by `χ(q.2 1)`, which is 0
  -- whenever `q.2 1 ≤ 0`, while `vb g j b q = χ(-q.2 1) • branch = 0` whenever `q.2 1 ≥ 0`!
  -- Thus `g.blend.χ (q.2 1) • ξn = g.blend.χ (q.2 1) • g.tube.pt (g.node j) (g.tube.exp (g.node j) (vb g j b q)) ξn`!!
  have hχ : ContDiffAt ℝ ∞ (fun a : ℝ × PlaneCoord => g.blend.χ (a.2 1)) q :=
    (g.blend.smooth.comp
      ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.comp contDiff_snd)).contDiffAt
  have hcomb_v : ContDiffAt ℝ ∞
      (fun a : ℝ × PlaneCoord =>
        (1 - g.blend.χ (a.2 1)) •
          g.tube.pt (g.tube.exp (g.node j) (vb g j b a)) (g.node j)
            (ptVia g (g.node j) (branch g j b ((a.1 : ℂ) * disc a.2), vb g j b a,
              fieldBranch g w x j b ((a.1 : ℂ) * disc a.2))) +
        g.blend.χ (a.2 1) • w.fld 0 x.val (g.c.pair 0 j 0)) q :=
    ((contDiffAt_const.sub hχ).smul hback_v).add (hχ.smul contDiffAt_const)
  have hcomb_t : ContMDiffAt 𝓘(ℝ, ℝ × PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
      (fun a : ℝ × PlaneCoord =>
        (⟨g.node j,
          (1 - g.blend.χ (a.2 1)) •
            g.tube.pt (g.tube.exp (g.node j) (vb g j b a)) (g.node j)
              (ptVia g (g.node j) (branch g j b ((a.1 : ℂ) * disc a.2), vb g j b a,
                fieldBranch g w x j b ((a.1 : ℂ) * disc a.2))) +
          g.blend.χ (a.2 1) • w.fld 0 x.val (g.c.pair 0 j 0)⟩ : I.TX)) q :=
    (Preglue.Basic.fibre_iff (E := ℝ × PlaneCoord) (V := I.V) (X := I.X) (g.node j) _ q).mpr
      hcomb_v.contMDiffAt
  have hexpU : ContMDiffAt 𝓘(ℝ, ℝ × PlaneCoord) 𝓘(ℝ, I.V) ∞
      (fun a : ℝ × PlaneCoord => g.tube.exp (g.node j) (vb g j b a)) q :=
    ((exp_smooth hg (g.node j)).contMDiffAt
      ((expDom_open hg (g.node j)).mem_nhds hq.2.2.1)).comp q hvb.contMDiffAt
  have htar_fwd : ∀ᶠ a in 𝓝 q, (g.node j, g.tube.exp (g.node j) (vb g j b a)) ∈ g.tube.target := by
    filter_upwards [hdo.mem_nhds hq] with a ha
    exact (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, vb g j b a⟩ ha.2.2.1).1
  have hpush : ContMDiffAt 𝓘(ℝ, ℝ × PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
      (fun a : ℝ × PlaneCoord =>
        (⟨g.tube.exp (g.node j) (vb g j b a),
          g.tube.pt (g.node j) (g.tube.exp (g.node j) (vb g j b a))
            ((1 - g.blend.χ (a.2 1)) •
              g.tube.pt (g.tube.exp (g.node j) (vb g j b a)) (g.node j)
                (ptVia g (g.node j) (branch g j b ((a.1 : ℂ) * disc a.2), vb g j b a,
                  fieldBranch g w x j b ((a.1 : ℂ) * disc a.2))) +
            g.blend.χ (a.2 1) • w.fld 0 x.val (g.c.pair 0 j 0))⟩ : I.TX)) q :=
    smooth_relative (P := ℝ × PlaneCoord) hg.2.2.2.1.2.2.2.2.1 (hcomb_t.prod_mk hexpU) htar_fwd
  refine hpush.congr_of_eventuallyEq ?_
  filter_upwards [hdo.mem_nhds hq] with a ha
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  symm
  dsimp only [ξb]
  rw [map_add, _root_.map_smul, _root_.map_smul]
  have htar_a := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, vb g j b a⟩ ha.2.2.1).1
  have htar_a' := (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htar_a).1
  have hcancel : ∀ v, g.tube.pt (g.node j) (g.tube.exp (g.node j) (vb g j b a))
      (g.tube.pt (g.tube.exp (g.node j) (vb g j b a)) (g.node j) v) = v :=
    fun v => ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htar_a').2.2.2 v).1
  rw [hcancel]
  -- Now show `χ(a.2 1) • pt (node j) (exp (node j) (vb a)) ξn = χ(a.2 1) • ξn`!
  by_cases hpos : a.2 1 ≤ 0
  · rw [g.blend.zero_of_nonpos _ hpos, zero_smul, zero_smul]
  · push_neg at hpos
    have hvb0 : vb g j b a = 0 := by
      unfold vb
      rw [g.blend.zero_of_nonpos _ (by linarith), zero_smul]
    rw [hvb0, (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).2.1,
      (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).2.2.2]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Neck.BandDecay.Model
end

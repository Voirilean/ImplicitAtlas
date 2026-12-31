import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core.Expression
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Surface

/-! Smoothness of the tube coordinates and of the two branches at a node. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.GW.AtlasFamilyResidual
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Lin.Core
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.NeckGeom

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

local instance modTop (I : Context) : TopologicalSpace I.Mod := I.τ I.B
local instance zTop (I : Context) : TopologicalSpace I.Z := paramTopology (FinFam I.data (I.B \ I.A))

variable {I : Context} {g : G I}

def expDom (g : G I) (n : I.X) : Set I.V := {x | (⟨n,x⟩ : I.TX) ∈ g.tube.source}

theorem expDom_open (hg : g.Good) (n : I.X) : IsOpen (expDom g n) := by
  letI := I.J.ac.manifold
  have hfib : ContMDiff 𝓘(ℝ,I.V) 𝓘(ℝ,I.V).tangent ∞ (fun x : I.V => (⟨n,x⟩ : I.TX)) := fun x =>
    (Preglue.Basic.fibre_iff (E := I.V) (V := I.V) (X := I.X) n (fun y : I.V => y) x).mpr
      contMDiffAt_id
  exact hg.2.2.2.1.1.preimage hfib.continuous

theorem exp_smooth (hg : g.Good) (n : I.X) :
    letI := I.J.ac.manifold
    ContMDiffOn 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) ∞ (g.tube.exp n) (expDom g n) := by
  letI := I.J.ac.manifold
  have hfib : ContMDiff 𝓘(ℝ,I.V) 𝓘(ℝ,I.V).tangent ∞ (fun x : I.V => (⟨n,x⟩ : I.TX)) := fun x =>
    (Preglue.Basic.fibre_iff (E := I.V) (V := I.V) (X := I.X) n (fun y : I.V => y) x).mpr
      contMDiffAt_id
  exact hg.2.2.2.1.2.2.1.comp hfib.contMDiffOn (fun x hx => hx)

/-- The derivative of the tube map, transported back to the centre. -/
def tubeD (g : G I) (n : I.X) (q : I.V × I.V) : I.V :=
  letI := I.J.ac.manifold
  g.tube.pt (g.tube.exp n q.1) n (mfderiv 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) (g.tube.exp n) q.1 q.2)

theorem tubeD_smooth (hg : g.Good) (n : I.X) :
    ContDiffOn ℝ ∞ (tubeD g n) (expDom g n ×ˢ univ) := by
  letI := I.J.ac.manifold
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  intro q hq
  refine ContDiffAt.contDiffWithinAt ?_
  have ho := expDom_open hg n
  have h1 := tangent_apply (P := I.V × I.V) (E := I.V) (V := I.V) (M := I.V) (W := I.X) ho
    (exp_smooth hg n) (p := q)
    (v := fun a : I.V × I.V => (⟨a.1, a.2⟩ : TangentBundle 𝓘(ℝ,I.V) I.V)) hq.1
    (tangent_make contDiffAt_fst contDiffAt_snd)
  have htar : ∀ᶠ a : I.V × I.V in 𝓝 q, (g.tube.exp n a.1, n) ∈ g.tube.target := by
    filter_upwards [(ho.preimage continuous_fst).mem_nhds hq.1] with a ha
    have h2 := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨n,a.1⟩ ha).1
    exact (hg.2.2.2.1.2.2.2.2.2.2.2 n _ h2).1
  have h3 := smooth_relative (P := I.V × I.V) hg.2.2.2.1.2.2.2.2.1
    (h1.prod_mk (contMDiffAt_const (c := n))) htar
  exact contMDiffAt_iff_contDiffAt.mp
    ((Preglue.Basic.fibre_iff (E := I.V × I.V) (V := I.V) (X := I.X) n (tubeD g n) q).mp h3)

theorem tubeD_neg (g : G I) (n : I.X) (x w : I.V) : tubeD g n (x, -w) = -tubeD g n (x, w) := by
  letI := I.J.ac.manifold
  unfold tubeD
  have h : mfderiv 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) (g.tube.exp n) x (-w) =
      -(mfderiv 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) (g.tube.exp n) x w) := map_neg _ w
  exact (congrArg _ h).trans (map_neg _ _)

theorem tubeD_zero (g : G I) (n : I.X) (x : I.V) : tubeD g n (x, 0) = 0 := by
  letI := I.J.ac.manifold
  unfold tubeD
  have h : mfderiv 𝓘(ℝ,I.V) 𝓘(ℝ,I.V) (g.tube.exp n) x 0 = 0 := map_zero _
  exact (congrArg _ h).trans (map_zero _)

/-- The branch `b` of the central map at node `j`, in tube coordinates. -/
def branch (g : G I) (j : Fin g.D.N) (b : Bool) (t : ℂ) : I.V :=
  g.tube.log (g.node j) (g.u 0 (g.c.pair 0 j (Preglue.Basic.inc b t)))

theorem zero_dom (hg : g.Good) (n : I.X) : (0 : I.V) ∈ expDom g n :=
  (hg.2.2.2.1.2.2.2.2.2.1 n).1

theorem branch_zero (hg : g.Good) (j : Fin g.D.N) (b : Bool) : branch g j b 0 = 0 := by
  unfold branch
  rw [Preglue.Basic.inc_zero]
  change g.tube.log (g.node j) (g.node j) = 0
  have h0 := hg.2.2.2.1.2.2.2.2.2.1 (g.node j)
  have h := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, 0⟩ h0.1).2
  change g.tube.log (g.node j) (g.tube.exp (g.node j) 0) = 0 at h
  rwa [h0.2.1] at h

theorem end_zero (hg : g.Good) (j : Fin g.D.N) (b : Bool) {y : PlaneCoord} (hy : -1/4 < y 1) :
    g.c.endPt 0 j b y = g.c.pair 0 j (Preglue.Basic.inc b (disc y)) := by
  have h0 := mem_of_mem_nhds (omega_nhds hg)
  have hwide : y ∈ wide ((0 : g.D.P).1 j) := ⟨hy, Or.inl rfl⟩
  rw [((((hg.2.2.1.2 0 h0).2.2 j).2.2.2 b).2 y hwide).1]
  change g.c.pair 0 j (box 0 b y) = _
  rw [Preglue.Basic.box_zero]

theorem old_eq_branch (hg : g.Good) (j : Fin g.D.N) (b : Bool) {y : PlaneCoord}
    (hy : -1/4 < y 1) : g.old j b (y 1, y 0) = branch g j b (disc y) := by
  change g.tube.log (g.node j) (g.u 0 (g.c.endPt 0 j b (plane (y 1) (y 0)))) = _
  rw [Preglue.Basic.plane_eta, end_zero hg j b hy]
  rfl

theorem branch_target (hg : g.Good) (j : Fin g.D.N) (b : Bool) {t : ℂ} (ht : ‖t‖ < 1) :
    (g.node j, g.u 0 (g.c.pair 0 j (Preglue.Basic.inc b t))) ∈ g.tube.target := by
  have h0 := mem_of_mem_nhds (omega_nhds hg)
  by_cases hz : t = 0
  · rw [hz, Preglue.Basic.inc_zero]
    exact tube_diag hg _
  obtain ⟨y, hy, hy1⟩ := Preglue.Basic.disc_surj hz
  have hpos : 0 < y 1 := by
    rw [hy1]
    have := Real.log_neg (norm_pos_iff.mpr hz) ht
    linarith
  have hvalid : valid ((0 : g.D.P).1 j) (y 1) := ⟨hpos.le, Or.inl rfl⟩
  have hend : g.c.endPt 0 j b y = g.c.pair 0 j (Preglue.Basic.inc b t) := by
    rw [end_zero hg j b (by linarith), hy]
  have hP := ((hg.2.2.2.2.1.2.2 0 h0).2.2.2 j).2 b y hvalid
  have hx : g.u 0 (g.c.endPt 0 j b y) = g.tube.exp (g.node j) (g.flat 0 j b (y 1, y 0)) := hP.1
  have hsrc : (⟨g.node j, g.flat 0 j b (y 1, y 0)⟩ : I.TX) ∈ g.tube.source := hP.2.1
  have h1 := (hg.2.2.2.1.2.2.2.2.2.2.1 _ hsrc).1
  change (g.node j, g.tube.exp (g.node j) (g.flat 0 j b (y 1, y 0))) ∈ g.tube.target at h1
  rw [← hx, hend] at h1
  exact h1

theorem branch_smooth (hg : g.Good) (j : Fin g.D.N) (b : Bool) {t : ℂ} (ht : ‖t‖ < 1) :
    ContDiffAt ℝ ∞ (branch g j b) t := by
  letI := I.J.ac.manifold
  have h0 := mem_of_mem_nhds (omega_nhds hg)
  have ht2 : ‖t‖ < 2 := lt_trans ht one_lt_two
  have h01 : (0 : g.D.P).1 j = 0 := rfl
  haveI : T2Space g.D.S.P.T := g.D.S.P.geom.total_hausdorff
  let N0 := g.D.norm 0
  have hU0 : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) ∞ (fun z => g.u 0 (N0.ν z)) :=
    (hg.2.2.2.2.1.2.2 0 h0).1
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
  set O : Set N0.surface.carrier := N0.ν ⁻¹' (g.c.pair 0 j '' ann 0 2) with hOdef
  have hO : IsOpen O := hQ.preimage N0.continuous
  have hm : Preglue.Basic.inc b t ∈ ann 0 2 := Preglue.Basic.inc_mem ht2
  have hζO : ζ ∈ O := ⟨_, hm, hζ.symm⟩
  have hgzs : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ × ℂ) ∞ (fun z => g.c.xy j (N0.ν z).val) O :=
    (hg.2.2.1.1 j).1.comp N0.smooth.contMDiffOn (by
      rintro z ⟨w, hw', e⟩; exact ⟨0, h0, w, hw', congrArg Subtype.val e⟩)
  set f : N0.surface.carrier → ℂ := fun z => Preglue.Basic.cmp b (g.c.xy j (N0.ν z).val)
    with hfdef
  have hfs : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ f O :=
    (Preglue.Basic.contDiff_cmp b).contMDiff.comp_contMDiffOn hgzs
  have hfζ : f ζ = t := by
    change Preglue.Basic.cmp b (g.c.xy j (N0.ν ζ).val) = t
    rw [hζ, hgP _ hm, Preglue.Basic.cmp_inc]
  have hPb : ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ)) ∞
      (fun s => (g.c.pair 0 j (Preglue.Basic.inc b s)).val) (Metric.ball 0 2) := by
    have h1 : ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,g.D.P × (ℂ × ℂ)) ∞
        (fun s : ℂ => ((0 : g.D.P), Preglue.Basic.inc b s)) :=
      (contDiff_const.prod (Preglue.Basic.contDiff_inc b)).contMDiff
    exact (hg.2.2.1.1 j).2.comp h1.contMDiffOn
      (fun s hs => ⟨h0, Preglue.Basic.inc_mem (mem_ball_zero_iff.mp hs)⟩)
  have heq : (fun z => (N0.ν z).val) =ᶠ[𝓝 ζ]
      (fun s => (g.c.pair 0 j (Preglue.Basic.inc b s)).val) ∘ f := by
    filter_upwards [hO.mem_nhds hζO, haxis] with z hzO hz0
    obtain ⟨w, hw', e⟩ := hzO
    have hgw : g.c.xy j (N0.ν z).val = w := by rw [← e]; exact hgP w hw'
    have hzero : Preglue.Basic.cmp (!b) w = 0 := by
      rw [← hgw]; exact hz0
    change (N0.ν z).val = (g.c.pair 0 j
      (Preglue.Basic.inc b (Preglue.Basic.cmp b (g.c.xy j (N0.ν z).val)))).val
    rw [hgw, Preglue.Basic.inc_cmp hzero, e]
  have hfd : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f ζ :=
    (hfs.contMDiffAt (hO.mem_nhds hζO)).mdifferentiableAt (by exact_mod_cast le_top)
  have hPd : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ))
      (fun s => (g.c.pair 0 j (Preglue.Basic.inc b s)).val) (f ζ) := by
    have hmem : f ζ ∈ Metric.ball (0:ℂ) 2 := by
      rw [hfζ]; exact mem_ball_zero_iff.mpr ht2
    exact (hPb.contMDiffAt (Metric.isOpen_ball.mem_nhds hmem)).mdifferentiableAt
      (by exact_mod_cast le_top)
  have hinj : Function.Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f ζ) := by
    intro v w e
    apply N0.immersion ζ
    have e1 := heq.mfderiv_eq (I := 𝓘(ℝ,ℂ)) (I' := 𝓘(ℝ,TotalModel I.g (I.n+g.D.S.stab.ℓ)))
    have e2 := mfderiv_comp ζ hPd hfd
    rw [e2] at e1
    have ev := DFunLike.congr_fun e1 v
    have ew := DFunLike.congr_fun e1 w
    exact ev.trans ((congrArg _ e).trans ew.symm)
  have hbij : Function.Bijective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f ζ) := by
    refine ⟨hinj, ?_⟩
    have key : ∀ F' : ℂ →L[ℝ] ℂ, Function.Injective F' → Function.Surjective F' :=
      fun F' h => LinearMap.surjective_of_injective (f := F'.toLinearMap) h
    exact key (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) f ζ) hinj
  obtain ⟨k, hk, hkx, hfk, _⟩ :=
    Preglue.Basic.local_inverse (E := ℂ) (F := ℂ) hO hζO hfs hbij
  rw [hfζ] at hk hkx hfk
  have htar : (g.node j, g.u 0 (N0.ν (k t))) ∈ g.tube.target := by
    rw [hkx, hζ]; exact branch_target hg j b ht
  have h1 : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) ∞ (fun s => g.u 0 (N0.ν (k s))) t :=
    (hU0.contMDiffAt (x := k t)).comp t hk
  have h2 : ContMDiffAt 𝓘(ℝ,ℂ) (𝓘(ℝ,I.V).prod 𝓘(ℝ,I.V)) ∞
      (fun s => (g.node j, g.u 0 (N0.ν (k s)))) t := contMDiffAt_const.prod_mk h1
  have h3 := (hg.2.2.2.1.2.2.2.1.contMDiffAt (hg.2.2.2.1.2.1.mem_nhds htar)).comp t h2
  have hsmooth : ContMDiffAt 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) ∞
      (fun s => g.tube.log (g.node j) (g.u 0 (N0.ν (k s)))) t :=
    (Preglue.Basic.fibre_iff (E := ℂ) (V := I.V) (X := I.X) (g.node j)
      (fun s => g.tube.log (g.node j) (g.u 0 (N0.ν (k s)))) t).mp h3
  have hev : branch g j b =ᶠ[𝓝 t] fun s => g.tube.log (g.node j) (g.u 0 (N0.ν (k s))) := by
    have hkO : ∀ᶠ s in 𝓝 t, k s ∈ O ∧ Preglue.Basic.cmp (!b) (g.c.xy j (N0.ν (k s)).val) = 0 := by
      have h1 : Tendsto k (𝓝 t) (𝓝 ζ) := by
        have := hk.continuousAt.tendsto
        rwa [hkx] at this
      exact h1.eventually
        (Filter.Eventually.and (show ∀ᶠ z in 𝓝 ζ, z ∈ O from hO.mem_nhds hζO) haxis)
    filter_upwards [hkO, hfk] with s hs hfs'
    obtain ⟨⟨w, hw', e⟩, hz0⟩ := hs
    have hgw : g.c.xy j (N0.ν (k s)).val = w := by rw [← e]; exact hgP w hw'
    have hzero : Preglue.Basic.cmp (!b) w = 0 := by
      rw [← hgw]; exact hz0
    have hcs : Preglue.Basic.cmp b w = s := by
      rw [← hgw]; exact hfs'
    have hν : N0.ν (k s) = g.c.pair 0 j (Preglue.Basic.inc b s) := by
      have hinc : Preglue.Basic.inc b s = w := by
        rw [← hcs]; exact Preglue.Basic.inc_cmp hzero
      rw [hinc]
      exact e.symm
    change g.tube.log (g.node j) (g.u 0 (g.c.pair 0 j (Preglue.Basic.inc b s))) =
      g.tube.log (g.node j) (g.u 0 (N0.ν (k s)))
    rw [hν]
  exact (contMDiffAt_iff_contDiffAt.mp hsmooth).congr_of_eventuallyEq hev

/-- The complex structure at the node. -/
def endoL (g : G I) (j : Fin g.D.N) : I.V →L[ℝ] I.V :=
  letI := I.J.ac.manifold
  I.J.ac.endo (g.node j)

def frameL (g : G I) (j : Fin g.D.N) (i : Fin (Module.finrank ℝ I.V)) : I.V →L[ℝ] ℝ :=
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  LinearMap.toContinuousLinearMap ((LinearMap.proj i).comp (g.nodeFrame j).toLinearMap)

/-- The Cauchy–Riemann expression in tube coordinates. -/
def nform (g : G I) (j : Fin g.D.N) (c : ℝ) (i : Fin (Module.finrank ℝ I.V))
    (q : I.V × I.V × I.V) : ℝ :=
  frameL g j i ((1/2:ℝ) • (tubeD g (g.node j) (q.1, q.2.1) +
    c • endoL g j (tubeD g (g.node j) (q.1, q.2.2))))

theorem nform_smooth (hg : g.Good) (j : Fin g.D.N) (c : ℝ) (i : Fin (Module.finrank ℝ I.V)) :
    ContDiffOn ℝ ∞ (nform g j c i) (expDom g (g.node j) ×ˢ univ) := by
  have h1 : ContDiffOn ℝ ∞ (fun q : I.V × I.V × I.V => tubeD g (g.node j) (q.1, q.2.1))
      (expDom g (g.node j) ×ˢ univ) :=
    (tubeD_smooth hg (g.node j)).comp
      (contDiff_fst.prod (contDiff_fst.comp contDiff_snd)).contDiffOn
      (fun q hq => ⟨hq.1, mem_univ _⟩)
  have h2 : ContDiffOn ℝ ∞ (fun q : I.V × I.V × I.V => tubeD g (g.node j) (q.1, q.2.2))
      (expDom g (g.node j) ×ˢ univ) :=
    (tubeD_smooth hg (g.node j)).comp
      (contDiff_fst.prod (contDiff_snd.comp contDiff_snd)).contDiffOn
      (fun q hq => ⟨hq.1, mem_univ _⟩)
  exact (frameL g j i).contDiff.comp_contDiffOn
    ((h1.add (((endoL g j).contDiff.comp_contDiffOn h2).const_smul c)).const_smul (1/2:ℝ))

theorem nform_zero (g : G I) (j : Fin g.D.N) (c : ℝ) (i : Fin (Module.finrank ℝ I.V))
    (x : I.V) : nform g j c i (x, 0, 0) = 0 := by
  unfold nform
  dsimp only
  rw [tubeD_zero]
  simp only [map_zero, smul_zero, add_zero]

theorem nform_neg (g : G I) (j : Fin g.D.N) (c : ℝ) (i : Fin (Module.finrank ℝ I.V))
    (x u v : I.V) : nform g j c i (x, -u, -v) = -nform g j c i (x, u, v) := by
  unfold nform
  dsimp only
  rw [tubeD_neg, tubeD_neg]
  simp only [map_neg, smul_neg, ← neg_add]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Zero.NeckGeom
end

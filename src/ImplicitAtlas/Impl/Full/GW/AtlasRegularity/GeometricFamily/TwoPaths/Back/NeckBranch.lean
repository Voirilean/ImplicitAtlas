import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Back.CoreBound
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Surface

/-!
# Smooth Branch Logarithm for `g.old j b` (Pardon B.7.3)

Factors `g.old j b (y 1, y 0)` through the `C^∞` branch map
`branchLog g j b : ℂ → I.V` on `Metric.ball (0 : ℂ) 1`.
-/

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Basic
open Set Topology Filter MeasureTheory AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Back

section NeckBranch

variable {I : Context} (g : G I)

/-- The `b`-branch of `g.u 0` at node `j` in exponential coordinates at `g.node j`. -/
def branchLog (j : Fin g.D.N) (b : Bool) (t : ℂ) : I.V :=
  g.tube.log (g.node j) (g.u 0 (g.c.pair 0 j (inc b t)))

theorem branchLog_zero (hg : g.Good) (j : Fin g.D.N) (b : Bool) :
    branchLog g j b 0 = 0 := by
  have hnode : g.u 0 (g.c.pair 0 j 0) = g.node j := rfl
  have hlog0 : g.tube.log (g.node j) (g.node j) = 0 := by
    have h1 := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, 0⟩ (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).1).2
    simpa [(hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).2.1] using h1
  unfold branchLog
  rw [inc_zero, hnode, hlog0]

theorem branchLog_disc_eq_old (hg : g.Good) (j : Fin g.D.N) (b : Bool)
    {y : PlaneCoord} (hy : y ∈ wide (0 : ℂ)) :
    branchLog g j b (disc y) = g.old j b (y 1, y 0) := by
  have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hend : g.c.endPt 0 j b y = g.c.pair 0 j (box 0 b y) :=
    ((((hg.2.2.1.2 0 hp0).2.2 j).2.2.2 b).2 y hy).1
  unfold branchLog G.old
  rw [Fibres.Insert.plane_eta, hend, box_zero]

theorem branchLog_mem_target (hg : g.Good) (j : Fin g.D.N) (b : Bool)
    {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) :
    (g.node j, g.u 0 (g.c.pair 0 j (inc b t))) ∈ g.tube.target ∧
    g.tube.exp (g.node j) (branchLog g j b t) = g.u 0 (g.c.pair 0 j (inc b t)) := by
  have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hht : ‖t‖ < 1 := mem_ball_zero_iff.mp ht
  by_cases ht0 : t = 0
  · subst ht0
    have hdiag : (g.node j, g.node j) ∈ g.tube.target := by
      have h1 := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, 0⟩ (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).1).1
      simpa [(hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).2.1] using h1
    unfold branchLog; rw [inc_zero]
    exact ⟨hdiag, (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ hdiag).2.2.1⟩
  · obtain ⟨y, hyd, hy1⟩ := disc_surj ht0
    have hy1_pos : 0 < y 1 := by
      rw [hy1]
      have := Real.log_neg (norm_pos_iff.mpr ht0) hht
      linarith
    have hval0 : valid ((0 : g.D.P).1 j) (y 1) := ⟨hy1_pos.le, Or.inl rfl⟩
    have hu0 := ((hg.2.2.2.2.1.2.2 0 hp0).2.2.2 j).2 b y hval0
    have hflat0 : g.flat 0 j b (y 1, y 0) = g.old j b (y 1, y 0) :=
      flat_eq_old_left (p := 0) (Or.inl rfl)
    have hsrc : (⟨g.node j, g.old j b (y 1, y 0)⟩ : I.TX) ∈ g.tube.source := by
      simpa [hflat0] using hu0.2.1
    have htgt : (g.node j, g.u 0 (g.c.endPt 0 j b y)) ∈ g.tube.target := by
      have := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, g.old j b (y 1, y 0)⟩ hsrc).1
      simpa [hu0.1, hflat0] using this
    have hend : g.c.endPt 0 j b y = g.c.pair 0 j (inc b t) := by
      have h1 := ((((hg.2.2.1.2 0 hp0).2.2 j).2.2.2 b).2 y ⟨by linarith, Or.inl rfl⟩).1
      change g.c.endPt 0 j b y = g.c.pair 0 j (box 0 b y) at h1
      rwa [box_zero, hyd] at h1
    rw [hend] at htgt
    exact ⟨htgt, (hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt).2.2.1⟩

set_option maxHeartbeats 1200000 in
/-- `branchLog g j b` is `C^∞` on `Metric.ball (0 : ℂ) 1`. -/
theorem contDiffOn_branchLog (hg : g.Good) (j : Fin g.D.N) (b : Bool) :
    ContDiffOn ℝ ∞ (branchLog g j b) (Metric.ball (0 : ℂ) 1) := by
  letI := I.J.ac.manifold
  haveI : FiniteDimensional ℝ I.V := I.J.ac.finite
  haveI : T2Space g.D.S.P.T := g.D.S.P.geom.total_hausdorff
  have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hU0 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ (fun z => g.u 0 ((g.D.norm 0).ν z)) :=
    (hg.2.2.2.2.1.2.2 0 hp0).1
  have hTt : IsOpen g.tube.target := hg.2.2.2.1.2.1
  have hTlog := hg.2.2.2.1.2.2.2.1
  intro t ht
  have ht1 : ‖t‖ < 1 := mem_ball_zero_iff.mp ht
  have ht2 : ‖t‖ < 2 := by linarith
  let N0 := g.D.norm 0
  have hQ : IsOpen (g.c.pair 0 j '' ann 0 2) := ((hg.2.2.1.2 0 hp0).2.2 j).2.1
  have hgP : ∀ w ∈ ann 0 2, g.c.xy j (g.c.pair 0 j w).val = w := ((hg.2.2.1.2 0 hp0).2.2 j).2.2.1
  have hgC : ContinuousOn (fun q : g.D.C 0 => g.c.xy j q.val) (g.c.pair 0 j '' ann 0 2) :=
    (hg.2.2.1.1 j).1.continuousOn.comp continuous_subtype_val.continuousOn
      (by rintro q ⟨w, hw', rfl⟩; exact ⟨0, hp0, w, hw', rfl⟩)
  have hP0 : ContinuousOn (fun w : ℂ × ℂ => g.c.pair 0 j w) (ann 0 2) := by
    have h2 : ContinuousOn (fun w : ℂ × ℂ => (g.c.pair 0 j w).val) (ann 0 2) :=
      (hg.2.2.1.1 j).2.continuousOn.comp (continuous_const.prod_mk continuous_id).continuousOn
        (fun w hw => ⟨hp0, hw⟩)
    exact continuousOn_iff_continuous_restrict.mpr
      (continuous_induced_rng.mpr (continuousOn_iff_continuous_restrict.mp h2))
  have hfib : (N0.ν ⁻¹' {g.c.pair 0 j 0}).Finite := by
    have hns : (g.c.pair 0 j 0).val ∉ g.D.reg :=
      ((hg.2.2.1.2 0 hp0).1 (g.c.pair 0 j 0)).mpr ⟨j, rfl, rfl⟩
    obtain ⟨z1, z2, _, hz12⟩ := N0.two_lifts _ hns
    exact (Set.toFinite {z1, z2}).subset (fun q hq => (hz12 q).mp hq)
  obtain ⟨ζ, hζ, haxis⟩ := one_axis N0.ν N0.continuous N0.onto (fun w => g.c.pair 0 j w)
    (fun q => g.c.xy j q.val) hQ hgC hgP hP0 hfib b t ht2
  set O : Set N0.surface.carrier := N0.ν ⁻¹' (g.c.pair 0 j '' ann 0 2)
  have hO : IsOpen O := hQ.preimage N0.continuous
  have hm : inc b t ∈ ann 0 2 := inc_mem ht2
  have hζO : ζ ∈ O := ⟨_, hm, hζ.symm⟩
  have hgzs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ (fun z => g.c.xy j (N0.ν z).val) O :=
    (hg.2.2.1.1 j).1.comp N0.smooth.contMDiffOn
      (by rintro z ⟨w, hw', e⟩; exact ⟨0, hp0, w, hw', congrArg Subtype.val e⟩)
  set f : N0.surface.carrier → ℂ := fun z => cmp b (g.c.xy j (N0.ν z).val)
  have hfs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f O :=
    (contDiff_cmp b).contMDiff.comp_contMDiffOn hgzs
  have hfζ : f ζ = t := by
    change cmp b (g.c.xy j (N0.ν ζ).val) = t
    rw [hζ, hgP _ hm, cmp_inc]
  have hPb : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ)) ∞
      (fun s => (g.c.pair 0 j (inc b s)).val) (Metric.ball 0 2) := by
    have h1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, g.D.P × (ℂ × ℂ)) ∞
        (fun s : ℂ => ((0 : g.D.P), inc b s)) :=
      (contDiff_const.prod (contDiff_inc b)).contMDiff
    exact (hg.2.2.1.1 j).2.comp h1.contMDiffOn
      (fun s hs => ⟨hp0, inc_mem (mem_ball_zero_iff.mp hs)⟩)
  have heq : (fun z => (N0.ν z).val) =ᶠ[𝓝 ζ] (fun s => (g.c.pair 0 j (inc b s)).val) ∘ f := by
    filter_upwards [hO.mem_nhds hζO, haxis] with z hzO hz0
    obtain ⟨w, hw', e⟩ := hzO
    have hgw : g.c.xy j (N0.ν z).val = w := by rw [← e]; exact hgP w hw'
    have hzero : cmp (!b) w = 0 := by rw [← hgw]; exact hz0
    change (N0.ν z).val = (g.c.pair 0 j (inc b (cmp b (g.c.xy j (N0.ν z).val)))).val
    rw [hgw, inc_cmp hzero, e]
  have hfd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f ζ :=
    (hfs.contMDiffAt (hO.mem_nhds hζO)).mdifferentiableAt (by exact_mod_cast le_top)
  have hPd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ))
      (fun s => (g.c.pair 0 j (inc b s)).val) (f ζ) := by
    have hmem : f ζ ∈ Metric.ball (0 : ℂ) 2 := by rw [hfζ]; exact mem_ball_zero_iff.mpr ht2
    exact (hPb.contMDiffAt (Metric.isOpen_ball.mem_nhds hmem)).mdifferentiableAt
      (by exact_mod_cast le_top)
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f ζ) := by
    intro v w e
    apply N0.immersion ζ
    have e1 := heq.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ)))
    have e2 := mfderiv_comp ζ hPd hfd
    rw [e2] at e1
    exact (DFunLike.congr_fun e1 v).trans ((congrArg _ e).trans (DFunLike.congr_fun e1 w).symm)
  have hbij : Function.Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f ζ) := by
    let Df : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f ζ
    exact ⟨hinj, LinearMap.surjective_of_injective (f := Df.toLinearMap) hinj⟩
  obtain ⟨k, hk, hkx, hfk, _⟩ := local_inverse (E := ℂ) (F := ℂ) hO hζO hfs hbij
  rw [hfζ] at hk hkx hfk
  have hsmooth : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞
      (fun s => g.tube.log (g.node j) (g.u 0 (N0.ν (k s)))) t := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ (fun s => g.u 0 (N0.ν (k s))) t :=
      (hU0.contMDiffAt (x := k t)).comp t hk
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, I.V).prod 𝓘(ℝ, I.V)) ∞
        (fun s => (g.node j, g.u 0 (N0.ν (k s)))) t := contMDiffAt_const.prod_mk h1
    have hmem : (g.node j, g.u 0 (N0.ν (k t))) ∈ g.tube.target := by
      rw [hkx, hζ]; exact (branchLog_mem_target g hg j b ht).1
    have h3 := (hTlog.contMDiffAt (hTt.mem_nhds hmem)).comp t h2
    exact (fibre_iff (g.node j) (fun s => g.tube.log (g.node j) (g.u 0 (N0.ν (k s)))) t).mp h3
  have hev : branchLog g j b =ᶠ[𝓝 t] fun s => g.tube.log (g.node j) (g.u 0 (N0.ν (k s))) := by
    have hkO : ∀ᶠ s in 𝓝 t, k s ∈ O ∧ cmp (!b) (g.c.xy j (N0.ν (k s)).val) = 0 := by
      have h1 : Tendsto k (𝓝 t) (𝓝 ζ) := by
        have := hk.continuousAt.tendsto; rwa [hkx] at this
      exact h1.eventually (Filter.Eventually.and (hO.mem_nhds hζO) haxis)
    filter_upwards [hkO, hfk] with s hs hfs'
    obtain ⟨⟨w, hw', e⟩, hz0⟩ := hs
    have hgw : g.c.xy j (N0.ν (k s)).val = w := by rw [← e]; exact hgP w hw'
    have hzero : cmp (!b) w = 0 := by rw [← hgw]; exact hz0
    have hcs : cmp b w = s := by rw [← hgw]; exact hfs'
    have hν : N0.ν (k s) = g.c.pair 0 j (inc b s) := by
      have hinc : inc b s = w := by rw [← hcs]; exact inc_cmp hzero
      rw [hinc]; exact e.symm
    change g.tube.log (g.node j) (g.u 0 (g.c.pair 0 j (inc b s))) =
      g.tube.log (g.node j) (g.u 0 (N0.ν (k s)))
    rw [hν]
  exact ((contMDiffAt_iff_contDiffAt.mp hsmooth).congr_of_eventuallyEq hev).contDiffWithinAt

end NeckBranch

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Back

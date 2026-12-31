import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Back.NeckBranch

/-!
# Smooth Holonomy Model and Uniform `C^k` Bounds on Necks (Pardon B.7.3)

Models `backHolonomy g p j b y` via `backHolonomyModel g j b (g.blend.χ (S - y 1)) (disc y)`,
proves `C^∞` smoothness of `backHolonomyModel` on a `p`-independent open set, and deduces
`p`-independent `dirDerivWord` bounds for `backNeckMat g p j b` on `0 < y 1 < 3 * S + 2`.
-/

noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Basic
open Set Topology Filter MeasureTheory AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Back

section NeckModel

variable {I : Context} (g : G I)

/-- Parameter-independent model of the back-transport holonomy as a function of `(τ, w) ∈ ℝ × ℂ`. -/
def backHolonomyModel (j : Fin g.D.N) (b : Bool) (τ : ℝ) (w : ℂ) : I.R →ₗ[ℝ] I.R :=
  let x₀ := g.tube.exp (g.node j) (branchLog g j b w)
  let x₁ := g.tube.exp (g.node j) (τ • branchLog g j b w)
  (g.nodeFrame j).toLinearMap.comp
    ((g.tube.pt x₀ (g.node j)).toLinearMap.comp
      ((g.tube.pt x₁ x₀).toLinearMap.comp
        ((g.tube.pt (g.node j) x₁).toLinearMap.comp
          (g.nodeFrame j).symm.toLinearMap)))

/-- The actual holonomy endomorphism of `I.R` appearing in `g.neckForm 0 (w.back p h) j b y`. -/
def backHolonomy (p : g.D.P) (j : Fin g.D.N) (b : Bool) (y : PlaneCoord) : I.R →ₗ[ℝ] I.R :=
  (g.nodeFrame j).toLinearMap.comp
    ((g.tube.pt (g.u 0 (g.c.endPt 0 j b y)) (g.node j)).toLinearMap.comp
      ((g.tube.pt (g.u p (g.c.endPt p j b y)) (g.u 0 (g.c.endPt 0 j b y))).toLinearMap.comp
        ((g.tube.pt (g.node j) (g.u p (g.c.endPt p j b y))).toLinearMap.comp
          (g.nodeFrame j).symm.toLinearMap)))

/-- Full multiplier matrix for `g.neckForm 0 (w.back p h) j b` on `0 ≤ y 1 ≤ 3 * S + 1`. -/
def backNeckMat (p : g.D.P) (j : Fin g.D.N) (b : Bool) (y : PlaneCoord)
    (r c : Fin 2 × G.UnitFrame (I := I)) : ℝ :=
  if r.1 = c.1 then
    g.cut.b (y 1 - 3 * length (p.1 j)) * backHolonomy g p j b y (Pi.single c.2 1) r.2
  else 0

theorem backHolonomy_eq_model (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (ha : p.1 j ≠ 0) (b : Bool) {y : PlaneCoord}
    (hy0 : 0 ≤ y 1) (hy1 : y 1 ≤ 4 * length (p.1 j)) :
    backHolonomy g p j b y =
      backHolonomyModel g j b (g.blend.χ (length (p.1 j) - y 1)) (disc y) := by
  have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hval : valid (p.1 j) (y 1) := ⟨hy0, Or.inr (by linarith)⟩
  have hval0 : valid ((0 : g.D.P).1 j) (y 1) := ⟨hy0, Or.inl rfl⟩
  have hup := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y hval
  have hu0 := ((hg.2.2.2.2.1.2.2 0 hp0).2.2.2 j).2 b y hval0
  have hflat0 : g.flat 0 j b (y 1, y 0) = g.old j b (y 1, y 0) :=
    flat_eq_old_left (p := 0) (Or.inl rfl)
  have hflat_p : g.flat p j b (y 1, y 0) =
      g.blend.χ (length (p.1 j) - y 1) • g.old j b (y 1, y 0) := by
    unfold G.flat
    rw [if_neg ha, pregluedBubbleMap_eq_flattened_left (by linarith : (y 1, y 0).1 ≤ 5 * length (p.1 j))]
    dsimp only
    by_cases h1 : y 1 ≤ length (p.1 j) - 1
    · rw [if_pos h1, g.blend.one_of_one_le _ (by linarith), one_smul]
    · by_cases h2 : y 1 ≤ length (p.1 j)
      · rw [if_neg h1, if_pos h2]; rfl
      · rw [if_neg h1, if_neg h2, g.blend.zero_of_nonpos _ (by linarith), zero_smul]
  have hold : branchLog g j b (disc y) = g.old j b (y 1, y 0) :=
    branchLog_disc_eq_old g hg j b ⟨by linarith, Or.inl rfl⟩
  unfold backHolonomy backHolonomyModel
  rw [hup.1, hu0.1, hflat0, hflat_p, hold]

theorem backHolonomy_eq_id_of_le (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (ha : p.1 j ≠ 0) (b : Bool) {y : PlaneCoord}
    (hy0 : 0 ≤ y 1) (hy1 : y 1 ≤ length (p.1 j) - 1) :
    backHolonomy g p j b y = LinearMap.id := by
  have hp0 : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hS : 4 < length (p.1 j) := ((hg.2.2.1.2 p hp).2.2 j).1 ha
  have hval : valid (p.1 j) (y 1) := ⟨hy0, Or.inr (by linarith)⟩
  have hval0 : valid ((0 : g.D.P).1 j) (y 1) := ⟨hy0, Or.inl rfl⟩
  have hup := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b y hval
  have hu0 := ((hg.2.2.2.2.1.2.2 0 hp0).2.2.2 j).2 b y hval0
  have hflat0 : g.flat 0 j b (y 1, y 0) = g.old j b (y 1, y 0) :=
    flat_eq_old_left (p := 0) (Or.inl rfl)
  have hflat : g.flat p j b (y 1, y 0) = g.old j b (y 1, y 0) :=
    flat_eq_old_left (Or.inr hy1)
  have hu_eq : g.u p (g.c.endPt p j b y) = g.u 0 (g.c.endPt 0 j b y) := by
    rw [hup.1, hu0.1, hflat, hflat0]
  have htgt : (g.node j, g.u 0 (g.c.endPt 0 j b y)) ∈ g.tube.target := by
    have hsrc : (⟨g.node j, g.old j b (y 1, y 0)⟩ : I.TX) ∈ g.tube.source := by
      simpa [hflat0] using hu0.2.1
    have := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, g.old j b (y 1, y 0)⟩ hsrc).1
    simpa [hu0.1, hflat0] using this
  have hpt_self : ∀ x v, g.tube.pt x x v = v := fun x v => (hg.2.2.2.1.2.2.2.2.2.1 x).2.2.2 v
  have hpt_inv : ∀ v, g.tube.pt (g.u 0 (g.c.endPt 0 j b y)) (g.node j)
      (g.tube.pt (g.node j) (g.u 0 (g.c.endPt 0 j b y)) v) = v :=
    fun v => ((hg.2.2.2.1.2.2.2.2.2.2.2 _ _ htgt).2.2.2 v).1
  unfold backHolonomy
  ext v r
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.id_apply, hu_eq,
    hpt_self, hpt_inv, LinearEquiv.apply_symm_apply]

set_option maxHeartbeats 1200000 in
/-- `backHolonomyModel g j b` is `C^∞` on `Ioo (-1/2) (3/2) ×ˢ Metric.ball (0 : ℂ) r₀`
for some `r₀ ∈ (0, 1)` independent of `p`. -/
theorem exists_radius_backHolonomyModel (hg : g.Good) (j : Fin g.D.N) (b : Bool) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 ∧
      ∀ r c : G.UnitFrame (I := I),
        ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => backHolonomyModel g j b q.1 q.2 (Pi.single c 1) r)
          (Ioo (-(1 : ℝ) / 2) (3 / 2) ×ˢ Metric.ball (0 : ℂ) r₀) := by
  letI := I.J.ac.manifold
  haveI : FiniteDimensional ℝ I.V := I.J.ac.finite
  have hL_cd : ContDiffOn ℝ ∞ (branchLog g j b) (Metric.ball (0 : ℂ) 1) :=
    contDiffOn_branchLog g hg j b
  have hL0 : branchLog g j b 0 = 0 := branchLog_zero g hg j b
  have hTs : IsOpen g.tube.source := hg.2.2.2.1.1
  have hTt : IsOpen g.tube.target := hg.2.2.2.1.2.1
  have hTexp := hg.2.2.2.1.2.2.1
  have hTpt := hg.2.2.2.1.2.2.2.2.1
  have hsrc0 : (⟨g.node j, (0 : I.V)⟩ : I.TX) ∈ g.tube.source :=
    (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).1
  have hexp0 : g.tube.exp (g.node j) 0 = g.node j :=
    (hg.2.2.2.1.2.2.2.2.2.1 (g.node j)).2.1
  have htgt0 : (g.node j, g.node j) ∈ g.tube.target := by
    have h1 := (hg.2.2.2.1.2.2.2.2.2.2.1 ⟨g.node j, 0⟩ hsrc0).1
    simpa [hexp0] using h1
  have hsec_md : ContMDiff 𝓘(ℝ, I.V) 𝓘(ℝ, I.V).tangent ∞ (fun v : I.V => (⟨g.node j, v⟩ : I.TX)) :=
    fun v => (fibre_iff (g.node j) id v).mpr contMDiffAt_id
  have hsec_cont : Continuous (fun v : I.V => (⟨g.node j, v⟩ : I.TX)) := hsec_md.continuous
  have hV_open : IsOpen {v : I.V | (⟨g.node j, v⟩ : I.TX) ∈ g.tube.source} :=
    hTs.preimage hsec_cont
  obtain ⟨δ₁, hδ₁, hδ₁_sub⟩ := Metric.isOpen_iff.mp hV_open 0 hsrc0
  have hexp_cont : ContinuousOn (fun v : I.V => g.tube.exp (g.node j) v) (Metric.ball 0 δ₁) :=
    hTexp.continuousOn.comp hsec_cont.continuousOn (fun v hv => hδ₁_sub hv)
  have hW_nhds : {v : I.V | v ∈ Metric.ball 0 δ₁ ∧
      (g.node j, g.tube.exp (g.node j) v) ∈ g.tube.target ∧
      (g.tube.exp (g.node j) v, g.node j) ∈ g.tube.target} ∈ 𝓝 (0 : I.V) := by
    have hc : ContinuousAt (fun v : I.V => g.tube.exp (g.node j) v) 0 :=
      hexp_cont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₁))
    have h1 := (continuousAt_const.prod hc).preimage_mem_nhds (by simpa [hexp0] using hTt.mem_nhds htgt0)
    have h2 := (hc.prod continuousAt_const).preimage_mem_nhds (by simpa [hexp0] using hTt.mem_nhds htgt0)
    exact Filter.inter_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₁)) (Filter.inter_mem h1 h2)
  have hpair_nhds : {p : I.V × I.V | (g.tube.exp (g.node j) p.1, g.tube.exp (g.node j) p.2) ∈ g.tube.target} ∈
      𝓝 ((0 : I.V), (0 : I.V)) := by
    have hc : ContinuousAt (fun v : I.V => g.tube.exp (g.node j) v) 0 :=
      hexp_cont.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₁))
    exact (hc.prodMap hc).preimage_mem_nhds
      (by simpa [Prod.map, hexp0] using hTt.mem_nhds htgt0)
  obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.mem_nhds_iff.mp hW_nhds
  obtain ⟨δ₃, hδ₃, hδ₃_sub⟩ := Metric.mem_nhds_iff.mp hpair_nhds
  set δ := min δ₂ δ₃
  have hδ : 0 < δ := lt_min hδ₂ hδ₃
  have hL_cont : ContinuousAt (branchLog g j b) 0 :=
    hL_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp
    (hL_cont.preimage_mem_nhds (by rw [hL0]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (show (0 : ℝ) < δ / 2 by positivity))))
  set r₀ := min (1 / 2) r₁
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) hr₁
  have hr₀_lt1 : r₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨r₀, hr₀_pos, hr₀_lt1, fun r c => ?_⟩
  set U : Set (ℝ × ℂ) := Ioo (-(1 : ℝ) / 2) (3 / 2) ×ˢ Metric.ball (0 : ℂ) r₀
  have hU_sub1 : ∀ q ∈ U, q.2 ∈ Metric.ball (0 : ℂ) 1 := fun q hq =>
    Metric.ball_subset_ball hr₀_lt1.le hq.2
  have hL_norm : ∀ q ∈ U, ‖branchLog g j b q.2‖ < δ / 2 := fun q hq => by
    have hq1 : q.2 ∈ Metric.ball 0 r₁ := Metric.ball_subset_ball (min_le_right _ _) hq.2
    simpa [Metric.mem_ball, dist_zero_right] using hr₁_sub hq1
  have hτL_norm : ∀ q ∈ U, ‖q.1 • branchLog g j b q.2‖ < δ := fun q hq => by
    have hτ : |q.1| < 3 / 2 := abs_lt.mpr ⟨by linarith [hq.1.1], hq.1.2⟩
    have hLn := hL_norm q hq
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [norm_nonneg (branchLog g j b q.2)]
  have hL_in : ∀ q ∈ U, branchLog g j b q.2 ∈ Metric.ball (0 : I.V) δ := fun q hq => by
    rw [Metric.mem_ball, dist_zero_right]; linarith [hL_norm q hq]
  have hτL_in : ∀ q ∈ U, q.1 • branchLog g j b q.2 ∈ Metric.ball (0 : I.V) δ := fun q hq => by
    rw [Metric.mem_ball, dist_zero_right]; exact hτL_norm q hq
  have hLq_cd : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => branchLog g j b q.2) U :=
    hL_cd.comp contDiff_snd.contDiffOn hU_sub1
  have hτLq_cd : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => q.1 • branchLog g j b q.2) U :=
    contDiff_fst.contDiffOn.smul hLq_cd
  have hx₀_md : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, I.V) ∞
      (fun q : ℝ × ℂ => g.tube.exp (g.node j) (branchLog g j b q.2)) U :=
    hTexp.comp (hsec_md.comp_contMDiffOn hLq_cd.contMDiffOn)
      (fun q hq => hδ₁_sub (hδ₂_sub (Metric.ball_subset_ball (min_le_left _ _) (hL_in q hq))).1)
  have hx₁_md : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, I.V) ∞
      (fun q : ℝ × ℂ => g.tube.exp (g.node j) (q.1 • branchLog g j b q.2)) U :=
    hTexp.comp (hsec_md.comp_contMDiffOn hτLq_cd.contMDiffOn)
      (fun q hq => hδ₁_sub (hδ₂_sub (Metric.ball_subset_ball (min_le_left _ _) (hτL_in q hq))).1)
  set v₀ : I.V := (g.nodeFrame j).symm (Pi.single c 1)
  let γ₁ : ℝ × ℂ → I.TX := fun q =>
    ⟨g.tube.exp (g.node j) (q.1 • branchLog g j b q.2),
      g.tube.pt (g.node j) (g.tube.exp (g.node j) (q.1 • branchLog g j b q.2)) v₀⟩
  have hγ₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, I.V).tangent ∞ γ₁ U :=
    hTpt.comp ((contMDiffOn_const (c := (⟨g.node j, v₀⟩ : I.TX))).prod_mk hx₁_md)
      (fun q hq => (hδ₂_sub (Metric.ball_subset_ball (min_le_left _ _) (hτL_in q hq))).2.1)
  let γ₂ : ℝ × ℂ → I.TX := fun q =>
    ⟨g.tube.exp (g.node j) (branchLog g j b q.2),
      g.tube.pt (γ₁ q).1 (g.tube.exp (g.node j) (branchLog g j b q.2)) (γ₁ q).2⟩
  have hγ₂ : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, I.V).tangent ∞ γ₂ U :=
    hTpt.comp (hγ₁.prod_mk hx₀_md) (fun q hq => by
      have hpair : (q.1 • branchLog g j b q.2, branchLog g j b q.2) ∈ Metric.ball ((0 : I.V), (0 : I.V)) δ₃ := by
        rw [Metric.mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
        exact max_lt (lt_of_lt_of_le (hτL_norm q hq) (min_le_right _ _))
          (lt_of_lt_of_le (by linarith [hL_norm q hq]) (min_le_right _ _))
      exact hδ₃_sub hpair)
  let γ₃ : ℝ × ℂ → I.TX := fun q => ⟨g.node j, g.tube.pt (γ₂ q).1 (g.node j) (γ₂ q).2⟩
  have hγ₃ : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, I.V).tangent ∞ γ₃ U :=
    hTpt.comp (hγ₂.prod_mk contMDiffOn_const)
      (fun q hq => (hδ₂_sub (Metric.ball_subset_ball (min_le_left _ _) (hL_in q hq))).2.2)
  have hfib_cd : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => (γ₃ q).2) U := by
    intro q hq
    have hU_open : IsOpen U := isOpen_Ioo.prod Metric.isOpen_ball
    exact (contMDiffAt_iff_contDiffAt.mp
      ((fibre_iff (g.node j) (fun q => (γ₃ q).2) q).mp (hγ₃.contMDiffAt (hU_open.mem_nhds hq)))).contDiffWithinAt
  exact (contDiffOn_pi.mp ((g.nodeFrame j).toContinuousLinearMap.contDiff.comp_contDiffOn hfib_cd)) r

end NeckModel

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.Back

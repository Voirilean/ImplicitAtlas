import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Branches.TubeEntry
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Coordinate
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.WeakJet
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.Basic

/-!
# Center-point extraction, `C^2` regularity on core disks, and the `C^1` ball Banach space

1. Extracts the center incidence data `(j_i, z_i)` in `disk 1` with interior membership and
   transversality for each incidence divisor `Dpt i`.
2. Upgrades `CompactSq k f r` (for `6 ≤ k`) to `ContDiffOn ℝ 2 f (disk 1)`.
3. Defines the `p`-independent Banach space `C1Ball z₀ r E` as a closed submodule of
   `(closedBall z₀ r →ᵇ E) × (closedBall z₀ r →ᵇ (PlaneCoord →L[ℝ] E))`, proves
   `ContDiffAt ℝ 1` of its evaluation map, and builds the uniformly bounded linear
   embedding `coreEmbed : S.X p →L[ℝ] C1Ball z₀ r I.R`.
-/

noncomputable section
open scoped Manifold ContDiff ENNReal Topology BoundedContinuousFunction
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibres ImplicitAtlas.Full.GW.AtlasFamilyFibresResidual
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert (hasCovJet_mono)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative
  (representativeEmbedding)
open Set Topology Filter Metric MeasureTheory AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Branches
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

/-! ### 1. Center incidence point data -/

lemma hg_base_zero {I : Context} {g : G I} (hg : g.Good) : g.D.base 0 = g.D.S.s :=
  hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

lemma hg_k_ge_six {I : Context} {g : G I} (hg : g.Good) : 6 ≤ g.D.k :=
  hg.1.2.2.2.2.2.2.2.2.1

lemma hg_center_isModuliPoint {I : Context} {g : G I} (hg : g.Good) :
    g.D.S.center.IsModuliPoint g.D.S.input := by
  have h := g.D.origin.val.property
  rwa [hg.1.2.2.2.2.2.1] at h

/-- Center intersection point transported from `fibre g.D.S.s` to `g.D.C 0`. -/
def centerPt {I : Context} {g : G I} (hg : g.Good) (i : Fin I.r) : g.D.C 0 :=
  ⟨(g.D.S.center.pts i).val, (hg_base_zero hg).symm ▸ (g.D.S.center.pts i).property⟩

lemma core_subset_disks_one {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω) :
    g.c.core p ⊆ g.c.disks p 1 := by
  have hmid_sub : g.c.middle p (Real.exp (-1 / 4)) ⊆ g.c.middle p 1 := by
    rintro q ⟨j, z, ⟨hprod, hz1, hz2⟩, rfl⟩
    have hexp : Real.exp (-1 / 4) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    exact ⟨j, z, ⟨hprod, hz1.trans hexp, hz2.trans hexp⟩, rfl⟩
  exact (compl_subset_compl.mpr hmid_sub).trans (hg.2.1.2 p hp).2.1

/-- For each incidence index `i`, there is a core disk `j` and point `z ∈ disk 1` representing
the center intersection point, with interior incidence and transversality. -/
lemma center_point_data {I : Context} {g : G I} (hg : g.Good) (i : Fin I.r) :
    ∃ (j : Fin g.c.m) (z : PlaneCoord), z ∈ disk 1 ∧
      g.c.pos 0 j z = centerPt hg i ∧
      g.u 0 (g.c.pos 0 j z) ∈ (g.D.S.input.Dpt i).interior ∧
      IsTransverseAt 𝓘(ℝ, ℂ) (fun q => g.u 0 ((g.D.norm 0).ν q))
        (g.c.patch 0 j z) (g.D.S.input.Dpt i) := by
  have h0 : (0 : g.D.P) ∈ g.D.Ω := hg_zero_mem_Ω hg
  have hmod := hg_center_isModuliPoint hg
  have hbr : (centerPt hg i).val ∈ closure (g.branch i) :=
    subset_closure (hg.2.2.2.2.2.1 i).2.1
  have hlab := (hg.2.2.2.2.2.2 0 h0).1 i (centerPt hg i) hbr
  have hdisk : centerPt hg i ∈ g.c.disks 0 1 := core_subset_disks_one hg h0 hlab.1
  rcases hdisk with ⟨j, z, hz, hpos⟩
  have hu_eq : g.u 0 (g.c.pos 0 j z) = g.D.S.center.map (g.D.S.center.pts i) :=
    hg.2.2.2.2.1.1 (g.D.S.center.pts i) (g.c.pos 0 j z) (by rw [hpos]; rfl)
  have hint : g.u 0 (g.c.pos 0 j z) ∈ (g.D.S.input.Dpt i).interior := by
    rw [hu_eq]
    exact hmod.choose_spec.2.2.2.1 i
  obtain ⟨w_s, hw_s_ν, hw_s_tr⟩ := hmod.choose_spec.2.2.2.2.1 i
  have htr : IsTransverseAt 𝓘(ℝ, ℂ) (fun q => g.u 0 ((g.D.norm 0).ν q))
      (g.c.patch 0 j z) (g.D.S.input.Dpt i) := by
    have hbase : g.D.base 0 = g.D.S.s := hg_base_zero hg
    have hu_fn : ∀ (b : g.D.S.P.B) (hb : b = g.D.S.s)
        (u₀ : g.D.S.P.F.fibre b → I.X)
        (hu₀ : ∀ (q₁ : g.D.S.P.F.fibre g.D.S.s) (q₂ : g.D.S.P.F.fibre b),
          q₁.val = q₂.val → u₀ q₂ = g.D.S.center.map q₁)
        (w₁ : (g.D.S.P.geom.norm b).surface.carrier)
        (hw₁ : ((g.D.S.P.geom.norm b).ν w₁).val = (g.D.S.center.pts i).val),
        IsTransverseAt 𝓘(ℝ, ℂ) (fun q => u₀ ((g.D.S.P.geom.norm b).ν q))
          w₁ (g.D.S.input.Dpt i) := by
      rintro _ rfl u₀ hu₀ w₁ hw₁
      have heq_fn : (fun q => u₀ ((g.D.S.P.geom.norm g.D.S.s).ν q)) =
          (fun q => g.D.S.center.map ((g.D.S.P.geom.norm g.D.S.s).ν q)) := by
        funext q; exact hu₀ _ _ rfl
      have hw_eq : w₁ = w_s := by
        apply (g.D.S.P.geom.norm g.D.S.s).unique_lift w₁ w_s
        · rw [hw₁]; exact hmod.choose i
        · exact Subtype.ext (hw₁.trans (congrArg Subtype.val hw_s_ν).symm)
      rw [heq_fn, hw_eq]
      exact hw_s_tr
    exact hu_fn (g.D.base 0) hbase (g.u 0) hg.2.2.2.2.1.1 (g.c.patch 0 j z)
      (by rw [show (g.D.S.P.geom.norm (g.D.base 0)).ν (g.c.patch 0 j z) = g.c.pos 0 j z from rfl,
        hpos]; rfl)
  exact ⟨j, z, hz, hpos, hint, htr⟩

/-! ### 2. `CompactSq` implies `ContDiffOn ℝ 2` on `disk 1` -/

lemma eqOn_of_ae_eq_continuousOn {U : Set PlaneCoord} (hU : IsOpen U)
    {f F : PlaneCoord → ℝ} (hf : ContinuousOn f U) (hF : ContinuousOn F U)
    (hae : f =ᵐ[volume.restrict U] F) : EqOn f F U := by
  intro x hx
  by_contra hne
  have hopen : IsOpen ({y ∈ U | f y ≠ F y}) := by
    have hcont : ContinuousOn (fun y => f y - F y) U := hf.sub hF
    have : {y ∈ U | f y ≠ F y} = U ∩ (fun y => f y - F y) ⁻¹' {0}ᶜ := by
      ext y; simp [sub_ne_zero]
    rw [this]
    exact hcont.isOpen_inter_preimage hU isOpen_compl_singleton
  have hpos : 0 < volume {y ∈ U | f y ≠ F y} := hopen.measure_pos volume ⟨x, hx, hne⟩
  have hzero : volume {y ∈ U | f y ≠ F y} = 0 := by
    have hmeas : volume.restrict U {y | f y ≠ F y} = 0 := ae_iff.mp hae
    have h1 : volume {y ∈ U | f y ≠ F y} = volume.restrict U {y ∈ U | f y ≠ F y} := by
      rw [Measure.restrict_apply hopen.measurableSet, inter_eq_left.mpr (fun y hy => hy.1)]
    rw [h1]
    exact measure_mono_null (fun y hy => hy.2) hmeas
  exact hpos.ne' hzero

lemma contDiffOn_two_of_compactSq {ι : Type} [Fintype ι] {k : ℕ} (hk : 6 ≤ k)
    {f : PlaneCoord → ι → ℝ} {r : ℝ} (hsq : CompactSq k f r) :
    ContDiffOn ℝ 2 f (disk 1) := by
  have hsub : disk 1 ⊆ disk 2 := Metric.ball_subset_ball (by norm_num)
  have hmu : volume.restrict (disk 1) ≤ volume.restrict (disk 2) :=
    Measure.restrict_mono hsub le_rfl
  obtain ⟨v, hv_rep, _⟩ := (rep_iff (isOpen_ball : IsOpen (disk 2)) hsq.1 continuous_const hmu r).mp
    hsq.2
  obtain ⟨J, hJ2, hvJ⟩ := hv_rep
  have hJ1 : HasCovJet (disk 1) 0 k f J := hasCovJet_mono hsub measurableSet_ball hJ2
  have hv1 : Rep (disk 1) 0 (fun _ => 0) f v := ⟨J, hJ1, hvJ⟩
  have hf1 : ContinuousOn f (disk 1) := hsq.1.mono hsub
  refine contDiffOn_pi.mpr fun l => ?_
  have hsob : IsChartSobolev (disk 1) k 2 (fun x => f x l) :=
    (hv1.chart isOpen_ball hf1 (Eventually.of_forall fun _ => by simp) l).1
  have hcond : ChartSobolevPointwiseCondition k 2 2 := by
    simp only [ChartSobolevPointwiseCondition, ENNReal.toReal_ofNat]
    have : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    norm_num
    linarith
  obtain ⟨F, hFc2, hae⟩ := representativeEmbedding (disk 1) isOpen_ball k 2 2
    ⟨by norm_num, by norm_num⟩ hcond (fun x => f x l) hsob
  have heq : EqOn (fun x => f x l) F (disk 1) :=
    eqOn_of_ae_eq_continuousOn isOpen_ball ((continuous_apply l).comp_continuousOn hf1)
      hFc2.continuousOn hae
  exact hFc2.congr heq

/-! ### 3. The `p`-independent Banach space `C1Ball z₀ r E` -/

/-- Opaque wrapper around `↥(closedBall z₀ r)` so typeclass search on bounded continuous
functions never unfolds `EuclideanSpace` / `WithLp` diamonds. -/
def DiskDom (z₀ : PlaneCoord) (r : ℝ) : Type := ↥(closedBall z₀ r)

instance instMetricDiskDom (z₀ : PlaneCoord) (r : ℝ) : MetricSpace (DiskDom z₀ r) :=
  inferInstanceAs (MetricSpace ↥(closedBall z₀ r))

def DiskDom.mk {z₀ : PlaneCoord} {r : ℝ} (z : PlaneCoord) (hz : z ∈ closedBall z₀ r) :
    DiskDom z₀ r := ⟨z, hz⟩

def DiskDom.val {z₀ : PlaneCoord} {r : ℝ} (x : DiskDom z₀ r) : PlaneCoord := x.1

lemma DiskDom.mem {z₀ : PlaneCoord} {r : ℝ} (x : DiskDom z₀ r) : x.val ∈ closedBall z₀ r := x.2

lemma DiskDom.continuous_val {z₀ : PlaneCoord} {r : ℝ} :
    Continuous (DiskDom.val (z₀ := z₀) (r := r)) := continuous_subtype_val

lemma DiskDom.dist_mk {z₀ : PlaneCoord} {r : ℝ} {z w : PlaneCoord}
    (hz : z ∈ closedBall z₀ r) (hw : w ∈ closedBall z₀ r) :
    dist (DiskDom.mk z hz) (DiskDom.mk w hw) = ‖z - w‖ :=
  dist_eq_norm z w

section C1Ball

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Classical in
/-- Extension by zero of a bounded continuous function on `DiskDom z₀ r` to `PlaneCoord`. -/
def extBall (z₀ : PlaneCoord) (r : ℝ) (f : DiskDom z₀ r →ᵇ E) (z : PlaneCoord) : E :=
  if h : z ∈ closedBall z₀ r then f (DiskDom.mk z h) else 0

/-- The submodule of `(DiskDom z₀ r →ᵇ E) × (DiskDom z₀ r →ᵇ (PlaneCoord →L[ℝ] E))`
where the second component is the Fréchet derivative of the first on `ball z₀ r`. -/
def C1BallSubmodule (z₀ : PlaneCoord) (r : ℝ) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ ((DiskDom z₀ r →ᵇ E) × (DiskDom z₀ r →ᵇ (PlaneCoord →L[ℝ] E))) where
  carrier := {p | ∀ z (hz : z ∈ ball z₀ r),
    HasFDerivAt (extBall z₀ r p.1) (p.2 (DiskDom.mk z (ball_subset_closedBall hz))) z}
  zero_mem' := by
    intro z _
    have hEq : extBall z₀ r (0 : DiskDom z₀ r →ᵇ E) = fun _ => (0 : E) := by
      funext w; simp [extBall]
    change HasFDerivAt (extBall z₀ r (0 : DiskDom z₀ r →ᵇ E)) 0 z
    rw [hEq]
    exact hasFDerivAt_const (0 : E) z
  add_mem' := by
    intro p q hp hq z hz
    have hev : extBall z₀ r (p.1 + q.1) =ᶠ[𝓝 z]
        fun w => extBall z₀ r p.1 w + extBall z₀ r q.1 w := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      simp [extBall, ball_subset_closedBall hw]
    exact ((hp z hz).add (hq z hz)).congr_of_eventuallyEq hev
  smul_mem' := by
    intro c p hp z hz
    have hev : extBall z₀ r (c • p.1) =ᶠ[𝓝 z] fun w => c • extBall z₀ r p.1 w := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      simp [extBall, ball_subset_closedBall hw]
    exact ((hp z hz).const_smul c).congr_of_eventuallyEq hev

lemma isClosed_c1BallSubmodule (z₀ : PlaneCoord) (r : ℝ) :
    IsClosed (C1BallSubmodule z₀ r E :
      Set ((DiskDom z₀ r →ᵇ E) × (DiskDom z₀ r →ᵇ (PlaneCoord →L[ℝ] E)))) := by
  rw [← closure_subset_iff_isClosed]
  intro p hp z hz
  rw [Metric.mem_closure_iff] at hp
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.isOpen_iff.mp isOpen_ball z hz
  have hcont : ContinuousAt p.2 (DiskDom.mk z (ball_subset_closedBall hz)) :=
    p.2.continuous.continuousAt
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.mp hcont (c / 4) (by positivity)
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : PlaneCoord) (lt_min hδ₁ hδ₂)) ?_
  intro h hh
  by_cases hh0 : h = 0
  · subst hh0; simp
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh0
  have hh_lt : ‖h‖ < min δ₁ δ₂ := by rw [Metric.mem_ball, dist_zero_right] at hh; exact hh
  have hh₁ : ‖h‖ < δ₁ := hh_lt.trans_le (min_le_left _ _)
  have hh₂ : ‖h‖ < δ₂ := hh_lt.trans_le (min_le_right _ _)
  have hseg_sub : segment ℝ z (z + h) ⊆ ball z δ₁ :=
    (convex_ball z δ₁).segment_subset (mem_ball_self hδ₁)
      (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hh₁)
  have hseg_sub₂ : segment ℝ z (z + h) ⊆ ball z δ₂ :=
    (convex_ball z δ₂).segment_subset (mem_ball_self hδ₂)
      (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hh₂)
  set ε : ℝ := min (c / 4) ((c / 4) * ‖h‖)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨q, hq, hdist⟩ := hp ε hε
  rw [Prod.dist_eq] at hdist
  have hdist1 : dist p.1 q.1 < (c / 4) * ‖h‖ :=
    ((le_max_left _ _).trans_lt hdist).trans_le (min_le_right _ _)
  have hdist2 : dist p.2 q.2 < c / 4 :=
    ((le_max_right _ _).trans_lt hdist).trans_le (min_le_left _ _)
  classical
  let g_q : PlaneCoord → E := fun w =>
    extBall z₀ r q.1 w - p.2 (DiskDom.mk z (ball_subset_closedBall hz)) w
  let g_q' : PlaneCoord → (PlaneCoord →L[ℝ] E) := fun w =>
    if hw : w ∈ ball z₀ r then
      q.2 (DiskDom.mk w (ball_subset_closedBall hw)) -
        p.2 (DiskDom.mk z (ball_subset_closedBall hz))
    else 0
  have hderiv : ∀ w ∈ segment ℝ z (z + h),
      HasFDerivWithinAt g_q (g_q' w) (segment ℝ z (z + h)) w := fun w hw => by
    have hwb : w ∈ ball z₀ r := hsub₁ (hseg_sub hw)
    simp only [g_q', hwb, ↓reduceDIte]
    exact ((hq w hwb).sub (p.2 (DiskDom.mk z (ball_subset_closedBall hz))).hasFDerivAt).hasFDerivWithinAt
  have hnorm : ∀ w ∈ segment ℝ z (z + h), ‖g_q' w‖ ≤ c / 2 := fun w hw => by
    have hwb : w ∈ ball z₀ r := hsub₁ (hseg_sub hw)
    simp only [g_q', hwb, ↓reduceDIte]
    set w' : DiskDom z₀ r := DiskDom.mk w (ball_subset_closedBall hwb)
    have h1 : ‖q.2 w' - p.2 w'‖ ≤ c / 4 := by
      rw [← dist_eq_norm, dist_comm]
      exact (BoundedContinuousFunction.dist_coe_le_dist w').trans hdist2.le
    have hdist_w : dist w' (DiskDom.mk z (ball_subset_closedBall hz)) < δ₂ := by
      rw [DiskDom.dist_mk]; exact mem_ball_iff_norm.mp (hseg_sub₂ hw)
    have h2 : ‖p.2 w' - p.2 (DiskDom.mk z (ball_subset_closedBall hz))‖ ≤ c / 4 := by
      rw [← dist_eq_norm]; exact (hball₂ hdist_w).le
    calc ‖q.2 w' - p.2 (DiskDom.mk z (ball_subset_closedBall hz))‖
        = ‖(q.2 w' - p.2 w') + (p.2 w' - p.2 (DiskDom.mk z (ball_subset_closedBall hz)))‖ := by abel_nf
      _ ≤ ‖q.2 w' - p.2 w'‖ + ‖p.2 w' - p.2 (DiskDom.mk z (ball_subset_closedBall hz))‖ := norm_add_le _ _
      _ ≤ c / 4 + c / 4 := add_le_add h1 h2
      _ = c / 2 := by ring
  have hmvt := (convex_segment z (z + h)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hderiv hnorm (left_mem_segment ℝ z (z + h)) (right_mem_segment ℝ z (z + h))
  have hrew : g_q (z + h) - g_q z =
      extBall z₀ r q.1 (z + h) - extBall z₀ r q.1 z -
        p.2 (DiskDom.mk z (ball_subset_closedBall hz)) h := by
    simp only [g_q, map_add]; abel
  rw [hrew, add_sub_cancel_left] at hmvt
  have hz_mem : z ∈ closedBall z₀ r := ball_subset_closedBall hz
  have hzh_mem : z + h ∈ closedBall z₀ r :=
    ball_subset_closedBall (hsub₁ (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hh₁))
  have hd_zh : ‖extBall z₀ r p.1 (z + h) - extBall z₀ r q.1 (z + h)‖ ≤ (c / 4) * ‖h‖ := by
    simp only [extBall, hzh_mem, ↓reduceDIte]
    rw [← dist_eq_norm]
    exact (BoundedContinuousFunction.dist_coe_le_dist (DiskDom.mk (z + h) hzh_mem)).trans hdist1.le
  have hd_z : ‖extBall z₀ r q.1 z - extBall z₀ r p.1 z‖ ≤ (c / 4) * ‖h‖ := by
    simp only [extBall, hz_mem, ↓reduceDIte]
    rw [← dist_eq_norm, dist_comm]
    exact (BoundedContinuousFunction.dist_coe_le_dist (DiskDom.mk z hz_mem)).trans hdist1.le
  have hsplit : extBall z₀ r p.1 (z + h) - extBall z₀ r p.1 z -
      p.2 (DiskDom.mk z (ball_subset_closedBall hz)) h =
      (extBall z₀ r p.1 (z + h) - extBall z₀ r q.1 (z + h)) +
      (extBall z₀ r q.1 (z + h) - extBall z₀ r q.1 z -
        p.2 (DiskDom.mk z (ball_subset_closedBall hz)) h) +
      (extBall z₀ r q.1 z - extBall z₀ r p.1 z) := by abel
  calc ‖extBall z₀ r p.1 (z + h) - extBall z₀ r p.1 z -
        p.2 (DiskDom.mk z (ball_subset_closedBall hz)) h‖
      ≤ ‖extBall z₀ r p.1 (z + h) - extBall z₀ r q.1 (z + h)‖ +
        ‖extBall z₀ r q.1 (z + h) - extBall z₀ r q.1 z -
          p.2 (DiskDom.mk z (ball_subset_closedBall hz)) h‖ +
        ‖extBall z₀ r q.1 z - extBall z₀ r p.1 z‖ := by
        rw [hsplit]
        exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ (c / 4) * ‖h‖ + (c / 2) * ‖h‖ + (c / 4) * ‖h‖ :=
        add_le_add (add_le_add hd_zh hmvt) hd_z
    _ = c * ‖h‖ := by ring

/-- The `p`-independent Banach space of `C^1` maps on `closedBall z₀ r`. -/
structure C1Ball (z₀ : PlaneCoord) (r : ℝ) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : Type where
  val : (DiskDom z₀ r →ᵇ E) × (DiskDom z₀ r →ᵇ (PlaneCoord →L[ℝ] E))
  mem : val ∈ C1BallSubmodule z₀ r E

lemma C1Ball.ext {z₀ : PlaneCoord} {r : ℝ} {w₁ w₂ : C1Ball z₀ r E}
    (h : w₁.val = w₂.val) : w₁ = w₂ := by
  cases w₁; cases w₂; congr

lemma C1Ball.hasFDeriv {z₀ : PlaneCoord} {r : ℝ} (w : C1Ball z₀ r E)
    {z : PlaneCoord} (hz : z ∈ ball z₀ r) :
    HasFDerivAt (extBall z₀ r w.val.1) (w.val.2 (DiskDom.mk z (ball_subset_closedBall hz))) z :=
  w.mem z hz

private def c1Zero {z₀ : PlaneCoord} {r : ℝ} : C1Ball z₀ r E :=
  ⟨0, (C1BallSubmodule z₀ r E).zero_mem⟩

private def c1Add {z₀ : PlaneCoord} {r : ℝ} (x y : C1Ball z₀ r E) : C1Ball z₀ r E :=
  ⟨(x.val.1 + y.val.1, x.val.2 + y.val.2), (C1BallSubmodule z₀ r E).add_mem x.mem y.mem⟩

private def c1Neg {z₀ : PlaneCoord} {r : ℝ} (x : C1Ball z₀ r E) : C1Ball z₀ r E :=
  ⟨(-x.val.1, -x.val.2), by
    intro z hz
    have hev : extBall z₀ r (-x.val.1) =ᶠ[𝓝 z] fun w => -extBall z₀ r x.val.1 w := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      simp [extBall, ball_subset_closedBall hw]
    exact (x.mem z hz).neg.congr_of_eventuallyEq hev⟩

private def c1Sub {z₀ : PlaneCoord} {r : ℝ} (x y : C1Ball z₀ r E) : C1Ball z₀ r E :=
  ⟨(x.val.1 - y.val.1, x.val.2 - y.val.2), by
    intro z hz
    have hev : extBall z₀ r (x.val.1 - y.val.1) =ᶠ[𝓝 z]
        fun w => extBall z₀ r x.val.1 w - extBall z₀ r y.val.1 w := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      simp [extBall, ball_subset_closedBall hw]
    exact ((x.mem z hz).sub (y.mem z hz)).congr_of_eventuallyEq hev⟩

private def c1Nsmul {z₀ : PlaneCoord} {r : ℝ} : ℕ → C1Ball z₀ r E → C1Ball z₀ r E
  | 0, _ => c1Zero
  | n + 1, x => c1Add (c1Nsmul n x) x

private def c1Zsmul {z₀ : PlaneCoord} {r : ℝ} : ℤ → C1Ball z₀ r E → C1Ball z₀ r E
  | Int.ofNat n, x => c1Nsmul n x
  | Int.negSucc n, x => c1Neg (c1Nsmul (n + 1) x)

private def c1AddCommGroup (z₀ : PlaneCoord) (r : ℝ) :
    AddCommGroup (C1Ball z₀ r E) where
  zero := c1Zero
  add := c1Add
  neg := c1Neg
  sub := c1Sub
  nsmul := c1Nsmul
  zsmul := c1Zsmul
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  add_assoc _ _ _ := C1Ball.ext (Prod.ext
    (BoundedContinuousFunction.ext fun _ => add_assoc _ _ _)
    (BoundedContinuousFunction.ext fun _ => add_assoc _ _ _))
  zero_add _ := C1Ball.ext (Prod.ext
    (BoundedContinuousFunction.ext fun _ => zero_add _)
    (BoundedContinuousFunction.ext fun _ => zero_add _))
  add_zero _ := C1Ball.ext (Prod.ext
    (BoundedContinuousFunction.ext fun _ => add_zero _)
    (BoundedContinuousFunction.ext fun _ => add_zero _))
  add_comm _ _ := C1Ball.ext (Prod.ext
    (BoundedContinuousFunction.ext fun _ => add_comm _ _)
    (BoundedContinuousFunction.ext fun _ => add_comm _ _))
  neg_add_cancel _ := C1Ball.ext (Prod.ext
    (BoundedContinuousFunction.ext fun _ => neg_add_cancel _)
    (BoundedContinuousFunction.ext fun _ => neg_add_cancel _))
  sub_eq_add_neg _ _ := C1Ball.ext (Prod.ext
    (BoundedContinuousFunction.ext fun _ => sub_eq_add_neg _ _)
    (BoundedContinuousFunction.ext fun _ => sub_eq_add_neg _ _))

set_option synthInstance.maxHeartbeats 80000 in
instance instNormedAddCommGroupC1Ball (z₀ : PlaneCoord) (r : ℝ) :
    NormedAddCommGroup (C1Ball z₀ r E) :=
  letI : AddCommGroup (C1Ball z₀ r E) := c1AddCommGroup (E := E) z₀ r
  NormedAddCommGroup.induced (E := C1Ball z₀ r E)
    (F := (DiskDom z₀ r →ᵇ E) × (DiskDom z₀ r →ᵇ (PlaneCoord →L[ℝ] E)))
    ({ toFun := C1Ball.val
       map_zero' := rfl
       map_add' := fun _ _ => rfl } : C1Ball z₀ r E →+ _)
    (fun _ _ h => C1Ball.ext h)

instance instNormedSpaceC1Ball (z₀ : PlaneCoord) (r : ℝ) :
    NormedSpace ℝ (C1Ball z₀ r E) where
  smul c x := ⟨(c • x.val.1, c • x.val.2), (C1BallSubmodule z₀ r E).smul_mem c x.mem⟩
  one_smul x := C1Ball.ext (Prod.ext
    (BoundedContinuousFunction.ext fun _ => one_smul ℝ _)
    (BoundedContinuousFunction.ext fun _ => one_smul ℝ _))
  mul_smul a b x := C1Ball.ext (Prod.ext
    (BoundedContinuousFunction.ext fun _ => mul_smul a b _)
    (BoundedContinuousFunction.ext fun _ => mul_smul a b _))
  smul_zero a := C1Ball.ext (Prod.ext
    (BoundedContinuousFunction.ext fun _ => smul_zero a)
    (BoundedContinuousFunction.ext fun _ => smul_zero a))
  smul_add a x y := C1Ball.ext (Prod.ext
    (BoundedContinuousFunction.ext fun _ => smul_add a _ _)
    (BoundedContinuousFunction.ext fun _ => smul_add a _ _))
  add_smul a b x := C1Ball.ext (Prod.ext
    (BoundedContinuousFunction.ext fun _ => add_smul a b _)
    (BoundedContinuousFunction.ext fun _ => add_smul a b _))
  zero_smul x := C1Ball.ext (Prod.ext
    (BoundedContinuousFunction.ext fun _ => zero_smul ℝ _)
    (BoundedContinuousFunction.ext fun _ => zero_smul ℝ _))
  norm_smul_le c x := by
    change max ‖c • x.val.1‖ ‖c • x.val.2‖ ≤ ‖c‖ * max ‖x.val.1‖ ‖x.val.2‖
    rw [mul_max_of_nonneg _ _ (norm_nonneg c)]
    have h1 : ‖c • x.val.1‖ ≤ ‖c‖ * ‖x.val.1‖ := by
      rw [BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg c) (norm_nonneg _))]
      intro y
      exact (norm_smul_le c (x.val.1 y)).trans
        (mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm x.val.1 y) (norm_nonneg c))
    have h2 : ‖c • x.val.2‖ ≤ ‖c‖ * ‖x.val.2‖ := by
      have hnn : 0 ≤ ‖c‖ * ‖x.val.2‖ := mul_nonneg (norm_nonneg c) (norm_nonneg x.val.2)
      rw [BoundedContinuousFunction.norm_le hnn]
      intro y
      exact (norm_smul_le c (x.val.2 y)).trans
        (mul_le_mul_of_nonneg_left (BoundedContinuousFunction.norm_coe_le_norm x.val.2 y) (norm_nonneg c))
    exact max_le_max h1 h2

instance instCompleteSpaceC1Ball (z₀ : PlaneCoord) (r : ℝ) [CompleteSpace E] :
    CompleteSpace (C1Ball z₀ r E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hu' : CauchySeq (fun n => (u n).val) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    exact hu
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hu'
  have hp_mem : p ∈ (C1BallSubmodule z₀ r E : Set _) :=
    (isClosed_c1BallSubmodule (E := E) z₀ r).mem_of_tendsto hp
      (Filter.Eventually.of_forall fun n => (u n).mem)
  exact ⟨⟨p, hp_mem⟩, by rw [Metric.tendsto_atTop] at hp ⊢; exact hp⟩

/-- Evaluation of a `C1Ball` element at a point in `PlaneCoord`. -/
def c1Eval {z₀ : PlaneCoord} {r : ℝ} (w : C1Ball z₀ r E) (z : PlaneCoord) : E :=
  extBall z₀ r w.val.1 z

lemma c1Eval_lipschitz {z₀ : PlaneCoord} {r : ℝ} (w : C1Ball z₀ r E)
    {z₁ z₂ : PlaneCoord} (hz₁ : z₁ ∈ ball z₀ r) (hz₂ : z₂ ∈ ball z₀ r) :
    ‖c1Eval w z₂ - c1Eval w z₁‖ ≤ ‖w‖ * ‖z₂ - z₁‖ := by
  classical
  let f' : PlaneCoord → (PlaneCoord →L[ℝ] E) := fun y =>
    if hy : y ∈ ball z₀ r then w.val.2 (DiskDom.mk y (ball_subset_closedBall hy)) else 0
  have hderiv : ∀ y ∈ ball z₀ r, HasFDerivWithinAt (c1Eval w) (f' y) (ball z₀ r) y :=
    fun y hy => by
      simp only [f', hy, ↓reduceDIte]
      exact (w.hasFDeriv hy).hasFDerivWithinAt
  have hnorm : ∀ y ∈ ball z₀ r, ‖f' y‖ ≤ ‖w‖ := fun y hy => by
    simp only [f', hy, ↓reduceDIte]
    exact (BoundedContinuousFunction.norm_coe_le_norm w.val.2 _).trans (norm_snd_le w.val)
  exact (convex_ball z₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hnorm hz₁ hz₂

/-- Derivative of `(w, z) ↦ c1Eval w z` at `(w, z)` for `z ∈ ball z₀ r`. -/
def c1EvalDeriv {z₀ : PlaneCoord} {r : ℝ} (w : C1Ball z₀ r E)
    {z : PlaneCoord} (hz : z ∈ ball z₀ r) :
    (C1Ball z₀ r E × PlaneCoord) →L[ℝ] E :=
  let ev : C1Ball z₀ r E →L[ℝ] E :=
    { toLinearMap :=
        { toFun := fun δw => δw.val.1 (DiskDom.mk z (ball_subset_closedBall hz))
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      cont := ((BoundedContinuousFunction.continuous_eval_const
        (x := DiskDom.mk z (ball_subset_closedBall hz))).comp continuous_fst).comp
        (show Isometry (C1Ball.val (z₀ := z₀) (r := r) (E := E)) from
          isometry_iff_dist_eq.mpr fun _ _ => rfl).continuous }
  ev.comp (ContinuousLinearMap.fst ℝ (C1Ball z₀ r E) PlaneCoord) +
    (w.val.2 (DiskDom.mk z (ball_subset_closedBall hz))).comp
      (ContinuousLinearMap.snd ℝ (C1Ball z₀ r E) PlaneCoord)

lemma hasFDerivAt_c1Eval {z₀ : PlaneCoord} {r : ℝ} (w : C1Ball z₀ r E)
    {z : PlaneCoord} (hz : z ∈ ball z₀ r) :
    HasFDerivAt (fun t : C1Ball z₀ r E × PlaneCoord => c1Eval t.1 t.2)
      (c1EvalDeriv w hz) (w, z) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.isOpen_iff.mp isOpen_ball z hz
  have hwd := (hasFDerivAt_iff_isLittleO_nhds_zero.mp (w.hasFDeriv hz)).bound
    (show 0 < c / 2 by positivity)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff_ball.mp hwd
  set δ := min (min δ₁ δ₂) (c / 2)
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (by positivity)
  refine Filter.eventually_of_mem
    (Metric.ball_mem_nhds (0 : C1Ball z₀ r E × PlaneCoord) hδ) ?_
  rintro ⟨δw, δz⟩ hmem
  have hnorm_lt : ‖(δw, δz)‖ < δ := by rw [Metric.mem_ball, dist_zero_right] at hmem; exact hmem
  have hδw_le : ‖δw‖ ≤ ‖(δw, δz)‖ := le_max_left _ _
  have hδz_le : ‖δz‖ ≤ ‖(δw, δz)‖ := le_max_right _ _
  have hδz_lt₁ : ‖δz‖ < δ₁ := (hδz_le.trans_lt hnorm_lt).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδz_lt₂ : ‖δz‖ < δ₂ := (hδz_le.trans_lt hnorm_lt).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hδw_ltc : ‖δw‖ < c / 2 := (hδw_le.trans_lt hnorm_lt).trans_le (min_le_right _ _)
  have hzz : z + δz ∈ ball z₀ r := hsub₁ (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hδz_lt₁)
  have h1 : ‖c1Eval w (z + δz) - c1Eval w z - w.val.2 (DiskDom.mk z (ball_subset_closedBall hz)) δz‖ ≤
      (c / 2) * ‖δz‖ := hball₂ δz (by rw [mem_ball, dist_zero_right]; exact hδz_lt₂)
  have h2 : ‖c1Eval δw (z + δz) - c1Eval δw z‖ ≤ ‖δw‖ * ‖δz‖ := by
    simpa [add_sub_cancel_left] using c1Eval_lipschitz δw hz hzz
  have hsplit : c1Eval (w + δw) (z + δz) - c1Eval w z - c1EvalDeriv w hz (δw, δz) =
      (c1Eval w (z + δz) - c1Eval w z - w.val.2 (DiskDom.mk z (ball_subset_closedBall hz)) δz) +
      (c1Eval δw (z + δz) - c1Eval δw z) := by
    simp only [c1Eval, extBall, ball_subset_closedBall hz, ball_subset_closedBall hzz,
      ↓reduceDIte, c1EvalDeriv, ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply]
    change (w.val.1 (DiskDom.mk (z + δz) _) + δw.val.1 (DiskDom.mk (z + δz) _)) -
      w.val.1 (DiskDom.mk z _) -
      (δw.val.1 (DiskDom.mk z _) + w.val.2 (DiskDom.mk z _) δz) = _
    abel
  calc ‖c1Eval (w + δw) (z + δz) - c1Eval w z - c1EvalDeriv w hz (δw, δz)‖
      ≤ ‖c1Eval w (z + δz) - c1Eval w z - w.val.2 (DiskDom.mk z (ball_subset_closedBall hz)) δz‖ +
        ‖c1Eval δw (z + δz) - c1Eval δw z‖ := by rw [hsplit]; exact norm_add_le _ _
    _ ≤ (c / 2) * ‖δz‖ + ‖δw‖ * ‖δz‖ := add_le_add h1 h2
    _ ≤ (c / 2) * ‖(δw, δz)‖ + (c / 2) * ‖(δw, δz)‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hδz_le (by positivity))
          (mul_le_mul hδw_ltc.le hδz_le (norm_nonneg _) (by positivity))
    _ = c * ‖(δw, δz)‖ := by ring

lemma contDiffAt_c1Eval {z₀ : PlaneCoord} {r : ℝ} (w₀ : C1Ball z₀ r E)
    {z₁ : PlaneCoord} (hz₁ : z₁ ∈ ball z₀ r) :
    ContDiffAt ℝ 1 (fun t : C1Ball z₀ r E × PlaneCoord => c1Eval t.1 t.2) (w₀, z₁) := by
  have hopen : IsOpen (univ ×ˢ ball z₀ r : Set (C1Ball z₀ r E × PlaneCoord)) :=
    isOpen_univ.prod isOpen_ball
  refine ContDiffOn.contDiffAt ?_ (hopen.mem_nhds ⟨trivial, hz₁⟩)
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
    contDiffOn_succ_iff_fderivWithin hopen.uniqueDiffOn]
  refine ⟨fun t ht => (hasFDerivAt_c1Eval t.1 ht.2).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  rw [contDiffOn_zero]
  classical
  have hfd_eq : EqOn
      (fderivWithin ℝ (fun t : C1Ball z₀ r E × PlaneCoord => c1Eval t.1 t.2) (univ ×ˢ ball z₀ r))
      (fun t => if h : t.2 ∈ ball z₀ r then c1EvalDeriv t.1 h else 0)
      (univ ×ˢ ball z₀ r) := fun t ht => by
    dsimp only
    rw [dif_pos ht.2, (hasFDerivAt_c1Eval t.1 ht.2).hasFDerivWithinAt.fderivWithin
      (hopen.uniqueDiffOn t ht)]
  refine ContinuousOn.congr ?_ hfd_eq
  intro ⟨w, z⟩ ⟨_, hz⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, _⟩ := Metric.isOpen_iff.mp isOpen_ball z hz
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.continuousAt_iff.mp
    (w.val.2.continuous.continuousAt (x := DiskDom.mk z (ball_subset_closedBall hz)))
    (ε / 3) (by positivity)
  refine ⟨min (min δ₁ δ₂) (ε / 3), lt_min (lt_min hδ₁ hδ₂) (by positivity), ?_⟩
  rintro ⟨w', z'⟩ ⟨_, hz'⟩ hdist
  rw [Prod.dist_eq] at hdist
  have hd_w : ‖w' - w‖ < ε / 3 := by
    rw [← dist_eq_norm]
    exact ((le_max_left _ _).trans_lt hdist).trans_le (min_le_right _ _)
  have hd_z : ‖z' - z‖ < min (min δ₁ δ₂) (ε / 3) := by
    rw [← dist_eq_norm]
    exact (le_max_right _ _).trans_lt hdist
  have hd_z₁ : ‖z' - z‖ < ε / 3 := hd_z.trans_le (min_le_right _ _)
  have hd_z₂ : ‖z' - z‖ < δ₂ := hd_z.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  simp only [dif_pos hz, dif_pos hz', dist_eq_norm]
  have hle : ‖c1EvalDeriv w' hz' - c1EvalDeriv w hz‖ ≤ ‖z' - z‖ + ‖w' - w‖ +
      ‖w.val.2 (DiskDom.mk z' (ball_subset_closedBall hz')) -
        w.val.2 (DiskDom.mk z (ball_subset_closedBall hz))‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
    rintro ⟨δw, δz⟩
    have hdiff : (c1EvalDeriv w' hz' - c1EvalDeriv w hz) (δw, δz) =
        (c1Eval δw z' - c1Eval δw z) +
        (w'.val.2 (DiskDom.mk z' (ball_subset_closedBall hz')) -
          w.val.2 (DiskDom.mk z' (ball_subset_closedBall hz'))) δz +
        (w.val.2 (DiskDom.mk z' (ball_subset_closedBall hz')) -
          w.val.2 (DiskDom.mk z (ball_subset_closedBall hz))) δz := by
      simp only [ContinuousLinearMap.sub_apply, c1EvalDeriv, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.comp_apply, c1Eval, extBall, ball_subset_closedBall hz,
        ball_subset_closedBall hz', ↓reduceDIte]
      change (δw.val.1 (DiskDom.mk z' _) + w'.val.2 (DiskDom.mk z' _) δz) -
        (δw.val.1 (DiskDom.mk z _) + w.val.2 (DiskDom.mk z _) δz) = _
      abel
    rw [hdiff]
    have h1 : ‖c1Eval δw z' - c1Eval δw z‖ ≤ ‖δw‖ * ‖z' - z‖ := c1Eval_lipschitz δw hz hz'
    have h2 : ‖(w'.val.2 (DiskDom.mk z' (ball_subset_closedBall hz')) -
        w.val.2 (DiskDom.mk z' (ball_subset_closedBall hz'))) δz‖ ≤ ‖w' - w‖ * ‖δz‖ :=
      (ContinuousLinearMap.le_opNorm _ δz).trans (mul_le_mul_of_nonneg_right
        ((BoundedContinuousFunction.norm_coe_le_norm (w'.val.2 - w.val.2) _).trans
          (norm_snd_le (w'.val - w.val))) (norm_nonneg _))
    have h3 := ContinuousLinearMap.le_opNorm
      (w.val.2 (DiskDom.mk z' (ball_subset_closedBall hz')) -
        w.val.2 (DiskDom.mk z (ball_subset_closedBall hz))) δz
    calc ‖_‖ ≤ ‖c1Eval δw z' - c1Eval δw z‖ +
          ‖(w'.val.2 (DiskDom.mk z' (ball_subset_closedBall hz')) -
            w.val.2 (DiskDom.mk z' (ball_subset_closedBall hz'))) δz‖ +
          ‖(w.val.2 (DiskDom.mk z' (ball_subset_closedBall hz')) -
            w.val.2 (DiskDom.mk z (ball_subset_closedBall hz))) δz‖ :=
          (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
      _ ≤ ‖δw‖ * ‖z' - z‖ + ‖w' - w‖ * ‖δz‖ +
          ‖w.val.2 (DiskDom.mk z' (ball_subset_closedBall hz')) -
            w.val.2 (DiskDom.mk z (ball_subset_closedBall hz))‖ * ‖δz‖ :=
          add_le_add (add_le_add h1 h2) h3
      _ ≤ ‖z' - z‖ * ‖(δw, δz)‖ + ‖w' - w‖ * ‖(δw, δz)‖ +
          ‖w.val.2 (DiskDom.mk z' (ball_subset_closedBall hz')) -
            w.val.2 (DiskDom.mk z (ball_subset_closedBall hz))‖ *
            ‖(δw, δz)‖ :=
          add_le_add (add_le_add
            (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)))
            (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))
      _ = _ := by ring
  have h3 : ‖w.val.2 (DiskDom.mk z' (ball_subset_closedBall hz')) -
      w.val.2 (DiskDom.mk z (ball_subset_closedBall hz))‖ < ε / 3 := by
    have : dist (DiskDom.mk z' (ball_subset_closedBall hz'))
        (DiskDom.mk z (ball_subset_closedBall hz)) < δ₂ := by
      rw [DiskDom.dist_mk]; exact hd_z₂
    simpa [dist_eq_norm] using hball₂ this
  linarith

end C1Ball

/-! ### 4. Uniformly bounded linear embedding `S.X p →L[ℝ] C1Ball z₀ r I.R` -/

lemma norm_fderiv_eq_iteratedFDeriv_one {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (f : F → H) (x : F) :
    ‖fderiv ℝ f x‖ = ‖iteratedFDeriv ℝ 1 f x‖ := by
  rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fderiv ℝ f), iteratedFDeriv_succ_eq_comp_right]
  exact ((continuousMultilinearCurryRightEquiv' ℝ 0 F H).symm.norm_map _).symm

/-- For any `p` where `S.SpacesAt p` and the `C`-Sobolev bound hold, the restriction of
`g.coreField p (S.fld p ·) j` to `closedBall z₀ r ⊆ disk 1` is a continuous linear map
into `C1Ball z₀ r I.R` of norm at most `C`. -/
def coreEmbed {I : Context} {g : G I} (S : FiberSpaces g) (hg : g.Good)
    {p : g.D.P} {j : Fin g.c.m} {z₀ : PlaneCoord} {r C : ℝ}
    (hsub : closedBall z₀ r ⊆ disk 1) (hC : 0 ≤ C)
    (hsp : S.SpacesAt p)
    (hsob : ∀ ξ : S.X p, ∀ z ∈ disk 1, ∀ l : ℕ, l + 2 ≤ g.D.k →
      ‖iteratedFDeriv ℝ l (g.coreField p (S.fld p ξ) j) z‖ ≤ C * ‖ξ‖) :
    S.X p →L[ℝ] C1Ball z₀ r I.R := by
  have hk : 6 ≤ g.D.k := hg_k_ge_six hg
  have hc2 : ∀ ξ : S.X p, ContDiffOn ℝ 2 (g.coreField p (S.fld p ξ) j) (disk 1) := by
    intro ξ
    rcases (hsp.2.2.1 ξ).2 with ⟨a, _, ha, _, _⟩
    exact contDiffOn_two_of_compactSq hk (ha j)
  let mkF : S.X p → (DiskDom z₀ r →ᵇ I.R) := fun ξ =>
    BoundedContinuousFunction.mkOfBound
      ⟨fun y => g.coreField p (S.fld p ξ) j y.val,
        (hc2 ξ).continuousOn.comp_continuous DiskDom.continuous_val (fun y => hsub y.mem)⟩
      (2 * (C * ‖ξ‖)) (fun x y => by
        have h1 : ‖g.coreField p (S.fld p ξ) j x.val‖ ≤ C * ‖ξ‖ := by
          simpa [norm_iteratedFDeriv_zero] using hsob ξ x.val (hsub x.mem) 0 (by omega)
        have h2 : ‖g.coreField p (S.fld p ξ) j y.val‖ ≤ C * ‖ξ‖ := by
          simpa [norm_iteratedFDeriv_zero] using hsob ξ y.val (hsub y.mem) 0 (by omega)
        rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans (by simp only [ContinuousMap.coe_mk]; linarith))
  let mkDF : S.X p → (DiskDom z₀ r →ᵇ (PlaneCoord →L[ℝ] I.R)) := fun ξ =>
    BoundedContinuousFunction.mkOfBound
      ⟨fun y => fderiv ℝ (g.coreField p (S.fld p ξ) j) y.val,
        ((hc2 ξ).continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).comp_continuous
          DiskDom.continuous_val (fun y => hsub y.mem)⟩
      (2 * (C * ‖ξ‖)) (fun x y => by
        have h1 : ‖fderiv ℝ (g.coreField p (S.fld p ξ) j) x.val‖ ≤ C * ‖ξ‖ := by
          rw [norm_fderiv_eq_iteratedFDeriv_one]
          exact hsob ξ x.val (hsub x.mem) 1 (by omega)
        have h2 : ‖fderiv ℝ (g.coreField p (S.fld p ξ) j) y.val‖ ≤ C * ‖ξ‖ := by
          rw [norm_fderiv_eq_iteratedFDeriv_one]
          exact hsob ξ y.val (hsub y.mem) 1 (by omega)
        rw [dist_eq_norm]
        exact (norm_sub_le _ _).trans (by simp only [ContinuousMap.coe_mk]; linarith))
  let mkVal : S.X p → C1Ball z₀ r I.R := fun ξ =>
    C1Ball.mk (mkF ξ, mkDF ξ) (by
      intro z hz
      have hz1 : z ∈ disk 1 := hsub (ball_subset_closedBall hz)
      have hfd : HasFDerivAt (g.coreField p (S.fld p ξ) j)
          (fderiv ℝ (g.coreField p (S.fld p ξ) j) z) z :=
        ((hc2 ξ).contDiffAt (isOpen_ball.mem_nhds hz1)).differentiableAt (by norm_num) |>.hasFDerivAt
      have hev : extBall z₀ r (mkF ξ) =ᶠ[𝓝 z] g.coreField p (S.fld p ξ) j := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        simp [extBall, ball_subset_closedBall hw, mkF, DiskDom.mk, DiskDom.val]
      exact hfd.congr_of_eventuallyEq hev)
  have hadd_fn : ∀ ξ η : S.X p, g.coreField p (S.fld p (ξ + η)) j =
      g.coreField p (S.fld p ξ) j + g.coreField p (S.fld p η) j := by
    intro ξ η; funext z; simp [G.coreField, map_add]
  have hsmul_fn : ∀ (c : ℝ) (ξ : S.X p), g.coreField p (S.fld p (c • ξ)) j =
      c • g.coreField p (S.fld p ξ) j := by
    intro c ξ; funext z; simp [G.coreField, _root_.map_smul]
  refine LinearMap.mkContinuous
    { toFun := mkVal
      map_add' := fun ξ η => by
        apply C1Ball.ext; apply Prod.ext <;> apply BoundedContinuousFunction.ext <;> intro y
        · change g.coreField p (S.fld p (ξ + η)) j y.val =
            g.coreField p (S.fld p ξ) j y.val + g.coreField p (S.fld p η) j y.val
          exact congrFun (hadd_fn ξ η) y.val
        · change fderiv ℝ (g.coreField p (S.fld p (ξ + η)) j) y.val =
            fderiv ℝ (g.coreField p (S.fld p ξ) j) y.val + fderiv ℝ (g.coreField p (S.fld p η) j) y.val
          rw [hadd_fn ξ η]
          exact fderiv_add
            ((hc2 ξ).contDiffAt (isOpen_ball.mem_nhds (hsub y.mem)) |>.differentiableAt (by norm_num))
            ((hc2 η).contDiffAt (isOpen_ball.mem_nhds (hsub y.mem)) |>.differentiableAt (by norm_num))
      map_smul' := fun c ξ => by
        apply C1Ball.ext; apply Prod.ext <;> apply BoundedContinuousFunction.ext <;> intro y
        · change g.coreField p (S.fld p (c • ξ)) j y.val =
            c • g.coreField p (S.fld p ξ) j y.val
          exact congrFun (hsmul_fn c ξ) y.val
        · change fderiv ℝ (g.coreField p (S.fld p (c • ξ)) j) y.val =
            c • fderiv ℝ (g.coreField p (S.fld p ξ) j) y.val
          rw [hsmul_fn c ξ]
          exact fderiv_const_smul
            ((hc2 ξ).contDiffAt (isOpen_ball.mem_nhds (hsub y.mem)) |>.differentiableAt (by norm_num)) c }
    C ?_
  intro ξ
  change max ‖mkF ξ‖ ‖mkDF ξ‖ ≤ C * ‖ξ‖
  refine max_le ?_ ?_
  · rw [BoundedContinuousFunction.norm_le (mul_nonneg hC (norm_nonneg ξ))]
    intro y
    simpa [mkF, norm_iteratedFDeriv_zero] using hsob ξ y.val (hsub y.mem) 0 (by omega)
  · rw [BoundedContinuousFunction.norm_le (mul_nonneg hC (norm_nonneg ξ))]
    intro y
    change ‖fderiv ℝ (g.coreField p (S.fld p ξ) j) y.val‖ ≤ C * ‖ξ‖
    rw [norm_fderiv_eq_iteratedFDeriv_one]
    exact hsob ξ y.val (hsub y.mem) 1 (by omega)

lemma c1Eval_coreEmbed {I : Context} {g : G I} (S : FiberSpaces g) (hg : g.Good)
    {p : g.D.P} {j : Fin g.c.m} {z₀ : PlaneCoord} {r C : ℝ}
    (hsub : closedBall z₀ r ⊆ disk 1) (hC : 0 ≤ C)
    (hsp : S.SpacesAt p)
    (hsob : ∀ ξ : S.X p, ∀ z ∈ disk 1, ∀ l : ℕ, l + 2 ≤ g.D.k →
      ‖iteratedFDeriv ℝ l (g.coreField p (S.fld p ξ) j) z‖ ≤ C * ‖ξ‖)
    (ξ : S.X p) {z : PlaneCoord} (hz : z ∈ closedBall z₀ r) :
    c1Eval (coreEmbed S hg hsub hC hsp hsob ξ) z = g.coreField p (S.fld p ξ) j z := by
  simp [c1Eval, extBall, hz, coreEmbed, C1Ball.val, DiskDom.mk, DiskDom.val]

lemma coreEmbed_norm_le {I : Context} {g : G I} (S : FiberSpaces g) (hg : g.Good)
    {p : g.D.P} {j : Fin g.c.m} {z₀ : PlaneCoord} {r C : ℝ}
    (hsub : closedBall z₀ r ⊆ disk 1) (hC : 0 ≤ C)
    (hsp : S.SpacesAt p)
    (hsob : ∀ ξ : S.X p, ∀ z ∈ disk 1, ∀ l : ℕ, l + 2 ≤ g.D.k →
      ‖iteratedFDeriv ℝ l (g.coreField p (S.fld p ξ) j) z‖ ≤ C * ‖ξ‖)
    (ξ : S.X p) :
    ‖coreEmbed S hg hsub hC hsp hsob ξ‖ ≤ C * ‖ξ‖ := by
  have hk : 6 ≤ g.D.k := hg_k_ge_six hg
  change max ‖(coreEmbed S hg hsub hC hsp hsob ξ).val.1‖
    ‖(coreEmbed S hg hsub hC hsp hsob ξ).val.2‖ ≤ C * ‖ξ‖
  refine max_le ?_ ?_
  · rw [BoundedContinuousFunction.norm_le (mul_nonneg hC (norm_nonneg ξ))]
    intro y
    change ‖g.coreField p (S.fld p ξ) j y.val‖ ≤ C * ‖ξ‖
    simpa [norm_iteratedFDeriv_zero] using hsob ξ y.val (hsub y.mem) 0 (by omega)
  · rw [BoundedContinuousFunction.norm_le (mul_nonneg hC (norm_nonneg ξ))]
    intro y
    change ‖fderiv ℝ (g.coreField p (S.fld p ξ) j) y.val‖ ≤ C * ‖ξ‖
    rw [norm_fderiv_eq_iteratedFDeriv_one]
    exact hsob ξ y.val (hsub y.mem) 1 (by omega)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Residual.Branches
end

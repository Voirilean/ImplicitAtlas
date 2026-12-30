import ImplicitAtlas.Impl.Full.GW.VerticalRegularity.Charts
import ImplicitAtlas.Impl.Full.GW.VerticalExp.Main
import ImplicitAtlas.Impl.Full.GW.VerticalTransport.Main
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevChartEmbedding.InteriorEstimate

/-!
# Vertical coordinates at a thickened map

A smooth local addition of the closed target, complex linear transport along it, and a
neighbourhood of zero in the Sobolev space of vertical directions on which the exponential of a
direction is a `C¹` map of the normalization.

The components of a complete direction in the compact cover are `C¹` (Sobolev embedding) and
bounded by the norm on small discs (interior estimate). A compactness argument on the
normalization, together with the tube lemma in the tangent bundle, then keeps the direction inside
the open set on which the local addition is smooth.
-/

noncomputable section

open scoped Manifold ContDiff ENNReal Topology

namespace ImplicitAtlas.Full.GW.Vertical

open Set Filter Metric MeasureTheory

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}

namespace Coords

/-! ### Sobolev input -/

theorem sobolevExponent (M : Model a k p) : EL.IsSobolevExponent (ENNReal.ofReal p) :=
  ⟨ENNReal.one_lt_ofReal.2 M.order.1, ENNReal.ofReal_lt_top⟩

theorem pointwise_one (M : Model a k p) :
    EL.ChartSobolevPointwiseCondition k 1 (ENNReal.ofReal p) :=
  ((EL.evaluationOrder_iff_pointwise k 1 p).1 M.order).2

theorem pointwise_zero (M : Model a k p) :
    EL.ChartSobolevPointwiseCondition k 0 (ENNReal.ofReal p) := by
  have h1 := M.order.1
  have h2 := M.order.2
  unfold EL.ChartSobolevPointwiseCondition
  rw [ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ p)]
  push_cast at h2 ⊢
  nlinarith

/-- Each coordinate component of a complete direction is `C¹` on its core. -/
theorem contDiffOn_components (M : Model a k p) (t : M.U) (i : Fin M.H.count)
    (j : Fin M.H.dim) : ContDiffOn ℝ 1 (M.H.source (M.ξ t) i j) (M.H.core i) := by
  have hs := (M.source (M.ξ t)).1 ⟨t, rfl⟩ i j
  obtain ⟨F, hF, hae⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative.representativeEmbedding
      (M.H.core i) (M.H.isOpen i) k 1 (ENNReal.ofReal p) (sobolevExponent M) (pointwise_one M)
      _ hs.1
  have hF1 : ContDiffOn ℝ 1 F (M.H.core i) := by exact_mod_cast hF
  have heq : EqOn (M.H.source (M.ξ t) i j) F (M.H.core i) :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq hae (M.H.isOpen i) hs.2 hF1.continuousOn
  exact hF1.congr heq

theorem norm_component_le (M : Model a k p) (t : M.U) (i : Fin M.H.count) (j : Fin M.H.dim) :
    EL.chartSobolevNorm (M.H.core i) k (ENNReal.ofReal p) (M.H.source (M.ξ t) i j) ≤ ‖t‖ := by
  rw [M.snorm t]
  unfold Cover.norm
  refine le_trans (Finset.single_le_sum
    (f := fun j => EL.chartSobolevNorm (M.H.core i) k (ENNReal.ofReal p)
      (M.H.source (M.ξ t) i j))
    (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ j)) ?_
  exact Finset.single_le_sum
    (f := fun i => ∑ j, EL.chartSobolevNorm (M.H.core i) k (ENNReal.ofReal p)
      (M.H.source (M.ξ t) i j))
    (fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ i)

/-! ### Lifting coordinates to the tangent bundle -/

variable [IsManifold 𝓘(ℝ, V) ∞ X]

/-- The tangent vector with base point read in the source coordinate and fibre coordinates read in
the trivialization at the centre of the disc. -/
def liftPoint (M : Model a k p) (i : Fin M.H.count)
    (q : EL.PlaneCoord × (Fin M.H.dim → ℝ)) : TangentBundle 𝓘(ℝ, V) X :=
  (trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type)
    (M.H.center i)).toPartialHomeomorph.symm
    (a.u (a.domain.curve.ν ((M.H.coord i).symm q.1)), M.H.frame.symm q.2)

theorem contMDiffOn_liftPoint (M : Model a k p) (i : Fin M.H.count) :
    ContMDiffOn 𝓘(ℝ, EL.PlaneCoord × (Fin M.H.dim → ℝ)) 𝓘(ℝ, V).tangent ∞ (liftPoint M i)
      (M.H.core i ×ˢ univ) := by
  have hcore : M.H.core i ⊆ (M.H.coord i).target := subset_closure.trans (M.H.compact i).2
  have hu : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞ (a.u ∘ a.domain.curve.ν) := a.smooth
  have hfst : ContMDiffOn 𝓘(ℝ, EL.PlaneCoord × (Fin M.H.dim → ℝ)) 𝓘(ℝ, EL.PlaneCoord) ∞
      (Prod.fst : EL.PlaneCoord × (Fin M.H.dim → ℝ) → EL.PlaneCoord)
      (M.H.core i ×ˢ univ) :=
    (contDiff_fst : ContDiff ℝ ∞
      (Prod.fst : EL.PlaneCoord × (Fin M.H.dim → ℝ) → EL.PlaneCoord)).contMDiff.contMDiffOn
  have h1 : ContMDiffOn 𝓘(ℝ, EL.PlaneCoord × (Fin M.H.dim → ℝ)) 𝓘(ℝ, V) ∞
      (fun q : EL.PlaneCoord × (Fin M.H.dim → ℝ) =>
        a.u (a.domain.curve.ν ((M.H.coord i).symm q.1))) (M.H.core i ×ˢ univ) := by
    have hz := (M.H.inv i).comp hfst fun q hq => hcore hq.1
    have h := hu.comp_contMDiffOn hz
    exact h
  have h2 : ContMDiffOn 𝓘(ℝ, EL.PlaneCoord × (Fin M.H.dim → ℝ)) 𝓘(ℝ, V) ∞
      (fun q : EL.PlaneCoord × (Fin M.H.dim → ℝ) => M.H.frame.symm q.2)
      (M.H.core i ×ˢ univ) :=
    (M.H.frame.symm.contDiff.comp contDiff_snd).contMDiff.contMDiffOn
  refine (Trivialization.contMDiffOn_symm (IB := 𝓘(ℝ, V)) (n := ∞)
    (trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) (M.H.center i))).comp
    (h1.prod_mk h2) fun q hq => ?_
  refine (trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) (M.H.center i)).mem_target.2 ?_
  exact M.H.fits i q.1 (subset_closure hq.1)

theorem liftPoint_zero (M : Model a k p) (i : Fin M.H.count) {y : EL.PlaneCoord}
    (hy : y ∈ M.H.core i) :
    liftPoint M i (y, 0) = ⟨a.u (a.domain.curve.ν ((M.H.coord i).symm y)), 0⟩ := by
  set e := trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) (M.H.center i) with he
  set x := a.u (a.domain.curve.ν ((M.H.coord i).symm y)) with hx
  have hbase : x ∈ e.baseSet := M.H.fits i y (subset_closure hy)
  have h0 : e.symm x 0 = 0 := (e.symmL ℝ x).map_zero
  unfold liftPoint
  dsimp only
  rw [map_zero]
  show e.toPartialHomeomorph.symm (x, 0) = Bundle.TotalSpace.mk x 0
  rw [← e.mk_symm hbase, h0]

/-- On actual directions the lift recovers the tangent vector. -/
theorem liftPoint_eq (M : Model a k p) (i : Fin M.H.count)
    (s : ∀ z : a.domain.curve.N, TangentSpace 𝓘(ℝ, V) (a.u (a.domain.curve.ν z)))
    {z : a.domain.curve.N} (hz : z ∈ (M.H.coord i).source)
    (hc : M.H.coord i z ∈ M.H.core i) :
    liftPoint M i (M.H.coord i z, fun j => M.H.components s i j (M.H.coord i z))
      = ⟨a.u (a.domain.curve.ν z), s z⟩ := by
  have hfit : a.u (a.domain.curve.ν z) ∈ (chartAt V (M.H.center i)).source := by
    have := M.H.fits i _ (subset_closure hc)
    rwa [(M.H.coord i).left_inv hz] at this
  set e := trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) (M.H.center i) with he
  have hbase : a.u (a.domain.curve.ν z) ∈ e.baseSet := hfit
  have hsrc : (⟨a.u (a.domain.curve.ν z), s z⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ e.source :=
    e.mem_source.2 hbase
  have hcomp : (fun j => M.H.components s i j (M.H.coord i z))
      = M.H.frame (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i))
          (a.u (a.domain.curve.ν z)) (s z)) := by
    funext j
    simp only [Cover.components]
    rw [(M.H.coord i).left_inv hz]
  have hmf : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i)) (a.u (a.domain.curve.ν z))
      = e.continuousLinearMapAt ℝ (a.u (a.domain.curve.ν z)) := by
    rw [mfderiv_chartAt_eq_tangentCoordChange hfit]
    exact (TangentBundle.trivializationAt_continuousLinearMapAt hbase).symm
  have happ : e.continuousLinearMapAt ℝ (a.u (a.domain.curve.ν z)) (s z)
      = (e ⟨a.u (a.domain.curve.ν z), s z⟩).2 := by
    exact congrFun (e.coe_linearMapAt_of_mem (R := ℝ) hbase) (s z)
  have key : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (M.H.center i))
      (a.u (a.domain.curve.ν z)) (s z) : V) = (e ⟨a.u (a.domain.curve.ν z), s z⟩).2 :=
    (DFunLike.congr_fun hmf (s z)).trans happ
  unfold liftPoint
  dsimp only
  rw [(M.H.coord i).left_inv hz, hcomp, ContinuousLinearEquiv.symm_apply_apply]
  refine Eq.trans (congrArg (fun w : V => e.toPartialHomeomorph.symm
    (a.u (a.domain.curve.ν z), w)) key) ?_
  have hpair : (a.u (a.domain.curve.ν z), (e ⟨a.u (a.domain.curve.ν z), s z⟩).2)
      = e ⟨a.u (a.domain.curve.ν z), s z⟩ := e.mk_proj_snd hsrc
  exact (congrArg e.toPartialHomeomorph.symm hpair).trans (e.toPartialHomeomorph.left_inv hsrc)

/-- Small fibre coordinates over a compact part of a core stay in a given neighbourhood of the zero
section. -/
theorem exists_tube (M : Model a k p) (i : Fin M.H.count)
    {O : Set (TangentBundle 𝓘(ℝ, V) X)} (hO : IsOpen O)
    (h0 : ∀ x : X, (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ O)
    {K : Set EL.PlaneCoord} (hK : IsCompact K) (hKU : K ⊆ M.H.core i) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ K, ∀ c : Fin M.H.dim → ℝ, ‖c‖ < ε → liftPoint M i (y, c) ∈ O := by
  have hS : IsOpen (M.H.core i ×ˢ (univ : Set (Fin M.H.dim → ℝ))) :=
    (M.H.isOpen i).prod isOpen_univ
  have hP : IsOpen (M.H.core i ×ˢ univ ∩ liftPoint M i ⁻¹' O) :=
    (contMDiffOn_liftPoint M i).continuousOn.isOpen_inter_preimage hS hO
  have hsub : K ×ˢ ({0} : Set (Fin M.H.dim → ℝ)) ⊆
      M.H.core i ×ˢ univ ∩ liftPoint M i ⁻¹' O := by
    rintro ⟨y, c⟩ ⟨hy, hc⟩
    rw [mem_singleton_iff] at hc
    subst hc
    refine ⟨⟨hKU hy, mem_univ _⟩, ?_⟩
    show liftPoint M i (y, 0) ∈ O
    rw [liftPoint_zero M i (hKU hy)]
    exact h0 _
  obtain ⟨u, v, _, hv, hKu, h0v, huv⟩ := generalized_tube_lemma hK isCompact_singleton hP hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  exact ⟨ε, hε, fun y hy c hc => (huv ⟨hKu hy, hball (mem_ball_zero_iff.2 hc)⟩).2⟩

/-- On a neighbourhood of zero the local addition of a direction is `C¹` on the normalization. -/
theorem exists_radius (M : Model a k p) (exp : ∀ x : X, TangentSpace 𝓘(ℝ, V) x → X)
    {O : Set (TangentBundle 𝓘(ℝ, V) X)} (hO : IsOpen O)
    (h0 : ∀ x : X, (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ O)
    (hexp : ContMDiffOn 𝓘(ℝ, V).tangent 𝓘(ℝ, V) ∞
      (fun t : TangentBundle 𝓘(ℝ, V) X => exp t.1 t.2) O) :
    ∃ R : Set M.U, IsOpen R ∧ (0 : M.U) ∈ R ∧ ∀ t ∈ R, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) 1
      (fun z : a.domain.curve.N =>
        exp (a.u (a.domain.curve.ν z)) (M.ξ t (a.domain.curve.ν z))) := by
  classical
  have hloc : ∀ z : a.domain.curve.N, ∃ i : Fin M.H.count, ∃ r : ℝ, 0 < r ∧
      z ∈ (M.H.coord i).source ∧ closedBall (M.H.coord i z) r ⊆ M.H.core i := by
    intro z
    obtain ⟨i, hz, hc⟩ := M.H.covers z
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 (M.H.isOpen i) _ hc
    exact ⟨i, ρ / 2, half_pos hρ, hz, (closedBall_subset_ball (half_lt_self hρ)).trans hsub⟩
  choose idx r hr hsrc hball using hloc
  have hsmall : ∀ z : a.domain.curve.N, ∃ δ : ℝ, 0 < δ ∧ ∀ t : M.U, ‖t‖ < δ →
      ∀ y ∈ ball (M.H.coord (idx z) z) (r z),
        liftPoint M (idx z) (y, fun j => M.H.source (M.ξ t) (idx z) j y) ∈ O := by
    intro z
    have hK : IsCompact (closedBall (M.H.coord (idx z) z) (r z)) := isCompact_closedBall _ _
    have hclB : closure (ball (M.H.coord (idx z) z) (r z))
        ⊆ closedBall (M.H.coord (idx z) z) (r z) := closure_ball_subset_closedBall
    have hrc : EL.IsChartRelCompact (ball (M.H.coord (idx z) z) (r z)) (M.H.core (idx z)) :=
      ⟨hK.of_isClosed_subset isClosed_closure hclB, hclB.trans (hball z)⟩
    obtain ⟨C, hC, hC'⟩ :=
      EL.Impl.SobolevChartEmbedding.InteriorEstimate.interiorChartEstimate
        (M.H.core (idx z)) (M.H.isOpen (idx z)) k 0 (ENNReal.ofReal p) (sobolevExponent M)
        (pointwise_zero M) (ball (M.H.coord (idx z) z) (r z)) isOpen_ball hrc
    obtain ⟨ε, hε, htube⟩ := exists_tube M (idx z) hO h0 hK (hball z)
    refine ⟨ε / (C + 1), div_pos hε (by linarith), fun t ht y hy => ?_⟩
    refine htube y (ball_subset_closedBall hy) _ ((pi_norm_lt_iff hε).2 fun j => ?_)
    have hs := (M.source (M.ξ t)).1 ⟨t, rfl⟩ (idx z) j
    have hc0 : ContDiffOn ℝ (0 : ℕ) (M.H.source (M.ξ t) (idx z) j) (M.H.core (idx z)) := by
      exact_mod_cast contDiffOn_zero.2 hs.2
    have hb := (hC' _ hs.1 hc0 y (subset_closure hy)).1
    calc ‖M.H.source (M.ξ t) (idx z) j y‖
        ≤ C * EL.chartSobolevNorm (M.H.core (idx z)) k (ENNReal.ofReal p)
            (M.H.source (M.ξ t) (idx z) j) := hb
      _ ≤ C * ‖t‖ := mul_le_mul_of_nonneg_left (norm_component_le M t (idx z) j) hC.le
      _ ≤ (C + 1) * ‖t‖ := by nlinarith [norm_nonneg t]
      _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left ht (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith : C + 1 ≠ 0)
  choose δ hδ hin using hsmall
  have hopen : ∀ z : a.domain.curve.N, IsOpen ((M.H.coord (idx z)).source ∩
      M.H.coord (idx z) ⁻¹' ball (M.H.coord (idx z) z) (r z)) :=
    fun z => (M.H.coord (idx z)).isOpen_inter_preimage isOpen_ball
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ hopen
    (fun z _ => mem_iUnion.2 ⟨z, hsrc z, mem_ball_self (hr z)⟩)
  refine ⟨⋂ z ∈ s, ball (0 : M.U) (δ z), isOpen_biInter_finset fun _ _ => isOpen_ball,
    mem_iInter₂.2 fun z _ => mem_ball_self (hδ z), fun t ht z' => ?_⟩
  obtain ⟨z, hz, hz'⟩ := mem_iUnion₂.1 (hs (mem_univ z'))
  have htz : ‖t‖ < δ z := mem_ball_zero_iff.1 (mem_iInter₂.1 ht z hz)
  have hy : M.H.coord (idx z) z' ∈ ball (M.H.coord (idx z) z) (r z) := hz'.2
  have hycore : M.H.coord (idx z) z' ∈ M.H.core (idx z) := hball z (ball_subset_closedBall hy)
  set Φ : EL.PlaneCoord → EL.PlaneCoord × (Fin M.H.dim → ℝ) :=
    fun y => (y, fun j => M.H.source (M.ξ t) (idx z) j y) with hΦdef
  have hΦ : ContDiffAt ℝ 1 Φ (M.H.coord (idx z) z') :=
    contDiffAt_id.prod (contDiffAt_pi.2 fun j =>
      (contDiffOn_components M t (idx z) j).contDiffAt ((M.H.isOpen (idx z)).mem_nhds hycore))
  have hcoord : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, EL.PlaneCoord) 1 (M.H.coord (idx z)) z' :=
    ((M.H.smooth (idx z)).contMDiffAt
      ((M.H.coord (idx z)).open_source.mem_nhds hz'.1)).of_le (by exact_mod_cast le_top)
  have hlift : ContMDiffAt 𝓘(ℝ, EL.PlaneCoord × (Fin M.H.dim → ℝ)) 𝓘(ℝ, V).tangent 1
      (liftPoint M (idx z)) (Φ (M.H.coord (idx z) z')) :=
    ((contMDiffOn_liftPoint M (idx z)).contMDiffAt
      (((M.H.isOpen (idx z)).prod isOpen_univ).mem_nhds
        ⟨hycore, mem_univ _⟩)).of_le (by exact_mod_cast le_top)
  have hmem : liftPoint M (idx z) (Φ (M.H.coord (idx z) z')) ∈ O := hin z t htz _ hy
  have hE : ContMDiffAt 𝓘(ℝ, V).tangent 𝓘(ℝ, V) 1
      (fun T : TangentBundle 𝓘(ℝ, V) X => exp T.1 T.2)
      (liftPoint M (idx z) (Φ (M.H.coord (idx z) z'))) :=
    (hexp.contMDiffAt (hO.mem_nhds hmem)).of_le (by exact_mod_cast le_top)
  have hcomp := hE.comp z' (hlift.comp z' (hΦ.contMDiffAt.comp z' hcoord))
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [(hopen z).mem_nhds hz'] with w hw
  have hwc : M.H.coord (idx z) w ∈ M.H.core (idx z) := hball z (ball_subset_closedBall hw.2)
  have hw' : liftPoint M (idx z) (Φ (M.H.coord (idx z) w))
      = ⟨a.u (a.domain.curve.ν w), M.ξ t (a.domain.curve.ν w)⟩ :=
    liftPoint_eq M (idx z) (fun z => M.ξ t (a.domain.curve.ν z)) hw.1 hwc
  show exp _ _ = exp (liftPoint M (idx z) (Φ (M.H.coord (idx z) w))).1
    (liftPoint M (idx z) (Φ (M.H.coord (idx z) w))).2
  rw [hw']

end Coords

/-- Vertical coordinates exist at every thickened map, with a local addition which is smooth on a
neighbourhood of the zero section. -/
theorem exists_coordinates (M : Model a k p) :
    letI := J.ac.manifold
    ∃ c : Coordinates M, ∃ O : Set (TangentBundle 𝓘(ℝ, V) X), IsOpen O ∧
      (∀ x : X, (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ O) ∧
      ContMDiffOn 𝓘(ℝ, V).tangent 𝓘(ℝ, V) ∞
        (fun t : TangentBundle 𝓘(ℝ, V) X => c.exp t.1 t.2) O := by
  letI := J.ac.manifold
  haveI := W.compact
  haveI := W.hausdorff
  haveI := J.ac.finite
  obtain ⟨exp, based, ⟨O, hO, h0, hexp⟩, lin⟩ := exists_localAddition (V := V) (X := X)
  have hsm : ∀ x : X, ContMDiffAt 𝓘(ℝ, V).tangent 𝓘(ℝ, V) ∞
      (fun t : TangentBundle 𝓘(ℝ, V) X => exp t.1 t.2) ⟨x, 0⟩ :=
    fun x => (hexp.contMDiffAt (hO.mem_nhds (h0 x)))
  obtain ⟨tr, hc, hid, htr⟩ :=
    exists_complexTransport J.ac.endo J.ac.sq J.smooth exp based hsm
  obtain ⟨R, hR, h0R, hrep⟩ := Coords.exists_radius M exp hO h0 hexp
  exact ⟨{ exp := exp, based := based, smooth := hsm, linearization := lin, transport := tr,
           complexLinear := hc, identity := hid, smoothTransport := htr, radius := R,
           isOpen := hR, zero_mem := h0R, continuousRep := hrep }, O, hO, h0, hexp⟩

end ImplicitAtlas.Full.GW.Vertical

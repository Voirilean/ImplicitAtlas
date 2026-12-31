import ImplicitAtlas.Specs.Full.GW.AtlasFamilyNeck
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev.CylInterior
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert.Geometry
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.CoreDefect.Fibre

/-!
# Pointwise differentiability of neck fields and preglued positions on `interior`

On the open cylinder `interior (p.1 j)`, every Sobolev field `neckField p w j b` from
`SourceSq` is differentiable at every point, and the preglued position `position g p j b`
is smooth (hence differentiable).
-/
set_option maxHeartbeats 1200000

noncomputable section
open scoped Manifold ContDiff BigOperators Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyNeck
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Spaces.Sobolev
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.CoreDefect
open MeasureTheory Set Filter AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Linearization

variable {I : Context} {g : G I}

theorem isOpen_interior (a : ℂ) : IsOpen (interior a) := by
  have hc : Continuous (fun y : PlaneCoord => y 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous
  by_cases ha : a = 0
  · have h : interior a = {y : PlaneCoord | 0 < y 1} := by
      ext y; simp [AtlasFamilyNeck.interior, ha]
    rw [h]
    exact isOpen_lt continuous_const hc
  · have h : interior a = {y : PlaneCoord | 0 < y 1} ∩ {y : PlaneCoord | y 1 < 6 * length a} := by
      ext y; simp [AtlasFamilyNeck.interior, ha]
    rw [h]
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

theorem interior_subset_valid {a : ℂ} {y : PlaneCoord} (hy : y ∈ interior a) :
    valid a (y 1) :=
  ⟨hy.1.le, hy.2.imp id le_of_lt⟩

theorem interior_subset_wide {a : ℂ} {y : PlaneCoord} (hy : y ∈ interior a) :
    y ∈ wide a :=
  valid_mem_wide (interior_subset_valid hy)

private lemma coord0_abs_le_norm (x : PlaneCoord) : |x 0| ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  have h := Finset.single_le_sum (f := fun j : Fin 2 => ‖x j‖ ^ 2)
    (fun j _ => sq_nonneg ‖x j‖) (Finset.mem_univ (0 : Fin 2))
  simpa [Real.norm_eq_abs, sq_abs] using h

private lemma small_ball_subset_three_strips (y : PlaneCoord) {r : ℝ} (hr : r ≤ 1 / 16) :
    Metric.ball y r ⊆
      (Metric.ball y r ∩ {z : PlaneCoord | ((⌊y 0⌋ - 1 : ℤ) : ℝ) ≤ z 0 ∧ z 0 < ((⌊y 0⌋ - 1 : ℤ) : ℝ) + 1}) ∪
      ((Metric.ball y r ∩ {z : PlaneCoord | (⌊y 0⌋ : ℝ) ≤ z 0 ∧ z 0 < (⌊y 0⌋ : ℝ) + 1}) ∪
       (Metric.ball y r ∩ {z : PlaneCoord | ((⌊y 0⌋ + 1 : ℤ) : ℝ) ≤ z 0 ∧ z 0 < ((⌊y 0⌋ + 1 : ℤ) : ℝ) + 1})) := by
  intro z hz
  have hdist : |z 0 - y 0| < 1 / 16 := by
    have h1 : |z 0 - y 0| ≤ ‖z - y‖ := by simpa using coord0_abs_le_norm (z - y)
    have h2 : ‖z - y‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    linarith
  have hlo : (⌊y 0⌋ : ℝ) ≤ y 0 := Int.floor_le (y 0)
  have hhi : y 0 < (⌊y 0⌋ : ℝ) + 1 := Int.lt_floor_add_one (y 0)
  have h1 : ((⌊y 0⌋ - 1 : ℤ) : ℝ) ≤ z 0 := by push_cast; linarith [(abs_lt.mp hdist).1]
  have h2 : z 0 < ((⌊y 0⌋ + 2 : ℤ) : ℝ) := by push_cast; linarith [(abs_lt.mp hdist).2]
  have hm_lo : ⌊y 0⌋ - 1 ≤ ⌊z 0⌋ := Int.le_floor.mpr h1
  have hm_hi : ⌊z 0⌋ < ⌊y 0⌋ + 2 := Int.floor_lt.mpr h2
  have hz_lo : (⌊z 0⌋ : ℝ) ≤ z 0 := Int.floor_le (z 0)
  have hz_hi : z 0 < (⌊z 0⌋ : ℝ) + 1 := Int.lt_floor_add_one (z 0)
  have hcases : ⌊z 0⌋ = ⌊y 0⌋ - 1 ∨ ⌊z 0⌋ = ⌊y 0⌋ ∨ ⌊z 0⌋ = ⌊y 0⌋ + 1 := by omega
  rcases hcases with h | h | h
  · left; exact ⟨hz, by rw [← h]; exact hz_lo, by rw [← h]; exact hz_hi⟩
  · right; left; exact ⟨hz, by rw [← h]; exact hz_lo, by rw [← h]; exact hz_hi⟩
  · right; right; exact ⟨hz, by rw [← h]; exact hz_lo, by rw [← h]; exact hz_hi⟩

private lemma strip_small_ball_integrable {ι : Type*} [Fintype ι]
    {reg : CylinderRegion} {k : ℕ} {δ : ℝ} (hδ0 : 0 < δ)
    {f : PlaneCoord → ι → ℝ} {G : List (Fin 2) → PlaneCoord → ι → ℝ}
    {c : ι → ℝ}
    (hper : IsPeriodicIn reg f) (hG : HasCovJet reg.strip 0 k f G)
    (hwf : weightedFinite (volume.restrict reg.period) k δ reg.distance (pieceJets c f G))
    (y : PlaneCoord) {r : ℝ} (hr : r ≤ 1 / 16) (hball : Metric.ball y r ⊆ reg.strip) :
    IntegrableOn (fun z => ∑ j ∈ Finset.range (k + 1), (pieceJets c f G z j) ^ 2)
      (Metric.ball y r) volume := by
  let E := fun z => ∑ j ∈ Finset.range (k + 1), (pieceJets c f G z j) ^ 2
  have hE_nn : ∀ z, 0 ≤ E z := fun z => Finset.sum_nonneg fun _ _ => sq_nonneg _
  let S : ℤ → Set PlaneCoord := fun m =>
    Metric.ball y r ∩ {z : PlaneCoord | (m : ℝ) ≤ z 0 ∧ z 0 < (m : ℝ) + 1}
  have hS_meas : ∀ m : ℤ, MeasurableSet (S m) := fun m =>
    Metric.isOpen_ball.measurableSet.inter
      ((measurableSet_le measurable_const (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).inter
       (measurableSet_lt (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable measurable_const))
  have hS_int : ∀ m : ℤ, IntegrableOn E (S m) volume := by
    intro m
    let T : Set PlaneCoord := (fun x => intShift m + x) ⁻¹' S m
    have hT_meas : MeasurableSet T :=
      (hS_meas m).preimage (continuous_const.add continuous_id).measurable
    have hT_sub_strip : T ⊆ reg.strip := fun x hx =>
      (mem_strip_intShift_add reg m x).mp (hball hx.1)
    have hT_sub_period : T ⊆ reg.period := by
      intro x hx
      have hstrip := hT_sub_strip hx
      have h0 : 0 ≤ x 0 ∧ x 0 < 1 := by
        have hmx := hx.2
        simp only [Set.mem_setOf_eq, PiLp.add_apply, intShift_apply_zero] at hmx
        constructor <;> linarith
      refine ⟨h0.1, h0.2, ?_⟩
      cases reg with
      | positive a => exact le_of_lt hstrip
      | negative b => exact le_of_lt hstrip
      | finite a b => exact ⟨le_of_lt hstrip.1, le_of_lt hstrip.2⟩
    have hmp : MeasurePreserving (fun x : PlaneCoord => intShift m + x) volume volume :=
      measurePreserving_add_left volume (intShift m)
    have h_ae : (fun x => E (intShift m + x)) =ᵐ[volume.restrict T] E :=
      ae_restrict_of_ae_restrict_of_subset hT_sub_strip (pieceJets_energy_intShift_ae hper hG c m)
    have h_dom : ∀ x ∈ T, E x ≤ Real.exp (δ / 8) * Real.exp (-2 * δ * reg.distance y) *
        (E x * Real.exp (2 * δ * reg.distance x)) := by
      intro x hx
      have hbx : intShift m + x ∈ Metric.ball y r := hx.1
      have hdist : |reg.distance x - reg.distance y| < 1 / 16 := by
        rw [← distance_intShift_add reg m x]
        exact (distance_sub_le reg (intShift m + x) y).trans_lt
          (lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_eq_norm] using hbx) hr)
      have hexp : 1 ≤ Real.exp (δ / 8) * Real.exp (-2 * δ * reg.distance y) *
          Real.exp (2 * δ * reg.distance x) := by
        rw [← Real.exp_add, ← Real.exp_add, Real.one_le_exp_iff]
        have := (abs_lt.mp hdist).1
        nlinarith
      calc E x = 1 * E x := (one_mul _).symm
        _ ≤ (Real.exp (δ / 8) * Real.exp (-2 * δ * reg.distance y) *
              Real.exp (2 * δ * reg.distance x)) * E x :=
            mul_le_mul_of_nonneg_right hexp (hE_nn x)
        _ = Real.exp (δ / 8) * Real.exp (-2 * δ * reg.distance y) *
              (E x * Real.exp (2 * δ * reg.distance x)) := by ring
    have hwf_T : IntegrableOn (fun x => E x * Real.exp (2 * δ * reg.distance x)) T volume :=
      IntegrableOn.mono_set hwf hT_sub_period
    have hint_T : IntegrableOn E T volume := by
      refine (hwf_T.const_mul (Real.exp (δ / 8) * Real.exp (-2 * δ * reg.distance y))).mono' ?_ ?_
      · have hexp_cont : Continuous (fun x => Real.exp (-(2 * δ * reg.distance x))) :=
          Real.continuous_exp.comp (continuous_const.mul reg.continuous_distance).neg
        refine (hwf_T.aestronglyMeasurable.mul hexp_cont.aestronglyMeasurable).congr ?_
        filter_upwards with x
        change (E x * Real.exp (2 * δ * reg.distance x)) * Real.exp (-(2 * δ * reg.distance x)) = E x
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      · exact (ae_restrict_iff' hT_meas).mpr (Filter.Eventually.of_forall fun x hx => by
          rw [Real.norm_eq_abs, abs_of_nonneg (hE_nn x)]
          exact h_dom x hx)
    have hint_shift : IntegrableOn (fun x => E (intShift m + x)) T volume :=
      hint_T.congr_fun_ae h_ae.symm
    exact (hmp.integrableOn_comp_preimage (Homeomorph.addLeft (intShift m)).measurableEmbedding).mp
      hint_shift
  exact ((hS_int (⌊y 0⌋ - 1)).union ((hS_int ⌊y 0⌋).union (hS_int (⌊y 0⌋ + 1)))).mono_set
    (small_ball_subset_three_strips y hr)

/-- Any periodic `W^{k,2}` cylinder function (`k ≥ 3`) is differentiable at every interior point. -/
theorem differentiableAt_of_hasPieceNormSq {ι : Type*} [Fintype ι]
    {reg : CylinderRegion} {k : ℕ} (hk : 3 ≤ k) {δ : ℝ} (hδ0 : 0 < δ)
    {f : PlaneCoord → ι → ℝ} {c : ι → ℝ} {s : ℝ}
    (hcont : ContinuousOn f reg.strip) (hper : IsPeriodicIn reg f)
    (hp : HasPieceNormSq reg 0 k δ c f s) {y : PlaneCoord} (hy : y ∈ reg.strip) :
    DifferentiableAt ℝ f y := by
  obtain ⟨G, hG, hwf, _⟩ := hp
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp reg.isOpen_strip y hy
  let r := min r₀ (1 / 16 : ℝ)
  have hr_pos : 0 < r := lt_min hr₀ (by norm_num)
  have hr_le : r ≤ 1 / 16 := min_le_right _ _
  have hball : Metric.ball y r ⊆ reg.strip := (Metric.ball_subset_ball (min_le_left _ _)).trans hball₀
  have hrel : IsChartRelCompact (Metric.ball y (r / 2)) (Metric.ball y r) :=
    ⟨(isCompact_closedBall y (r / 2)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall,
      Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by linarith))⟩
  obtain ⟨_, _, hloc⟩ := local_sobolev_vec_bound (ι := ι)
    (Metric.ball y r) (Metric.ball y (r / 2)) Metric.isOpen_ball Metric.isOpen_ball hrel k hk
  let h : PlaneCoord → ι → ℝ := fun z => f z - c
  let G' : List (Fin 2) → PlaneCoord → ι → ℝ := fun w z => if w = [] then f z - c else G w z
  have hG' : HasCovJet (Metric.ball y r) 0 k h G' :=
    hasCovJet_mono hball Metric.isOpen_ball.measurableSet (hasCovJet_sub_const reg.isOpen_strip hG c)
  have hcont_h : ContinuousOn h (Metric.ball y r) :=
    (hcont.mono hball).sub continuousOn_const
  have hint_E := strip_small_ball_integrable hδ0 hper hG hwf y hr_le hball
  have hint_h : IntegrableOn (fun z => ∑ j ∈ Finset.range (k + 1), (pieceJets 0 h G' z j) ^ 2)
      (Metric.ball y r) volume := by
    refine hint_E.congr_fun (fun z _ => ?_) Metric.isOpen_ball.measurableSet
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := pieceJets_sub_const_eq c f G z j
    simp only [h, G'] at h1 ⊢
    rw [h1]
  have hcd := (hloc h G' hcont_h hG' hint_h).1
  have hdiff_h : DifferentiableAt ℝ h y :=
    (hcd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))).differentiableAt
      (by exact_mod_cast (show (1 : ℕ) ≤ k - 2 by omega))
  have hf_eq : f = fun z => h z + c := by funext z; simp [h]
  rw [hf_eq]
  exact hdiff_h.add (differentiableAt_const c)

/-- Every Sobolev neck field from `SourceSq` is differentiable at every point of `interior (p.1 j)`. -/
theorem differentiableAt_neckField (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    {w : g.Field p} {e : g.D.S.E} {r : ℝ} (hsq : g.SourceSq p w e r)
    (j : Fin g.D.N) (b : Bool) {y : PlaneCoord} (hy : y ∈ interior (p.1 j)) :
    DifferentiableAt ℝ (g.neckField p w j b) y := by
  have hk : 3 ≤ g.D.k := by
    have := hg.1.2.2.2.2.2.2.2.2.1; omega
  have hδ : 0 < g.D.δ := hg.1.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, _, hcyl, _⟩ := hsq
  have hj := hcyl j
  unfold CylSq at hj
  by_cases ha : p.1 j = 0
  · simp only [ha, ↓reduceIte] at hj
    obtain ⟨x₁, x₂, htrue, hfalse, _⟩ := hj
    have hstrip : y ∈ PieceKind.bubbleEnd.region.strip := by
      simpa [PieceKind.region, CylinderRegion.strip] using hy.1
    have hsub : PieceKind.bubbleEnd.region.strip ⊆ {z : PlaneCoord | valid 0 (z 1)} := by
      intro z hz
      exact ⟨le_of_lt hz, Or.inl rfl⟩
    cases b
    · exact differentiableAt_of_hasPieceNormSq hk hδ (hfalse.1.mono hsub) hfalse.2.1 hfalse.2.2.2 hstrip
    · exact differentiableAt_of_hasPieceNormSq hk hδ (htrue.1.mono hsub) htrue.2.1 htrue.2.2.2 hstrip
  · simp only [ha, ↓reduceIte] at hj
    obtain ⟨c, htrue⟩ := hj
    have hstrip_eq : (PieceKind.bubbleNeck (length (p.1 j))).region.strip = interior (p.1 j) := by
      ext z; simp [PieceKind.region, CylinderRegion.strip, AtlasFamilyNeck.interior, ha]
    have hsub : (PieceKind.bubbleNeck (length (p.1 j))).region.strip ⊆
        {z : PlaneCoord | valid (p.1 j) (z 1)} := by
      intro z hz
      rw [hstrip_eq] at hz
      exact interior_subset_valid hz
    have hdiff_true : ∀ z ∈ interior (p.1 j),
        DifferentiableAt ℝ (g.neckField p w j true) z := fun z hz =>
      differentiableAt_of_hasPieceNormSq hk hδ (htrue.1.mono hsub) htrue.2.1 htrue.2.2.2
        (hstrip_eq.symm ▸ hz)
    cases b
    · have hsy : seam (p.1 j) y ∈ interior (p.1 j) := by
        refine ⟨?_, Or.inr ?_⟩ <;> simp only [seam_apply_one]
        · linarith [hy.2.resolve_left ha]
        · linarith [hy.1]
      have hseam_diff : DifferentiableAt ℝ (seam (p.1 j)) y := by
        have h : seam (p.1 j) = fun z => !₂[twist (p.1 j), 6 * length (p.1 j)] - z := by
          funext z; ext i; fin_cases i <;> simp [seam, plane]
        rw [h]
        exact (differentiableAt_const _).sub differentiableAt_id
      have hcomp := (hdiff_true (seam (p.1 j) y) hsy).comp y hseam_diff
      have hev : g.neckField p w j false =ᶠ[𝓝 y] fun z => g.neckField p w j true (seam (p.1 j) z) := by
        filter_upwards [(isOpen_interior (p.1 j)).mem_nhds hy] with z hz
        unfold G.neckField G.anchored
        rw [endPt_seam hg hp j ha false (interior_subset_wide hz)]
        rfl
      exact hcomp.congr_of_eventuallyEq hev
    · exact hdiff_true y hy

/-- The preglued position `position g p j b` is differentiable on `interior (p.1 j)`. -/
theorem differentiableAt_position (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (j : Fin g.D.N) (b : Bool) {y : PlaneCoord} (hy : y ∈ interior (p.1 j)) :
    DifferentiableAt ℝ (position g p j b) y := by
  letI := I.J.ac.manifold
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  have hwide : y ∈ wide (p.1 j) := interior_subset_wide hy
  have hcyl : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) ∞ (g.c.cyl p j b) (wide (p.1 j)) :=
    (((hg.2.2.1.2 p hp).2.2 j).2.2.2 b).1
  have hu_sm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ∞ (fun q => g.u p ((g.D.norm p).ν q)) :=
    (hg.2.2.2.2.1.2.2 p hp).1
  have hcomp : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) ∞
      (fun z => g.u p (g.c.endPt p j b z)) (interior (p.1 j)) :=
    hu_sm.comp_contMDiffOn (hcyl.mono fun _ hz => interior_subset_wide hz)
  have hpair : ContMDiffOn 𝓘(ℝ, PlaneCoord) (𝓘(ℝ, I.V).prod 𝓘(ℝ, I.V)) ∞
      (fun z => (g.node j, g.u p (g.c.endPt p j b z))) (interior (p.1 j)) :=
    contMDiffOn_const.prod_mk hcomp
  have hmaps : MapsTo (fun z => (g.node j, g.u p (g.c.endPt p j b z)))
      (interior (p.1 j)) g.tube.target := by
    intro z hz
    have hP := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b z (interior_subset_valid hz)
    have ht := (hg.2.2.2.1.2.2.2.2.2.2.1 _ hP.2.1).1
    change (g.node j, g.tube.exp (g.node j) (g.flat p j b (z 1, z 0))) ∈ g.tube.target at ht
    rwa [← hP.1] at ht
  have hlog : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
      (fun z => (⟨g.node j, g.tube.log (g.node j) (g.u p (g.c.endPt p j b z))⟩ : I.TX))
      (interior (p.1 j)) :=
    hg.2.2.2.1.2.2.2.1.comp hpair hmaps
  have hcd : ContDiffOn ℝ ∞
      (fun z => g.tube.log (g.node j) (g.u p (g.c.endPt p j b z))) (interior (p.1 j)) :=
    contDiffOn_snd_const (g.node j) hlog (fun _ _ => rfl)
  have hdiff : DifferentiableAt ℝ
      (fun z => g.tube.log (g.node j) (g.u p (g.c.endPt p j b z))) y :=
    (hcd.contDiffAt ((isOpen_interior (p.1 j)).mem_nhds hy)).differentiableAt (by simp)
  have hev : position g p j b =ᶠ[𝓝 y]
      fun z => g.tube.log (g.node j) (g.u p (g.c.endPt p j b z)) := by
    filter_upwards [(isOpen_interior (p.1 j)).mem_nhds hy] with z hz
    have hP := ((hg.2.2.2.2.1.2.2 p hp).2.2.2 j).2 b z (interior_subset_valid hz)
    have hinv := (hg.2.2.2.1.2.2.2.2.2.2.1 _ hP.2.1).2
    change g.tube.log (g.node j) (g.tube.exp (g.node j) (g.flat p j b (z 1, z 0))) =
      position g p j b z at hinv
    rw [← hP.1] at hinv
    exact hinv.symm
  exact hdiff.congr_of_eventuallyEq hev

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.TwoPaths.NeckDefect.Linearization

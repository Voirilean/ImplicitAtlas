import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.FarPiece
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.NearPatch
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.Chart
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.Sum
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.Stages

/-! The weighted tail part of the difference of the pulled-back linearizations: the sum of the
estimates near the cut and on the windows far out, along every stage. -/

noncomputable section

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst
  (inpt)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
  (refl_zero refl_one refl_iso outward_refl coord_dist pt_norm cover_bound jets_sq_le sum_sq_le
    sq_sum_le sob_of_jets enorm_ne_top)
open scoped Manifold ContDiff Topology ENNReal

/-- The weak equation of the pulled operator, on representatives. -/
theorem pull_weak {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {x₀ : FloerParameterFiber T p q k δ} {U : Set (FloerParameterFiber T p q k δ)}
    (g : FloerGeometricTrivialization x₀ U)
    (D : ∀ x : U, g.toTrivialization.Ws x →L[ℝ] g.toTrivialization.Ys x)
    (hD : ∀ x : U, IsFloerLinearizationOn
      (g.toTrivialization.srcModel x) (g.toTrivialization.tgtModel x) (D x))
    (y : U) (C : FloerConnectionData y.1.1.raw) (w : g.W) (ξ : FloerAlong x₀.1.raw)
    (η : FloerForms x₀.1.raw) (hξ : g.toTrivialization.srcRef.rel w ξ)
    (hη : g.toTrivialization.tgtRef.rel (g.toTrivialization.pull D y w) η) :
    FloerWeakEquation C .trajectory
      (floerTransportSection (g.toTrivialization.srcTransport y) ξ)
      (floerTransportForm (g.toTrivialization.tgtTransport y) η) := by
  have ht := g.toTrivialization.tgt_rep y _ _ hη
  have e : g.toTrivialization.tgtIso y (g.toTrivialization.pull D y w) =
      D y (g.toTrivialization.srcIso y w) := by
    simp [FloerTrivialization.pull]
  rw [e] at ht
  exact RealizesFloerDerivativeOn.weak (hD y) C (g.toTrivialization.src_rep y w ξ hξ) ht

/-- **The estimate of the weighted tail along one stage.** -/
theorem stage_est {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R R₀ : ℕ}
    (x0 : FloerStage T p q k δ R₀) {U : Set (FloerParameterFiber T p q k δ)}
    (g : FloerGeometricTrivialization x0.includeData U)
    (D : ∀ x : U, g.toTrivialization.Ws x →L[ℝ] g.toTrivialization.Ys x)
    (hD : ∀ x : U, IsFloerLinearizationOn
      (g.toTrivialization.srcModel x) (g.toTrivialization.tgtModel x) (D x))
    (a : FloerStage T p q k δ R) (ha : a.includeData ∈ U) (b : Bool) (dd : Fin 2)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ c in @nhds _ (FloerStage.standard T p q k δ R) a, ∀ hc : c.includeData ∈ U,
      ∀ (w : g.W) (η0 η1 : FloerForms x0.includeData.1.raw),
        g.toTrivialization.tgtRef.rel (g.toTrivialization.pull D ⟨c.includeData, hc⟩ w) η0 →
        g.toTrivialization.tgtRef.rel (g.toTrivialization.pull D ⟨a.includeData, ha⟩ w) η1 →
        tailForm g.toTrivialization.tgtRef.choice b dd (fun y => η0 y - η1 y) ≤ ε * ‖w‖ := by
  haveI : FiniteDimensional ℝ T.E := T.σ.finite
  have hk6 : 6 ≤ k := a.small.1
  have hk : 4 ≤ k := by omega
  have hδ : 0 ≤ δ := a.small.2.1.le
  obtain ⟨c₀, hc₀⟩ : ∃ c : FloerNormChoice x0.includeData.1.raw,
      c = g.toTrivialization.tgtRef.choice := ⟨_, rfl⟩
  rw [← hc₀]
  obtain ⟨cs, hcs⟩ : ∃ c : FloerNormChoice x0.includeData.1.raw,
      c = g.toTrivialization.srcRef.choice := ⟨_, rfl⟩
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = c₀.cut := ⟨_, rfl⟩
  obtain ⟨cS, hcSdef⟩ : ∃ c : ℝ, c = cs.cut := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hcdef ▸ c₀.zero_le_cut
  have hcS0 : 0 ≤ cS := hcSdef ▸ cs.zero_le_cut
  obtain ⟨A, hA⟩ : ∃ A : ∀ b, FloerTube (floerOrbitAt p q b), ∀ b, A b = c₀.tube b :=
    ⟨fun b => c₀.tube b, fun _ => rfl⟩
  have h0in : x0.map.inTube b (A b) c := by
    rw [hA, hcdef]
    exact c₀.inTube b
  have hain : a.map.inTube b (A b) c := by
    have hs := g.same_tgt_choice ⟨a.includeData, ha⟩
    have h := (g.toTrivialization.tgtModel ⟨a.includeData, ha⟩).choice.inTube b
    have htube : (show FloerTube (floerOrbitAt p q b) from
          (g.toTrivialization.tgtModel ⟨a.includeData, ha⟩).choice.tube b) =
        (show FloerTube (floerOrbitAt p q b) from g.toTrivialization.tgtRef.choice.tube b) :=
      hs.2.1 b
    have h' : a.map.inTube b
        (show FloerTube (floerOrbitAt p q b) from
          (g.toTrivialization.tgtModel ⟨a.includeData, ha⟩).choice.tube b)
        (g.toTrivialization.tgtModel ⟨a.includeData, ha⟩).choice.cut := h
    rw [htube, hs.1] at h'
    rw [hA, hcdef, hc₀]
    exact h'
  have h0inS : x0.map.inTube b (cs.tube b) cS := by
    rw [hcSdef]
    exact cs.inTube b
  -- the constant parameter
  obtain ⟨S0, hS0⟩ : ∃ S0 : ℝ, S0 = max (R:ℝ) (R₀:ℝ) := ⟨_, rfl⟩
  obtain ⟨σ0, hσ0⟩ : ∃ σ0 : ℝ, σ0 = if b then S0 else -S0 := ⟨_, rfl⟩
  have hσR : (R:ℝ) ≤ if b then σ0 else -σ0 := by
    have h : (R:ℝ) ≤ S0 := hS0 ▸ le_max_left _ _
    cases b <;> simp [hσ0, h]
  have hσR0 : (R₀:ℝ) ≤ if b then σ0 else -σ0 := by
    have h : (R₀:ℝ) ≤ S0 := hS0 ▸ le_max_right _ _
    cases b <;> simp [hσ0, h]
  -- the charts over the times
  have hfar := fun τ : ℝ => far_chart x0 g a A b σ0 τ
  choose rf ρf hrf hrf4 hρf bxf aaf ef hchart hW using hfar
  obtain ⟨tf, htf, hcovT⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).elim_nhds_subcover
    (fun τ => ball τ (rf τ / 16))
    (fun τ _ => ball_mem_nhds τ (by have := hrf τ; positivity))
  -- where the far region starts
  obtain ⟨S, hS1, hS2, hS3, hS4, hslog⟩ : ∃ S : ℝ, c + 2 ≤ S ∧ cS + 2 ≤ S ∧ (R : ℝ) ≤ S ∧
      (R₀ : ℝ) ≤ S ∧ ∀ τ ∈ tf, ∀ y : PlaneCoord, S ≤ y 1 →
        ‖x0.map.logAt b (A b) y‖ ≤ ρf τ / 2 ∧ ‖a.map.logAt b (A b) y‖ ≤ ρf τ / 2 := by
    have h1 : ∀ᶠ S : ℝ in atTop, ∀ τ ∈ tf, ∀ y : PlaneCoord, S ≤ y 1 →
        ‖x0.map.logAt b (A b) y‖ ≤ ρf τ / 2 ∧ ‖a.map.logAt b (A b) y‖ ≤ ρf τ / 2 := by
      refine (eventually_all_finset tf).2 fun τ _ => ?_
      have u1 := Tube.logAt_small x0.includeData.1.raw b (A b) (half_pos (hρf τ))
      have u2 := Tube.logAt_small a.includeData.1.raw b (A b) (half_pos (hρf τ))
      filter_upwards [u1, u2] with S v1 v2 y hy
      exact ⟨(v1 y hy).le, (v2 y hy).le⟩
    obtain ⟨S, h⟩ := (h1.and ((eventually_ge_atTop (c + 2)).and
      ((eventually_ge_atTop (cS + 2)).and ((eventually_ge_atTop (R : ℝ)).and
      (eventually_ge_atTop (R₀ : ℝ)))))).exists
    exact ⟨S, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, h.1⟩
  -- the margin of the patch cover of the source
  obtain ⟨μ, hμ, hcov⟩ : ∃ μ > 0, ∀ y : PlaneCoord, -μ ≤ y 0 → y 0 ≤ 1 + μ → -(cS + μ) ≤ y 1 →
      y 1 ≤ cS + μ → ∃ j, y ∈ (cs.patch j).region := by
    set K : Set PlaneCoord := {y | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ -cS ≤ y 1 ∧ y 1 ≤ cS} with hK
    have hKs : K ⊆ ⋃ j, (cs.patch j).region := by
      intro y hy
      refine cs.covers ⟨hy.1, hy.2.1, ?_⟩
      rw [← hcSdef]
      exact abs_le.2 ⟨hy.2.2.1, hy.2.2.2⟩
    obtain ⟨μ, hμ, hsub⟩ := (ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail.isCompact_rect
      0 1 (-cS) cS).exists_cthickening_subset_open
      (isOpen_iUnion fun j => (cs.patch j).isOpen_region) hKs
    refine ⟨μ/2, by positivity, fun y h1 h2 h3 h4 => ?_⟩
    refine mem_iUnion.1 (hsub ?_)
    obtain ⟨z, hz⟩ : ∃ z : PlaneCoord,
        z = Tube.pt (max 0 (min 1 (y 0))) (max (-cS) (min cS (y 1))) := ⟨_, rfl⟩
    have hzK : z ∈ K := by
      rw [hz]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [Tube.pt_zero]; exact le_max_left _ _
      · rw [Tube.pt_zero]; exact max_le zero_le_one (min_le_left _ _)
      · rw [Tube.pt_one]; exact le_max_left _ _
      · rw [Tube.pt_one]; exact max_le (by linarith) (min_le_left _ _)
    refine mem_cthickening_of_dist_le _ z μ K hzK ?_
    have hc0' : |y 0 - z 0| ≤ μ/2 := by
      rw [hz, Tube.pt_zero, abs_le]
      rcases le_total 1 (y 0) with h | h
      · rw [min_eq_left h, max_eq_right (zero_le_one' ℝ)]
        constructor <;> linarith
      · rw [min_eq_right h]
        rcases le_total 0 (y 0) with h' | h'
        · rw [max_eq_right h']
          constructor <;> linarith
        · rw [max_eq_left h']
          constructor <;> linarith
    have hc1' : |y 1 - z 1| ≤ μ/2 := by
      rw [hz, Tube.pt_one, abs_le]
      rcases le_total cS (y 1) with h | h
      · rw [min_eq_left h, max_eq_right (by linarith : -cS ≤ cS)]
        constructor <;> linarith
      · rw [min_eq_right h]
        rcases le_total (-cS) (y 1) with h' | h'
        · rw [max_eq_right h']
          constructor <;> linarith
        · rw [max_eq_left h']
          constructor <;> linarith
    rw [dist_eq_norm]
    refine (pt_norm (y - z)).trans ?_
    show |y 0 - z 0| + |y 1 - z 1| ≤ μ
    linarith
  -- one ball around every point of the compact part
  obtain ⟨Z, hZ⟩ : ∃ Z : Set PlaneCoord, Z = {y | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ c ≤ y 1 ∧ y 1 ≤ S + 2} :=
    ⟨_, rfl⟩
  have H : ∀ z : PlaneCoord, ∃ r : ℝ, ∃ Cg : ℝ≥0∞, 0 < r ∧ r ≤ 1 ∧ Cg ≠ ⊤ ∧ (z ∈ Z →
      ∀ ε' : ℝ, 0 < ε' →
      ∀ᶠ c' in @nhds _ (FloerStage.standard T p q k δ R) a, ∀ hc : c'.includeData ∈ U,
      ∀ (w : g.W) (ξ : FloerAlong x0.includeData.1.raw), g.toTrivialization.srcRef.rel w ξ →
      ∀ (η0 η1 : PlaneCoord → (PlaneCoord →L[ℝ] T.E))
        (C : FloerConnectionData (inpt c'.path c'.map c'.small))
        (C1 : FloerConnectionData (inpt a.path a.map a.small)),
        (∀ ξ', g.toTrivialization.srcRef.rel w ξ' →
          FloerWeakEquation C .trajectory
            (floerTransportSection (g.toTrivialization.srcTransport ⟨c'.includeData, hc⟩) ξ')
            (floerTransportForm (g.toTrivialization.tgtTransport ⟨c'.includeData, hc⟩) η0) ∧
          FloerWeakEquation C1 .trajectory
            (floerTransportSection (g.toTrivialization.srcTransport ⟨a.includeData, ha⟩) ξ')
            (floerTransportForm (g.toTrivialization.tgtTransport ⟨a.includeData, ha⟩) η1)) →
        (∀ i, IsChartSobolev (ball z (r/8)) (k-1) 2 (fun y =>
          x0.includeData.1.raw.tubeExpr b (A b) (fun u => (η0 u - η1 u) (planeDir dd)) y i)) ∧
        (∑ i, chartSobolevENorm (ball z (r/8)) (k-1) 2 (fun y =>
          x0.includeData.1.raw.tubeExpr b (A b) (fun u => (η0 u - η1 u) (planeDir dd)) y i)) ≤
          ENNReal.ofReal ε' *
            (Cg * ENNReal.ofReal (g.toTrivialization.srcRef.choice.sourceNorm ξ))) := by
    intro z
    by_cases hz : z ∈ Z
    swap
    · exact ⟨1, 0, one_pos, le_rfl, ENNReal.zero_ne_top, fun h => absurd h hz⟩
    have hz' := hz
    rw [hZ] at hz'
    obtain ⟨hz00, hz01, hz1c, hz1S⟩ := hz'
    letI := T.σ.manifold
    obtain ⟨aa, haa⟩ : ∃ aa : T.M, aa = a.map.outward b z := ⟨_, rfl⟩
    have hsrc : ∀ (u : FloerCylinderMap T p q) (x : T.M),
        IsOpen {y : PlaneCoord | u.outward b y ∈ (extChartAt T.I x).source} := fun u x =>
      (isOpen_extChartAt_source (I := T.I) x).preimage (Tube.outward_cont u b)
    have himg : ∀ (u : FloerCylinderMap T p q) {o : FloerEnd T} (B : FloerTube o),
        IsOpen {y : PlaneCoord | u.outward b y ∈ B.image (y 0 : FloerTime)} := fun u o B =>
      B.openImage.preimage (f := fun y : PlaneCoord => (y 0, u.outward b y))
        (Tube.cont0.prod_mk (Tube.outward_cont u b))
    have haz : a.map.outward b z ∈ (extChartAt T.I aa).source := by
      rw [haa]
      exact mem_extChartAt_source (I := T.I) _
    obtain ⟨rc, hrc, -, hcore⟩ := Topo.core_log (fun b => {A b}) c a.path a.small a.map
      a.weighted b (A b) ((A b).frame ((0:ℝ) : FloerTime)).symm z (hain z hz1c)
    by_cases htail : cS + μ/2 ≤ z 1
    · obtain ⟨xz, hxz⟩ : ∃ xz : T.M, xz = x0.map.outward b z := ⟨_, rfl⟩
      set G : Set PlaneCoord := ({y | x0.map.outward b y ∈ (A b).image (y 0 : FloerTime)} ∩
        {y | x0.map.outward b y ∈ (extChartAt T.I xz).source}) ∩
        (({y | a.map.outward b y ∈ (A b).image (y 0 : FloerTime)} ∩
        {y | a.map.outward b y ∈ (extChartAt T.I aa).source}) ∩
        {y | x0.map.outward b y ∈ (cs.tube b).image (y 0 : FloerTime)}) with hG
      have hGo : IsOpen G := ((himg x0.map (A b)).inter (hsrc x0.map xz)).inter
        (((himg a.map (A b)).inter (hsrc a.map aa)).inter (himg x0.map (cs.tube b)))
      have hzG : z ∈ G := by
        refine ⟨⟨h0in z hz1c, ?_⟩, ⟨hain z hz1c, haz⟩, h0inS z (by linarith)⟩
        rw [hxz]
        exact mem_extChartAt_source (I := T.I) _
      obtain ⟨r1, hr1, hr1G⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hGo.mem_nhds hzG)
      obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min (r1/2) (min rc (min 1 (μ/2))) := ⟨_, rfl⟩
      have hr0 : 0 < r := hr ▸ lt_min (half_pos hr1) (lt_min hrc (lt_min one_pos (half_pos hμ)))
      have hrr1 : r ≤ r1/2 := hr ▸ min_le_left _ _
      have hrrc : r ≤ rc := hr ▸ (min_le_right _ _).trans (min_le_left _ _)
      have hr1' : r ≤ 1 := hr ▸ (min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))
      have hrμ : r ≤ μ/2 := hr ▸ (min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _))
      have hG' : closedBall z (2*r) ⊆ G :=
        (closedBall_subset_closedBall (by linarith)).trans hr1G
      refine ⟨r, ((2 * (cs.tube b).n : ℕ) : ℝ≥0∞), hr0, hr1', ENNReal.natCast_ne_top _,
        fun _ ε' hε' => ?_⟩
      have h := near_tube x0 g a ha A c hc0 b dd z aa r rc hr0 hrrc hr1' ⟨hz00, hz01⟩
        (by rw [← hcs, ← hcSdef]; linarith) hcore (fun y hy => by
          have h := hG' hy
          rw [← hcs, ← hxz]
          exact ⟨h.1.1, h.1.2, h.2.1.1, h.2.1.2, h.2.2⟩) ε' hε'
      rw [← hcs] at h ⊢
      exact h
    · push_neg at htail
      have hz'1 : reflectAt b z 1 = if b then z 1 else -(z 1) := refl_one b z
      obtain ⟨j, hj⟩ : ∃ j, reflectAt b z ∈ (cs.patch j).region := by
        refine hcov _ (by rw [refl_zero]; linarith) (by rw [refl_zero]; linarith) ?_ ?_
        · rw [hz'1]
          split_ifs <;> linarith
        · rw [hz'1]
          split_ifs <;> linarith
      have hrefl : Continuous (reflectAt b) := by
        obtain ⟨E, hE⟩ := refl_iso b
        have e : reflectAt b = E := funext hE
        rw [e]
        exact E.continuous
      set G : Set PlaneCoord := ({y | x0.map.outward b y ∈ (A b).image (y 0 : FloerTime)} ∩
        {y | x0.map.outward b y ∈ (extChartAt T.I (show T.M from (cs.patch j).base)).source}) ∩
        (({y | a.map.outward b y ∈ (A b).image (y 0 : FloerTime)} ∩
        {y | a.map.outward b y ∈ (extChartAt T.I aa).source}) ∩
        reflectAt b ⁻¹' (cs.patch j).region) with hG
      have hGo : IsOpen G := ((himg x0.map (A b)).inter (hsrc x0.map _)).inter
        (((himg a.map (A b)).inter (hsrc a.map aa)).inter
          ((cs.patch j).isOpen_region.preimage hrefl))
      have hzG : z ∈ G := by
        refine ⟨⟨h0in z hz1c, ?_⟩, ⟨hain z hz1c, haz⟩, hj⟩
        have h := (cs.patch j).inPatch (subset_closure hj)
        rwa [outward_refl] at h
      obtain ⟨r1, hr1, hr1G⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hGo.mem_nhds hzG)
      obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min (r1/2) (min rc 1) := ⟨_, rfl⟩
      have hr0 : 0 < r := hr ▸ lt_min (half_pos hr1) (lt_min hrc one_pos)
      have hrr1 : r ≤ r1/2 := hr ▸ min_le_left _ _
      have hrrc : r ≤ rc := hr ▸ (min_le_right _ _).trans (min_le_left _ _)
      have hr1' : r ≤ 1 := hr ▸ (min_le_right _ _).trans (min_le_right _ _)
      have hG' : closedBall z (2*r) ⊆ G :=
        (closedBall_subset_closedBall (by linarith)).trans hr1G
      refine ⟨r, 1, hr0, hr1', ENNReal.one_ne_top, fun _ ε' hε' => ?_⟩
      subst hcs
      exact near_patch x0 g a ha A c hc0 b dd z aa j r rc hr0 hrrc hcore (fun y hy => by
        have h := hG' hy
        exact ⟨h.1.1, h.1.2, h.2.1.1, h.2.1.2, h.2.2⟩) ε' hε'
  choose r Cg hr0 hr1 hCg H using H
  have hZc : IsCompact Z := hZ ▸
    ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail.isCompact_rect
      0 1 c (S + 2)
  obtain ⟨t, htZ, hcovZ⟩ := hZc.elim_nhds_subcover (fun z => ball z (r z / 8))
    (fun z _ => ball_mem_nhds z (by have := hr0 z; positivity))
  -- the constant of the whole estimate
  obtain ⟨st, hst⟩ : ∃ st : ℝ → ℝ, ∀ τ, st τ = rf τ / 16 := ⟨_, fun _ => rfl⟩
  have hst0 : ∀ τ, 0 < st τ := fun τ => by
    rw [hst]
    have := hrf τ
    positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0∞, M = (∑ z ∈ t, ENNReal.ofReal (Real.exp (2 * δ * (S + 3))) *
      (Cg z) ^ 2) + ∑ τ ∈ tf, ENNReal.ofReal (Real.exp (4 * δ)) * ((cs.tube b).n : ℝ≥0∞) * 3 *
        ((⌈2 / st τ⌉₊ + 1 : ℕ) : ℝ≥0∞) := ⟨_, rfl⟩
  have hMt : M ≠ ⊤ := by
    rw [hM]
    refine ENNReal.add_ne_top.2 ⟨(ENNReal.sum_lt_top.2 fun z _ => ?_).ne,
      (ENNReal.sum_lt_top.2 fun τ _ => ?_).ne⟩
    · exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (hCg z))).lt_top
    · exact (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.natCast_ne_top _)) (by norm_num)) (ENNReal.natCast_ne_top _)).lt_top
  obtain ⟨ε₁, hε₁⟩ : ∃ e : ℝ, e = ε / (M.toReal + 1) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  have hε₁0 : 0 < ε₁ := hε₁ ▸ by positivity
  have hsmall : ENNReal.ofReal ε₁ ^ 2 * M ≤ ENNReal.ofReal ε ^ 2 := by
    rw [← ENNReal.ofReal_toReal hMt, ← ENNReal.ofReal_pow hε₁0.le,
      ← ENNReal.ofReal_pow hε.le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ε₁ * (M.toReal + 1) = ε := by
      rw [hε₁]
      exact div_mul_cancel₀ _ (by positivity)
    rw [← h1, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    nlinarith
  -- the estimates which hold near `a`
  have hnear : ∀ᶠ c' in @nhds _ (FloerStage.standard T p q k δ R) a, ∀ z ∈ t,
      ∀ hc : c'.includeData ∈ U,
      ∀ (w : g.W) (ξ : FloerAlong x0.includeData.1.raw), g.toTrivialization.srcRef.rel w ξ →
      ∀ (η0 η1 : PlaneCoord → (PlaneCoord →L[ℝ] T.E))
        (C : FloerConnectionData (inpt c'.path c'.map c'.small))
        (C1 : FloerConnectionData (inpt a.path a.map a.small)),
        (∀ ξ', g.toTrivialization.srcRef.rel w ξ' →
          FloerWeakEquation C .trajectory
            (floerTransportSection (g.toTrivialization.srcTransport ⟨c'.includeData, hc⟩) ξ')
            (floerTransportForm (g.toTrivialization.tgtTransport ⟨c'.includeData, hc⟩) η0) ∧
          FloerWeakEquation C1 .trajectory
            (floerTransportSection (g.toTrivialization.srcTransport ⟨a.includeData, ha⟩) ξ')
            (floerTransportForm (g.toTrivialization.tgtTransport ⟨a.includeData, ha⟩) η1)) →
        (∀ i, IsChartSobolev (ball z (r z/8)) (k-1) 2 (fun y =>
          x0.includeData.1.raw.tubeExpr b (A b) (fun u => (η0 u - η1 u) (planeDir dd)) y i)) ∧
        (∑ i, chartSobolevENorm (ball z (r z/8)) (k-1) 2 (fun y =>
          x0.includeData.1.raw.tubeExpr b (A b) (fun u => (η0 u - η1 u) (planeDir dd)) y i)) ≤
          ENNReal.ofReal ε₁ *
            (Cg z * ENNReal.ofReal (g.toTrivialization.srcRef.choice.sourceNorm ξ)) :=
    (eventually_all_finset t).2 fun z hz => H z (htZ z hz) ε₁ hε₁0
  have hfarE : ∀ᶠ c' in @nhds _ (FloerStage.standard T p q k δ R) a, ∀ τ ∈ tf,
      ∀ hc : c'.includeData ∈ U,
      ∀ (w : g.W) (ξ : FloerAlong x0.includeData.1.raw), g.toTrivialization.srcRef.rel w ξ →
      ∀ (η0 η1 : PlaneCoord → (PlaneCoord →L[ℝ] T.E))
        (C : FloerConnectionData (inpt c'.path c'.map c'.small))
        (C1 : FloerConnectionData (inpt a.path a.map a.small)),
        (∀ ξ', g.toTrivialization.srcRef.rel w ξ' →
          FloerWeakEquation C .trajectory
            (floerTransportSection (g.toTrivialization.srcTransport ⟨c'.includeData, hc⟩) ξ')
            (floerTransportForm (g.toTrivialization.tgtTransport ⟨c'.includeData, hc⟩) η0) ∧
          FloerWeakEquation C1 .trajectory
            (floerTransportSection (g.toTrivialization.srcTransport ⟨a.includeData, ha⟩) ξ')
            (floerTransportForm (g.toTrivialization.tgtTransport ⟨a.includeData, ha⟩) η1)) →
      ∀ n : ℕ,
        (∀ i, IsChartSobolev
            (ball (τ • planeDir 0 + (S+1) • planeDir 1 + ((n:ℝ) * st τ) • planeDir 1) (rf τ/8))
            (k-1) 2 (fun y => x0.includeData.1.raw.tubeExpr b (A b)
              (fun u => (η0 u - η1 u) (planeDir dd)) y i)) ∧
        (∑ i, chartSobolevENorm
            (ball (τ • planeDir 0 + (S+1) • planeDir 1 + ((n:ℝ) * st τ) • planeDir 1) (rf τ/8))
            (k-1) 2 (fun y => x0.includeData.1.raw.tubeExpr b (A b)
              (fun u => (η0 u - η1 u) (planeDir dd)) y i)) ≤
          ENNReal.ofReal ε₁ * ∑ i, chartSobolevENorm
            (ball (τ • planeDir 0 + (S+1) • planeDir 1 + ((n:ℝ) * st τ) • planeDir 1) (rf τ/4))
            k 2 (fun y => x0.includeData.1.raw.tubeExpr b
              (g.toTrivialization.srcRef.choice.tube b) ξ y i) := by
    refine (eventually_all_finset tf).2 fun τ hτ => ?_
    exact far_window x0 g a ha A c hc0 b dd τ (htf τ hτ) (rf τ) (hrf τ) (hrf4 τ) (st τ)
      (hst0 τ).le S hS3 hS4 c hc0 (by linarith) (by rw [← hcs, ← hcSdef]; linarith) h0in hain
      (bxf τ) (aaf τ) (ρf τ) (hρf τ) (hchart τ) (hslog τ hτ) (ef τ) σ0 hσR hσR0 (hW τ) ε₁
      hε₁0
  filter_upwards [hnear, hfarE] with c' hnr hfr hc w η0 η1 hrel0 hrel1
  -- the data of `w`
  obtain ⟨ξ, hξ⟩ := g.toTrivialization.srcRef.isRealization.exists_rep w
  obtain ⟨C⟩ : Nonempty (FloerConnectionData (inpt c'.path c'.map c'.small)) :=
    (hD ⟨c'.includeData, hc⟩).1
  obtain ⟨C1⟩ : Nonempty (FloerConnectionData (inpt a.path a.map a.small)) :=
    (hD ⟨a.includeData, ha⟩).1
  have hsol : ∀ ξ', g.toTrivialization.srcRef.rel w ξ' →
      FloerWeakEquation C .trajectory
        (floerTransportSection (g.toTrivialization.srcTransport ⟨c'.includeData, hc⟩) ξ')
        (floerTransportForm (g.toTrivialization.tgtTransport ⟨c'.includeData, hc⟩) η0) ∧
      FloerWeakEquation C1 .trajectory
        (floerTransportSection (g.toTrivialization.srcTransport ⟨a.includeData, ha⟩) ξ')
        (floerTransportForm (g.toTrivialization.tgtTransport ⟨a.includeData, ha⟩) η1) :=
    fun ξ' hξ' => ⟨pull_weak g D hD ⟨c'.includeData, hc⟩ C w ξ' η0 hξ' hrel0,
      pull_weak g D hD ⟨a.includeData, ha⟩ C1 w ξ' η1 hξ' hrel1⟩
  have hnorm : ‖w‖ = g.toTrivialization.srcRef.choice.sourceNorm ξ :=
    g.toTrivialization.srcRef.isRealization.norm_rep _ _ hξ
  obtain ⟨Nal, hNal⟩ : ∃ N : ℝ, N = g.toTrivialization.srcRef.choice.sourceNorm ξ := ⟨_, rfl⟩
  rw [hnorm, ← hNal]
  have hNal0 : 0 ≤ Nal := by
    rw [hNal, ← hnorm]
    exact norm_nonneg _
  -- the tail jets of the difference
  have hdmem := g.toTrivialization.tgtRef.isRealization.rep_mem _ _
    (rel_sub g.toTrivialization.tgtRef hrel0 hrel1)
  rw [← hc₀] at hdmem
  have hdt := (hdmem.2.2 dd).2 b
  unfold tailForm
  rw [← hcdef, ← hA]
  change IsFloerTail (k-1) δ c₀.cut (x0.includeData.1.raw.tubeExpr b (c₀.tube b)
    (fun u => (η0 u - η1 u) (planeDir dd))) at hdt
  rw [← hcdef, ← hA] at hdt
  let e0 : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := η0
  let e1 : PlaneCoord → (PlaneCoord →L[ℝ] T.E) := η1
  change IsFloerTail (k-1) δ c (x0.includeData.1.raw.tubeExpr b (A b)
    (fun u => (e0 u - e1 u) (planeDir dd))) at hdt
  change floerTailNorm (k-1) δ c (x0.includeData.1.raw.tubeExpr b (A b)
    (fun u => (e0 u - e1 u) (planeDir dd))) ≤ ε * Nal
  obtain ⟨F, hF⟩ : ∃ F : PlaneCoord → Fin (A b).n → ℝ, F = x0.includeData.1.raw.tubeExpr b (A b)
      (fun u => (e0 u - e1 u) (planeDir dd)) := ⟨_, rfl⟩
  rw [← hF] at hdt ⊢
  obtain ⟨J, hJ, hJf⟩ := Seminorm.isFloerTail_iff_jetQ.1 hdt
  rw [Seminorm.floerTailNorm_eq hJ]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (ENNReal.rpow_le_rpow_iff (z := 2) (by norm_num)).1 ?_
  rw [ENNReal.rpow_two, ENNReal.rpow_two, ← Seminorm.floerTailJetPow_eq hJ,
    ENNReal.ofReal_mul hε.le, mul_pow]
  -- the tail jets of the source representative
  have hξc : ξ ∈ g.toTrivialization.srcRef.choice.sourceCarrier :=
    g.toTrivialization.srcRef.isRealization.rep_mem _ _ hξ
  have htail : IsFloerTail k δ cS (x0.includeData.1.raw.tubeExpr b (cs.tube b) ξ) := by
    rw [hcSdef, hcs]
    exact hξc.2.2 b
  obtain ⟨Γ, hΓ, hΓf⟩ := htail
  have hQ : floerTailJetPow k δ cS Γ ≤ ENNReal.ofReal Nal ^ 2 := by
    obtain ⟨Γ', hΓ', hfin'⟩ := Seminorm.isFloerTail_iff_jetQ.1 ⟨Γ, hΓ, hΓf⟩
    have hpow : floerTailJetPow k δ cS Γ = Seminorm.jetQ k δ cS Γ' ^ 2 := by
      rw [Seminorm.floerTailJetPow_eq hΓ, Seminorm.jetQ_unique hΓ hΓ']
    rw [hpow]
    refine pow_le_pow_left' ?_ 2
    rw [← ENNReal.ofReal_toReal hfin'.ne]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Seminorm.floerTailNorm_eq hΓ', hNal, hcSdef, hcs]
    exact ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.tail_le_alongNorm
      (x := x0.includeData.1) (c := g.toTrivialization.srcRef.choice) (m := k) b ξ
  have hnr' := fun z (hz : z ∈ t) => hnr z hz hc w ξ hξ e0 e1 C C1 hsol
  have hfr' := fun τ (hτ : τ ∈ tf) => hfr τ hτ hc w ξ hξ e0 e1 C C1 hsol
  rw [← hF] at hnr' hfr'
  rw [← hNal] at hnr'
  rw [← hcs] at hfr'
  obtain ⟨G, hGdef⟩ : ∃ G : PlaneCoord → Fin (cs.tube b).n → ℝ,
      G = x0.includeData.1.raw.tubeExpr b (cs.tube b) ξ := ⟨_, rfl⟩
  rw [← hGdef] at hΓ hfr'
  -- the cover of one period of the end
  obtain ⟨cen, hcen⟩ : ∃ cen : ℝ → ℕ → PlaneCoord, ∀ τ n,
      cen τ n = τ • planeDir 0 + (S+1) • planeDir 1 + ((n:ℝ) * st τ) • planeDir 1 :=
    ⟨_, fun _ _ => rfl⟩
  simp only [← hcen] at hfr'
  have cen0 : ∀ τ n, cen τ n 0 = τ := fun τ n => by
    rw [hcen]
    simp [planeDir]
  have cen1 : ∀ τ n, cen τ n 1 = S + 1 + (n:ℝ) * st τ := fun τ n => by
    rw [hcen]
    simp [planeDir]
  have hcover : ∀ y ∈ endPeriod c, c < y 1 → (∃ z ∈ t, y ∈ ball z (r z / 8)) ∨
      ∃ n : ℕ, y ∈ ⋃ τ ∈ tf, ball (cen τ n) (rf τ / 8) := by
    intro y hy _
    obtain ⟨h00, h01, h1c⟩ := hy
    by_cases hfar' : y 1 ≤ S + 2
    · have hyZ : y ∈ Z := hZ ▸ ⟨h00, h01.le, h1c, hfar'⟩
      have h := hcovZ hyZ
      rw [mem_iUnion₂] at h
      obtain ⟨z, hz, h⟩ := h
      exact Or.inl ⟨z, hz, h⟩
    · push_neg at hfar'
      have h := hcovT (show y 0 ∈ Icc (0:ℝ) 1 from ⟨h00, h01.le⟩)
      rw [mem_iUnion₂] at h
      obtain ⟨τ, hτ, h⟩ := h
      have hs := hst0 τ
      have hu : 0 ≤ (y 1 - S - 1) / st τ := div_nonneg (by linarith) hs.le
      have f1 := Nat.floor_le hu
      have f2 := Nat.lt_floor_add_one ((y 1 - S - 1) / st τ)
      rw [le_div_iff₀ hs] at f1
      rw [div_lt_iff₀ hs] at f2
      refine Or.inr ⟨⌊(y 1 - S - 1) / st τ⌋₊, mem_iUnion₂.2 ⟨τ, hτ, ?_⟩⟩
      rw [mem_ball, dist_eq_norm]
      refine (pt_norm _).trans_lt ?_
      have d0 : |y 0 - τ| < rf τ / 16 := by
        rw [mem_ball, Real.dist_eq] at h
        exact h
      have d1 : |y 1 - (S + 1 + (⌊(y 1 - S - 1) / st τ⌋₊ : ℝ) * st τ)| < rf τ / 16 := by
        rw [abs_lt]
        have := hst τ
        constructor <;> nlinarith
      rw [PiLp.sub_apply, PiLp.sub_apply, cen0, cen1]
      linarith
  have hcb : ∀ i ab, ∫⁻ y in endPeriod c, Tube.wsq δ (J i ab) y ≤
      (∑ z ∈ t, ∫⁻ y in ball z (r z / 8) ∩ endStrip c, Tube.wsq δ (J i ab) y) +
        ∑' n : ℕ, ∑ τ ∈ tf, ∫⁻ y in ball (cen τ n) (rf τ / 8), Tube.wsq δ (J i ab) y :=
    fun i ab =>
    (cover_bound t (fun z => ball z (r z / 8))
      (fun n : ℕ => ⋃ τ ∈ tf, ball (cen τ n) (rf τ / 8)) c hcover _).trans
      (add_le_add le_rfl (ENNReal.tsum_le_tsum fun n => biUnion_lintegral_le _ _ _))
  have hsplit : floerTailJetPow (k-1) δ c J ≤
      (∑ z ∈ t, ∑ i, ∑ ab ∈ chartMultiIndices (k-1),
        ∫⁻ y in ball z (r z / 8) ∩ endStrip c, Tube.wsq δ (J i ab) y) +
      ∑ τ ∈ tf, ∑' n : ℕ, ∑ i, ∑ ab ∈ chartMultiIndices (k-1),
        ∫⁻ y in ball (cen τ n) (rf τ / 8), Tube.wsq δ (J i ab) y := by
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab _ => hcb i ab).trans
      (le_of_eq ?_)
    simp only [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm (s := t)]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    · rw [← tsum_sum fun τ _ => ENNReal.summable]
      have e : ∀ i ab, (∑' n : ℕ, ∑ τ ∈ tf,
          ∫⁻ y in ball (cen τ n) (rf τ / 8), Tube.wsq δ (J i ab) y) =
          ∑' n : ℕ, ∑ τ ∈ tf, ∫⁻ y in ball (cen τ n) (rf τ / 8), Tube.wsq δ (J i ab) y :=
        fun _ _ => rfl
      rw [show (∑ i, ∑ ab ∈ chartMultiIndices (k-1), ∑' n : ℕ, ∑ τ ∈ tf,
          ∫⁻ y in ball (cen τ n) (rf τ / 8), Tube.wsq δ (J i ab) y) =
          ∑' n : ℕ, ∑ i, ∑ ab ∈ chartMultiIndices (k-1), ∑ τ ∈ tf,
          ∫⁻ y in ball (cen τ n) (rf τ / 8), Tube.wsq δ (J i ab) y by
        rw [tsum_sum fun i _ => ENNReal.summable]
        exact Finset.sum_congr rfl fun i _ => (tsum_sum fun ab _ => ENNReal.summable).symm]
      refine tsum_congr fun n => ?_
      rw [Finset.sum_comm (s := tf)]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  -- the balls
  have hblock : ∀ z ∈ t, (∑ i, ∑ ab ∈ chartMultiIndices (k-1),
      ∫⁻ y in ball z (r z / 8) ∩ endStrip c, Tube.wsq δ (J i ab) y) ≤
      ENNReal.ofReal ε₁ ^ 2 * (ENNReal.ofReal (Real.exp (2 * δ * (S + 3))) * (Cg z) ^ 2) *
        ENNReal.ofReal Nal ^ 2 := by
    intro z hz
    obtain ⟨hqs, hqle⟩ := hnr' z hz
    have hzZ := htZ z hz
    rw [hZ] at hzZ
    have hy1 : ∀ y ∈ ball z (r z / 8), y 1 ≤ S + 3 := by
      intro y hy
      have h := (coord_dist y z 1).trans_lt (mem_ball.1 hy)
      rw [abs_lt] at h
      have := hr1 z
      linarith [h.2, hzZ.2.2.2]
    have hjet : ∀ i, ∑ ab ∈ chartMultiIndices (k-1),
        ∫⁻ y in ball z (r z / 8) ∩ endStrip c, ENNReal.ofReal ((J i ab y) ^ 2) ≤
        chartSobolevENorm (ball z (r z / 8)) (k-1) 2 (fun y => F y i) ^ 2 := fun i =>
      jets_sq_le (Seminorm.isOpen_endStrip' c) isOpen_ball
        (p := fun y => F y i) (fun ab hab => (hJ i ab hab).1) (hqs i) Filter.EventuallyEq.rfl
    have hw : ∀ i ab, ∫⁻ y in ball z (r z / 8) ∩ endStrip c, Tube.wsq δ (J i ab) y ≤
        ENNReal.ofReal (Real.exp (2 * δ * (S + 3))) *
          ∫⁻ y in ball z (r z / 8) ∩ endStrip c, ENNReal.ofReal ((J i ab y) ^ 2) := by
      intro i ab
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' (isOpen_ball.inter
        (Seminorm.isOpen_endStrip' c)).measurableSet fun y hy => ?_
      rw [Tube.wsq_eq, mul_comm]
      refine mul_le_mul_right' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _
      exact mul_le_mul_of_nonneg_left (hy1 y hy.1) (by positivity)
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab _ => hw i ab).trans ?_
    simp only [← Finset.mul_sum]
    have h3 : (∑ i, ∑ ab ∈ chartMultiIndices (k-1),
        ∫⁻ y in ball z (r z / 8) ∩ endStrip c, ENNReal.ofReal ((J i ab y) ^ 2)) ≤
        (ENNReal.ofReal ε₁ * (Cg z * ENNReal.ofReal Nal)) ^ 2 := by
      refine (Finset.sum_le_sum fun i _ => hjet i).trans ((sq_sum_le _ _).trans ?_)
      exact pow_le_pow_left' hqle 2
    refine (mul_le_mul_left' h3 _).trans (le_of_eq ?_)
    ring
  -- the windows
  have hwindow : ∀ τ ∈ tf, ∀ n : ℕ, (∑ i, ∑ ab ∈ chartMultiIndices (k-1),
      ∫⁻ y in ball (cen τ n) (rf τ / 8), Tube.wsq δ (J i ab) y) ≤
      (ENNReal.ofReal ε₁ ^ 2 * ENNReal.ofReal (Real.exp (4 * δ)) * ((cs.tube b).n : ℝ≥0∞)) *
        ∑ i, ∑ ab ∈ chartMultiIndices k,
          3 * ∫⁻ y in Tube.band (S + n * st τ) (S + n * st τ + 2), Tube.wsq δ (Γ i ab) y := by
    intro τ hτ n
    have hτ01 := htf τ hτ
    have hr4 := hrf4 τ
    have hrp := hrf τ
    have hn0 : 0 ≤ (n:ℝ) * st τ := mul_nonneg (Nat.cast_nonneg n) (hst0 τ).le
    have hcoord : ∀ y ∈ ball (cen τ n) (rf τ / 4),
        y 0 ∈ Ioo (-1:ℝ) 2 ∧ y 1 ∈ Ioo (S + n * st τ) (S + n * st τ + 2) := by
      intro y hy
      have h0 := (coord_dist y (cen τ n) 0).trans_lt (mem_ball.1 hy)
      have h1 := (coord_dist y (cen τ n) 1).trans_lt (mem_ball.1 hy)
      rw [cen0, abs_lt] at h0
      rw [cen1, abs_lt] at h1
      exact ⟨⟨by linarith [h0.1, hτ01.1], by linarith [h0.2, hτ01.2]⟩,
        by linarith [h1.1], by linarith [h1.2]⟩
    have h84 : ball (cen τ n) (rf τ / 8) ⊆ ball (cen τ n) (rf τ / 4) :=
      ball_subset_ball (by linarith)
    have hsubS : ball (cen τ n) (rf τ / 4) ⊆ endStrip cS := fun y hy => by
      show cS < y 1
      linarith [(hcoord y hy).2.1]
    have hsubc : ball (cen τ n) (rf τ / 8) ⊆ endStrip c := fun y hy => by
      show c < y 1
      linarith [(hcoord y (h84 hy)).2.1]
    obtain ⟨hqs, hqle⟩ := hfr' τ hτ n
    have hjet : ∀ i, ∑ ab ∈ chartMultiIndices (k-1),
        ∫⁻ y in ball (cen τ n) (rf τ / 8), ENNReal.ofReal ((J i ab y) ^ 2) ≤
        chartSobolevENorm (ball (cen τ n) (rf τ / 8)) (k-1) 2 (fun y => F y i) ^ 2 := by
      intro i
      have h := jets_sq_le (Seminorm.isOpen_endStrip' c) isOpen_ball
        (V := ball (cen τ n) (rf τ / 8)) (m := k-1)
        (p := fun y => F y i) (J := J i) (fun ab hab => (hJ i ab hab).1) (hqs i)
        Filter.EventuallyEq.rfl
      rwa [inter_eq_left.2 hsubc] at h
    -- the source jets on the larger ball
    have hw4 : ∀ i ab, ∫⁻ y in ball (cen τ n) (rf τ / 4), ENNReal.ofReal ((Γ i ab y) ^ 2) ≤
        ENNReal.ofReal (Real.exp (-(2 * δ * (S + n * st τ)))) *
          ∫⁻ y in ball (cen τ n) (rf τ / 4), Tube.wsq δ (Γ i ab) y := fun i ab =>
      Tube.sq_le_wsq hδ measurableSet_ball (fun y hy => (hcoord y hy).2.1.le) _
    have hwbox : ∀ i, ∀ ab ∈ chartMultiIndices k,
        ∫⁻ y in ball (cen τ n) (rf τ / 4), Tube.wsq δ (Γ i ab) y ≤
        3 * ∫⁻ y in Tube.band (S + n * st τ) (S + n * st τ + 2), Tube.wsq δ (Γ i ab) y :=
      fun i ab hab =>
      (lintegral_mono_set (show ball (cen τ n) (rf τ / 4) ⊆
          Tube.box (-1) 2 (S + n * st τ) (S + n * st τ + 2) from fun y hy =>
          ⟨(hcoord y hy).1, (hcoord y hy).2⟩)).trans (Tube.box_le_band (hΓ i ab hab).2.1 _ _)
    have hbandfin : ∀ i, ∀ ab ∈ chartMultiIndices k,
        ∫⁻ y in Tube.band (S + n * st τ) (S + n * st τ + 2), Tube.wsq δ (Γ i ab) y < ⊤ := by
      intro i ab hab
      refine lt_of_le_of_lt ?_ (lt_of_le_of_lt hQ (ENNReal.pow_lt_top ENNReal.ofReal_lt_top 2))
      refine (lintegral_mono_set (show Tube.band (S + n * st τ) (S + n * st τ + 2) ⊆
        endPeriod cS from fun y hy => ⟨hy.1, hy.2.1, by linarith [hy.2.2.1]⟩)).trans ?_
      refine (Finset.single_le_sum (f := fun ab => ∫⁻ y in endPeriod cS,
        Tube.wsq δ (Γ i ab) y) (fun _ _ => zero_le _) hab).trans ?_
      exact Finset.single_le_sum (f := fun j => ∑ ab ∈ chartMultiIndices k,
        ∫⁻ y in endPeriod cS, Tube.wsq δ (Γ j ab) y) (fun _ _ => zero_le _) (Finset.mem_univ i)
    have hG : ∀ i, chartSobolevENorm (ball (cen τ n) (rf τ / 4)) k 2 (fun y => G y i) ^ 2 ≤
        ENNReal.ofReal (Real.exp (-(2 * δ * (S + n * st τ)))) * ∑ ab ∈ chartMultiIndices k,
          3 * ∫⁻ y in Tube.band (S + n * st τ) (S + n * st τ + 2), Tube.wsq δ (Γ i ab) y := by
      intro i
      rw [Finset.mul_sum]
      refine (sob_of_jets (U := ball (cen τ n) (rf τ / 4)) (m := k) (f := fun y => G y i)
        (G := Γ i) (B := fun ab => ENNReal.ofReal (Real.exp (-(2 * δ * (S + n * st τ)))) *
          (3 * ∫⁻ y in Tube.band (S + n * st τ) (S + n * st τ + 2), Tube.wsq δ (Γ i ab) y))
        (fun ab hab => Tube.word_restrict isOpen_ball (Seminorm.isOpen_endStrip' cS) hsubS _ _ _
          (hΓ i ab hab).1)
        (fun ab hab => (hΓ i ab hab).2.2.mono_measure (Measure.restrict_mono hsubS le_rfl))
        (fun ab hab => (hw4 i ab).trans (mul_le_mul_left' (hwbox i ab hab) _))
        (fun ab hab => ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top (by norm_num) (hbandfin i ab hab)))).2
    have hw : ∀ i ab, ∫⁻ y in ball (cen τ n) (rf τ / 8), Tube.wsq δ (J i ab) y ≤
        ENNReal.ofReal (Real.exp (2 * δ * (S + n * st τ + 2))) *
          ∫⁻ y in ball (cen τ n) (rf τ / 8), ENNReal.ofReal ((J i ab y) ^ 2) := by
      intro i ab
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
      rw [Tube.wsq_eq, mul_comm]
      refine mul_le_mul_right' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _
      exact mul_le_mul_of_nonneg_left (hcoord y (h84 hy)).2.2.le (by positivity)
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab _ => hw i ab).trans ?_
    simp only [← Finset.mul_sum (s := chartMultiIndices (k-1))]
    rw [← Finset.mul_sum]
    obtain ⟨P, hP⟩ : ∃ P : ℝ≥0∞, P = ∑ i, ∑ ab ∈ chartMultiIndices k,
        3 * ∫⁻ y in Tube.band (S + n * st τ) (S + n * st τ + 2), Tube.wsq δ (Γ i ab) y :=
      ⟨_, rfl⟩
    rw [← hP]
    have h3 : (∑ i, ∑ ab ∈ chartMultiIndices (k-1),
          ∫⁻ y in ball (cen τ n) (rf τ / 8), ENNReal.ofReal ((J i ab y) ^ 2)) ≤
        ENNReal.ofReal ε₁ ^ 2 * (((cs.tube b).n : ℝ≥0∞) *
          (ENNReal.ofReal (Real.exp (-(2 * δ * (S + n * st τ)))) * P)) := by
      refine (Finset.sum_le_sum fun i _ => hjet i).trans ((sq_sum_le _ _).trans ?_)
      refine (pow_le_pow_left' hqle 2).trans ?_
      rw [mul_pow]
      refine mul_le_mul_left' ((sum_sq_le _).trans ?_) _
      rw [Fintype.card_fin]
      refine mul_le_mul_left' ?_ _
      rw [hP, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hG i
    refine (mul_le_mul_left' h3 _).trans (le_of_eq ?_)
    have he : ENNReal.ofReal (Real.exp (2 * δ * (S + n * st τ + 2))) *
        ENNReal.ofReal (Real.exp (-(2 * δ * (S + n * st τ)))) =
        ENNReal.ofReal (Real.exp (4 * δ)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
    rw [← he]
    ring
  have hfarsum : ∀ τ ∈ tf, (∑' n : ℕ, ∑ i, ∑ ab ∈ chartMultiIndices (k-1),
      ∫⁻ y in ball (cen τ n) (rf τ / 8), Tube.wsq δ (J i ab) y) ≤
      ENNReal.ofReal ε₁ ^ 2 * (ENNReal.ofReal (Real.exp (4 * δ)) * ((cs.tube b).n : ℝ≥0∞) * 3 *
        ((⌈2 / st τ⌉₊ + 1 : ℕ) : ℝ≥0∞)) * ENNReal.ofReal Nal ^ 2 := by
    intro τ hτ
    refine (ENNReal.tsum_le_tsum (hwindow τ hτ)).trans ?_
    rw [ENNReal.tsum_mul_left]
    have hsum : (∑' n : ℕ, ∑ i, ∑ ab ∈ chartMultiIndices k,
        3 * ∫⁻ y in Tube.band (S + n * st τ) (S + n * st τ + 2), Tube.wsq δ (Γ i ab) y) ≤
        3 * ((⌈2 / st τ⌉₊ + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal Nal ^ 2 := by
      rw [tsum_sum fun i _ => ENNReal.summable]
      have h1 : ∀ i, (∑' n : ℕ, ∑ ab ∈ chartMultiIndices k,
          3 * ∫⁻ y in Tube.band (S + n * st τ) (S + n * st τ + 2), Tube.wsq δ (Γ i ab) y) ≤
          3 * ((⌈2 / st τ⌉₊ + 1 : ℕ) : ℝ≥0∞) *
            ∑ ab ∈ chartMultiIndices k, ∫⁻ y in endPeriod cS, Tube.wsq δ (Γ i ab) y := by
        intro i
        rw [tsum_sum fun ab _ => ENNReal.summable, Finset.mul_sum]
        refine Finset.sum_le_sum fun ab _ => ?_
        rw [ENNReal.tsum_mul_left, mul_assoc]
        exact mul_le_mul_left' (band_tsum_le S (st τ) cS (hst0 τ) (by linarith) _) _
      refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_left' hQ _
    refine (mul_le_mul_left' hsum _).trans (le_of_eq ?_)
    ring
  -- conclusion
  refine hsplit.trans (le_trans ?_ (mul_le_mul_right' hsmall _))
  rw [hM, mul_add, add_mul]
  refine add_le_add ?_ ?_
  · rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum hblock
  · rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum hfarsum

/-- **The weighted tail part of the difference of the pulled-back linearizations** (C.13.2). -/
theorem proved : ImplicitAtlas.Full.EL.FloerOperatorDifferenceTail := by
  intro T p q k δ x₀ U
  letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
  intro hU hx₀ g D hD x₁ ε hε
  obtain ⟨R₀, x0, rfl⟩ := FloerStage.covers x₀
  suffices h : ∀ (b : Bool) (d : Fin 2), ∀ᶠ x in 𝓝 x₁,
      ∀ (w : g.W) (η η₁ : FloerForms x0.includeData.1.raw),
        g.toTrivialization.tgtRef.rel (g.toTrivialization.pull D x w) η →
        g.toTrivialization.tgtRef.rel (g.toTrivialization.pull D x₁ w) η₁ →
          tailForm g.toTrivialization.tgtRef.choice b d (fun y => η y - η₁ y) ≤ ε * ‖w‖ by
    have hall := eventually_all.2 fun b => eventually_all.2 (h b)
    filter_upwards [hall] with x hx w η η₁ hη hη₁ b d
    exact hx b d w η η₁ hη hη₁
  intro b d
  obtain ⟨N, hN⟩ : ∃ N : U → U → ℝ≥0∞, ∀ x y, N x y = ⨆ w : g.W,
      ENNReal.ofReal (tauY b d g.toTrivialization.tgtRef
        (g.toTrivialization.pull D x w - g.toTrivialization.pull D y w)) / ‖w‖ₑ :=
    ⟨_, fun _ _ => rfl⟩
  have htri : ∀ x y z, N x z ≤ N x y + N y z := by
    intro x y z
    rw [hN x z]
    refine iSup_le fun w => ?_
    have h := tauY_add b d g.toTrivialization.tgtRef
      (g.toTrivialization.pull D x w - g.toTrivialization.pull D y w)
      (g.toTrivialization.pull D y w - g.toTrivialization.pull D z w)
    rw [sub_add_sub_cancel] at h
    refine (ENNReal.div_le_div_right ((ENNReal.ofReal_le_ofReal h).trans
      (ENNReal.ofReal_add_le)) _).trans ?_
    rw [ENNReal.add_div, hN x y, hN y z]
    exact add_le_add (le_iSup (fun w : g.W => ENNReal.ofReal (tauY b d g.toTrivialization.tgtRef
      (g.toTrivialization.pull D x w - g.toTrivialization.pull D y w)) / ‖w‖ₑ) w)
      (le_iSup (fun w : g.W => ENNReal.ofReal (tauY b d g.toTrivialization.tgtRef
      (g.toTrivialization.pull D y w - g.toTrivialization.pull D z w)) / ‖w‖ₑ) w)
  have hstage : ∀ (R : ℕ) (a : FloerStage T p q k δ R) (ha : a.includeData ∈ U) (ε' : ℝ≥0∞),
      0 < ε' → ∀ᶠ c in @nhds _ (FloerStage.standard T p q k δ R) a,
        ∀ hc : c.includeData ∈ U, N ⟨_, hc⟩ ⟨_, ha⟩ < ε' := by
    intro R a ha ε' hε'
    obtain ⟨e, he0, he⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e < ε' := by
      obtain ⟨z, hz0, hz⟩ := exists_between hε'
      have hzt : z ≠ ⊤ := (lt_of_lt_of_le hz le_top).ne
      refine ⟨z.toReal, ENNReal.toReal_pos hz0.ne' hzt, ?_⟩
      rwa [ENNReal.ofReal_toReal hzt]
    filter_upwards [stage_est x0 g D hD a ha b d e he0] with c hc hcU
    refine lt_of_le_of_lt ?_ he
    rw [hN]
    refine iSup_le fun w => ?_
    obtain ⟨η0, h0⟩ := g.toTrivialization.tgtRef.isRealization.exists_rep
      (g.toTrivialization.pull D ⟨c.includeData, hcU⟩ w)
    obtain ⟨η1, h1⟩ := g.toTrivialization.tgtRef.isRealization.exists_rep
      (g.toTrivialization.pull D ⟨a.includeData, ha⟩ w)
    rw [tauY_eq b d g.toTrivialization.tgtRef (rel_sub g.toTrivialization.tgtRef h0 h1)]
    have h := hc hcU w η0 η1 h0 h1
    refine ENNReal.div_le_of_le_mul ?_
    rw [← ofReal_norm_eq_coe_nnnorm, ← ENNReal.ofReal_mul he0.le]
    exact ENNReal.ofReal_le_ofReal h
  have h0 : N x₁ x₁ < ENNReal.ofReal ε := by
    have e : N x₁ x₁ = 0 := by
      rw [hN]
      refine le_antisymm (iSup_le fun w => ?_) (zero_le _)
      rw [sub_self, tauY_zero, ENNReal.ofReal_zero, ENNReal.zero_div]
    rw [e]
    exact ENNReal.ofReal_pos.2 hε
  have h := tendsto_of_stages U hU N htri hstage x₁ (ENNReal.ofReal ε) h0
  filter_upwards [h] with x hx w η η₁ hη hη₁
  have hrel := rel_sub g.toTrivialization.tgtRef hη hη₁
  have h1 : ENNReal.ofReal (tauY b d g.toTrivialization.tgtRef
      (g.toTrivialization.pull D x w - g.toTrivialization.pull D x₁ w)) / ‖w‖ₑ ≤
      ENNReal.ofReal ε := by
    refine le_trans ?_ hx.le
    rw [hN]
    exact le_iSup (fun w : g.W => ENNReal.ofReal (tauY b d g.toTrivialization.tgtRef
      (g.toTrivialization.pull D x w - g.toTrivialization.pull D x₁ w)) / ‖w‖ₑ) w
  have h2 := tauY_eq b d g.toTrivialization.tgtRef hrel
  rw [← h2]
  by_cases hw : w = 0
  · rw [hw, map_zero, map_zero, sub_self, tauY_zero, norm_zero, mul_zero]
  · have hwn : ‖w‖ₑ ≠ 0 := by simpa using hw
    have h3 := (ENNReal.div_le_iff hwn (by simp)).1 h1
    rw [← ofReal_norm_eq_coe_nnnorm, ← ENNReal.ofReal_mul hε.le] at h3
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail
end

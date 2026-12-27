import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail.Far

/-!
Norm continuity of the weighted tail terms of the target along a fixed stage: assembly of the
estimates near the cut and on the windows far out.
-/

noncomputable section

set_option autoImplicit false

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open scoped Manifold ContDiff Topology ENNReal

set_option maxHeartbeats 3200000 in
theorem side (hl : FloerLocalMultiplierContinuity) (hc : FloerUniformCompositionBound)
    {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R R₀ : ℕ}
    (x0 : FloerStage T p q k δ R₀) {U : Set (FloerParameterFiber T p q k δ)}
    (g : FloerGeometricTrivialization x0.includeData U) (a : FloerStage T p q k δ R)
    (ha : a.includeData ∈ U) (sgn : Bool) (ε : ℝ) (hε : 0 < ε) :
    ∃ O, Topo.PairOpen k δ (fun b => {g.toTrivialization.tgtRef.choice.tube b})
        g.toTrivialization.tgtRef.choice.cut O ∧ a.view ∈ O ∧
      ∀ b : FloerStage T p q k δ R, b.view ∈ O → ∀ (hb : b.includeData ∈ U) (w : g.Y)
        (η₀ : FloerForms x0.includeData.1.raw), g.toTrivialization.tgtRef.rel w η₀ →
        ∀ d : Fin 2,
          |floerTailNorm (k - 1) δ (g.toTrivialization.tgtModel ⟨b.includeData, hb⟩).choice.cut
              (b.includeData.1.raw.tubeExpr sgn
                ((g.toTrivialization.tgtModel ⟨b.includeData, hb⟩).choice.tube sgn)
                (fun y => floerTransportForm
                  (g.toTrivialization.tgtTransport ⟨b.includeData, hb⟩) η₀ y (planeDir d))) -
            floerTailNorm (k - 1) δ (g.toTrivialization.tgtModel ⟨a.includeData, ha⟩).choice.cut
              (a.includeData.1.raw.tubeExpr sgn
                ((g.toTrivialization.tgtModel ⟨a.includeData, ha⟩).choice.tube sgn)
                (fun y => floerTransportForm
                  (g.toTrivialization.tgtTransport ⟨a.includeData, ha⟩) η₀ y (planeDir d)))| ≤
          ε / 2 * g.toTrivialization.tgtRef.choice.alongNorm (k - 1) δ
            (fun y => η₀ y (planeDir d)) := by
  have hk6 : 6 ≤ k := a.small.1
  have hk : 4 ≤ k := by omega
  have hm : 4 ≤ k - 1 := by omega
  have hδ : 0 ≤ δ := a.small.2.1.le
  obtain ⟨c₀, hc₀⟩ : ∃ c : FloerNormChoice x0.includeData.1.raw,
      c = g.toTrivialization.tgtRef.choice := ⟨_, rfl⟩
  rw [← hc₀]
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = c₀.cut := ⟨_, rfl⟩
  rw [← hcdef]
  have hc0 : 0 ≤ c := hcdef ▸ c₀.zero_le_cut
  obtain ⟨A, hA⟩ : ∃ A : ∀ b, FloerTube (floerOrbitAt p q b), ∀ b, A b = c₀.tube b :=
    ⟨fun b => c₀.tube b, fun _ => rfl⟩
  have eA : (fun b => ({c₀.tube b} : Set (FloerTube (floerOrbitAt p q b)))) = fun b => {A b} := by
    funext b
    rw [hA]
  rw [eA]
  have hstage : ∀ (b : FloerStage T p q k δ R) (hb : b.includeData ∈ U),
      (g.toTrivialization.tgtModel ⟨b.includeData, hb⟩).choice.cut = c ∧
        (g.toTrivialization.tgtModel ⟨b.includeData, hb⟩).choice.tube sgn = A sgn := by
    intro b hb
    have h := g.same_tgt_choice ⟨b.includeData, hb⟩
    refine ⟨?_, ?_⟩
    · rw [hcdef, hc₀]
      exact h.1
    · rw [hA, hc₀]
      exact h.2.1 sgn
  have h0in : x0.map.inTube sgn (A sgn) c := by
    rw [hA, hcdef]
    exact c₀.inTube sgn
  have hain : a.map.inTube sgn (A sgn) c := by
    have h := (g.toTrivialization.tgtModel ⟨a.includeData, ha⟩).choice.inTube sgn
    rw [(hstage a ha).1, (hstage a ha).2] at h
    exact h
  have hd : ∀ y, (x0.map.outward sgn y, a.map.outward sgn y) ∈ g.transport.diagNbhd := by
    intro y
    have h : (x0.map.outward true (reflectAt sgn y), a.map.outward true (reflectAt sgn y)) ∈
        g.transport.diagNbhd := g.inDiagNbhd ⟨a.includeData, ha⟩ (reflectAt sgn y)
    rwa [outward_refl, outward_refl] at h
  -- a uniform radius for the pairs of logarithms
  obtain ⟨ρ, hρ, hρd⟩ : ∃ ρ > 0, ∀ t ∈ Icc (-1:ℝ) 2, ∀ v va : Fin (A sgn).n → ℝ, ‖v‖ ≤ ρ →
      ‖va‖ ≤ ρ → (t, v, va) ∈ domPair (A sgn) g.transport := by
    set K0 : Set (ℝ × (Fin (A sgn).n → ℝ) × (Fin (A sgn).n → ℝ)) :=
      (fun t : ℝ => (t, (0 : Fin (A sgn).n → ℝ), (0 : Fin (A sgn).n → ℝ))) '' Icc (-1) 2 with hK0
    have hK0c : IsCompact K0 := isCompact_Icc.image (continuous_id.prod_mk continuous_const)
    have hK0s : K0 ⊆ domPair (A sgn) g.transport := by
      rintro _ ⟨t, -, rfl⟩
      have h0 : (0 : Fin (A sgn).n → ℝ) ∈ (A sgn).dom (t : FloerTime) := (A sgn).zero _
      refine ⟨h0, h0, ?_⟩
      exact g.transport.diag_mem _
    obtain ⟨ρ, hρ, hsub⟩ := hK0c.exists_cthickening_subset_open
      (isOpen_domPair (A sgn) g.transport) hK0s
    refine ⟨ρ, hρ, fun t ht v va hv hva => hsub ?_⟩
    refine mem_cthickening_of_dist_le _ (t, 0, 0) ρ K0 ⟨t, ht, rfl⟩ ?_
    rw [Prod.dist_eq, Prod.dist_eq]
    simp only [dist_self, dist_zero_right]
    exact max_le hρ.le (max_le hv hva)
  -- where the far region starts
  obtain ⟨S, hS1, hS2, hS3, hs0, hsa⟩ : ∃ S : ℝ, c + 2 ≤ S ∧ (R : ℝ) ≤ S ∧ (R₀ : ℝ) ≤ S ∧
      (∀ y : PlaneCoord, S ≤ y 1 → ‖x0.map.logAt sgn (A sgn) y‖ ≤ ρ/2) ∧
      (∀ y : PlaneCoord, S ≤ y 1 → ‖a.map.logAt sgn (A sgn) y‖ ≤ ρ/2) := by
    have h1 := Tube.logAt_small x0.includeData.1.raw sgn (A sgn) (half_pos hρ)
    have h2 := Tube.logAt_small a.includeData.1.raw sgn (A sgn) (half_pos hρ)
    obtain ⟨S, h⟩ := (h1.and (h2.and ((eventually_ge_atTop (c + 2)).and
      ((eventually_ge_atTop (R : ℝ)).and (eventually_ge_atTop (R₀ : ℝ)))))).exists
    exact ⟨S, h.2.2.1, h.2.2.2.1, h.2.2.2.2, fun y hy => (h.1 y hy).le,
      fun y hy => (h.2.1 y hy).le⟩
  -- the margin of the patch cover
  obtain ⟨μ, hμ, hcov⟩ : ∃ μ > 0, ∀ y : PlaneCoord, -μ ≤ y 0 → y 0 ≤ 1 + μ → -(c + μ) ≤ y 1 →
      y 1 ≤ c + μ → ∃ j, y ∈ (c₀.patch j).region := by
    set K : Set PlaneCoord := {y | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ -c ≤ y 1 ∧ y 1 ≤ c} with hK
    have hKs : K ⊆ ⋃ j, (c₀.patch j).region := by
      intro y hy
      refine c₀.covers ⟨hy.1, hy.2.1, ?_⟩
      rw [← hcdef]
      exact abs_le.2 ⟨hy.2.2.1, hy.2.2.2⟩
    obtain ⟨μ, hμ, hsub⟩ := (isCompact_rect 0 1 (-c) c).exists_cthickening_subset_open
      (isOpen_iUnion fun j => (c₀.patch j).isOpen_region) hKs
    refine ⟨μ/2, by positivity, fun y h1 h2 h3 h4 => ?_⟩
    refine mem_iUnion.1 (hsub ?_)
    obtain ⟨z, hz⟩ : ∃ z : PlaneCoord, z = Tube.pt (max 0 (min 1 (y 0))) (max (-c) (min c (y 1))) :=
      ⟨_, rfl⟩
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
      rcases le_total c (y 1) with h | h
      · rw [min_eq_left h, max_eq_right (by linarith : -c ≤ c)]
        constructor <;> linarith
      · rw [min_eq_right h]
        rcases le_total (-c) (y 1) with h' | h'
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
      ∃ (rc : ℝ) (xz xa : T.M), r ≤ rc ∧
        (∀ y ∈ closedBall z r, x0.map.outward sgn y ∈ (A sgn).image (y 0 : FloerTime) ∧
          x0.map.outward sgn y ∈ (extChartAt T.I xz).source) ∧
        (∀ y ∈ closedBall z r, a.map.outward sgn y ∈ (A sgn).image (y 0 : FloerTime) ∧
          a.map.outward sgn y ∈ (extChartAt T.I xa).source) ∧
        (∀ ε' > 0, ∃ O : Set (FloerPair T p q), FloerBasic k δ (fun b => {A b}) c O ∧
          (∀ P, (P, a.map) ∈ O) ∧ ∀ w ∈ O,
            (∀ y ∈ ball z rc, w.2.outward sgn y ∈ (A sgn).image (y 0 : FloerTime)) ∧
              ∀ l, chartSobolevENorm (ball z rc) k 2 (fun y => w.2.logAt sgn (A sgn) y l -
                a.map.logAt sgn (A sgn) y l) ≤ ENNReal.ofReal ε') ∧
        (∀ ξ : FloerAlong x0.includeData.1.raw, x0.includeData.1.raw.IsLocalSobolev (k-1) ξ →
          (∀ b, IsFloerTail (k-1) δ c
            (x0.includeData.1.raw.tubeExpr b (c₀.tube b) ξ)) →
          (∀ i, IsChartSobolev (ball z (r/4)) (k-1) 2
            (fun y => x0.includeData.1.raw.tubeExpr sgn (A sgn) ξ y i)) ∧
          (∑ i, chartSobolevENorm (ball z (r/4)) (k-1) 2
            (fun y => x0.includeData.1.raw.tubeExpr sgn (A sgn) ξ y i)) ≤
            Cg * ENNReal.ofReal (c₀.alongNorm (k-1) δ ξ))) := by
    intro z
    by_cases hz : z ∈ Z
    swap
    · exact ⟨1, 0, one_pos, le_rfl, ENNReal.zero_ne_top, fun h => absurd h hz⟩
    have hz' := hz
    rw [hZ] at hz'
    obtain ⟨hz00, hz01, hz1c, hz1S⟩ := hz'
    letI := T.σ.manifold
    set xz := x0.map.outward sgn z with hxz
    set xa := a.map.outward sgn z with hxa
    set G : Set PlaneCoord := ({y | x0.map.outward sgn y ∈ (A sgn).image (y 0 : FloerTime)} ∩
      {y | x0.map.outward sgn y ∈ (extChartAt T.I xz).source}) ∩
      ({y | a.map.outward sgn y ∈ (A sgn).image (y 0 : FloerTime)} ∩
      {y | a.map.outward sgn y ∈ (extChartAt T.I xa).source}) with hG
    have himg : ∀ u : FloerCylinderMap T p q,
        IsOpen {y : PlaneCoord | u.outward sgn y ∈ (A sgn).image (y 0 : FloerTime)} := fun u =>
      (A sgn).openImage.preimage (f := fun y : PlaneCoord => (y 0, u.outward sgn y))
        (Tube.cont0.prod_mk (Tube.outward_cont u sgn))
    have hsrc : ∀ (u : FloerCylinderMap T p q) (x : T.M),
        IsOpen {y : PlaneCoord | u.outward sgn y ∈ (extChartAt T.I x).source} := fun u x =>
      (isOpen_extChartAt_source (I := T.I) x).preimage (Tube.outward_cont u sgn)
    have hGo : IsOpen G := ((himg x0.map).inter (hsrc x0.map xz)).inter
      ((himg a.map).inter (hsrc a.map xa))
    have hzG : z ∈ G := by
      refine ⟨⟨h0in z hz1c, ?_⟩, hain z hz1c, ?_⟩
      · exact mem_extChartAt_source (I := T.I) xz
      · exact mem_extChartAt_source (I := T.I) xa
    obtain ⟨rc, hrc, -, hcore⟩ := Topo.core_log (fun b => {A b}) c a.path a.small a.map
      a.weighted sgn (A sgn) ((A sgn).frame ((0:ℝ) : FloerTime)).symm z (hain z hz1c)
    by_cases htail : c + μ/2 ≤ z 1
    · obtain ⟨r1, hr1, hr1G⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hGo.mem_nhds hzG)
      obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min r1 (min rc (min 1 μ)) := ⟨_, rfl⟩
      have hr0 : 0 < r := hr ▸ lt_min hr1 (lt_min hrc (lt_min one_pos hμ))
      have hrr1 : r ≤ r1 := hr ▸ min_le_left _ _
      have hrrc : r ≤ rc := hr ▸ (min_le_right _ _).trans (min_le_left _ _)
      have hr1' : r ≤ 1 := hr ▸ (min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))
      have hrμ : r ≤ μ := hr ▸ (min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _))
      have hG' : closedBall z r ⊆ G := (closedBall_subset_closedBall hrr1).trans hr1G
      refine ⟨r, ((2 * (A sgn).n : ℕ) : ℝ≥0∞), hr0, hr1', ENNReal.natCast_ne_top _, fun _ =>
        ⟨rc, xz, xa, hrrc, fun y hy => (hG' hy).1, fun y hy => (hG' hy).2, hcore,
          fun ξ _ htl => ?_⟩⟩
      have h1 := htl sgn
      rw [← hA] at h1
      obtain ⟨Γ, hΓ, hΓf⟩ := h1
      have hQ : floerTailJetPow (k-1) δ c Γ ≤
          ENNReal.ofReal (c₀.alongNorm (k-1) δ ξ) ^ 2 := by
        obtain ⟨Γ', hΓ', hfin'⟩ := Seminorm.isFloerTail_iff_jetQ.1 ⟨Γ, hΓ, hΓf⟩
        have hpow : floerTailJetPow (k-1) δ c Γ = Seminorm.jetQ (k-1) δ c Γ' ^ 2 := by
          rw [Seminorm.floerTailJetPow_eq hΓ, Seminorm.jetQ_unique hΓ hΓ']
        rw [hpow]
        refine pow_le_pow_left' ?_ 2
        rw [← ENNReal.ofReal_toReal hfin'.ne]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Seminorm.floerTailNorm_eq hΓ']
        have h2 := FloerModels.tail_le_alongNorm (c := c₀) (m := k-1) sgn ξ
        rw [← hA, ← hcdef] at h2
        exact h2
      have hrow := fun i => tail_ball (δ := δ) hδ hc0 hΓ hΓf (z := z) (r := r/4)
        (by linarith) ⟨hz00, hz01⟩ (by linarith) i
      refine ⟨fun i => (hrow i).1, ?_⟩
      have hi : ∀ i, chartSobolevENorm (ball z (r/4)) (k-1) 2
          (fun y => x0.includeData.1.raw.tubeExpr sgn (A sgn) ξ y i) ≤
          2 * ENNReal.ofReal (c₀.alongNorm (k-1) δ ξ) := by
        intro i
        refine (ENNReal.rpow_le_rpow_iff (z := 2) (by norm_num)).1 ?_
        rw [ENNReal.rpow_two, ENNReal.rpow_two, mul_pow]
        exact (hrow i).2.trans (mul_le_mul' (by norm_num) hQ)
      refine (Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      push_cast
      ring
    · push_neg at htail
      have hz'1 : reflectAt sgn z 1 = if sgn then z 1 else -(z 1) := refl_one sgn z
      obtain ⟨j, hj⟩ : ∃ j, reflectAt sgn z ∈ (c₀.patch j).region := by
        refine hcov _ (by rw [refl_zero]; linarith) (by rw [refl_zero]; linarith) ?_ ?_
        · rw [hz'1]
          split_ifs <;> linarith
        · rw [hz'1]
          split_ifs <;> linarith
      have hrefl : Continuous (reflectAt sgn) := by
        obtain ⟨E, hE⟩ := refl_iso sgn
        have e : reflectAt sgn = E := funext hE
        rw [e]
        exact E.continuous
      have hGj : IsOpen (G ∩ reflectAt sgn ⁻¹' (c₀.patch j).region) :=
        hGo.inter ((c₀.patch j).isOpen_region.preimage hrefl)
      obtain ⟨r1, hr1, hr1G⟩ := Metric.nhds_basis_closedBall.mem_iff.1
        (hGj.mem_nhds ⟨hzG, hj⟩)
      obtain ⟨r, hr⟩ : ∃ r : ℝ, r = min r1 (min rc 1) := ⟨_, rfl⟩
      have hr0 : 0 < r := hr ▸ lt_min hr1 (lt_min hrc one_pos)
      have hrr1 : r ≤ r1 := hr ▸ min_le_left _ _
      have hrrc : r ≤ rc := hr ▸ (min_le_right _ _).trans (min_le_left _ _)
      have hr1' : r ≤ 1 := hr ▸ (min_le_right _ _).trans (min_le_right _ _)
      have hG' : closedBall z r ⊆ G ∩ reflectAt sgn ⁻¹' (c₀.patch j).region :=
        (closedBall_subset_closedBall hrr1).trans hr1G
      have h0' : ∀ y ∈ closedBall z r,
          x0.includeData.1.raw.map.outward sgn y ∈ (A sgn).image (y 0 : FloerTime) ∧
          x0.includeData.1.raw.map.outward sgn y ∈
            (extChartAt x0.includeData.1.raw.target.I (c₀.patch j).base).source ∧
          reflectAt sgn y ∈ (c₀.patch j).region := by
        intro y hy
        refine ⟨(hG' hy).1.1.1, ?_, (hG' hy).2⟩
        have h := (c₀.patch j).inPatch (subset_closure (hG' hy).2)
        rwa [outward_refl] at h
      obtain ⟨C, hC, hpb⟩ := patch_ball x0.includeData.1 c₀ sgn (A sgn) j hm (Nat.sub_le k 1)
        hr0 h0'
      refine ⟨r, C, hr0, hr1', hC, fun _ =>
        ⟨rc, xz, xa, hrrc, fun y hy => (hG' hy).1.1, fun y hy => (hG' hy).1.2, hcore,
          fun ξ hloc _ => ?_⟩⟩
      obtain ⟨hs, hle⟩ := hpb ξ hloc
      have hsub : ball z (r/4) ⊆ ball z (r/2) := ball_subset_ball (by linarith)
      refine ⟨fun i => sob_restrict isOpen_ball isOpen_ball hsub (hs i), ?_⟩
      exact (Finset.sum_le_sum fun i _ =>
        enorm_mono_set isOpen_ball isOpen_ball hsub _).trans hle
  choose r Cg hr0 hr1 hCg H using H
  have hZc : IsCompact Z := hZ ▸ isCompact_rect 0 1 c (S + 2)
  obtain ⟨t, htZ, hcovZ⟩ := hZc.elim_nhds_subcover (fun z => ball z (r z / 8))
    (fun z _ => ball_mem_nhds z (by have := hr0 z; positivity))
  -- the constant of the whole estimate
  obtain ⟨M, hM⟩ : ∃ M : ℝ≥0∞, M = (∑ z ∈ t, ENNReal.ofReal (Real.exp (2 * δ * (S + 3))) *
      (Cg z) ^ 2) + 9 * ENNReal.ofReal (Real.exp (5 * δ)) * ((A sgn).n : ℝ≥0∞) := ⟨_, rfl⟩
  have hMt : M ≠ ⊤ := by
    rw [hM]
    refine ENNReal.add_ne_top.2 ⟨(ENNReal.sum_lt_top.2 fun z _ => ?_).ne, ?_⟩
    · exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top (hCg z))).lt_top
    · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
        (ENNReal.natCast_ne_top _)
  obtain ⟨ε₁, hε₁⟩ : ∃ e : ℝ, e = (ε/2) / (M.toReal + 1) := ⟨_, rfl⟩
  have hM0 : 0 ≤ M.toReal := ENNReal.toReal_nonneg
  have hε₁0 : 0 < ε₁ := hε₁ ▸ by positivity
  have hsmall : ENNReal.ofReal ε₁ ^ 2 * M ≤ ENNReal.ofReal (ε/2) ^ 2 := by
    rw [← ENNReal.ofReal_toReal hMt, ← ENNReal.ofReal_pow hε₁0.le,
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ε₁ * (M.toReal + 1) = ε / 2 := by
      rw [hε₁]
      exact div_mul_cancel₀ _ (by positivity)
    rw [← h1, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    nlinarith
  obtain ⟨Of, hOf, haOf, hfar⟩ := diff_far hl hc x0 a sgn A g.transport c S hc0 hS1 h0in hain ρ
    hρ hρd hs0 hsa ε₁ hε₁0
  have hnear : ∀ z, ∃ O, Topo.PairOpen k δ (fun b => {A b}) c O ∧ a.view ∈ O ∧
      (z ∈ t → ∀ b : FloerStage T p q k δ R, b.view ∈ O →
        (∀ y ∈ ball z (r z/8), b.map.outward sgn y ∈ (A sgn).image (y 0 : FloerTime)) ∧
        ∀ f : PlaneCoord → Fin (A sgn).n → ℝ,
          (∀ i, IsChartSobolev (ball z (r z/4)) (k-1) 2 (fun y => f y i)) →
          (∀ j, IsChartSobolev (ball z (r z/8)) (k-1) 2 (fun y =>
            qd (A sgn) g.transport b.path.J a.path.J x0.path.J (sig sgn)
              (x0.map.logAt sgn (A sgn)) (a.map.logAt sgn (A sgn)) (b.map.logAt sgn (A sgn))
              f y j)) ∧
          (∑ j, chartSobolevENorm (ball z (r z/8)) (k-1) 2 (fun y =>
            qd (A sgn) g.transport b.path.J a.path.J x0.path.J (sig sgn)
              (x0.map.logAt sgn (A sgn)) (a.map.logAt sgn (A sgn)) (b.map.logAt sgn (A sgn))
              f y j)) ≤
            ENNReal.ofReal ε₁ * ∑ i, chartSobolevENorm (ball z (r z/4)) (k-1) 2
              (fun y => f y i)) := by
    intro z
    by_cases hz : z ∈ t
    swap
    · exact ⟨univ, @isOpen_univ _ (TopologicalSpace.generateFrom
        {s | FloerBasic k δ (fun b => {A b}) c s}), mem_univ _, fun h => absurd h hz⟩
    obtain ⟨rc, xz, xa, hrrc, h1, h2, hcore, -⟩ := H z (htZ z hz)
    obtain ⟨O, hO, haO, h⟩ := diff_ball hl hc x0 a sgn A c g.transport hd z (hr0 z) hrrc xz xa
      h1 h2 hcore ε₁ hε₁0
    exact ⟨O, hO, haO, fun _ => h⟩
  choose Ob hOb haOb hball using hnear
  refine ⟨Of ∩ ⋂ z ∈ t, Ob z, ?_, ⟨haOf, mem_iInter₂.2 fun z _ => haOb z⟩,
    fun b hbO hb w η₀ hrel d => ?_⟩
  · exact @IsOpen.inter _ (TopologicalSpace.generateFrom
      {s | FloerBasic k δ (fun b => {A b}) c s}) _ _ hOf
      (@isOpen_biInter_finset _ _ (TopologicalSpace.generateFrom
        {s | FloerBasic k δ (fun b => {A b}) c s}) t Ob (fun z _ => hOb z))
  -- the data of `w`
  obtain ⟨ξ, hξ⟩ : ∃ ξ : FloerAlong x0.includeData.1.raw, ξ = fun y => η₀ y (planeDir d) :=
    ⟨_, rfl⟩
  rw [← hξ]
  have hmem : η₀ ∈ c₀.targetCarrier := by
    rw [hc₀]
    exact g.toTrivialization.tgtRef.isRealization.rep_mem w η₀ hrel
  have hloc : x0.includeData.1.raw.IsLocalSobolev (k-1) ξ := hξ ▸ (hmem.2.2 d).1
  have htl : ∀ b', IsFloerTail (k-1) δ c (x0.includeData.1.raw.tubeExpr b' (c₀.tube b') ξ) := by
    rw [hξ, hcdef]
    exact (hmem.2.2 d).2
  obtain ⟨Nal, hNal⟩ : ∃ N : ℝ, N = c₀.alongNorm (k-1) δ ξ := ⟨_, rfl⟩
  rw [← hNal]
  have hNal0 : 0 ≤ Nal := hNal ▸ FloerModels.alongNorm_nonneg (c := c₀) (m := k-1) ξ
  -- the two tails
  have hbmem := (g.toTrivialization.tgtModel ⟨b.includeData, hb⟩).isRealization.rep_mem _ _
    (g.toTrivialization.tgt_rep ⟨b.includeData, hb⟩ w η₀ hrel)
  have hamem := (g.toTrivialization.tgtModel ⟨a.includeData, ha⟩).isRealization.rep_mem _ _
    (g.toTrivialization.tgt_rep ⟨a.includeData, ha⟩ w η₀ hrel)
  have hbt := (hbmem.2.2 d).2 sgn
  have hat := (hamem.2.2 d).2 sgn
  rw [(hstage b hb).1, (hstage b hb).2]
  rw [(hstage a ha).1, (hstage a ha).2]
  change IsFloerTail (k-1) δ (g.toTrivialization.tgtModel ⟨b.includeData, hb⟩).choice.cut
    (b.includeData.1.raw.tubeExpr sgn
      ((g.toTrivialization.tgtModel ⟨b.includeData, hb⟩).choice.tube sgn)
      (fun y => floerTransportForm (g.toTrivialization.tgtTransport ⟨b.includeData, hb⟩) η₀ y
        (planeDir d))) at hbt
  change IsFloerTail (k-1) δ (g.toTrivialization.tgtModel ⟨a.includeData, ha⟩).choice.cut
    (a.includeData.1.raw.tubeExpr sgn
      ((g.toTrivialization.tgtModel ⟨a.includeData, ha⟩).choice.tube sgn)
      (fun y => floerTransportForm (g.toTrivialization.tgtTransport ⟨a.includeData, ha⟩) η₀ y
        (planeDir d))) at hat
  rw [(hstage b hb).1, (hstage b hb).2] at hbt
  rw [(hstage a ha).1, (hstage a ha).2] at hat
  obtain ⟨hb', hhb'⟩ : ∃ h : PlaneCoord → Fin (A sgn).n → ℝ, h =
      b.includeData.1.raw.tubeExpr sgn (A sgn)
        (fun y => floerTransportForm (g.toTrivialization.tgtTransport ⟨b.includeData, hb⟩) η₀ y
          (planeDir d)) := ⟨_, rfl⟩
  obtain ⟨ha', hha'⟩ : ∃ h : PlaneCoord → Fin (A sgn).n → ℝ, h =
      a.includeData.1.raw.tubeExpr sgn (A sgn)
        (fun y => floerTransportForm (g.toTrivialization.tgtTransport ⟨a.includeData, ha⟩) η₀ y
          (planeDir d)) := ⟨_, rfl⟩
  obtain ⟨g0, hg0⟩ : ∃ h : PlaneCoord → Fin (A sgn).n → ℝ,
      h = x0.includeData.1.raw.tubeExpr sgn (A sgn) ξ := ⟨_, rfl⟩
  rw [← hhb'] at hbt ⊢
  rw [← hha'] at hat ⊢
  obtain ⟨Gb, hGb, hGbf⟩ := Seminorm.isFloerTail_iff_jetQ.1 hbt
  obtain ⟨Ga, hGa, hGaf⟩ := Seminorm.isFloerTail_iff_jetQ.1 hat
  have h1 := htl sgn
  rw [← hA, ← hg0] at h1
  obtain ⟨Γ, hΓ, hΓf⟩ := h1
  have hQΓ : floerTailJetPow (k-1) δ c Γ ≤ ENNReal.ofReal Nal ^ 2 := by
    obtain ⟨Γ', hΓ', hfin'⟩ := Seminorm.isFloerTail_iff_jetQ.1 ⟨Γ, hΓ, hΓf⟩
    have hpow : floerTailJetPow (k-1) δ c Γ = Seminorm.jetQ (k-1) δ c Γ' ^ 2 := by
      rw [Seminorm.floerTailJetPow_eq hΓ, Seminorm.jetQ_unique hΓ hΓ']
    rw [hpow]
    refine pow_le_pow_left' ?_ 2
    rw [← ENNReal.ofReal_toReal hfin'.ne]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← Seminorm.floerTailNorm_eq hΓ', hNal, hg0]
    have h2 := FloerModels.tail_le_alongNorm (c := c₀) (m := k-1) sgn ξ
    rw [← hA, ← hcdef] at h2
    exact h2
  -- the difference of the jets
  obtain ⟨J, hJdef⟩ : ∃ J : Fin (A sgn).n → ℕ × ℕ → PlaneCoord → ℝ,
      J = fun i ab y => Gb i ab y + (-1) * Ga i ab y := ⟨_, rfl⟩
  have hJ : FloerTailJet (k-1) c (fun y => hb' y + (-1:ℝ) • ha' y) J :=
    hJdef ▸ Seminorm.jet_add hGb (Seminorm.jet_smul (-1) hGa)
  have hdiff : |floerTailNorm (k - 1) δ c hb' - floerTailNorm (k - 1) δ c ha'| ≤
      (Seminorm.jetQ (k-1) δ c J).toReal ∧ Seminorm.jetQ (k-1) δ c J < ⊤ := by
    have e1 : (fun i ab y => J i ab y + Ga i ab y) = Gb := by
      funext i ab y
      rw [hJdef]
      ring
    have e2 : (fun i ab y => Gb i ab y + (-1) * J i ab y) = Ga := by
      funext i ab y
      rw [hJdef]
      ring
    have t1 := Seminorm.jetQ_add_le (δ := δ) hJ hGa
    rw [e1] at t1
    have t2 := Seminorm.jetQ_add_le (δ := δ) hGb (Seminorm.jet_smul (-1) hJ)
    rw [e2, Seminorm.jetQ_smul] at t2
    have hn : (‖(-1:ℝ)‖₊ : ℝ≥0∞) = 1 := by simp
    rw [hn, one_mul] at t2
    have hJf : Seminorm.jetQ (k-1) δ c J < ⊤ := by
      have t3 := Seminorm.jetQ_add_le (δ := δ) hGb (Seminorm.jet_smul (-1) hGa)
      rw [Seminorm.jetQ_smul, hn, one_mul] at t3
      rw [hJdef]
      exact lt_of_le_of_lt t3 (ENNReal.add_lt_top.2 ⟨hGbf, hGaf⟩)
    refine ⟨?_, hJf⟩
    rw [Seminorm.floerTailNorm_eq hGb, Seminorm.floerTailNorm_eq hGa, abs_le]
    have u1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hJf.ne, hGaf.ne⟩) t1
    have u2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hGbf.ne, hJf.ne⟩) t2
    rw [ENNReal.toReal_add hJf.ne hGaf.ne] at u1
    rw [ENNReal.toReal_add hGbf.ne hJf.ne] at u2
    constructor <;> linarith
  refine hdiff.1.trans ?_
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine (ENNReal.rpow_le_rpow_iff (z := 2) (by norm_num)).1 ?_
  rw [ENNReal.rpow_two, ENNReal.rpow_two, ← Seminorm.floerTailJetPow_eq hJ,
    ENNReal.ofReal_mul (by positivity), mul_pow]
  -- identity through the reference tail
  have hbO1 := hbO.1
  obtain ⟨hbin, hwin⟩ := hfar b hbO1
  have hbO2 : ∀ z, z ∈ t → b.view ∈ Ob z := fun z hz => mem_iInter₂.1 hbO.2 z hz
  have hid : ∀ (s : PlaneCoord → ℝ) (v0 va vb f : PlaneCoord → Fin (A sgn).n → ℝ)
      (y y' : PlaneCoord), y' 0 = y 0 →
      x0.path.J (s y') = x0.path.J (sig sgn y) → a.path.J (s y') = a.path.J (sig sgn y) →
      b.path.J (s y') = b.path.J (sig sgn y) →
      x0.map.outward sgn y ∈ (A sgn).image (y 0 : FloerTime) →
      a.map.outward sgn y ∈ (A sgn).image (y 0 : FloerTime) →
      b.map.outward sgn y ∈ (A sgn).image (y 0 : FloerTime) →
      v0 y' = x0.map.logAt sgn (A sgn) y → va y' = a.map.logAt sgn (A sgn) y →
      vb y' = b.map.logAt sgn (A sgn) y → f y' = g0 y → ∀ i,
      hb' y i + (-1) * ha' y i =
        qd (A sgn) g.transport b.path.J a.path.J x0.path.J s v0 va vb f y' i := by
    intro s v0 va vb f y y' hy j0 ja jb i0 ia ib e0 ea eb ef i
    have h := tail_identity (A sgn) g.transport x0.path a.path b.path (x0.map.outward sgn)
      (a.map.outward sgn) (b.map.outward sgn) s v0 va vb y y' hy (sig sgn y) j0 ja jb i0 ia ib
      e0 ea eb (η₀ (reflectAt sgn y) (planeDir d)) f (by rw [ef, hg0, hξ]; rfl)
    have eb' : hb' y = Dlog (A sgn) (y 0) (b.map.outward sgn y)
        (g.transport.complexMap (x0.path.J (sig sgn y)) (b.path.J (sig sgn y))
          (x0.map.outward sgn y) (b.map.outward sgn y)
          (η₀ (reflectAt sgn y) (planeDir d))) := by
      rw [hhb']
      exact tube_transport x0 g b hb sgn (A sgn) η₀ d y
    have ea' : ha' y = Dlog (A sgn) (y 0) (a.map.outward sgn y)
        (g.transport.complexMap (x0.path.J (sig sgn y)) (a.path.J (sig sgn y))
          (x0.map.outward sgn y) (a.map.outward sgn y)
          (η₀ (reflectAt sgn y) (planeDir d))) := by
      rw [hha']
      exact tube_transport x0 g a ha sgn (A sgn) η₀ d y
    rw [← eb', ← ea'] at h
    have hi := congrFun h i
    rw [Pi.sub_apply] at hi
    rw [← hi]
    ring
  -- the cover of one period of the end
  have hcover : ∀ y ∈ endPeriod c, c < y 1 → (∃ z ∈ t, y ∈ ball z (r z / 8)) ∨
      ∃ n : ℕ, y ∈ Tube.box (-1/4) (5/4) (1 + (S + n)) (3 + (S + n)) := by
    intro y hy _
    obtain ⟨h00, h01, h1c⟩ := hy
    by_cases hfar' : y 1 ≤ S + 2
    · have hyZ : y ∈ Z := hZ ▸ ⟨h00, h01.le, h1c, hfar'⟩
      have h := hcovZ hyZ
      rw [mem_iUnion₂] at h
      obtain ⟨z, hz, h⟩ := h
      exact Or.inl ⟨z, hz, h⟩
    · push_neg at hfar'
      refine Or.inr ⟨⌊y 1 - S - 2⌋₊, ?_⟩
      have f1 := Nat.floor_le (show 0 ≤ y 1 - S - 2 by linarith)
      have f2 := Nat.lt_floor_add_one (y 1 - S - 2)
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hcb : ∀ i ab, ∫⁻ y in endPeriod c, Tube.wsq δ (J i ab) y ≤
      (∑ z ∈ t, ∫⁻ y in ball z (r z / 8) ∩ endStrip c, Tube.wsq δ (J i ab) y) +
        ∑' n : ℕ, ∫⁻ y in Tube.box (-1/4) (5/4) (1 + (S + n)) (3 + (S + n)),
          Tube.wsq δ (J i ab) y := fun i ab =>
    cover_bound t (fun z => ball z (r z / 8))
      (fun n : ℕ => Tube.box (-1/4) (5/4) (1 + (S + n)) (3 + (S + n))) c hcover _
  have hsplit : floerTailJetPow (k-1) δ c J ≤
      (∑ z ∈ t, ∑ i, ∑ ab ∈ chartMultiIndices (k-1),
        ∫⁻ y in ball z (r z / 8) ∩ endStrip c, Tube.wsq δ (J i ab) y) +
      ∑' n : ℕ, ∑ i, ∑ ab ∈ chartMultiIndices (k-1),
        ∫⁻ y in Tube.box (-1/4) (5/4) (1 + (S + n)) (3 + (S + n)), Tube.wsq δ (J i ab) y := by
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab _ => hcb i ab).trans
      (le_of_eq ?_)
    simp only [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm (s := t)]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    · rw [tsum_sum fun i _ => ENNReal.summable]
      exact Finset.sum_congr rfl fun i _ => (tsum_sum fun ab _ => ENNReal.summable).symm
  -- the balls
  have hblock : ∀ z ∈ t, (∑ i, ∑ ab ∈ chartMultiIndices (k-1),
      ∫⁻ y in ball z (r z / 8) ∩ endStrip c, Tube.wsq δ (J i ab) y) ≤
      ENNReal.ofReal ε₁ ^ 2 * (ENNReal.ofReal (Real.exp (2 * δ * (S + 3))) * (Cg z) ^ 2) *
        ENNReal.ofReal Nal ^ 2 := by
    intro z hz
    obtain ⟨rc, xz, xa, hrrc, h0z, haz, -, hgz⟩ := H z (htZ z hz)
    obtain ⟨hbim, hq⟩ := hball z hz b (hbO2 z hz)
    obtain ⟨hgs, hgle⟩ := hgz ξ hloc htl
    rw [← hg0, ← hNal] at hgle
    rw [← hg0] at hgs
    obtain ⟨hqs, hqle⟩ := hq g0 hgs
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
        chartSobolevENorm (ball z (r z / 8)) (k-1) 2 (fun y =>
          qd (A sgn) g.transport b.path.J a.path.J x0.path.J (sig sgn)
            (x0.map.logAt sgn (A sgn)) (a.map.logAt sgn (A sgn)) (b.map.logAt sgn (A sgn))
            g0 y i) ^ 2 := by
      intro i
      refine jets_sq_le (Seminorm.isOpen_endStrip' c) isOpen_ball
        (p := fun y => (hb' y + (-1:ℝ) • ha' y) i) (fun ab hab => (hJ i ab hab).1) (hqs i) ?_
      filter_upwards [ae_restrict_mem (isOpen_ball.inter
        (Seminorm.isOpen_endStrip' c)).measurableSet] with y hy
      have hyb : y ∈ closedBall z (r z) := by
        have h1 := mem_ball.1 hy.1
        have := hr0 z
        exact mem_closedBall.2 (by linarith)
      show hb' y i + (-1) * ha' y i = _
      exact hid (sig sgn) _ _ _ g0 y y rfl rfl rfl rfl (h0z y hyb).1 (haz y hyb).1
        (hbim y hy.1) rfl rfl rfl rfl i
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
      exact pow_le_pow_left' (hqle.trans (mul_le_mul_left' hgle _)) 2
    refine (mul_le_mul_left' h3 _).trans (le_of_eq ?_)
    ring
  -- the windows
  have hwindow : ∀ n : ℕ, (∑ i, ∑ ab ∈ chartMultiIndices (k-1),
      ∫⁻ y in Tube.box (-1/4) (5/4) (1 + (S + n)) (3 + (S + n)), Tube.wsq δ (J i ab) y) ≤
      (3 * ENNReal.ofReal ε₁ ^ 2 * ENNReal.ofReal (Real.exp (5 * δ)) * ((A sgn).n : ℝ≥0∞)) *
        ∑ i, ∑ ab ∈ chartMultiIndices (k-1),
          ∫⁻ y in Tube.band (S + 1/2 + n) (S + 1/2 + n + 3), Tube.wsq δ (Γ i ab) y := by
    intro n
    have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have htr1 : ∀ y : PlaneCoord, (y + Tube.pt 0 (S + n)) 1 = y 1 + (S + n) := fun y =>
      Tube.add_pt_one _ _ _
    have htr0 : ∀ y : PlaneCoord, (y + Tube.pt 0 (S + n)) 0 = y 0 := fun y => by
      rw [Tube.add_pt_zero, add_zero]
    have hch : c ≤ S + n + 1/2 := by linarith
    have wg := fun i => window_jet (m := k-1) (c := c) (δ := δ) hδ
      (f := fun y => g0 y i) (G := Γ i) (hΓ i)
      (fun ab hab => lt_of_le_of_lt ((Finset.single_le_sum
        (f := fun ab => ∫⁻ y in endPeriod c, Tube.wsq δ (Γ i ab) y) (fun _ _ => zero_le _)
        hab).trans (Finset.single_le_sum (f := fun j => ∑ ab ∈ chartMultiIndices (k-1),
          ∫⁻ y in endPeriod c, Tube.wsq δ (Γ j ab) y) (fun _ _ => zero_le _)
          (Finset.mem_univ i))) hΓf)
      (a := -1/2) (b := 3/2) (d := 1/2) (e := 7/2) (h := S + n) (by norm_num) (by norm_num) hch
    obtain ⟨hqs, hqle⟩ := (hwin n (fun y => g0 (y + Tube.pt 0 (S + n))) (fun i => (wg i).1))
    have hV0 : IsOpen (Tube.box (-1/4) (5/4) 1 3) := Tube.isOpen_box _ _ _ _
    have hmaps : Tube.box (-1/4) (5/4) 1 3 ⊆
        (fun y => y + Tube.pt 0 (S + n)) ⁻¹' endStrip c := by
      intro y hy
      show c < (y + Tube.pt 0 (S + n)) 1
      rw [htr1]
      have := hy.2.1
      linarith
    have hjet : ∀ i, ∑ ab ∈ chartMultiIndices (k-1),
        ∫⁻ y in Tube.box (-1/4) (5/4) 1 3, ENNReal.ofReal ((J i ab (y + Tube.pt 0 (S + n))) ^ 2)
        ≤ chartSobolevENorm (Tube.box (-1/4) (5/4) 1 3) (k-1) 2 (fun y =>
          qd (A sgn) g.transport b.path.J a.path.J x0.path.J (fun _ => sig sgn (Tube.pt 0 S))
            (fun y => x0.map.logAt sgn (A sgn) (y + Tube.pt 0 (S + n)))
            (fun y => a.map.logAt sgn (A sgn) (y + Tube.pt 0 (S + n)))
            (fun y => b.map.logAt sgn (A sgn) (y + Tube.pt 0 (S + n)))
            (fun y => g0 (y + Tube.pt 0 (S + n))) y i) ^ 2 := by
      intro i
      have hw := jet_shift (Seminorm.isOpen_endStrip' c) hV0 hmaps
        (p := fun y => (hb' y + (-1:ℝ) • ha' y) i) (J := J i) (fun ab hab => (hJ i ab hab).1)
      have h := jets_sq_le hV0 hV0 (m := k-1)
        (p := fun y => (hb' (y + Tube.pt 0 (S + n)) +
          (-1:ℝ) • ha' (y + Tube.pt 0 (S + n))) i)
        (J := fun ab y => J i ab (y + Tube.pt 0 (S + n))) hw (hqs i) (by
          rw [inter_self]
          filter_upwards [ae_restrict_mem hV0.measurableSet] with y hy
          show hb' (y + Tube.pt 0 (S + n)) i + (-1) * ha' (y + Tube.pt 0 (S + n)) i = _
          have hS4 : S ≤ (y + Tube.pt 0 (S + n)) 1 := by
            rw [htr1]
            have := hy.2.1
            linarith
          have hSS : S ≤ Tube.pt 0 S 1 := (Tube.pt_one 0 S).symm ▸ le_rfl
          refine hid (fun _ => sig sgn (Tube.pt 0 S)) _ _ _ _ (y + Tube.pt 0 (S + n)) y
            (htr0 y).symm (J_far x0 sgn (hS3.trans hSS) (hS3.trans hS4))
            (J_far a sgn (hS2.trans hSS) (hS2.trans hS4))
            (J_far b sgn (hS2.trans hSS) (hS2.trans hS4))
            (h0in _ (by linarith)) (hain _ (by linarith)) (hbin _ (by linarith))
            rfl rfl rfl rfl i)
      rw [inter_self] at h
      exact h
    have hw : ∀ i ab, ∫⁻ y in Tube.box (-1/4) (5/4) (1 + (S + n)) (3 + (S + n)),
          Tube.wsq δ (J i ab) y ≤
        ENNReal.ofReal (Real.exp (2 * δ * (3 + (S + n)))) *
          ∫⁻ y in Tube.box (-1/4) (5/4) 1 3,
            ENNReal.ofReal ((J i ab (y + Tube.pt 0 (S + n))) ^ 2) := by
      intro i ab
      rw [lintegral_shift (Tube.pt 0 (S + n)) (shift_box (-1/4) (5/4) 1 3 (S + n))
        (fun y => ENNReal.ofReal ((J i ab y) ^ 2)),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' (Tube.isOpen_box _ _ _ _).measurableSet fun y hy => ?_
      rw [Tube.wsq_eq, mul_comm]
      refine mul_le_mul_right' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _
      exact mul_le_mul_of_nonneg_left hy.2.2.le (by positivity)
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun ab _ => hw i ab).trans ?_
    simp only [← Finset.mul_sum]
    obtain ⟨P, hP⟩ : ∃ P : ℝ≥0∞, P = ∑ i, ∑ ab ∈ chartMultiIndices (k-1),
        ∫⁻ y in Tube.band (S + 1/2 + n) (S + 1/2 + n + 3), Tube.wsq δ (Γ i ab) y := ⟨_, rfl⟩
    rw [← hP]
    have hg2 : (∑ i, chartSobolevENorm (Tube.box (-1/2) (3/2) (1/2) (7/2)) (k-1) 2
          (fun y => g0 (y + Tube.pt 0 (S + n)) i) ^ 2) ≤
        ENNReal.ofReal (Real.exp (-(2 * δ * (S + n + 1/2)))) * (3 * P) := by
      rw [hP, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ((wg i).2).trans ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun ab hab => mul_le_mul_left' ?_ _
      have eb1 : S + n + 1/2 = S + 1/2 + n := by ring
      have eb2 : S + n + 7/2 = S + 1/2 + n + 3 := by ring
      rw [eb1, eb2]
      exact Tube.box_le_band (hΓ i ab hab).2.1 _ _
    have h3 : (∑ i, ∑ ab ∈ chartMultiIndices (k-1), ∫⁻ y in Tube.box (-1/4) (5/4) 1 3,
          ENNReal.ofReal ((J i ab (y + Tube.pt 0 (S + n))) ^ 2)) ≤
        ENNReal.ofReal ε₁ ^ 2 * (((A sgn).n : ℝ≥0∞) *
          (ENNReal.ofReal (Real.exp (-(2 * δ * (S + n + 1/2)))) * (3 * P))) := by
      refine (Finset.sum_le_sum fun i _ => hjet i).trans ((sq_sum_le _ _).trans ?_)
      refine (pow_le_pow_left' hqle 2).trans ?_
      rw [mul_pow]
      refine mul_le_mul_left' ((sum_sq_le _).trans ?_) _
      rw [Fintype.card_fin]
      exact mul_le_mul_left' hg2 _
    refine (mul_le_mul_left' h3 _).trans (le_of_eq ?_)
    have he : ENNReal.ofReal (Real.exp (2 * δ * (3 + (S + n)))) *
        ENNReal.ofReal (Real.exp (-(2 * δ * (S + n + 1/2)))) =
        ENNReal.ofReal (Real.exp (5 * δ)) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
    rw [← he]
    ring
  have hfarsum : (∑' n : ℕ, ∑ i, ∑ ab ∈ chartMultiIndices (k-1),
      ∫⁻ y in Tube.box (-1/4) (5/4) (1 + (S + n)) (3 + (S + n)), Tube.wsq δ (J i ab) y) ≤
      ENNReal.ofReal ε₁ ^ 2 * (9 * ENNReal.ofReal (Real.exp (5 * δ)) * ((A sgn).n : ℝ≥0∞)) *
        ENNReal.ofReal Nal ^ 2 := by
    refine (ENNReal.tsum_le_tsum hwindow).trans ?_
    rw [ENNReal.tsum_mul_left]
    have h3 : (∑' n : ℕ, ∑ i, ∑ ab ∈ chartMultiIndices (k-1),
        ∫⁻ y in Tube.band (S + 1/2 + n) (S + 1/2 + n + 3), Tube.wsq δ (Γ i ab) y) ≤
        3 * ENNReal.ofReal Nal ^ 2 := by
      rw [tsum_sum fun i _ => ENNReal.summable]
      refine le_trans ?_ (mul_le_mul_left' hQΓ 3)
      unfold floerTailJetPow
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [tsum_sum fun ab _ => ENNReal.summable, Finset.mul_sum]
      refine Finset.sum_le_sum fun ab _ => ?_
      refine (Tube.tsum_thick (S + 1/2) (Tube.wsq δ (Γ i ab))).trans (mul_le_mul_left' ?_ _)
      refine lintegral_mono_set (show endPeriod (S + 1/2) ⊆ endPeriod c from fun y hy => ?_)
      exact ⟨hy.1, hy.2.1, le_trans (by linarith) hy.2.2⟩
    refine (mul_le_mul_left' h3 _).trans (le_of_eq ?_)
    ring
  refine hsplit.trans ((add_le_add (Finset.sum_le_sum hblock) hfarsum).trans ?_)
  have htot : (∑ z ∈ t, ENNReal.ofReal ε₁ ^ 2 *
        (ENNReal.ofReal (Real.exp (2 * δ * (S + 3))) * (Cg z) ^ 2) * ENNReal.ofReal Nal ^ 2) +
      ENNReal.ofReal ε₁ ^ 2 * (9 * ENNReal.ofReal (Real.exp (5 * δ)) * ((A sgn).n : ℝ≥0∞)) *
        ENNReal.ofReal Nal ^ 2 =
      ENNReal.ofReal ε₁ ^ 2 * M * ENNReal.ofReal Nal ^ 2 := by
    rw [hM, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  rw [htot]
  exact mul_le_mul_right' hsmall _

theorem proved (hl : FloerLocalMultiplierContinuity) (_ht : FloerTailMultiplierContinuity)
    (hc : FloerUniformCompositionBound) :
    ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
      (x₀ : FloerParameterFiber T p q k δ) (U : Set (FloerParameterFiber T p q k δ)),
      letI : TopologicalSpace (FloerParameterFiber T p q k δ) := FloerOperatorTopology T p q k δ
      IsOpen U → x₀ ∈ U →
      ∀ (g : FloerGeometricTrivialization x₀ U) (R : ℕ) (a : FloerStage T p q k δ R)
        (ha : a.includeData ∈ U) (ε : ℝ), 0 < ε →
        ∃ O : Set (FloerStage T p q k δ R),
          @IsOpen _ (FloerStage.standard T p q k δ R) O ∧ a ∈ O ∧
          ∀ (b : FloerStage T p q k δ R), b ∈ O → ∀ (hb : b.includeData ∈ U)
            (w : g.Y) (η₀ : FloerForms x₀.1.raw),
            g.toTrivialization.tgtRef.rel w η₀ →
            ∀ d : Fin 2,
              |(∑ sgn : Bool, floerTailNorm (k - 1) δ
                  (g.toTrivialization.tgtModel ⟨b.includeData, hb⟩).choice.cut
                  (b.includeData.1.raw.tubeExpr sgn
                    ((g.toTrivialization.tgtModel ⟨b.includeData, hb⟩).choice.tube sgn)
                    (fun y => floerTransportForm
                      (g.toTrivialization.tgtTransport ⟨b.includeData, hb⟩) η₀ y (planeDir d)))) -
               (∑ sgn : Bool, floerTailNorm (k - 1) δ
                  (g.toTrivialization.tgtModel ⟨a.includeData, ha⟩).choice.cut
                  (a.includeData.1.raw.tubeExpr sgn
                    ((g.toTrivialization.tgtModel ⟨a.includeData, ha⟩).choice.tube sgn)
                    (fun y => floerTransportForm
                      (g.toTrivialization.tgtTransport ⟨a.includeData, ha⟩) η₀ y (planeDir d))))| ≤
                ε * ‖w‖ := by
  intro T p q k δ x₀ U _ _ g R a ha ε hε
  obtain ⟨R₀, x0, hx0⟩ := FloerStage.covers x₀
  subst hx0
  have hn := fun sgn => side hl hc x0 g a ha sgn ε hε
  choose O hO haO hest using hn
  obtain ⟨c₀, hc₀⟩ : ∃ c : FloerNormChoice x0.includeData.1.raw,
      c = g.toTrivialization.tgtRef.choice := ⟨_, rfl⟩
  have hc0 : 0 ≤ c₀.cut := c₀.zero_le_cut
  have hstd : FloerStage.topology T p q k δ R (fun b => {c₀.tube b}) c₀.cut =
      FloerStage.standard T p q k δ R := Topo.stage_topology_eq (fun b => c₀.tube b) c₀.cut hc0
  rw [← hc₀] at hO
  refine ⟨FloerStage.view ⁻¹' (O true ∩ O false), ?_, ⟨haO true, haO false⟩,
    fun b hbO hb w η₀ hrel d => ?_⟩
  · rw [← hstd]
    exact ⟨O true ∩ O false, @IsOpen.inter _ (TopologicalSpace.generateFrom
      {s | FloerBasic k δ (fun b => {c₀.tube b}) c₀.cut s}) _ _ (hO true) (hO false), rfl⟩
  have h1 := hest true b hbO.1 hb w η₀ hrel d
  have h2 := hest false b hbO.2 hb w η₀ hrel d
  have hmem : η₀ ∈ g.toTrivialization.tgtRef.choice.targetCarrier :=
    g.toTrivialization.tgtRef.isRealization.rep_mem w η₀ hrel
  have hnorm : ‖w‖ = g.toTrivialization.tgtRef.choice.targetNorm η₀ :=
    g.toTrivialization.tgtRef.isRealization.norm_rep w η₀ hrel
  have hle : g.toTrivialization.tgtRef.choice.alongNorm (k - 1) δ (fun y => η₀ y (planeDir d)) ≤
      ‖w‖ := by
    rw [hnorm]
    exact Finset.single_le_sum (s := Finset.univ) (f := fun d : Fin 2 =>
      g.toTrivialization.tgtRef.choice.alongNorm (k - 1) δ (fun y => η₀ y (planeDir d)))
      (fun d _ => FloerModels.alongNorm_nonneg (c := g.toTrivialization.tgtRef.choice) (m := k-1) _)
      (Finset.mem_univ d)
  rw [Fintype.sum_bool, Fintype.sum_bool]
  have h3 := (abs_add_le _ _).trans (add_le_add h1 h2)
  rw [add_sub_add_comm]
  refine h3.trans ?_
  have h4 := mul_le_mul_of_nonneg_left hle hε.le
  linarith

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
end

import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange.Local

/-!
# Transport of local estimates between charts

A local estimate is carried along a smooth local diffeomorphism and a smooth change of frame.
Every point of a punctured chart target, every point of the excised edge of a punctured core and
every point of the start edge of an end therefore has a neighbourhood with a local estimate.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange
open ImplicitAtlas.Full.EL MeasureTheory Filter Set Matrix Metric
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op
  (isOpen_punctured isOpen_puncturedCore local_inverse)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity
  (chart_inverse change_mem)
open scoped ENNReal Topology ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : CylindricalEllipticData ι} {k : ℕ}
  {δb δm : ℝ}

theorem comp_hasInverse {U V : Set PlaneCoord} {Ψ Θ : PlaneCoord → PlaneCoord}
    (hΨ : HasSmoothChartInverse U Ψ) (hΘ : HasSmoothChartInverse V Θ) (hm : MapsTo Ψ U V) :
    HasSmoothChartInverse U (Θ ∘ Ψ) := by
  obtain ⟨hoΨ, σ, hσ, hl⟩ := hΨ
  obtain ⟨hoΘ, τ, hτ, hr⟩ := hΘ
  have hsub : Ψ '' U ⊆ V := hm.image_subset
  have himg : (Θ ∘ Ψ) '' U = Θ '' V ∩ τ ⁻¹' (Ψ '' U) := by
    rw [image_comp]
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨mem_image_of_mem _ (hsub hv), ?_⟩
      show τ (Θ v) ∈ Ψ '' U
      rw [hr (hsub hv)]
      exact hv
    · rintro ⟨⟨v, hv, rfl⟩, h⟩
      have h' : τ (Θ v) ∈ Ψ '' U := h
      rw [hr hv] at h'
      exact ⟨v, h', rfl⟩
  have hmt : MapsTo τ ((Θ ∘ Ψ) '' U) (Ψ '' U) := fun x hx => by
    rw [himg] at hx
    exact hx.2
  refine ⟨?_, σ ∘ τ, fun r => ?_, fun y hy => ?_⟩
  · rw [himg]
    exact (hτ 0).continuousOn.isOpen_inter_preimage hoΘ hoΨ
  · refine (hσ r).comp ((hτ r).mono ?_) hmt
    rw [himg]
    exact inter_subset_left
  · show σ (τ (Θ (Ψ y))) = y
    rw [hr (hm hy), hl hy]

/-- Transport of a local estimate along a change of variables and of frame. -/
theorem Loc.transport {f g : SrcTuple D → PlaneCoord → ι → ℝ} {V' U Ω : Set PlaneCoord}
    (h : Loc D k δb δm f V') (hΩ : IsOpen Ω) (hV' : IsOpen V') (hU : IsOpen U)
    (hUΩ : IsChartRelCompact U Ω) {Φ : PlaneCoord → PlaneCoord}
    (hΦ : ∀ r : ℕ, ContDiffOn ℝ r Φ Ω) (hm : MapsTo Φ Ω V')
    (hinv : HasSmoothChartInverse Ω Φ) {M : PlaneCoord → Matrix ι ι ℝ}
    (hM : ∀ r : ℕ, ContDiffOn ℝ r (fun z i j => M z i j) Ω)
    (hid : ∀ s ∈ srcSections D k δb δm,
      g s =ᵐ[volume.restrict U] fun z => M z *ᵥ f s (Φ z)) :
    Loc D k δb δm g U := by
  obtain ⟨q, hq, C, hC, h⟩ := h
  obtain ⟨C₂, hC₂, V'', hV'', hrel, -, h2⟩ :=
    pullback ι Ω V' hΩ hV' Φ hΦ hm hinv k 2 exponentTwo U hU hUΩ
  obtain ⟨C₃, hC₃, h3⟩ := matrixMultiplier ι Ω hΩ M hM k 2 exponentTwo U hU hUΩ
  refine ⟨q, hq, C₃ * C₂ * C, by positivity, fun s hs η hη hw => ?_⟩
  obtain ⟨hf, hfn⟩ := h s hs η hη hw
  have hsub : V'' ⊆ V' := subset_closure.trans hrel.2
  have hfV := isChartSobolevVec_restrict V' V'' hV'' hsub k 2 hf
  have hfVn := (chartSobolevNormVec_restrict V' V'' hV'' hsub k 2 hf).trans hfn
  obtain ⟨hp, hpn⟩ := h2 (f s) hfV
  obtain ⟨hM1, hM2⟩ := h3 _ hp
  have hae : ∀ i, (fun z => (M z *ᵥ f s (Φ z)) i) =ᵐ[volume.restrict U] fun z => g s z i :=
    fun i => (hid s hs).symm.mono fun z hz => congrFun hz i
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨G, hG⟩ := hM1 i
    exact ⟨G, ImplicitAtlas.Full.EL.Impl.SobolevChartBanach.congrJet U k 2 _ _ G (hae i) hG⟩
  have e : chartSobolevNormVec U k 2 (g s) =
      chartSobolevNormVec U k 2 (fun z => M z *ᵥ f s (Φ z)) :=
    Finset.sum_congr rfl fun i _ => (chartSobolevNorm_congr_ae (hae i)).symm
  rw [e]
  refine hM2.trans ?_
  have := mul_le_mul_of_nonneg_left (hpn.trans (mul_le_mul_of_nonneg_left hfVn hC₂.le)) hC₃.le
  refine this.trans (le_of_eq ?_)
  ring

theorem smooth_transition (hD : D.Admissible k δb δm) (b a : D.A) {Ω : Set PlaneCoord}
    (hΩ : Ω ⊆ D.S.overlap a b) (r : ℕ) :
    ContDiffOn ℝ r (fun z i j => D.src.trans b a ((D.S.chart a).symm z) i j) Ω := by
  have h1 := hD.smoothSrc r b a
  have h2 : MapsTo (D.S.change a b) Ω (D.S.overlap b a) := fun z hz =>
    (change_mem D.S a b (hΩ hz)).1
  refine (h1.comp ((hD.smoothAtlas r a b).mono hΩ) h2).congr fun z hz => ?_
  have hz' : z ∈ (D.S.chart a).target ∧ (D.S.chart a).symm z ∈ (D.S.chart b).source := by
    have h := hΩ hz
    rw [ChartSystem.overlap, PartialEquiv.trans_source] at h
    exact h
  have e : (D.S.chart b).symm (D.S.change a b z) = (D.S.chart a).symm z :=
    (D.S.chart b).left_inv hz'.2
  funext i j
  change D.src.trans b a ((D.S.chart a).symm z) i j =
    D.src.trans b a ((D.S.chart b).symm (D.S.change a b z)) i j
  rw [e]

theorem mem_overlap {a b : D.A} {z : PlaneCoord} :
    z ∈ D.S.overlap a b ↔
      z ∈ (D.S.chart a).target ∧ (D.S.chart a).symm z ∈ (D.S.chart b).source := by
  rw [ChartSystem.overlap, PartialEquiv.trans_source]
  rfl

/-! ### Points of the punctured chart targets -/

set_option maxHeartbeats 1000000 in
theorem chart_point (hD : D.Admissible k δb δm) (a : D.A) {z : PlaneCoord}
    (hz : z ∈ D.puncturedTarget a) :
    ∃ ρ : ℝ, 0 < ρ ∧ ball z ρ ⊆ D.puncturedTarget a ∧
      Loc D k δb δm (fun s => s.1 a) (ball z ρ) := by
  obtain ⟨b, hxb, hcore⟩ := D.S.core_cover ((D.S.chart a).symm z)
  have hzab : z ∈ D.S.overlap a b := mem_overlap.2 ⟨hz.1, hxb⟩
  obtain ⟨w, hw⟩ : ∃ w, w = D.S.change a b z := ⟨_, rfl⟩
  have hw' : w = D.S.chart b ((D.S.chart a).symm z) := hw
  have hwback : (D.S.chart b).symm w = (D.S.chart a).symm z := by
    rw [hw']
    exact (D.S.chart b).left_inv hxb
  have hwc : w ∈ D.puncturedCore b := ⟨by rw [hw']; exact hcore, by rw [hwback]; exact hz.2⟩
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 (isOpen_puncturedCore hD b) w hwc
  have hR2 : closedBall w (R / 2) ⊆ D.puncturedCore b :=
    (closedBall_subset_ball (by linarith)).trans hball
  have hloc := core_interior hD b (by positivity : (0 : ℝ) < R / 2) hR2
  obtain ⟨V', hV'⟩ : ∃ V', V' = ball w (R / 2 / 3) := ⟨_, rfl⟩
  rw [← hV'] at hloc
  have hV'o : IsOpen V' := by rw [hV']; exact isOpen_ball
  have hφc : ContinuousOn (D.S.change a b) (D.S.overlap a b) :=
    (hD.smoothAtlas 0 a b).continuousOn
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : Set PlaneCoord,
      Ω = (D.S.overlap a b ∩ D.S.change a b ⁻¹' V') ∩ D.puncturedTarget a := ⟨_, rfl⟩
  have hΩo : IsOpen Ω := by
    rw [hΩ]
    exact (hφc.isOpen_inter_preimage (hD.openOverlaps a b) hV'o).inter (isOpen_punctured hD a)
  have hzΩ : z ∈ Ω := by
    rw [hΩ]
    refine ⟨⟨hzab, ?_⟩, hz⟩
    rw [mem_preimage, ← hw, hV']
    exact mem_ball_self (by positivity)
  have hΩ' : ∀ y ∈ Ω, y ∈ D.S.overlap a b ∧ D.S.change a b y ∈ V' ∧ y ∈ D.puncturedTarget a := by
    intro y hy
    rw [hΩ] at hy
    exact ⟨hy.1.1, hy.1.2, hy.2⟩
  have hΩab : Ω ⊆ D.S.overlap a b := fun y hy => (hΩ' y hy).1
  obtain ⟨ρ, hρ, hρΩ⟩ := Metric.isOpen_iff.1 hΩo z hzΩ
  have hcl : closure (ball z (ρ / 2)) = closedBall z (ρ / 2) := closure_ball z (by positivity)
  have hUΩ : IsChartRelCompact (ball z (ρ / 2)) Ω := by
    refine ⟨?_, ?_⟩ <;> rw [hcl]
    · exact isCompact_closedBall _ _
    · exact (closedBall_subset_ball (by linarith)).trans hρΩ
  have hUsub : ball z (ρ / 2) ⊆ Ω := subset_closure.trans hUΩ.2
  refine ⟨ρ / 2, by positivity, fun y hy => (hΩ' y (hUsub hy)).2.2, ?_⟩
  refine hloc.transport hΩo hV'o isOpen_ball hUΩ
    (Φ := D.S.change a b) (M := fun y => D.src.trans b a ((D.S.chart a).symm y))
    (fun r => (hD.smoothAtlas r a b).mono hΩab) (fun y hy => (hΩ' y hy).2.1)
    (chart_inverse D.S hD.openOverlaps hD.smoothAtlas a b hΩo hΩab)
    (smooth_transition hD b a hΩab) fun s hs => ?_
  have hsub : ball z (ρ / 2) ⊆ D.puncturedOverlap a b := fun y hy =>
    ⟨hΩab (hUsub hy), (hΩ' y (hUsub hy)).2.2.2⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hs.1.1 a b),
    ae_restrict_mem measurableSet_ball] with y hy hyU
  have hya : (D.S.chart a).symm y ∈ (D.S.chart a).source :=
    (D.S.chart a).map_target (mem_overlap.1 (hΩab (hUsub hyU))).1
  have hyb : (D.S.chart a).symm y ∈ (D.S.chart b).source := (mem_overlap.1 (hΩab (hUsub hyU))).2
  have hy' : s.1 b (D.S.change a b y) =
      D.src.trans a b ((D.S.chart a).symm y) *ᵥ s.1 a y := hy
  show s.1 a y = D.src.trans b a ((D.S.chart a).symm y) *ᵥ s.1 b (D.S.change a b y)
  rw [hy', Matrix.mulVec_mulVec, D.src.trans_comp a b a _ hya hyb hya,
    D.src.trans_self a _ hya, Matrix.one_mulVec]

/-! ### The collars -/

structure Collar (D : CylindricalEllipticData ι) (e : D.E) (w ε : ℝ) : Prop where
  w_pos : 0 < w
  ε_pos : 0 < ε
  collar_eq : (D.endData e).collar = (D.endData e).region.collarStrip w
  mem : ∀ y ∈ (D.endData e).region.extCollarStrip w ε,
    (D.endData e).change y ∈ (D.S.chart (D.endData e).chartIdx).target
  smooth : ∀ m : ℕ, ContDiffOn ℝ m (D.endData e).change
    ((D.endData e).region.extCollarStrip w ε)
  bij : ∀ y ∈ (D.endData e).region.extCollarStrip w ε,
    Function.Bijective (fderiv ℝ (D.endData e).change y)
  frame : ∀ m : ℕ, ContDiffOn ℝ m (fun y => fun i j => (D.endData e).srcFrame y i j)
    ((D.endData e).region.extCollarStrip w ε)
  unit : ∀ y ∈ (D.endData e).region.extCollarStrip w ε, IsUnit ((D.endData e).srcFrame y)
  excised : ∀ y ∈ (D.endData e).region.extCollarStrip w ε,
    (D.endData e).change y ∈ (D.endData e).excised ↔ w ≤ (D.endData e).region.distance y
  front : frontier (D.endData e).excised ⊆
    (D.endData e).change '' (D.endData e).region.levelSet w

theorem exists_collar (hD : D.Admissible k δb δm) (e : D.E) : ∃ w ε : ℝ, Collar D e w ε := by
  obtain ⟨w, ε, hw, hε, -, hrest⟩ := (hD.ends e).collar_gluing
  obtain ⟨h1, h2, h3, h4, -, h6, -, h8, -, -, -, h12, h13⟩ := hrest
  exact ⟨w, ε, ⟨hw, hε, h1, h2, h3, h4, h6, h8, h12, h13⟩⟩

theorem distance_eq (e : D.E) (y : PlaneCoord) :
    (D.endData e).region.distance y =
      sg (D.endData e).direction * (y 1 - (D.endData e).start) :=
  end_distance (D.endData e).direction (D.endData e).start y

theorem distance_lip (e : D.E) (y z : PlaneCoord) :
    |(D.endData e).region.distance y - (D.endData e).region.distance z| ≤ dist y z := by
  rw [distance_eq, distance_eq, ← mul_sub, abs_mul, abs_sg, one_mul,
    show y 1 - (D.endData e).start - (z 1 - (D.endData e).start) = (y - z) 1 by
      simp, dist_eq_norm]
  exact abs_coord_le (y - z) 1

theorem mem_strip_iff (e : D.E) (y : PlaneCoord) :
    y ∈ (D.endData e).region.strip ↔ 0 < (D.endData e).region.distance y := by
  have h : (D.endData e).region.strip =
      {y | 0 < sg (D.endData e).direction * (y 1 - (D.endData e).start)} :=
    end_strip (D.endData e).direction (D.endData e).start
  rw [h, distance_eq]
  rfl

set_option maxHeartbeats 1000000 in
/-- The image of the start edge of an end lies in the punctured chart target. -/
theorem start_punctured (hD : D.Admissible k δb δm) (e : D.E) {w ε : ℝ} (hc : Collar D e w ε)
    {y₀ : PlaneCoord} (hy₀ : (D.endData e).region.distance y₀ = 0) :
    (D.endData e).change y₀ ∈ D.puncturedTarget (D.endData e).chartIdx := by
  have hext : y₀ ∈ (D.endData e).region.extCollarStrip w ε := by
    constructor <;> rw [hy₀] <;> linarith [hc.w_pos, hc.ε_pos]
  set a := (D.endData e).chartIdx with ha
  have hz₀ := hc.mem y₀ hext
  refine ⟨hz₀, fun h => ?_⟩
  obtain ⟨e', v, hv, hvz⟩ := mem_iUnion.1 h
  by_cases hee : e' = e
  · subst hee
    have hvt := (D.endData e').excised_sub hv
    have e1 : v = (D.endData e').change y₀ := by
      have h' := congrArg (D.S.chart a) hvz
      rwa [(D.S.chart _).right_inv hvt, (D.S.chart _).right_inv hz₀] at h'
    have h2 := (hc.excised y₀ hext).1 (by rw [← e1]; exact hv)
    rw [hy₀] at h2
    exact absurd h2 (not_le.2 hc.w_pos)
  · obtain ⟨w', ε', hc'⟩ := exists_collar hD e'
    set a' := (D.endData e').chartIdx with ha'
    have hvt := (D.endData e').excised_sub hv
    -- the filled disc of the other end is a neighbourhood of `v`
    have hnb : (D.endData e').filledDisc ∈ 𝓝 v := by
      by_cases hint : v ∈ interior (D.endData e').excised
      · exact mem_of_superset (isOpen_interior.mem_nhds hint)
          (interior_subset.trans subset_union_left)
      have hfr : v ∈ frontier (D.endData e').excised := ⟨subset_closure hv, hint⟩
      obtain ⟨y₁, hy₁, hy₁v⟩ := hc'.front hfr
      have hy₁d : (D.endData e').region.distance y₁ = w' := hy₁
      have hy₁ext : y₁ ∈ (D.endData e').region.extCollarStrip w' ε' := by
        constructor <;> rw [hy₁d] <;> linarith [hc'.w_pos, hc'.ε_pos]
      obtain ⟨W, W', σ, hW, hW', hy₁W, hWU, hσ, hmap, hmap', hl, hr⟩ :=
        local_inverse ((D.endData e').region.isOpen_extCollarStrip w' ε') hc'.smooth hc'.bij
          hy₁ext
      have hvW' : v ∈ W' := by rw [← hy₁v]; exact hmap hy₁W
      have hσv : σ v = y₁ := by rw [← hy₁v]; exact hl y₁ hy₁W
      have hO : IsOpen (W' ∩ σ ⁻¹' ball y₁ w') :=
        (hσ 0).continuousOn.isOpen_inter_preimage hW' isOpen_ball
      refine mem_of_superset (hO.mem_nhds ⟨hvW', ?_⟩) fun x hx => ?_
      · show σ v ∈ ball y₁ w'
        rw [hσv]
        exact mem_ball_self hc'.w_pos
      have hyW : σ x ∈ W := hmap' hx.1
      have hyx : (D.endData e').change (σ x) = x := hr x hx.1
      have hd : 0 < (D.endData e').region.distance (σ x) := by
        have h1 := distance_lip (D := D) e' (σ x) y₁
        have h2 : dist (σ x) y₁ < w' := hx.2
        rw [hy₁d] at h1
        linarith [(abs_le.1 h1).1]
      by_cases hle : w' ≤ (D.endData e').region.distance (σ x)
      · refine Or.inl ?_
        have h := (hc'.excised _ (hWU hyW)).2 hle
        rwa [hyx] at h
      · refine Or.inr ⟨σ x, ?_, hyx⟩
        rw [hc'.collar_eq]
        exact ⟨hd, not_le.1 hle⟩
    -- transport this neighbourhood to the chart of `e`
    have hvsrc : (D.S.chart a').symm v ∈ (D.S.chart a).source := by
      rw [hvz]
      exact (D.S.chart a).map_target hz₀
    have hov : (D.endData e).change y₀ ∈ D.S.overlap a a' := by
      refine mem_overlap.2 ⟨hz₀, ?_⟩
      rw [← hvz]
      exact (D.S.chart a').map_target hvt
    have hch : D.S.change a a' ((D.endData e).change y₀) = v := by
      show D.S.chart a' ((D.S.chart a).symm ((D.endData e).change y₀)) = v
      rw [← hvz, (D.S.chart a').right_inv hvt]
    have hφ : ContinuousAt (D.S.change a a') ((D.endData e).change y₀) :=
      (hD.smoothAtlas 0 a a').continuousOn.continuousAt ((hD.openOverlaps a a').mem_nhds hov)
    have hcomp : ContinuousAt (fun y => D.S.change a a' ((D.endData e).change y)) y₀ :=
      hφ.comp ((hc.smooth 0).continuousOn.continuousAt
        (((D.endData e).region.isOpen_extCollarStrip w ε).mem_nhds hext))
    have hev : ∀ᶠ y in 𝓝 y₀, D.S.change a a' ((D.endData e).change y) ∈
        (D.endData e').filledDisc ∧ (D.endData e).change y ∈ D.S.overlap a a' ∧
          (D.endData e).region.distance y < w := by
      have h1 := hcomp.preimage_mem_nhds (by rw [hch]; exact hnb)
      have h2 : ∀ᶠ y in 𝓝 y₀, (D.endData e).change y ∈ D.S.overlap a a' :=
        ((hc.smooth 0).continuousOn.continuousAt
          (((D.endData e).region.isOpen_extCollarStrip w ε).mem_nhds hext)).preimage_mem_nhds
          ((hD.openOverlaps a a').mem_nhds hov)
      have h3 : ∀ᶠ y in 𝓝 y₀, (D.endData e).region.distance y < w :=
        (D.endData e).region.continuous_distance.continuousAt.preimage_mem_nhds
          (Iio_mem_nhds (by rw [hy₀]; exact hc.w_pos))
      filter_upwards [h1, h2, h3] with y a1 a2 a3
      exact ⟨a1, a2, a3⟩
    obtain ⟨t, ht, htball⟩ := Metric.eventually_nhds_iff.1 hev
    -- a point of the collar of `e` near `y₀`
    set y := y₀ + ((t / 2) * sg (D.endData e).direction) • planeDir 1 with hy
    have hyd : (D.endData e).region.distance y = t / 2 := by
      have h1 : y 1 = y₀ 1 + (t / 2) * sg (D.endData e).direction := by
        simp [hy, planeDir, EuclideanSpace.single_apply]
      have h2 : sg (D.endData e).direction * sg (D.endData e).direction = 1 := by
        rcases sg_cases (D.endData e).direction with h | h <;> rw [h] <;> ring
      rw [distance_eq] at hy₀ ⊢
      rw [h1]
      linear_combination hy₀ + (t / 2) * h2
    have hyt : dist y y₀ < t := by
      rw [hy, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_mul, abs_sg, mul_one,
        abs_of_pos (by positivity)]
      calc t / 2 * ‖planeDir 1‖ ≤ t / 2 * 1 :=
            mul_le_mul_of_nonneg_left (norm_planeDir 1) (by positivity)
        _ < t := by linarith
    obtain ⟨a1, a2, a3⟩ := htball hyt
    have hycol : y ∈ (D.endData e).collar := by
      rw [hc.collar_eq]
      exact ⟨by rw [hyd]; positivity, a3⟩
    have h1 : (D.S.chart a).symm ((D.endData e).change y) ∈ (D.endData e).filledDiscSurf :=
      ⟨_, Or.inr ⟨y, hycol, rfl⟩, rfl⟩
    have h2 : (D.S.chart a).symm ((D.endData e).change y) ∈ (D.endData e').filledDiscSurf := by
      refine ⟨_, a1, ?_⟩
      exact (D.S.chart a').left_inv (mem_overlap.1 a2).2
    exact Set.disjoint_left.1 (hD.ends_disjoint (Ne.symm hee)) h1 h2

theorem restrict_inverse {W W' Ω : Set PlaneCoord} {f σ : PlaneCoord → PlaneCoord}
    (hW' : IsOpen W') (hσ : ∀ r : ℕ, ContDiffOn ℝ r σ W') (hmap : MapsTo f W W')
    (hl : ∀ y ∈ W, σ (f y) = y) (hr : ∀ z ∈ W', f (σ z) = z) (hΩ : IsOpen Ω) (hΩW : Ω ⊆ W) :
    HasSmoothChartInverse Ω f := by
  have himg : f '' Ω = W' ∩ σ ⁻¹' Ω := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨hmap (hΩW hy), ?_⟩
      show σ (f y) ∈ Ω
      rw [hl y (hΩW hy)]
      exact hy
    · rintro ⟨hx, h⟩
      exact ⟨σ x, h, hr x hx⟩
  refine ⟨?_, σ, fun m => ?_, fun y hy => hl y (hΩW hy)⟩
  · rw [himg]
    exact (hσ 0).continuousOn.isOpen_inter_preimage hW' hΩ
  · rw [himg]
    exact (hσ m).mono inter_subset_left

theorem inv_frame_smooth {e : D.E} {w ε : ℝ} (hc : Collar D e w ε) {Ω : Set PlaneCoord}
    (hΩ : Ω ⊆ (D.endData e).region.extCollarStrip w ε) (m : ℕ) :
    ContDiffOn ℝ m (fun y i j => ((D.endData e).srcFrame y)⁻¹ i j) Ω := by
  refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
  refine contDiffOn_inv (m := (D.endData e).srcFrame) (fun i j => ?_) (fun y hy => ?_) i j
  · exact (contDiffOn_pi.1 (contDiffOn_pi.1 (hc.frame m) i) j).mono hΩ
  · exact ((Matrix.isUnit_iff_isUnit_det _).1 (hc.unit y (hΩ hy))).ne_zero

theorem collar_identity {e : D.E} {s : SrcTuple D} (hs : s ∈ srcSections D k δb δm)
    {U : Set PlaneCoord} (hUcol : U ⊆ (D.endData e).collar) (hUm : MeasurableSet U)
    (hun : ∀ y ∈ U, IsUnit ((D.endData e).srcFrame y)) :
    ∀ᵐ y ∂volume.restrict U, srcEndExpr D δb δm s e y =
      ((D.endData e).srcFrame y)⁻¹ *ᵥ
        s.1 (D.endData e).chartIdx ((D.endData e).change y) := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hUcol (hs.2.2.2 e),
    ae_restrict_mem hUm] with y hy hyU
  have h := (Matrix.isUnit_iff_isUnit_det _).1 (hun y hyU)
  rw [hy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h, Matrix.one_mulVec]

/-- The estimate at the start edge of an end, from the core side. -/
theorem collar_start (hD : D.Admissible k δb δm) (e : D.E) {y₀ : PlaneCoord}
    (hy₀ : (D.endData e).region.distance y₀ = 0) :
    ∃ r : ℝ, 0 < r ∧ Loc D k δb δm (fun s => srcEndExpr D δb δm s e)
      (ball y₀ r ∩ (D.endData e).region.strip) := by
  obtain ⟨w, ε, hc⟩ := exists_collar hD e
  have hext : y₀ ∈ (D.endData e).region.extCollarStrip w ε := by
    constructor <;> rw [hy₀] <;> linarith [hc.w_pos, hc.ε_pos]
  obtain ⟨ρ, hρ, -, hloc⟩ :=
    chart_point hD (D.endData e).chartIdx (start_punctured hD e hc hy₀)
  obtain ⟨W, W', σ, hW, hW', hy₀W, hWU, hσ, hmap, -, hl, hr⟩ :=
    local_inverse ((D.endData e).region.isOpen_extCollarStrip w ε) hc.smooth hc.bij hext
  have hcW : ∀ m : ℕ, ContDiffOn ℝ m (D.endData e).change W := fun m => (hc.smooth m).mono hWU
  obtain ⟨Ω, hΩ⟩ : ∃ Ω : Set PlaneCoord,
      Ω = W ∩ (D.endData e).change ⁻¹' ball ((D.endData e).change y₀) ρ := ⟨_, rfl⟩
  have hΩo : IsOpen Ω := by
    rw [hΩ]
    exact (hcW 0).continuousOn.isOpen_inter_preimage hW isOpen_ball
  have hy₀Ω : y₀ ∈ Ω := by
    rw [hΩ]
    refine ⟨hy₀W, ?_⟩
    rw [mem_preimage]
    exact mem_ball_self hρ
  have hΩW : Ω ⊆ W := by
    rw [hΩ]
    exact inter_subset_left
  have hΩm : MapsTo (D.endData e).change Ω (ball ((D.endData e).change y₀) ρ) := by
    intro y hy
    rw [hΩ] at hy
    exact hy.2
  have hinv : HasSmoothChartInverse Ω (D.endData e).change :=
    restrict_inverse hW' hσ hmap hl hr hΩo hΩW
  obtain ⟨t, ht, htΩ⟩ := Metric.isOpen_iff.1 hΩo y₀ hy₀Ω
  obtain ⟨r, hr0, hrt, hrw⟩ : ∃ r : ℝ, 0 < r ∧ closedBall y₀ r ⊆ Ω ∧ r ≤ w := by
    refine ⟨min (t / 2) w, lt_min (by positivity) hc.w_pos, ?_, min_le_right _ _⟩
    exact (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (by linarith))).trans htΩ
  have hUo : IsOpen (ball y₀ r ∩ (D.endData e).region.strip) :=
    isOpen_ball.inter (D.endData e).region.isOpen_strip
  have hclU : closure (ball y₀ r ∩ (D.endData e).region.strip) ⊆ closedBall y₀ r :=
    (closure_mono inter_subset_left).trans closure_ball_subset_closedBall
  have hUΩ : IsChartRelCompact (ball y₀ r ∩ (D.endData e).region.strip) Ω :=
    ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hclU, hclU.trans hrt⟩
  have hUcol : ball y₀ r ∩ (D.endData e).region.strip ⊆ (D.endData e).collar := by
    intro y hy
    rw [hc.collar_eq]
    refine ⟨(mem_strip_iff e y).1 hy.2, ?_⟩
    have h1 := distance_lip (D := D) e y y₀
    rw [hy₀, sub_zero] at h1
    exact lt_of_le_of_lt ((le_abs_self _).trans h1) (lt_of_lt_of_le hy.1 hrw)
  have hΩext : Ω ⊆ (D.endData e).region.extCollarStrip w ε := hΩW.trans hWU
  refine ⟨r, hr0, hloc.transport hΩo isOpen_ball hUo hUΩ
    (Φ := (D.endData e).change) (M := fun y => ((D.endData e).srcFrame y)⁻¹)
    (fun m => (hcW m).mono hΩW) hΩm hinv (inv_frame_smooth hc hΩext) fun s hs => ?_⟩
  exact collar_identity hs hUcol hUo.measurableSet
    fun y hy => hc.unit y (hΩext (hUΩ.2 (subset_closure hy)))

/-! ### The excised edge of a core -/

set_option maxHeartbeats 1000000 in
theorem excised_point (hD : D.Admissible k δb δm) (a : D.A) {z : PlaneCoord}
    (hz : z ∈ closure (D.puncturedCore a))
    (hex : (D.S.chart a).symm z ∈ D.excisedSurf) :
    ∃ ρ : ℝ, 0 < ρ ∧ Loc D k δb δm (fun s => s.1 a) (ball z ρ ∩ D.puncturedTarget a) := by
  have hzt : z ∈ (D.S.chart a).target := by
    refine (D.S.relCompact_core a).2 (closure_mono ?_ hz)
    exact fun y hy => hy.1
  obtain ⟨e, v, hv, hvz⟩ := mem_iUnion.1 hex
  obtain ⟨w, ε, hc⟩ := exists_collar hD e
  set b := (D.endData e).chartIdx with hb
  have hvt := (D.endData e).excised_sub hv
  have hzab : z ∈ D.S.overlap a b := by
    refine mem_overlap.2 ⟨hzt, ?_⟩
    rw [← hvz]
    exact (D.S.chart b).map_target hvt
  have hch : D.S.change a b z = v := by
    show D.S.chart b ((D.S.chart a).symm z) = v
    rw [← hvz, (D.S.chart b).right_inv hvt]
  have hφc : ContinuousOn (D.S.change a b) (D.S.overlap a b) :=
    (hD.smoothAtlas 0 a b).continuousOn
  have hexc : ∀ x ∈ D.S.overlap a b, D.S.change a b x ∈ (D.endData e).excised →
      x ∉ D.puncturedTarget a := by
    intro x hx h hp
    refine hp.2 (mem_iUnion.2 ⟨e, _, h, ?_⟩)
    exact (D.S.chart b).left_inv (mem_overlap.1 hx).2
  have hint : v ∉ interior (D.endData e).excised := by
    intro h
    have hO : IsOpen (D.S.overlap a b ∩
        D.S.change a b ⁻¹' interior (D.endData e).excised) :=
      hφc.isOpen_inter_preimage (hD.openOverlaps a b) isOpen_interior
    have hzO : z ∈ D.S.overlap a b ∩ D.S.change a b ⁻¹' interior (D.endData e).excised :=
      ⟨hzab, by rw [mem_preimage, hch]; exact h⟩
    obtain ⟨x, hxO, hxc⟩ := mem_closure_iff.1 hz _ hO hzO
    refine hexc x hxO.1 (interior_subset hxO.2) ⟨?_, hxc.2⟩
    exact (D.S.relCompact_core a).2 (subset_closure hxc.1)
  have hfr : v ∈ frontier (D.endData e).excised := ⟨subset_closure hv, hint⟩
  obtain ⟨y₀, hy₀, hy₀v⟩ := hc.front hfr
  have hy₀d : (D.endData e).region.distance y₀ = w := hy₀
  have hext : y₀ ∈ (D.endData e).region.extCollarStrip w ε := by
    constructor <;> rw [hy₀d] <;> linarith [hc.w_pos, hc.ε_pos]
  set R := w / 2 with hRdef
  have hR : 0 < R := by have := hc.w_pos; positivity
  have hRS : closedBall y₀ R ⊆ (D.endData e).region.strip := by
    intro y hy
    rw [mem_strip_iff]
    have h1 := distance_lip (D := D) e y y₀
    rw [hy₀d] at h1
    have h2 : dist y y₀ ≤ R := hy
    linarith [(abs_le.1 h1).1, hc.w_pos]
  have hloc := end_interior hD e hR hRS
  set V' := ball y₀ (R / 3) with hV'
  obtain ⟨W, W', σ, hW, hW', hy₀W, hWU, hσ, hmap, hmap', hl, hr⟩ :=
    local_inverse ((D.endData e).region.isOpen_extCollarStrip w ε) hc.smooth hc.bij hext
  have hvW' : v ∈ W' := by rw [← hy₀v]; exact hmap hy₀W
  have hσv : σ v = y₀ := by rw [← hy₀v]; exact hl y₀ hy₀W
  set O : Set PlaneCoord := W' ∩ σ ⁻¹' V' with hO
  have hOo : IsOpen O := (hσ 0).continuousOn.isOpen_inter_preimage hW' isOpen_ball
  set Ω : Set PlaneCoord := D.S.overlap a b ∩ D.S.change a b ⁻¹' O with hΩ
  have hΩo : IsOpen Ω := hφc.isOpen_inter_preimage (hD.openOverlaps a b) hOo
  have hΩab : Ω ⊆ D.S.overlap a b := inter_subset_left
  have hzΩ : z ∈ Ω := by
    refine ⟨hzab, ?_⟩
    rw [mem_preimage, hch]
    refine ⟨hvW', ?_⟩
    show σ v ∈ V'
    rw [hσv]
    exact mem_ball_self (by positivity)
  have hσinv : HasSmoothChartInverse W' σ := by
    have himg : σ '' W' = W := by
      refine Subset.antisymm hmap'.image_subset fun y hy => ?_
      exact ⟨_, hmap hy, hl y hy⟩
    refine ⟨by rw [himg]; exact hW, (D.endData e).change, fun m => ?_, fun x hx => hr x hx⟩
    rw [himg]
    exact (hc.smooth m).mono hWU
  have hinv : HasSmoothChartInverse Ω (σ ∘ D.S.change a b) :=
    comp_hasInverse (chart_inverse D.S hD.openOverlaps hD.smoothAtlas a b hΩo hΩab) hσinv
      fun x hx => hx.2.1
  have hΦ : ∀ m : ℕ, ContDiffOn ℝ m (σ ∘ D.S.change a b) Ω := fun m =>
    (hσ m).comp ((hD.smoothAtlas m a b).mono hΩab) fun x hx => hx.2.1
  have hΦm : MapsTo (σ ∘ D.S.change a b) Ω V' := fun x hx => hx.2.2
  have hΦext : MapsTo (σ ∘ D.S.change a b) Ω ((D.endData e).region.extCollarStrip w ε) :=
    fun x hx => hWU (hmap' hx.2.1)
  set M : PlaneCoord → Matrix ι ι ℝ := fun x =>
    D.src.trans b a ((D.S.chart a).symm x) * (D.endData e).srcFrame (σ (D.S.change a b x))
    with hMdef
  have hM : ∀ m : ℕ, ContDiffOn ℝ m (fun x i j => M x i j) Ω := by
    intro m
    have h1 := smooth_transition hD b a hΩab m
    have h2 : ContDiffOn ℝ m
        (fun x i j => (D.endData e).srcFrame (σ (D.S.change a b x)) i j) Ω :=
      (hc.frame m).comp (hΦ m) hΦext
    refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
    simp only [hMdef, Matrix.mul_apply]
    refine ContDiffOn.sum fun l _ => ?_
    exact (contDiffOn_pi.1 (contDiffOn_pi.1 h1 i) l).mul
      (contDiffOn_pi.1 (contDiffOn_pi.1 h2 l) j)
  obtain ⟨t, ht, htΩ⟩ := Metric.isOpen_iff.1 hΩo z hzΩ
  set U : Set PlaneCoord := ball z (t / 2) ∩ D.puncturedTarget a with hU
  have hUo : IsOpen U := isOpen_ball.inter (isOpen_punctured hD a)
  have hclU : closure U ⊆ closedBall z (t / 2) :=
    (closure_mono inter_subset_left).trans closure_ball_subset_closedBall
  have hUΩ : IsChartRelCompact U Ω :=
    ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure hclU,
      hclU.trans ((closedBall_subset_ball (by linarith)).trans htΩ)⟩
  have hUsub : U ⊆ Ω := subset_closure.trans hUΩ.2
  refine ⟨t / 2, by positivity, hloc.transport hΩo isOpen_ball hUo hUΩ
    (Φ := σ ∘ D.S.change a b) (M := M) hΦ hΦm hinv hM fun s hs => ?_⟩
  -- the collar identity, carried to the chart `a`
  have hcol : ∀ᵐ x ∂volume.restrict U,
      s.1 b (D.S.change a b x) = (D.endData e).srcFrame (σ (D.S.change a b x)) *ᵥ
        srcEndExpr D δb δm s e (σ (D.S.change a b x)) := by
    set N : Set PlaneCoord := {y | y ∈ (D.endData e).collar ∧
      ¬s.1 b ((D.endData e).change y) =
        (D.endData e).srcFrame y *ᵥ srcEndExpr D δb δm s e y} with hN
    have hN0 : volume N = 0 := by
      have h1 := (ae_restrict_iff' (D.endData e).isOpen_collar.measurableSet).1 (hs.2.2.2 e)
      refine measure_mono_null (fun y hy => ?_) (ae_iff.1 h1)
      exact fun h => hy.2 (h hy.1)
    set Ω₂ : Set PlaneCoord := (D.endData e).collar ∩
      (D.endData e).change ⁻¹' D.S.overlap b a with hΩ₂
    set F : PlaneCoord → PlaneCoord := fun y => D.S.change b a ((D.endData e).change y) with hF
    have hcolext : (D.endData e).collar ⊆ (D.endData e).region.extCollarStrip w ε := by
      rw [hc.collar_eq]
      exact CylinderRegion.collarStrip_subset_extCollarStrip _ hc.ε_pos
    have hFd : DifferentiableOn ℝ F (N ∩ Ω₂) := by
      have h1 : DifferentiableOn ℝ (D.S.change b a) (D.S.overlap b a) :=
        (hD.smoothAtlas 1 b a).differentiableOn (by norm_num)
      have h2 : DifferentiableOn ℝ (D.endData e).change Ω₂ :=
        ((hc.smooth 1).differentiableOn (by norm_num)).mono (inter_subset_left.trans hcolext)
      exact (h1.comp h2 fun y hy => hy.2).mono inter_subset_right
    have hFN : volume (F '' (N ∩ Ω₂)) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hFd
        (measure_mono_null inter_subset_left hN0)
    rw [ae_restrict_iff' hUo.measurableSet, ae_iff]
    refine measure_mono_null (fun x hx => ?_) hFN
    rw [Set.mem_setOf_eq, Classical.not_imp] at hx
    obtain ⟨hxU, hx⟩ := hx
    have hxΩ := hUsub hxU
    set y := σ (D.S.change a b x) with hy
    have hcy : (D.endData e).change y = D.S.change a b x := hr _ hxΩ.2.1
    have hyW : y ∈ W := hmap' hxΩ.2.1
    have hycol : y ∈ (D.endData e).collar := by
      rw [hc.collar_eq]
      constructor
      · have h1 := distance_lip (D := D) e y y₀
        rw [hy₀d] at h1
        have h2 : dist y y₀ < R / 3 := hxΩ.2.2
        linarith [(abs_le.1 h1).1, hc.w_pos]
      · refine not_le.1 fun hle => ?_
        have h1 := (hc.excised y (hWU hyW)).2 hle
        rw [hcy] at h1
        exact hexc x hxΩ.1 h1 hxU.2
    have hov := (change_mem D.S a b hxΩ.1)
    have hFy : F y = x := by
      show D.S.change b a ((D.endData e).change y) = x
      rw [hcy]
      exact hov.2
    refine ⟨y, ⟨⟨hycol, fun h => hx ?_⟩, hycol, ?_⟩, hFy⟩
    · rwa [hcy] at h
    · rw [mem_preimage, hcy]
      exact hov.1
  have hsub : U ⊆ D.puncturedOverlap a b := fun x hx => ⟨hΩab (hUsub hx), hx.2.2⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub (hs.1.1 a b), hcol,
    ae_restrict_mem hUo.measurableSet] with x hx hxc hxU
  have hxa : (D.S.chart a).symm x ∈ (D.S.chart a).source :=
    (D.S.chart a).map_target hxU.2.1
  have hxb : (D.S.chart a).symm x ∈ (D.S.chart b).source := (mem_overlap.1 (hΩab (hUsub hxU))).2
  have hx' : s.1 b (D.S.change a b x) =
      D.src.trans a b ((D.S.chart a).symm x) *ᵥ s.1 a x := hx
  show s.1 a x = M x *ᵥ srcEndExpr D δb δm s e (σ (D.S.change a b x))
  rw [hMdef]
  simp only
  rw [← Matrix.mulVec_mulVec, ← hxc, hx', Matrix.mulVec_mulVec,
    D.src.trans_comp a b a _ hxa hxb hxa, D.src.trans_self a _ hxa, Matrix.one_mulVec]

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.KernelRange
end

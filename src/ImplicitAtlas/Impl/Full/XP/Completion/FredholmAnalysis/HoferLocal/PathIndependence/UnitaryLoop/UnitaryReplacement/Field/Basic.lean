import ImplicitAtlas.Specs.Full.XP.HoferLocalUnitaryBuild

/-!
# Piecewise Unitary Fibre Transport Field Construction (`XT3_FA2_HOFER_LOCAL_FH93_LOOP_UNITARY_FIELD`)

Proves `ImplicitAtlas.Full.EL.FloerPiecewiseUnitaryTransportExists`: given a smooth end-fixed
constant-`(H, J)` loop of cylinder maps `u` and a local smooth unitary parallel transport
`U : FloerLocalUnitaryTransport m.stage.path`, subdivides `[0, 1]` uniformly using compactness
of `[0, 1] × [0, 1] × [-endCut, endCut]` and composes `U.map` piecewise to build a global
smooth, `1`-periodic, end-identity unitary fibre transport field
`FloerPiecewiseUnitaryTransport m endCut u`.
-/

open scoped Manifold ContDiff Topology
open Filter Topology

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Field

open ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.EL

section Helpers

/-- Convert a unit continuous linear map `A : E →L[ℝ] E` into a continuous linear equivalence
whose underlying continuous linear map is `A`. -/
private def unitToCLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (hA : IsUnit A) : E ≃L[ℝ] E :=
  let u := hA.unit
  { toLinearMap := (u : E →L[ℝ] E).toLinearMap
    invFun := ((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)
    left_inv := fun v => by
      have h : ((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E).comp (u : E →L[ℝ] E) =
          ContinuousLinearMap.id ℝ E := by
        change (((u⁻¹ * u : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)) = 1
        simp
      exact congrArg (fun f : E →L[ℝ] E => f v) h
    right_inv := fun v => by
      have h : (u : E →L[ℝ] E).comp ((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) =
          ContinuousLinearMap.id ℝ E := by
        change (((u * u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E)) = 1
        simp
      exact congrArg (fun f : E →L[ℝ] E => f v) h
    continuous_toFun := (u : E →L[ℝ] E).continuous
    continuous_invFun := ((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E).continuous }

private lemma unitToCLE_coe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (hA : IsUnit A) :
    ((unitToCLE A hA : E ≃L[ℝ] E) : E →L[ℝ] E) = A := by
  ext v
  change ((hA.unit : E →L[ℝ] E) v) = A v
  rw [hA.unit_spec]

private lemma unitToCLE_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (hA : IsUnit A) (v : E) :
    unitToCLE A hA v = A v := by
  have h := congrArg (fun f : E →L[ℝ] E => f v) (unitToCLE_coe A hA)
  exact h

private lemma unitToCLE_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hA : IsUnit (ContinuousLinearMap.id ℝ E)) :
    unitToCLE (ContinuousLinearMap.id ℝ E) hA = ContinuousLinearEquiv.refl ℝ E := by
  ext v
  simp [unitToCLE_apply]

/-- Plane coordinates `(t, r)` embedded in `PlaneCoord = EuclideanSpace ℝ (Fin 2)`. -/
private def mkPlane (p : ℝ × ℝ) : PlaneCoord :=
  p.1 • planeDir 0 + p.2 • planeDir 1

private lemma continuous_mkPlane : Continuous mkPlane :=
  (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

private lemma mkPlane_apply_zero (p : ℝ × ℝ) : mkPlane p 0 = p.1 := by
  simp [mkPlane, planeDir, EuclideanSpace.single_apply]

private lemma mkPlane_apply_one (p : ℝ × ℝ) : mkPlane p 1 = p.2 := by
  simp [mkPlane, planeDir, EuclideanSpace.single_apply]

private lemma planeDir_zero_apply_zero : planeDir 0 0 = 1 := by
  simp [planeDir, EuclideanSpace.single_apply]

private lemma planeDir_zero_apply_one : planeDir 0 1 = 0 := by
  simp [planeDir, EuclideanSpace.single_apply]

/-- `floerPoint` is `1`-periodic in the first plane coordinate `y 0`. -/
private lemma floerPoint_add_planeDir_zero {T : FloerTarget} {p q : FloerEnd T}
    (u : FloerCylinderMap T p q) (y : PlaneCoord) :
    floerPoint u (y + planeDir 0) = floerPoint u y := by
  unfold floerPoint
  have h0 : ((y + planeDir 0) 0 : FloerTime) = (y 0 : FloerTime) := by
    change (((y 0 + planeDir 0 0 : ℝ) : AddCircle (1 : ℝ))) = ((y 0 : ℝ) : AddCircle (1 : ℝ))
    rw [planeDir_zero_apply_zero]
    exact AddCircle.coe_add_period 1 (y 0)
  have h1 : (y + planeDir 0) 1 = y 1 := by
    change y 1 + planeDir 0 1 = y 1
    rw [planeDir_zero_apply_one, add_zero]
  rw [h0, h1]

/-- Shifting `y 0` by `-⌊y 0⌋` leaves `floerPoint` unchanged. -/
private lemma floerPoint_fract_shift {T : FloerTarget} {p q : FloerEnd T}
    (u : FloerCylinderMap T p q) (y : PlaneCoord) :
    floerPoint u (mkPlane (y 0 - (⌊y 0⌋ : ℝ), y 1)) = floerPoint u y := by
  unfold floerPoint
  rw [mkPlane_apply_zero, mkPlane_apply_one]
  have h0 : ((y 0 - (⌊y 0⌋ : ℝ) : ℝ) : FloerTime) = (y 0 : FloerTime) := by
    change (((y 0 - (⌊y 0⌋ : ℝ) : ℝ) : AddCircle (1 : ℝ))) = ((y 0 : ℝ) : AddCircle (1 : ℝ))
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
    exact ⟨⌊y 0⌋, by rw [zsmul_eq_mul, mul_one]; ring⟩
  rw [h0]

/-- Chain rule for `extChartAt` composition with its inverse. -/
private lemma mfderiv_extChartAt_symm_comp {T : FloerTarget} (x₀ b : T.M)
    (hb : b ∈ (extChartAt T.I x₀).source) :
    (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I x₀).symm (extChartAt T.I x₀ b)).comp
      (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I x₀) b) =
      ContinuousLinearMap.id ℝ T.E := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  haveI := T.σ.manifold
  have hopen : IsOpen (extChartAt T.I x₀).source := isOpen_extChartAt_source x₀
  have hopenT : IsOpen (extChartAt T.I x₀).target := isOpen_extChartAt_target x₀
  have hmem : extChartAt T.I x₀ b ∈ (extChartAt T.I x₀).target :=
    (extChartAt T.I x₀).map_source hb
  have hb' : b ∈ (chartAt T.B x₀).source := by rwa [← extChartAt_source T.I x₀]
  have h1 : MDifferentiableAt T.I 𝓘(ℝ, T.E) (extChartAt T.I x₀) b :=
    mdifferentiableAt_extChartAt hb'
  have h2 : MDifferentiableAt 𝓘(ℝ, T.E) T.I (extChartAt T.I x₀).symm (extChartAt T.I x₀ b) :=
    ((contMDiffOn_extChartAt_symm (n := (⊤ : ℕ∞)) x₀).mdifferentiableOn
      (WithTop.coe_le_coe.mpr le_top) _ hmem).mdifferentiableAt
      (hopenT.mem_nhds hmem)
  have hev : ((extChartAt T.I x₀).symm ∘ extChartAt T.I x₀) =ᶠ[𝓝 b] id := by
    filter_upwards [hopen.mem_nhds hb] with z hz
    exact (extChartAt T.I x₀).left_inv hz
  have hcomp := mfderiv_comp (I := T.I) (I' := 𝓘(ℝ, T.E)) (I'' := T.I) b h2 h1
  rw [← hcomp, hev.mfderiv_eq, mfderiv_id]
  rfl

/-- Composition of `floerFibreCoord` through an intermediate chart. -/
private lemma floerFibreCoord_comp {T : FloerTarget} (x₁ x₂ x₃ a b c : T.M)
    (hb : b ∈ (extChartAt T.I x₂).source) (σ τ : T.E →L[ℝ] T.E) :
    floerFibreCoord x₁ x₃ a c (τ.comp σ) =
      (floerFibreCoord x₂ x₃ b c τ).comp (floerFibreCoord x₁ x₂ a b σ) := by
  unfold floerFibreCoord
  dsimp only
  simp only [ContinuousLinearMap.comp_assoc]
  congr 1
  rw [← ContinuousLinearMap.comp_assoc (mfderiv 𝓘(ℝ, T.E) T.I (extChartAt T.I x₂).symm _),
    mfderiv_extChartAt_symm_comp x₂ b hb, ContinuousLinearMap.id_comp]

/-- Finite closed-cover gluing for `ContinuousOn`. -/
private lemma continuousOn_biUnion_of_isClosed {α β ι : Type*} [DecidableEq ι]
    [TopologicalSpace α] [TopologicalSpace β]
    (t : Finset ι) (A : ι → Set α) (f : α → β)
    (hclosed : ∀ i ∈ t, IsClosed (A i)) (hcont : ∀ i ∈ t, ContinuousOn f (A i)) :
    ContinuousOn f (⋃ i ∈ t, A i) := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    have hA_closed : IsClosed (A a) := hclosed a (Finset.mem_insert_self a s)
    have hU_closed : IsClosed (⋃ i ∈ s, A i) :=
      isClosed_biUnion_finset fun i hi => hclosed i (Finset.mem_insert_of_mem hi)
    have hA_cont : ContinuousOn f (A a) := hcont a (Finset.mem_insert_self a s)
    have hU_cont : ContinuousOn f (⋃ i ∈ s, A i) :=
      ih (fun i hi => hclosed i (Finset.mem_insert_of_mem hi))
         (fun i hi => hcont i (Finset.mem_insert_of_mem hi))
    rw [continuousOn_iff_isClosed] at hA_cont hU_cont ⊢
    intro K hK
    obtain ⟨U₁, hU₁_closed, hU₁_eq⟩ := hA_cont K hK
    obtain ⟨U₂, hU₂_closed, hU₂_eq⟩ := hU_cont K hK
    refine ⟨(U₁ ∩ A a) ∪ (U₂ ∩ ⋃ i ∈ s, A i),
      (hU₁_closed.inter hA_closed).union (hU₂_closed.inter hU_closed), ?_⟩
    ext x
    constructor
    · rintro ⟨hxK, hxA | hxU⟩
      · refine ⟨Or.inl ?_, Or.inl hxA⟩
        have hx : x ∈ f ⁻¹' K ∩ A a := ⟨hxK, hxA⟩
        rw [hU₁_eq] at hx
        exact ⟨hx.1, hxA⟩
      · refine ⟨Or.inr ?_, Or.inr hxU⟩
        have hx : x ∈ f ⁻¹' K ∩ ⋃ i ∈ s, A i := ⟨hxK, hxU⟩
        rw [hU₂_eq] at hx
        exact ⟨hx.1, hxU⟩
    · rintro ⟨⟨hxU₁, hxA⟩ | ⟨hxU₂, hxU⟩, _⟩
      · have hx : x ∈ U₁ ∩ A a := ⟨hxU₁, hxA⟩
        rw [← hU₁_eq] at hx
        exact ⟨hx.1, Or.inl hxA⟩
      · have hx : x ∈ U₂ ∩ ⋃ i ∈ s, A i := ⟨hxU₂, hxU⟩
        rw [← hU₂_eq] at hx
        exact ⟨hx.1, Or.inr hxU⟩

/-- Uniform grid subdivision of `[0, 1]` whose subintervals map into `U.dom` for all `y`. -/
private lemma exists_uniform_subdivision {T : FloerTarget} {p q : FloerEnd T}
    {k : ℕ} {δ : ℝ} (m : FloerModelledDatum T p q k δ)
    (endCut : ℝ) (u : unitInterval → FloerCylinderMap T p q)
    (hu : FloerSmoothEndFixedMapLoop m endCut u)
    (U : FloerLocalUnitaryTransport m.stage.path) :
    ∃ (N : ℕ) (_ : 0 < N),
      ∀ (i : Fin N) (s : unitInterval),
        ((i.1 : ℝ) / (N : ℝ) ≤ s.1) → (s.1 ≤ ((i.1 + 1 : ℕ) : ℝ) / (N : ℝ)) →
        ∀ y : PlaneCoord,
          (y 1, floerPoint (u ⟨(i.1 : ℝ) / (N : ℝ),
            ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast i.2.le) (by positivity)⟩⟩) y,
            floerPoint (u s) y) ∈ U.dom := by
  haveI := T.σ.manifold
  obtain ⟨_hu0, _hu1, _hcont, ⟨Umap, hUmap_smooth, hUmap_eq⟩, hu_end⟩ := hu
  have hUmap_cont : Continuous Umap := hUmap_smooth.continuous
  have hu_joint_cont : Continuous (fun z : unitInterval × PlaneCoord => floerPoint (u z.1) z.2) := by
    have h : (fun z : unitInterval × PlaneCoord => floerPoint (u z.1) z.2) =
        fun z => Umap (z.1.1, z.2) := by
      ext z; exact (hUmap_eq z.1 z.2).symm
    rw [h]
    exact hUmap_cont.comp ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd)
  let Φ : (unitInterval × unitInterval) × PlaneCoord → ℝ × T.M × T.M :=
    fun z => (z.2 1, floerPoint (u z.1.1) z.2, floerPoint (u z.1.2) z.2)
  have hΦ_cont : Continuous Φ := by
    refine Continuous.prod_mk ?_ (Continuous.prod_mk ?_ ?_)
    · exact (continuous_apply (1 : Fin 2)).comp continuous_snd
    · exact hu_joint_cont.comp ((continuous_fst.comp continuous_fst).prod_mk continuous_snd)
    · exact hu_joint_cont.comp ((continuous_snd.comp continuous_fst).prod_mk continuous_snd)
  let Rcut : ℝ := max endCut 0
  let Krect : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-Rcut) Rcut
  let Sy : Set PlaneCoord := mkPlane '' Krect
  have hSy_compact : IsCompact Sy := (isCompact_Icc.prod isCompact_Icc).image continuous_mkPlane
  -- For each s₀ : unitInterval, find an open ball around s₀ such that B × B × Sy ⊆ Φ⁻¹' U.dom
  have hnbhd : ∀ s₀ : unitInterval, ∃ r > 0,
      ∀ s₁ s₂ : unitInterval, dist s₁ s₀ < r → dist s₂ s₀ < r →
        ∀ y ∈ Sy, Φ ((s₁, s₂), y) ∈ U.dom := by
    intro s₀
    have hopen : IsOpen (Φ ⁻¹' U.dom) := U.isOpen_dom.preimage hΦ_cont
    have hdiag : ({(s₀, s₀)} : Set (unitInterval × unitInterval)) ×ˢ Sy ⊆ Φ ⁻¹' U.dom := by
      rintro ⟨⟨s₁, s₂⟩, y⟩ ⟨hs, _⟩
      simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hs
      change (y 1, floerPoint (u s₁) y, floerPoint (u s₂) y) ∈ U.dom
      rw [hs.1, hs.2]
      exact U.diag_mem (y 1) (floerPoint (u s₀) y)
    obtain ⟨W, V, hW_open, _hV_open, hsW, hSyV, hWV⟩ :=
      generalized_tube_lemma isCompact_singleton hSy_compact hopen hdiag
    have hmemW : (s₀, s₀) ∈ W := hsW (Set.mem_singleton _)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hW_open (s₀, s₀) hmemW
    refine ⟨r, hr_pos, fun s₁ s₂ h₁ h₂ y hy => ?_⟩
    have hdist : dist (s₁, s₂) (s₀, s₀) < r := by
      rw [Prod.dist_eq]
      exact max_lt h₁ h₂
    exact hWV ⟨hr_sub hdist, hSyV hy⟩
  choose r hr_pos hr_prop using hnbhd
  -- Apply Lebesgue number lemma to the open cover {Metric.ball s₀ (r s₀)} of unitInterval
  have hcover : (Set.univ : Set unitInterval) ⊆ ⋃ s₀ : unitInterval, Metric.ball s₀ (r s₀) := by
    intro s _
    exact Set.mem_iUnion.mpr ⟨s, Metric.mem_ball_self (hr_pos s)⟩
  obtain ⟨ε, hε_pos, hleb⟩ :=
    lebesgue_number_lemma_of_metric isCompact_univ (fun s₀ => Metric.isOpen_ball) hcover
  -- Choose N > 0 with 1 / N < ε
  let N : ℕ := Nat.floor (1 / ε) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_inv : (1 : ℝ) / (N : ℝ) < ε := by
    have h1 : 1 / ε < (N : ℝ) := by
      simpa [N] using Nat.lt_floor_add_one (1 / ε)
    have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    rw [div_lt_iff₀ hN_rpos]
    have h2 := (div_lt_iff₀ hε_pos).mp h1
    linarith
  refine ⟨N, hN_pos, ?_⟩
  intro i s hs_lo hs_hi y
  let s_i : unitInterval := ⟨(i.1 : ℝ) / (N : ℝ),
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast i.2.le) (by positivity)⟩⟩
  by_cases hend : endCut ≤ |y 1|
  · have h1 : floerPoint (u s_i) y = floerPoint m.stage.map y := hu_end s_i y hend
    have h2 : floerPoint (u s) y = floerPoint m.stage.map y := hu_end s y hend
    rw [h1, h2]
    exact U.diag_mem (y 1) (floerPoint m.stage.map y)
  · push_neg at hend
    have hdist : dist s s_i < ε := by
      change |s.1 - (i.1 : ℝ) / (N : ℝ)| < ε
      have hdiff_nonneg : 0 ≤ s.1 - (i.1 : ℝ) / (N : ℝ) := by linarith
      rw [abs_of_nonneg hdiff_nonneg]
      have hstep : ((i.1 + 1 : ℕ) : ℝ) / (N : ℝ) - (i.1 : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by
        push_cast
        ring
      linarith
    obtain ⟨s₀, hs₀⟩ := hleb s_i (Set.mem_univ s_i)
    have hs_i_mem : dist s_i s₀ < r s₀ := Metric.mem_ball.mp (hs₀ (Metric.mem_ball_self hε_pos))
    have hs_mem : dist s s₀ < r s₀ := Metric.mem_ball.mp (hs₀ (Metric.mem_ball.mpr hdist))
    let y' : PlaneCoord := mkPlane (y 0 - (⌊y 0⌋ : ℝ), y 1)
    have hy'_mem : y' ∈ Sy := by
      refine ⟨(y 0 - (⌊y 0⌋ : ℝ), y 1), ⟨?_, ?_⟩, rfl⟩
      · exact ⟨sub_nonneg.mpr (Int.floor_le (y 0)),
          by dsimp only; linarith [Int.lt_floor_add_one (y 0)]⟩
      · have habs : |y 1| ≤ Rcut := le_trans hend.le (le_max_left endCut 0)
        exact abs_le.mp habs
    have hdom' : Φ ((s_i, s), y') ∈ U.dom := hr_prop s₀ s_i s hs_i_mem hs_mem y' hy'_mem
    change (y' 1, floerPoint (u s_i) y', floerPoint (u s) y') ∈ U.dom at hdom'
    dsimp only [y'] at hdom'
    rw [mkPlane_apply_one, floerPoint_fract_shift, floerPoint_fract_shift] at hdom'
    exact hdom'

/-- Smoothness in `y` of a single local step `y ↦ floerFibreCoord a b (u_{s₁}(y)) (u_{s₂}(y)) (U.map (y 1) ...)`. -/
private lemma contDiffAt_local_step {T : FloerTarget} {p q : FloerEnd T}
    (P : FloerCylinderPath T p q) (U : FloerLocalUnitaryTransport P)
    (Umap : ℝ × PlaneCoord → T.M)
    (hUmap_smooth : letI := T.σ.manifold;
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, PlaneCoord)) T.I ∞ Umap)
    (s₁ s₂ : ℝ) (a b : T.M) (y₀ : PlaneCoord)
    (ha : Umap (s₁, y₀) ∈ (extChartAt T.I a).source)
    (hb : Umap (s₂, y₀) ∈ (extChartAt T.I b).source)
    (hdom : (y₀ 1, Umap (s₁, y₀), Umap (s₂, y₀)) ∈ U.dom) :
    ContDiffAt ℝ ∞
      (fun y : PlaneCoord =>
        floerFibreCoord a b (Umap (s₁, y)) (Umap (s₂, y))
          (U.map (y 1) (Umap (s₁, y)) (Umap (s₂, y))))
      y₀ := by
  haveI := T.σ.manifold
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  have hU1_mdiff : ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (fun y : PlaneCoord => Umap (s₁, y)) :=
    hUmap_smooth.comp (contMDiff_const.prod_mk contMDiff_id)
  have hU2_mdiff : ContMDiff 𝓘(ℝ, PlaneCoord) T.I ∞ (fun y : PlaneCoord => Umap (s₂, y)) :=
    hUmap_smooth.comp (contMDiff_const.prod_mk contMDiff_id)
  have hchart1 : ContDiffAt ℝ ∞ (fun y : PlaneCoord => extChartAt T.I a (Umap (s₁, y))) y₀ := by
    rw [← contMDiffAt_iff_contDiffAt]
    have h1 : ContMDiffAt T.I 𝓘(ℝ, T.E) ∞ (extChartAt T.I a) (Umap (s₁, y₀)) :=
      (contMDiffOn_extChartAt (I := T.I) (x := a) (n := (⊤ : ℕ∞))).contMDiffAt
        (by rw [← extChartAt_source T.I a]; exact (isOpen_extChartAt_source a).mem_nhds ha)
    exact h1.comp y₀ (hU1_mdiff.contMDiffAt)
  have hchart2 : ContDiffAt ℝ ∞ (fun y : PlaneCoord => extChartAt T.I b (Umap (s₂, y))) y₀ := by
    rw [← contMDiffAt_iff_contDiffAt]
    have h2 : ContMDiffAt T.I 𝓘(ℝ, T.E) ∞ (extChartAt T.I b) (Umap (s₂, y₀)) :=
      (contMDiffOn_extChartAt (I := T.I) (x := b) (n := (⊤ : ℕ∞))).contMDiffAt
        (by rw [← extChartAt_source T.I b]; exact (isOpen_extChartAt_source b).mem_nhds hb)
    exact h2.comp y₀ (hU2_mdiff.contMDiffAt)
  have hy1 : ContDiffAt ℝ ∞ (fun y : PlaneCoord => y 1) y₀ :=
    (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.contDiffAt
  let g : PlaneCoord → ℝ × T.E × T.E :=
    fun y => (y 1, extChartAt T.I a (Umap (s₁, y)), extChartAt T.I b (Umap (s₂, y)))
  have hg_smooth : ContDiffAt ℝ ∞ g y₀ := hy1.prod (hchart1.prod hchart2)
  let D : Set (ℝ × T.E × T.E) :=
    {z | z.2.1 ∈ (extChartAt T.I a).target ∧ z.2.2 ∈ (extChartAt T.I b).target ∧
      (z.1, (extChartAt T.I a).symm z.2.1, (extChartAt T.I b).symm z.2.2) ∈ U.dom}
  have hD_open : IsOpen D := by
    have hO1 : IsOpen {z : ℝ × T.E × T.E | z.2.1 ∈ (extChartAt T.I a).target} :=
      (isOpen_extChartAt_target a).preimage (continuous_fst.comp continuous_snd)
    have hO2 : IsOpen {z : ℝ × T.E × T.E | z.2.2 ∈ (extChartAt T.I b).target} :=
      (isOpen_extChartAt_target b).preimage (continuous_snd.comp continuous_snd)
    have hcont_symm : ContinuousOn
        (fun z : ℝ × T.E × T.E =>
          (z.1, (extChartAt T.I a).symm z.2.1, (extChartAt T.I b).symm z.2.2))
        ({z | z.2.1 ∈ (extChartAt T.I a).target} ∩ {z | z.2.2 ∈ (extChartAt T.I b).target}) := by
      refine continuous_fst.continuousOn.prod (ContinuousOn.prod ?_ ?_)
      · exact ((contMDiffOn_extChartAt_symm (n := (⊤ : ℕ∞)) a).continuousOn.comp
          (continuous_fst.comp continuous_snd).continuousOn (fun _ hz => hz.1))
      · exact ((contMDiffOn_extChartAt_symm (n := (⊤ : ℕ∞)) b).continuousOn.comp
          (continuous_snd.comp continuous_snd).continuousOn (fun _ hz => hz.2))
    have hpre := hcont_symm.isOpen_inter_preimage (hO1.inter hO2) U.isOpen_dom
    convert hpre using 1
    ext z
    simp [D, and_assoc]
  have hg0_mem : g y₀ ∈ D := by
    refine ⟨(extChartAt T.I a).map_source ha, (extChartAt T.I b).map_source hb, ?_⟩
    dsimp only [g]
    rw [(extChartAt T.I a).left_inv ha, (extChartAt T.I b).left_inv hb]
    exact hdom
  have hU_at : ContDiffAt ℝ ∞
      (fun z : ℝ × T.E × T.E =>
        let m₁ := (extChartAt T.I a).symm z.2.1
        let m₂ := (extChartAt T.I b).symm z.2.2
        (T.toCoords b m₂).comp ((U.map z.1 m₁ m₂).comp (T.fromCoords a m₁)))
      (g y₀) :=
    (U.smooth_in_charts a b).contDiffAt (hD_open.mem_nhds hg0_mem)
  have hcomp_smooth := hU_at.comp y₀ hg_smooth
  have hev : (fun y : PlaneCoord =>
      (T.toCoords b ((extChartAt T.I b).symm (extChartAt T.I b (Umap (s₂, y))))).comp
        ((U.map (y 1) ((extChartAt T.I a).symm (extChartAt T.I a (Umap (s₁, y))))
          ((extChartAt T.I b).symm (extChartAt T.I b (Umap (s₂, y))))).comp
          (T.fromCoords a ((extChartAt T.I a).symm (extChartAt T.I a (Umap (s₁, y)))))))
      =ᶠ[𝓝 y₀]
      (fun y : PlaneCoord =>
        floerFibreCoord a b (Umap (s₁, y)) (Umap (s₂, y))
          (U.map (y 1) (Umap (s₁, y)) (Umap (s₂, y)))) := by
    have hopen1 : IsOpen {y : PlaneCoord | Umap (s₁, y) ∈ (extChartAt T.I a).source} :=
      (isOpen_extChartAt_source a).preimage hU1_mdiff.continuous
    have hopen2 : IsOpen {y : PlaneCoord | Umap (s₂, y) ∈ (extChartAt T.I b).source} :=
      (isOpen_extChartAt_source b).preimage hU2_mdiff.continuous
    filter_upwards [(hopen1.inter hopen2).mem_nhds ⟨ha, hb⟩] with y ⟨hy1', hy2'⟩
    rw [(extChartAt T.I a).left_inv hy1', (extChartAt T.I b).left_inv hy2']
    rfl
  exact hcomp_smooth.congr_of_eventuallyEq hev.symm

/-- Joint continuity in `(s, y)` of a single local step `(s, y) ↦ floerFibreCoord a b (Umap (s₁, y)) (Umap (s.1, y)) (U.map (y 1) ...)`. -/
private lemma continuousAt_local_step_joint {T : FloerTarget} {p q : FloerEnd T}
    (P : FloerCylinderPath T p q) (U : FloerLocalUnitaryTransport P)
    (Umap : ℝ × PlaneCoord → T.M)
    (hUmap_cont : Continuous Umap)
    (s₁ : ℝ) (a b : T.M) (z₀ : unitInterval × PlaneCoord)
    (ha : Umap (s₁, z₀.2) ∈ (extChartAt T.I a).source)
    (hb : Umap (z₀.1.1, z₀.2) ∈ (extChartAt T.I b).source)
    (hdom : (z₀.2 1, Umap (s₁, z₀.2), Umap (z₀.1.1, z₀.2)) ∈ U.dom) :
    ContinuousAt
      (fun z : unitInterval × PlaneCoord =>
        floerFibreCoord a b (Umap (s₁, z.2)) (Umap (z.1.1, z.2))
          (U.map (z.2 1) (Umap (s₁, z.2)) (Umap (z.1.1, z.2))))
      z₀ := by
  haveI := T.σ.manifold
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  have hU1_cont : Continuous (fun z : unitInterval × PlaneCoord => Umap (s₁, z.2)) :=
    hUmap_cont.comp (continuous_const.prod_mk continuous_snd)
  have hU2_cont : Continuous (fun z : unitInterval × PlaneCoord => Umap (z.1.1, z.2)) :=
    hUmap_cont.comp ((continuous_subtype_val.comp continuous_fst).prod_mk continuous_snd)
  have hc1 : ContinuousAt (fun z : unitInterval × PlaneCoord => extChartAt T.I a (Umap (s₁, z.2))) z₀ :=
    ContinuousAt.comp (g := extChartAt T.I a) (f := fun z : unitInterval × PlaneCoord => Umap (s₁, z.2))
      ((continuousOn_extChartAt (I := T.I) (x := a)).continuousAt
        ((isOpen_extChartAt_source a).mem_nhds ha))
      hU1_cont.continuousAt
  have hc2 : ContinuousAt (fun z : unitInterval × PlaneCoord => extChartAt T.I b (Umap (z.1.1, z.2))) z₀ :=
    ContinuousAt.comp (g := extChartAt T.I b) (f := fun z : unitInterval × PlaneCoord => Umap (z.1.1, z.2))
      ((continuousOn_extChartAt (I := T.I) (x := b)).continuousAt
        ((isOpen_extChartAt_source b).mem_nhds hb))
      hU2_cont.continuousAt
  have hy1 : ContinuousAt (fun z : unitInterval × PlaneCoord => z.2 1) z₀ :=
    ((continuous_apply (1 : Fin 2)).comp continuous_snd).continuousAt
  let g : unitInterval × PlaneCoord → ℝ × T.E × T.E :=
    fun z => (z.2 1, extChartAt T.I a (Umap (s₁, z.2)), extChartAt T.I b (Umap (z.1.1, z.2)))
  have hg_cont : ContinuousAt g z₀ := hy1.prod (hc1.prod hc2)
  let D : Set (ℝ × T.E × T.E) :=
    {w | w.2.1 ∈ (extChartAt T.I a).target ∧ w.2.2 ∈ (extChartAt T.I b).target ∧
      (w.1, (extChartAt T.I a).symm w.2.1, (extChartAt T.I b).symm w.2.2) ∈ U.dom}
  have hD_open : IsOpen D := by
    have hO1 : IsOpen {w : ℝ × T.E × T.E | w.2.1 ∈ (extChartAt T.I a).target} :=
      (isOpen_extChartAt_target a).preimage (continuous_fst.comp continuous_snd)
    have hO2 : IsOpen {w : ℝ × T.E × T.E | w.2.2 ∈ (extChartAt T.I b).target} :=
      (isOpen_extChartAt_target b).preimage (continuous_snd.comp continuous_snd)
    have hcont_symm : ContinuousOn
        (fun w : ℝ × T.E × T.E =>
          (w.1, (extChartAt T.I a).symm w.2.1, (extChartAt T.I b).symm w.2.2))
        ({w | w.2.1 ∈ (extChartAt T.I a).target} ∩ {w | w.2.2 ∈ (extChartAt T.I b).target}) := by
      refine continuous_fst.continuousOn.prod (ContinuousOn.prod ?_ ?_)
      · exact ((contMDiffOn_extChartAt_symm (n := (⊤ : ℕ∞)) a).continuousOn.comp
          (continuous_fst.comp continuous_snd).continuousOn (fun _ hw => hw.1))
      · exact ((contMDiffOn_extChartAt_symm (n := (⊤ : ℕ∞)) b).continuousOn.comp
          (continuous_snd.comp continuous_snd).continuousOn (fun _ hw => hw.2))
    have hpre := hcont_symm.isOpen_inter_preimage (hO1.inter hO2) U.isOpen_dom
    convert hpre using 1
    ext w
    simp [D, and_assoc]
  have hg0_mem : g z₀ ∈ D := by
    refine ⟨(extChartAt T.I a).map_source ha, (extChartAt T.I b).map_source hb, ?_⟩
    dsimp only [g]
    rw [(extChartAt T.I a).left_inv ha, (extChartAt T.I b).left_inv hb]
    exact hdom
  have hU_at : ContinuousAt
      (fun w : ℝ × T.E × T.E =>
        let m₁ := (extChartAt T.I a).symm w.2.1
        let m₂ := (extChartAt T.I b).symm w.2.2
        (T.toCoords b m₂).comp ((U.map w.1 m₁ m₂).comp (T.fromCoords a m₁)))
      (g z₀) :=
    ((U.smooth_in_charts a b).contDiffAt (hD_open.mem_nhds hg0_mem)).continuousAt
  have hcomp_cont := hU_at.comp hg_cont
  have hev : (fun z : unitInterval × PlaneCoord =>
      (T.toCoords b ((extChartAt T.I b).symm (extChartAt T.I b (Umap (z.1.1, z.2))))).comp
        ((U.map (z.2 1) ((extChartAt T.I a).symm (extChartAt T.I a (Umap (s₁, z.2))))
          ((extChartAt T.I b).symm (extChartAt T.I b (Umap (z.1.1, z.2))))).comp
          (T.fromCoords a ((extChartAt T.I a).symm (extChartAt T.I a (Umap (s₁, z.2)))))))
      =ᶠ[𝓝 z₀]
      (fun z : unitInterval × PlaneCoord =>
        floerFibreCoord a b (Umap (s₁, z.2)) (Umap (z.1.1, z.2))
          (U.map (z.2 1) (Umap (s₁, z.2)) (Umap (z.1.1, z.2)))) := by
    have hopen1 : IsOpen {z : unitInterval × PlaneCoord | Umap (s₁, z.2) ∈ (extChartAt T.I a).source} :=
      (isOpen_extChartAt_source a).preimage hU1_cont
    have hopen2 : IsOpen {z : unitInterval × PlaneCoord | Umap (z.1.1, z.2) ∈ (extChartAt T.I b).source} :=
      (isOpen_extChartAt_source b).preimage hU2_cont
    filter_upwards [(hopen1.inter hopen2).mem_nhds ⟨ha, hb⟩] with z ⟨hz1, hz2⟩
    rw [(extChartAt T.I a).left_inv hz1, (extChartAt T.I b).left_inv hz2]
    rfl
  exact hcomp_cont.congr hev

private lemma contDiffAt_clm_comp {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : X → (E →L[ℝ] E)} {x₀ : X}
    (hf : ContDiffAt ℝ ∞ f x₀) (hg : ContDiffAt ℝ ∞ g x₀) :
    ContDiffAt ℝ ∞ (fun x => (f x).comp (g x)) x₀ :=
  ((ContinuousLinearMap.compL ℝ E E E).isBoundedBilinearMap.contDiff.contDiffAt).comp x₀ (hf.prod hg)

private lemma continuousAt_clm_comp {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : X → (E →L[ℝ] E)} {x₀ : X}
    (hf : ContinuousAt f x₀) (hg : ContinuousAt g x₀) :
    ContinuousAt (fun x => (f x).comp (g x)) x₀ :=
  ((ContinuousLinearMap.compL ℝ E E E).isBoundedBilinearMap.continuous.continuousAt).comp
    (hf.prod hg)

end Helpers

/-- Main theorem for `XT3_FA2_HOFER_LOCAL_FH93_LOOP_UNITARY_FIELD`:
constructs a `FloerPiecewiseUnitaryTransport m endCut u` by subdividing `[0, 1]` uniformly and
composing the local unitary transport `U` piecewise. -/
theorem proved : FloerPiecewiseUnitaryTransportExists := by
  intro T p q k δ m _hm_smooth endCut u hu U
  haveI := T.σ.manifold
  obtain ⟨N, hN, hsub⟩ := exists_uniform_subdivision m endCut u hu U
  obtain ⟨hu0, _hu1, _hcont, ⟨Umap, hUmap_smooth, hUmap_eq⟩, hu_end⟩ := hu
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  -- Uniform grid points pts i = i / N
  let pts : Fin (N + 1) → unitInterval := fun i =>
    ⟨(i.1 : ℝ) / (N : ℝ),
      ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ i.2) hN_rpos.le⟩⟩
  have hpts_zero : pts 0 = 0 := by
    apply Subtype.ext; simp [pts]
  have hpts_last : pts (Fin.last N) = 1 := by
    apply Subtype.ext; simp [pts, div_self hN_rpos.ne']
  have hpts_mono : Monotone pts := by
    intro i j hij
    change (i.1 : ℝ) / (N : ℝ) ≤ (j.1 : ℝ) / (N : ℝ)
    exact div_le_div_of_nonneg_right (by exact_mod_cast hij) hN_rpos.le
  have hinDom : ∀ (i : Fin N) (s : unitInterval),
      pts i.castSucc ≤ s → s ≤ pts i.succ →
      ∀ y : PlaneCoord, (y 1, floerPoint (u (pts i.castSucc)) y, floerPoint (u s) y) ∈ U.dom :=
    fun i s h1 h2 y => hsub i s h1 h2 y
  -- Local step CLE on [pts i.castSucc, pts i.succ]
  let stepCLE : ∀ (i : Fin N) (s : unitInterval),
      pts i.castSucc ≤ s → s ≤ pts i.succ → PlaneCoord → (T.E ≃L[ℝ] T.E) :=
    fun i s h1 h2 y =>
      unitToCLE
        (U.map (y 1) (floerPoint (u (pts i.castSucc)) y) (floerPoint (u s) y))
        (U.map_unit _ _ _ (hinDom i s h1 h2 y))
  have hstepCLE_apply : ∀ (i : Fin N) (s : unitInterval) (h1 : pts i.castSucc ≤ s)
      (h2 : s ≤ pts i.succ) (y : PlaneCoord) (v : T.E),
      stepCLE i s h1 h2 y v =
        U.map (y 1) (floerPoint (u (pts i.castSucc)) y) (floerPoint (u s) y) v :=
    fun i s h1 h2 y v => unitToCLE_apply _ _ v
  -- Grid-node transports σNode j (for j ≤ N) by recursion
  let σNode : ∀ (j : ℕ), j ≤ N → PlaneCoord → (T.E ≃L[ℝ] T.E) :=
    Nat.rec
      (fun _ _ => ContinuousLinearEquiv.refl ℝ T.E)
      (fun j ih hj y =>
        (ih (Nat.le_of_succ_le hj) y).trans
          (stepCLE ⟨j, Nat.lt_of_succ_le hj⟩ (pts ⟨j + 1, Nat.succ_le_succ hj⟩)
            (hpts_mono (show (⟨j, Nat.lt_of_succ_le hj⟩ : Fin N).castSucc ≤
              ⟨j + 1, Nat.succ_le_succ hj⟩ by exact Nat.le_succ j))
            le_rfl y))
  have hσNode_zero : ∀ y, σNode 0 (Nat.zero_le N) y = ContinuousLinearEquiv.refl ℝ T.E :=
    fun _ => rfl
  have hσNode_succ : ∀ (j : ℕ) (hj : j + 1 ≤ N) (y : PlaneCoord) (v : T.E),
      σNode (j + 1) hj y v =
        U.map (y 1) (floerPoint (u (pts ⟨j, by omega⟩)) y)
          (floerPoint (u (pts ⟨j + 1, by omega⟩)) y) (σNode j (Nat.le_of_succ_le hj) y v) := by
    intro j hj y v
    dsimp only [σNode]
    exact hstepCLE_apply ⟨j, Nat.lt_of_succ_le hj⟩ (pts ⟨j + 1, Nat.succ_le_succ hj⟩)
      (hpts_mono (show (⟨j, Nat.lt_of_succ_le hj⟩ : Fin N).castSucc ≤
        ⟨j + 1, Nat.succ_le_succ hj⟩ by exact Nat.le_succ j))
      le_rfl y (σNode j (Nat.le_of_succ_le hj) y v)
  -- Canonical subinterval index idx s : Fin N for any s : unitInterval
  let idx : unitInterval → Fin N := fun s =>
    if hs : s.1 < 1 then
      ⟨Nat.floor (s.1 * (N : ℝ)), by
        have hlt : s.1 * (N : ℝ) < (N : ℝ) := by nlinarith
        exact (Nat.floor_lt (by have := s.2.1; positivity)).mpr hlt⟩
    else
      ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  have hidx_lo : ∀ s : unitInterval, pts (idx s).castSucc ≤ s := by
    intro s
    dsimp only [idx]
    split_ifs with hs
    · change ((Nat.floor (s.1 * (N : ℝ)) : ℕ) : ℝ) / (N : ℝ) ≤ s.1
      rw [div_le_iff₀ hN_rpos]
      exact Nat.floor_le (by have := s.2.1; positivity)
    · have hs1 : s.1 = 1 := le_antisymm s.2.2 (not_lt.mp hs)
      change ((N - 1 : ℕ) : ℝ) / (N : ℝ) ≤ s.1
      rw [hs1]
      exact div_le_one_of_le₀ (by exact_mod_cast Nat.sub_le N 1) hN_rpos.le
  have hidx_hi : ∀ s : unitInterval, s ≤ pts (idx s).succ := by
    intro s
    dsimp only [idx]
    split_ifs with hs
    · change s.1 ≤ ((Nat.floor (s.1 * (N : ℝ)) + 1 : ℕ) : ℝ) / (N : ℝ)
      rw [le_div_iff₀ hN_rpos]
      push_cast
      exact (Nat.lt_floor_add_one (s.1 * (N : ℝ))).le
    · have hs1 : s.1 = 1 := le_antisymm s.2.2 (not_lt.mp hs)
      change s.1 ≤ ((N - 1 + 1 : ℕ) : ℝ) / (N : ℝ)
      have hN1 : N - 1 + 1 = N := Nat.sub_add_cancel hN
      rw [hN1, div_self hN_rpos.ne', hs1]
  -- Define σ s y
  let σ : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E) := fun s y =>
    (σNode (idx s).1 (Nat.le_of_lt (idx s).2) y).trans
      (stepCLE (idx s) s (hidx_lo s) (hidx_hi s) y)
  have hσNode_eq : ∀ {j₁ j₂ : ℕ} (h₁ : j₁ ≤ N) (h₂ : j₂ ≤ N) (heq : j₁ = j₂)
      (y : PlaneCoord) (v : T.E), σNode j₁ h₁ y v = σNode j₂ h₂ y v := by
    rintro j₁ _ h₁ h₂ rfl y v; rfl
  -- σ at grid points pts j equals σNode j
  have hσ_pts : ∀ (j : Fin (N + 1)) (y : PlaneCoord),
      σ (pts j) y = σNode j.1 (Nat.le_of_lt_succ j.2) y := by
    intro j y
    ext v
    by_cases hj : j.1 < N
    · have hlt1 : (pts j).1 < 1 := by
        change (j.1 : ℝ) / (N : ℝ) < 1
        rw [div_lt_one hN_rpos]
        exact_mod_cast hj
      have hidx_eq : idx (pts j) = ⟨j.1, hj⟩ := by
        apply Fin.ext
        dsimp only [idx]
        rw [dif_pos hlt1]
        have hmul : (pts j).1 * (N : ℝ) = (j.1 : ℝ) := by
          change ((j.1 : ℝ) / (N : ℝ)) * (N : ℝ) = (j.1 : ℝ)
          exact div_mul_cancel₀ _ hN_rpos.ne'
        change Nat.floor ((pts j).1 * (N : ℝ)) = j.1
        rw [hmul, Nat.floor_natCast]
      have hcast_eq : (idx (pts j)).castSucc = j := by
        apply Fin.ext; simp [hidx_eq]
      change stepCLE (idx (pts j)) (pts j) (hidx_lo (pts j)) (hidx_hi (pts j)) y
        (σNode (idx (pts j)).1 (Nat.le_of_lt (idx (pts j)).2) y v) = _
      rw [hstepCLE_apply (idx (pts j)) (pts j) (hidx_lo (pts j)) (hidx_hi (pts j)),
        hcast_eq, U.map_diag, ContinuousLinearMap.id_apply]
      have hval : (idx (pts j)).1 = j.1 := by simp [hidx_eq]
      exact hσNode_eq _ _ hval y v
    · have hjN : j.1 = N := by omega
      have hnotlt : ¬ (pts j).1 < 1 := by
        change ¬ (j.1 : ℝ) / (N : ℝ) < 1
        rw [hjN, div_self hN_rpos.ne']
        exact lt_irrefl 1
      have hidx_eq : idx (pts j) = ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := by
        dsimp only [idx]
        rw [dif_neg hnotlt]
      have hpts_j : pts j = pts ⟨N - 1 + 1, by omega⟩ := by
        apply Subtype.ext
        change (j.1 : ℝ) / (N : ℝ) = ((N - 1 + 1 : ℕ) : ℝ) / (N : ℝ)
        have : N - 1 + 1 = N := Nat.sub_add_cancel hN
        rw [hjN, this]
      have hcast_eq : (idx (pts j)).castSucc = ⟨N - 1, by omega⟩ := by
        apply Fin.ext; simp [hidx_eq]
      have hpt_cast : pts (idx (pts j)).castSucc = pts ⟨N - 1, by omega⟩ :=
        congrArg pts hcast_eq
      have hpt_j_eq : floerPoint (u (pts j)) y =
          floerPoint (u (pts ⟨N - 1 + 1, by omega⟩)) y :=
        congrArg (fun s => floerPoint (u s) y) hpts_j
      change stepCLE (idx (pts j)) (pts j) (hidx_lo (pts j)) (hidx_hi (pts j)) y
        (σNode (idx (pts j)).1 (Nat.le_of_lt (idx (pts j)).2) y v) = _
      have hstep := hσNode_succ (N - 1) (by omega) y v
      have hval1 : (idx (pts j)).1 = N - 1 := by simp [hidx_eq]
      have hlhs : σNode (idx (pts j)).1 (Nat.le_of_lt (idx (pts j)).2) y v =
          σNode (N - 1) (Nat.le_of_succ_le (by omega : N - 1 + 1 ≤ N)) y v :=
        hσNode_eq _ _ hval1 y v
      rw [hstepCLE_apply (idx (pts j)) (pts j) (hidx_lo (pts j)) (hidx_hi (pts j)),
        hlhs, hpt_cast, hpt_j_eq, ← hstep]
      exact hσNode_eq (j₁ := N - 1 + 1) (j₂ := j.1) (by omega) (Nat.le_of_lt_succ j.2)
        (by omega) y v
  -- Verify σ_step on every subinterval [pts i.castSucc, pts i.succ]
  have hσ_step : ∀ (i : Fin N) (s : unitInterval),
      pts i.castSucc ≤ s → s ≤ pts i.succ →
      ∀ (y : PlaneCoord) (v : T.E),
        σ s y v = U.map (y 1) (floerPoint (u (pts i.castSucc)) y) (floerPoint (u s) y)
          (σ (pts i.castSucc) y v) := by
    intro i s h1 h2 y v
    by_cases hleft : s = pts i.castSucc
    · subst hleft
      rw [U.map_diag, ContinuousLinearMap.id_apply]
    · by_cases hright : s = pts i.succ
      · subst hright
        rw [hσ_pts i.succ y, hσ_pts i.castSucc y]
        exact hσNode_succ i.1 (Nat.succ_le_of_lt i.2) y v
      · have hlt1 : s.1 < 1 := by
          have hs_lt : s.1 < (pts i.succ).1 := lt_of_le_of_ne h2 (fun heq => hright (Subtype.ext heq))
          exact lt_of_lt_of_le hs_lt (pts i.succ).2.2
        have hidx_eq : idx s = i := by
          apply Fin.ext
          dsimp only [idx]
          rw [dif_pos hlt1]
          have hlo : (i.1 : ℝ) ≤ s.1 * (N : ℝ) := (div_le_iff₀ hN_rpos).mp h1
          have hhi : s.1 * (N : ℝ) < ((i.1 + 1 : ℕ) : ℝ) := by
            have hs_lt : s.1 < ((i.1 + 1 : ℕ) : ℝ) / (N : ℝ) :=
              lt_of_le_of_ne h2 (fun heq => hright (Subtype.ext heq))
            exact (lt_div_iff₀ hN_rpos).mp hs_lt
          have hfl_ge : i.1 ≤ Nat.floor (s.1 * (N : ℝ)) := Nat.le_floor hlo
          have hfl_lt : Nat.floor (s.1 * (N : ℝ)) < i.1 + 1 :=
            (Nat.floor_lt (by have := s.2.1; positivity)).mpr hhi
          dsimp only
          omega
        change stepCLE (idx s) s (hidx_lo s) (hidx_hi s) y
          (σNode (idx s).1 (Nat.le_of_lt (idx s).2) y v) = _
        rw [hstepCLE_apply (idx s) s (hidx_lo s) (hidx_hi s), hσ_pts i.castSucc y]
        have hcast : pts (idx s).castSucc = pts i.castSucc := congrArg (fun k : Fin N => pts k.castSucc) hidx_eq
        rw [hcast]
        have hval : (idx s).1 = i.1 := by rw [hidx_eq]
        congr 1
        exact hσNode_eq _ _ hval y v
  -- Verify σ_zero
  have hσ_zero : ∀ y : PlaneCoord, σ 0 y = ContinuousLinearEquiv.refl ℝ T.E := by
    intro y
    rw [← hpts_zero, hσ_pts 0 y]
    exact hσNode_zero y
  -- Verify σ_periodic
  have hσNode_periodic : ∀ (j : ℕ) (hj : j ≤ N) (y : PlaneCoord),
      σNode j hj (y + planeDir 0) = σNode j hj y := by
    intro j
    induction j with
    | zero => intro _ y; rfl
    | succ j ih =>
      intro hj y
      ext v
      rw [hσNode_succ j hj (y + planeDir 0) v, hσNode_succ j hj y v]
      have hy1 : (y + planeDir 0) 1 = y 1 := by
        change y 1 + planeDir 0 1 = y 1; rw [planeDir_zero_apply_one, add_zero]
      rw [hy1, floerPoint_add_planeDir_zero, floerPoint_add_planeDir_zero,
        ih (Nat.le_of_succ_le hj) y]
  have hσ_periodic : ∀ (s : unitInterval) (y : PlaneCoord),
      σ s (y + planeDir 0) = σ s y := by
    intro s y
    ext v
    rw [hσ_step (idx s) s (hidx_lo s) (hidx_hi s) (y + planeDir 0) v,
      hσ_step (idx s) s (hidx_lo s) (hidx_hi s) y v,
      hσ_pts (idx s).castSucc (y + planeDir 0), hσ_pts (idx s).castSucc y]
    have hy1 : (y + planeDir 0) 1 = y 1 := by
      change y 1 + planeDir 0 1 = y 1; rw [planeDir_zero_apply_one, add_zero]
    rw [hy1, floerPoint_add_planeDir_zero, floerPoint_add_planeDir_zero,
      hσNode_periodic _ _ y]
  -- Verify σ_end_id
  have hσNode_end_id : ∀ (j : ℕ) (hj : j ≤ N) (y : PlaneCoord),
      endCut ≤ |y 1| → σNode j hj y = ContinuousLinearEquiv.refl ℝ T.E := by
    intro j
    induction j with
    | zero => intro _ _ _; rfl
    | succ j ih =>
      intro hj y hy
      ext v
      rw [hσNode_succ j hj y v, hu_end _ y hy, hu_end _ y hy, U.map_diag,
        ContinuousLinearMap.id_apply, ih (Nat.le_of_succ_le hj) y hy]
  have hσ_end_id : ∀ (s : unitInterval) (y : PlaneCoord),
      endCut ≤ |y 1| → σ s y = ContinuousLinearEquiv.refl ℝ T.E := by
    intro s y hy
    ext v
    rw [hσ_step (idx s) s (hidx_lo s) (hidx_hi s) y v,
      hσ_pts (idx s).castSucc y, hσNode_end_id _ _ y hy,
      hu_end _ y hy, hu_end _ y hy, U.map_diag, ContinuousLinearMap.id_apply]
  -- Verify σ_complex
  have hσNode_complex : ∀ (j : ℕ) (hj : j ≤ N) (y : PlaneCoord) (v : T.E),
      σNode j hj y ((m.stage.path.J (y 1)).endo (floerPoint m.stage.map y) v) =
        (m.stage.path.J (y 1)).endo (floerPoint (u (pts ⟨j, Nat.lt_succ_of_le hj⟩)) y)
          (σNode j hj y v) := by
    intro j
    induction j with
    | zero =>
      intro _ y v
      change (m.stage.path.J (y 1)).endo (floerPoint m.stage.map y) v =
        (m.stage.path.J (y 1)).endo (floerPoint (u (pts 0)) y) v
      rw [hpts_zero, hu0]
    | succ j ih =>
      intro hj y v
      rw [hσNode_succ j hj y, hσNode_succ j hj y, ih (Nat.le_of_succ_le hj) y v]
      exact U.map_complex (y 1) _ _
        (hinDom ⟨j, Nat.lt_of_succ_le hj⟩ (pts ⟨j + 1, Nat.succ_le_succ hj⟩)
          (hpts_mono (Nat.le_succ j)) le_rfl y) _
  have hσ_complex : ∀ (s : unitInterval) (y : PlaneCoord) (v : T.E),
      σ s y ((m.stage.path.J (y 1)).endo (floerPoint m.stage.map y) v) =
        (m.stage.path.J (y 1)).endo (floerPoint (u s) y) (σ s y v) := by
    intro s y v
    rw [hσ_step (idx s) s (hidx_lo s) (hidx_hi s) y,
      hσ_step (idx s) s (hidx_lo s) (hidx_hi s) y,
      hσ_pts (idx s).castSucc y]
    have hcmplx := hσNode_complex (idx s).1 (Nat.le_of_lt (idx s).2) y v
    dsimp only [Fin.castSucc, Fin.castAdd, Fin.castLE]
    rw [hcmplx]
    exact U.map_complex (y 1) _ _ (hinDom (idx s) s (hidx_lo s) (hidx_hi s) y) _
  -- Verify σ_symp
  have hσNode_symp : ∀ (j : ℕ) (hj : j ≤ N) (y : PlaneCoord) (v w : T.E),
      T.σ.omega (floerPoint (u (pts ⟨j, Nat.lt_succ_of_le hj⟩)) y)
          (σNode j hj y v) (σNode j hj y w) =
        T.σ.omega (floerPoint m.stage.map y) v w := by
    intro j
    induction j with
    | zero =>
      intro _ y v w
      change T.σ.omega (floerPoint (u (pts 0)) y) v w = T.σ.omega (floerPoint m.stage.map y) v w
      rw [hpts_zero, hu0]
    | succ j ih =>
      intro hj y v w
      rw [hσNode_succ j hj y v, hσNode_succ j hj y w]
      have hdom : (y 1, floerPoint (u (pts ⟨j, by omega⟩)) y,
          floerPoint (u (pts ⟨j + 1, Nat.succ_le_succ hj⟩)) y) ∈ U.dom :=
        hinDom ⟨j, Nat.lt_of_succ_le hj⟩ (pts ⟨j + 1, Nat.succ_le_succ hj⟩)
          (hpts_mono (Nat.le_succ j)) le_rfl y
      rw [U.map_symp (y 1) _ _ hdom]
      exact ih (Nat.le_of_succ_le hj) y v w
  have hσ_symp : ∀ (s : unitInterval) (y : PlaneCoord) (v w : T.E),
      T.σ.omega (floerPoint (u s) y) (σ s y v) (σ s y w) =
        T.σ.omega (floerPoint m.stage.map y) v w := by
    intro s y v w
    rw [hσ_step (idx s) s (hidx_lo s) (hidx_hi s) y v,
      hσ_step (idx s) s (hidx_lo s) (hidx_hi s) y w,
      hσ_pts (idx s).castSucc y]
    rw [U.map_symp (y 1) _ _ (hinDom (idx s) s (hidx_lo s) (hidx_hi s) y)]
    exact hσNode_symp (idx s).1 (Nat.le_of_lt (idx s).2) y v w
  -- Verify σ_smooth_in_y by induction on grid nodes j
  have hσNode_smooth : ∀ (j : ℕ) (hj : j ≤ N) (x₁ x₂ : T.M) (y₀ : PlaneCoord),
      floerPoint m.stage.map y₀ ∈ (extChartAt T.I x₁).source →
      floerPoint (u (pts ⟨j, Nat.lt_succ_of_le hj⟩)) y₀ ∈ (extChartAt T.I x₂).source →
      ContDiffAt ℝ ∞
        (fun y : PlaneCoord =>
          floerFibreCoord x₁ x₂ (floerPoint m.stage.map y)
            (floerPoint (u (pts ⟨j, Nat.lt_succ_of_le hj⟩)) y)
            (σNode j hj y).toContinuousLinearMap)
        y₀ := by
    intro j
    induction j with
    | zero =>
      intro _ x₁ x₂ y₀ h1 h2
      have hstep := contDiffAt_local_step m.stage.path U Umap hUmap_smooth
        (pts 0).1 (pts 0).1 x₁ x₂ y₀
        (by rw [hUmap_eq, hpts_zero, hu0]; exact h1)
        (by rw [hUmap_eq]; exact h2)
        (by rw [hUmap_eq]; exact U.diag_mem _ _)
      refine hstep.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      rw [hUmap_eq, hpts_zero, hu0, U.map_diag]
      change floerFibreCoord x₁ x₂ (floerPoint m.stage.map y) (floerPoint (u (pts 0)) y)
          (ContinuousLinearMap.id ℝ T.E) =
        floerFibreCoord x₁ x₂ (floerPoint m.stage.map y) (floerPoint m.stage.map y)
          (ContinuousLinearMap.id ℝ T.E)
      rw [hpts_zero, hu0]
    | succ j ih =>
      intro hj x₁ x₂ y₀ h1 h2
      let a_mid : T.M := floerPoint (u (pts ⟨j, by omega⟩)) y₀
      have hmid_src : floerPoint (u (pts ⟨j, by omega⟩)) y₀ ∈ (extChartAt T.I a_mid).source :=
        mem_extChartAt_source a_mid
      have hprev := ih (Nat.le_of_succ_le hj) x₁ a_mid y₀ h1 hmid_src
      have hstep := contDiffAt_local_step m.stage.path U Umap hUmap_smooth
        (pts ⟨j, by omega⟩).1 (pts ⟨j + 1, Nat.succ_le_succ hj⟩).1 a_mid x₂ y₀
        (by rw [hUmap_eq]; exact hmid_src)
        (by rw [hUmap_eq]; exact h2)
        (by
          rw [hUmap_eq, hUmap_eq]
          exact hinDom ⟨j, Nat.lt_of_succ_le hj⟩ (pts ⟨j + 1, Nat.succ_le_succ hj⟩)
            (hpts_mono (Nat.le_succ j)) le_rfl y₀)
      have hcomp_smooth : ContDiffAt ℝ ∞
          (fun y : PlaneCoord =>
            (floerFibreCoord a_mid x₂ (Umap ((pts ⟨j, by omega⟩).1, y))
              (Umap ((pts ⟨j + 1, Nat.succ_le_succ hj⟩).1, y))
              (U.map (y 1) (Umap ((pts ⟨j, by omega⟩).1, y))
                (Umap ((pts ⟨j + 1, Nat.succ_le_succ hj⟩).1, y)))).comp
            (floerFibreCoord x₁ a_mid (floerPoint m.stage.map y)
              (floerPoint (u (pts ⟨j, by omega⟩)) y)
              (σNode j (Nat.le_of_succ_le hj) y).toContinuousLinearMap))
          y₀ :=
        contDiffAt_clm_comp hstep hprev
      have hmid_cont : Continuous (fun y : PlaneCoord => floerPoint (u (pts ⟨j, by omega⟩)) y) := by
        have : (fun y : PlaneCoord => floerPoint (u (pts ⟨j, by omega⟩)) y) =
            fun y => Umap ((pts ⟨j, by omega⟩).1, y) := by
          ext y; exact (hUmap_eq _ y).symm
        rw [this]
        exact hUmap_smooth.continuous.comp (continuous_const.prod_mk continuous_id)
      have hev : (fun y : PlaneCoord =>
          floerFibreCoord x₁ x₂ (floerPoint m.stage.map y)
            (floerPoint (u (pts ⟨j + 1, Nat.succ_le_succ hj⟩)) y)
            (σNode (j + 1) hj y).toContinuousLinearMap)
          =ᶠ[𝓝 y₀]
          (fun y : PlaneCoord =>
            (floerFibreCoord a_mid x₂ (Umap ((pts ⟨j, by omega⟩).1, y))
              (Umap ((pts ⟨j + 1, Nat.succ_le_succ hj⟩).1, y))
              (U.map (y 1) (Umap ((pts ⟨j, by omega⟩).1, y))
                (Umap ((pts ⟨j + 1, Nat.succ_le_succ hj⟩).1, y)))).comp
            (floerFibreCoord x₁ a_mid (floerPoint m.stage.map y)
              (floerPoint (u (pts ⟨j, by omega⟩)) y)
              (σNode j (Nat.le_of_succ_le hj) y).toContinuousLinearMap)) := by
        filter_upwards [((isOpen_extChartAt_source a_mid).preimage hmid_cont).mem_nhds hmid_src]
          with y hy_mid
        rw [hUmap_eq, hUmap_eq]
        have hσ_eq : (σNode (j + 1) hj y).toContinuousLinearMap =
            (U.map (y 1) (floerPoint (u (pts ⟨j, by omega⟩)) y)
              (floerPoint (u (pts ⟨j + 1, Nat.succ_le_succ hj⟩)) y)).comp
              (σNode j (Nat.le_of_succ_le hj) y).toContinuousLinearMap := by
          ext v; exact hσNode_succ j hj y v
        rw [hσ_eq]
        exact floerFibreCoord_comp x₁ a_mid x₂ _ _ _ hy_mid _ _
      exact hcomp_smooth.congr_of_eventuallyEq hev
  have hσ_smooth_in_y : ∀ (s : unitInterval) (x₁ x₂ : T.M), ContDiffOn ℝ ∞
      (fun y : PlaneCoord =>
        floerFibreCoord x₁ x₂ (floerPoint m.stage.map y) (floerPoint (u s) y)
          (σ s y : T.E →L[ℝ] T.E))
      {y | floerPoint m.stage.map y ∈ (extChartAt T.I x₁).source ∧
        floerPoint (u s) y ∈ (extChartAt T.I x₂).source} := by
    intro s x₁ x₂ y₀ ⟨h1, h2⟩
    refine ContDiffAt.contDiffWithinAt ?_
    let i := idx s
    let a_mid : T.M := floerPoint (u (pts i.castSucc)) y₀
    have hmid_src : floerPoint (u (pts i.castSucc)) y₀ ∈ (extChartAt T.I a_mid).source :=
      mem_extChartAt_source a_mid
    have hprev := hσNode_smooth i.1 (Nat.le_of_lt i.2) x₁ a_mid y₀ h1 hmid_src
    have hstep := contDiffAt_local_step m.stage.path U Umap hUmap_smooth
      (pts i.castSucc).1 s.1 a_mid x₂ y₀
      (by rw [hUmap_eq]; exact hmid_src)
      (by rw [hUmap_eq]; exact h2)
      (by rw [hUmap_eq, hUmap_eq]; exact hinDom i s (hidx_lo s) (hidx_hi s) y₀)
    have hcomp_smooth : ContDiffAt ℝ ∞
        (fun y : PlaneCoord =>
          (floerFibreCoord a_mid x₂ (Umap ((pts i.castSucc).1, y)) (Umap (s.1, y))
            (U.map (y 1) (Umap ((pts i.castSucc).1, y)) (Umap (s.1, y)))).comp
          (floerFibreCoord x₁ a_mid (floerPoint m.stage.map y)
            (floerPoint (u (pts i.castSucc)) y)
            (σNode i.1 (Nat.le_of_lt i.2) y).toContinuousLinearMap))
        y₀ :=
      contDiffAt_clm_comp hstep hprev
    have hmid_cont : Continuous (fun y : PlaneCoord => floerPoint (u (pts i.castSucc)) y) := by
      have : (fun y : PlaneCoord => floerPoint (u (pts i.castSucc)) y) =
          fun y => Umap ((pts i.castSucc).1, y) := by
        ext y; exact (hUmap_eq _ y).symm
      rw [this]
      exact hUmap_smooth.continuous.comp (continuous_const.prod_mk continuous_id)
    have hev : (fun y : PlaneCoord =>
        floerFibreCoord x₁ x₂ (floerPoint m.stage.map y) (floerPoint (u s) y)
          (σ s y : T.E →L[ℝ] T.E))
        =ᶠ[𝓝 y₀]
        (fun y : PlaneCoord =>
          (floerFibreCoord a_mid x₂ (Umap ((pts i.castSucc).1, y)) (Umap (s.1, y))
            (U.map (y 1) (Umap ((pts i.castSucc).1, y)) (Umap (s.1, y)))).comp
          (floerFibreCoord x₁ a_mid (floerPoint m.stage.map y)
            (floerPoint (u (pts i.castSucc)) y)
            (σNode i.1 (Nat.le_of_lt i.2) y).toContinuousLinearMap)) := by
      filter_upwards [((isOpen_extChartAt_source a_mid).preimage hmid_cont).mem_nhds hmid_src]
        with y hy_mid
      rw [hUmap_eq, hUmap_eq]
      have hσ_eq : (σ s y : T.E →L[ℝ] T.E) =
          (U.map (y 1) (floerPoint (u (pts i.castSucc)) y) (floerPoint (u s) y)).comp
            (σNode i.1 (Nat.le_of_lt i.2) y).toContinuousLinearMap := by
        ext v
        change (σ s y) v = _
        rw [hσ_step i s (hidx_lo s) (hidx_hi s) y v, hσ_pts i.castSucc y]
        rfl
      rw [hσ_eq]
      exact floerFibreCoord_comp x₁ a_mid x₂ _ _ _ hy_mid _ _
    exact hcomp_smooth.congr_of_eventuallyEq hev
  -- Verify σ_continuous via finite closed cover by subintervals [pts i.castSucc, pts i.succ]
  have hσ_continuous : FloerFibreContinuous u σ := by
    intro x₁ x₂
    let S : Set (unitInterval × PlaneCoord) :=
      {z | floerPoint (u 0) z.2 ∈ (extChartAt T.I x₁).source ∧
        floerPoint (u z.1) z.2 ∈ (extChartAt T.I x₂).source}
    let F : unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) :=
      fun z => floerFibreCoord x₁ x₂ (floerPoint (u 0) z.2)
        (floerPoint (u z.1) z.2) (σ z.1 z.2 : T.E →L[ℝ] T.E)
    rw [continuousOn_iff_continuous_restrict]
    rw [continuous_iff_continuousOn_univ]
    let C : Fin N → Set S := fun i =>
      {z : S | pts i.castSucc ≤ z.1.1 ∧ z.1.1 ≤ pts i.succ}
    have hC_union : (⋃ i ∈ (Finset.univ : Finset (Fin N)), C i) = Set.univ := by
      ext ⟨⟨s, y⟩, hmem⟩
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, Set.mem_univ, iff_true]
      exact ⟨idx s, hidx_lo s, hidx_hi s⟩
    rw [← hC_union]
    refine continuousOn_biUnion_of_isClosed Finset.univ C (S.restrict F) ?_ ?_
    · intro i _
      have hcont_s : Continuous (fun z : S => z.1.1) :=
        continuous_fst.comp continuous_subtype_val
      exact isClosed_Icc.preimage hcont_s
    · intro i _ z₀ hz₀
      let a_mid : T.M := floerPoint (u (pts i.castSucc)) z₀.1.2
      have hmid_src : floerPoint (u (pts i.castSucc)) z₀.1.2 ∈ (extChartAt T.I a_mid).source :=
        mem_extChartAt_source a_mid
      have h1 : floerPoint m.stage.map z₀.1.2 ∈ (extChartAt T.I x₁).source := by
        simpa [hu0] using z₀.2.1
      have h2 : floerPoint (u z₀.1.1) z₀.1.2 ∈ (extChartAt T.I x₂).source := z₀.2.2
      have hprev_y : ContinuousAt
          (fun y : PlaneCoord =>
            floerFibreCoord x₁ a_mid (floerPoint m.stage.map y)
              (floerPoint (u (pts i.castSucc)) y)
              (σNode i.1 (Nat.le_of_lt i.2) y).toContinuousLinearMap)
          z₀.1.2 :=
        (hσNode_smooth i.1 (Nat.le_of_lt i.2) x₁ a_mid z₀.1.2 h1 hmid_src).continuousAt
      have hprev_z : ContinuousAt
          (fun z : unitInterval × PlaneCoord =>
            floerFibreCoord x₁ a_mid (floerPoint m.stage.map z.2)
              (floerPoint (u (pts i.castSucc)) z.2)
              (σNode i.1 (Nat.le_of_lt i.2) z.2).toContinuousLinearMap)
          z₀.1 :=
        hprev_y.comp continuous_snd.continuousAt
      have hstep_z : ContinuousAt
          (fun z : unitInterval × PlaneCoord =>
            floerFibreCoord a_mid x₂ (Umap ((pts i.castSucc).1, z.2)) (Umap (z.1.1, z.2))
              (U.map (z.2 1) (Umap ((pts i.castSucc).1, z.2)) (Umap (z.1.1, z.2))))
          z₀.1 :=
        continuousAt_local_step_joint m.stage.path U Umap hUmap_smooth.continuous
          (pts i.castSucc).1 a_mid x₂ z₀.1
          (by rw [hUmap_eq]; exact hmid_src)
          (by rw [hUmap_eq]; exact h2)
          (by rw [hUmap_eq, hUmap_eq]; exact hinDom i z₀.1.1 hz₀.1 hz₀.2 z₀.1.2)
      let G : unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) := fun z =>
        (floerFibreCoord a_mid x₂ (Umap ((pts i.castSucc).1, z.2)) (Umap (z.1.1, z.2))
          (U.map (z.2 1) (Umap ((pts i.castSucc).1, z.2)) (Umap (z.1.1, z.2)))).comp
        (floerFibreCoord x₁ a_mid (floerPoint m.stage.map z.2)
          (floerPoint (u (pts i.castSucc)) z.2)
          (σNode i.1 (Nat.le_of_lt i.2) z.2).toContinuousLinearMap)
      have hG_cont : ContinuousAt (S.restrict G) z₀ :=
        (continuousAt_clm_comp hstep_z hprev_z).comp continuous_subtype_val.continuousAt
      have hmid_cont : Continuous (fun z : S => floerPoint (u (pts i.castSucc)) z.1.2) := by
        have : (fun z : S => floerPoint (u (pts i.castSucc)) z.1.2) =
            fun z => Umap ((pts i.castSucc).1, z.1.2) := by
          ext z; exact (hUmap_eq _ z.1.2).symm
        rw [this]
        exact hUmap_smooth.continuous.comp
          (continuous_const.prod_mk (continuous_snd.comp continuous_subtype_val))
      have hev : S.restrict F =ᶠ[𝓝[C i] z₀] S.restrict G := by
        have hopen_mid : IsOpen {z : S | floerPoint (u (pts i.castSucc)) z.1.2 ∈ (extChartAt T.I a_mid).source} :=
          (isOpen_extChartAt_source a_mid).preimage hmid_cont
        filter_upwards [nhdsWithin_le_nhds (hopen_mid.mem_nhds hmid_src), self_mem_nhdsWithin]
          with z hz_mid hz_C
        change floerFibreCoord x₁ x₂ (floerPoint (u 0) z.1.2) (floerPoint (u z.1.1) z.1.2)
            (σ z.1.1 z.1.2 : T.E →L[ℝ] T.E) = G z.1
        dsimp only [G]
        rw [hUmap_eq, hUmap_eq, hu0]
        have hσ_eq : (σ z.1.1 z.1.2 : T.E →L[ℝ] T.E) =
            (U.map (z.1.2 1) (floerPoint (u (pts i.castSucc)) z.1.2)
              (floerPoint (u z.1.1) z.1.2)).comp
              (σNode i.1 (Nat.le_of_lt i.2) z.1.2).toContinuousLinearMap := by
          ext v
          change (σ z.1.1 z.1.2) v = _
          rw [hσ_step i z.1.1 hz_C.1 hz_C.2 z.1.2 v, hσ_pts i.castSucc z.1.2]
          rfl
        rw [hσ_eq]
        exact floerFibreCoord_comp x₁ a_mid x₂ _ _ _ hz_mid _ _
      exact hG_cont.continuousWithinAt.congr_of_eventuallyEq hev
        (hev.self_of_nhdsWithin hz₀)
  exact ⟨{
    U := U
    N := N
    hN := hN
    pts := pts
    pts_zero := hpts_zero
    pts_last := hpts_last
    pts_mono := hpts_mono
    σ := σ
    σ_zero := hσ_zero
    σ_periodic := hσ_periodic
    σ_end_id := hσ_end_id
    σ_complex := hσ_complex
    σ_symp := hσ_symp
    σ_continuous := hσ_continuous
    σ_smooth_in_y := hσ_smooth_in_y
    inDom := hinDom
    σ_step := hσ_step
  }⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Field
end

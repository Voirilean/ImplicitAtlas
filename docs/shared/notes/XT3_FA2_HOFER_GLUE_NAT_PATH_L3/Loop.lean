import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.Band
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3

open Set Filter Topology MeasureTheory
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open scoped Manifold

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap

attribute [local instance] FloerDataFamily.normedWs FloerDataFamily.spaceWs
  FloerDataFamily.normedYs FloerDataFamily.spaceYs
variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
  {m n : FloerModelledDatum T p q k δ} {t : FloerTransport m n}

-- Rebase the fibre transport as in Coherence.FamilyOps.floerFibreContinuous_rev
-- with an arbitrary continuous change of parameters.
private theorem continuous_floerPoint (u : FloerCylinderMap T p q) :
    Continuous (floerPoint u) :=
  Tube.outward_cont u true

theorem fibre_reparam (γ : unitInterval → unitInterval) (hγ : Continuous γ) (u : unitInterval → FloerCylinderMap T p q)
    (σ : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E))
    (hσ : FloerFibreContinuous u σ) :
    FloerFibreContinuous (fun t => u (γ t))
      (fun t y => (σ (γ 0) y).symm.trans (σ (γ t) y)) := by
  haveI := T.σ.finite
  haveI : T2Space T.E := t2Space_of_normed
  haveI : CompleteSpace T.E := FiniteDimensional.complete ℝ T.E
  intro x₁ x₂ z₀ hz₀
  let x₀ : T.M := floerPoint (u 0) z₀.2
  let U : Set (unitInterval × PlaneCoord) :=
    {z | floerPoint (u 0) z.2 ∈ (extChartAt T.I x₀).source}
  have hU_open : IsOpen U :=
    (isOpen_extChartAt_source x₀).preimage ((continuous_floerPoint (u 0)).comp continuous_snd)
  have hz₀U : z₀ ∈ U := mem_extChartAt_source x₀
  let S : Set (unitInterval × PlaneCoord) :=
    {z | floerPoint (u (γ 0)) z.2 ∈ (extChartAt T.I x₁).source ∧
      floerPoint (u (γ z.1)) z.2 ∈ (extChartAt T.I x₂).source}
  let g₁ : unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) :=
    fun z => floerFibreCoord x₀ x₁ (floerPoint (u 0) z.2) (floerPoint (u (γ 0)) z.2) (σ (γ 0) z.2)
  let g₂ : unitInterval × PlaneCoord → (T.E →L[ℝ] T.E) :=
    fun z => floerFibreCoord x₀ x₂ (floerPoint (u 0) z.2)
      (floerPoint (u (γ z.1)) z.2) (σ (γ z.1) z.2)
  have hg₁ : ContinuousWithinAt g₁ S z₀ := by
    let φ : unitInterval × PlaneCoord → unitInterval × PlaneCoord := fun z => (γ 0, z.2)
    have hmap : Continuous φ := continuous_const.prod_mk continuous_snd
    have hsub : MapsTo φ (S ∩ U)
        {z | floerPoint (u 0) z.2 ∈ (extChartAt T.I x₀).source ∧
          floerPoint (u z.1) z.2 ∈ (extChartAt T.I x₁).source} := by
      rintro z ⟨hzS, hzU⟩
      exact ⟨hzU, by simpa [S] using hzS.1⟩
    have hc : ContinuousWithinAt g₁ (S ∩ U) z₀ :=
      (hσ x₀ x₁ (φ z₀) (hsub ⟨hz₀, hz₀U⟩)).comp hmap.continuousWithinAt hsub
    exact hc.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hU_open.mem_nhds hz₀U)))
  have hg₂ : ContinuousWithinAt g₂ S z₀ := by
    let φ : unitInterval × PlaneCoord → unitInterval × PlaneCoord := fun z => (γ z.1, z.2)
    have hmap : Continuous φ := (hγ.comp continuous_fst).prod_mk continuous_snd
    have hsub : MapsTo φ (S ∩ U)
        {z | floerPoint (u 0) z.2 ∈ (extChartAt T.I x₀).source ∧
          floerPoint (u z.1) z.2 ∈ (extChartAt T.I x₂).source} := by
      rintro z ⟨hzS, hzU⟩
      exact ⟨hzU, hzS.2⟩
    have hc : ContinuousWithinAt g₂ (S ∩ U) z₀ :=
      (hσ x₀ x₂ (φ z₀) (hsub ⟨hz₀, hz₀U⟩)).comp hmap.continuousWithinAt hsub
    exact hc.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hU_open.mem_nhds hz₀U)))
  have hunit : IsUnit (g₁ z₀) :=
    (floerFibreCoord_inv' x₀ x₁ (floerPoint (u 0) z₀.2) (floerPoint (u (γ 0)) z₀.2)
      hz₀U (by simpa [S] using hz₀.1) (σ (γ 0) z₀.2)).1
  have hg₁_inv : ContinuousWithinAt (fun z => Ring.inverse (g₁ z)) S z₀ := by
    rcases hunit with ⟨u₀, hu₀⟩
    have hcont : ContinuousAt Ring.inverse (g₁ z₀) :=
      hu₀ ▸ NormedRing.inverse_continuousAt u₀
    exact hcont.comp_continuousWithinAt hg₁
  have hprod : ContinuousWithinAt (fun z => (g₂ z).comp (Ring.inverse (g₁ z))) S z₀ :=
    hg₂.mul hg₁_inv
  refine hprod.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hU_open.mem_nhds hz₀U))] with z hz
    have hz1 : floerPoint (u (γ 0)) z.2 ∈ (extChartAt T.I x₁).source := by
      simpa [S] using hz.1.1
    have hinv := (floerFibreCoord_inv' x₀ x₁ (floerPoint (u 0) z.2) (floerPoint (u (γ 0)) z.2)
      hz.2 hz1 (σ (γ 0) z.2)).2
    have hcomp := floerFibreCoord_comp' x₁ x₀ x₂
      (floerPoint (u (γ 0)) z.2) (floerPoint (u 0) z.2) (floerPoint (u (γ z.1)) z.2)
      hz.2 ((σ (γ 0) z.2).symm : T.E →L[ℝ] T.E) (σ (γ z.1) z.2 : T.E →L[ℝ] T.E)
    simpa only [g₁, g₂, hinv] using hcomp
  · have hz1 : floerPoint (u (γ 0)) z₀.2 ∈ (extChartAt T.I x₁).source := by
      simpa [S] using hz₀.1
    have hinv := (floerFibreCoord_inv' x₀ x₁ (floerPoint (u 0) z₀.2) (floerPoint (u (γ 0)) z₀.2)
      hz₀U hz1 (σ (γ 0) z₀.2)).2
    have hcomp := floerFibreCoord_comp' x₁ x₀ x₂
      (floerPoint (u (γ 0)) z₀.2) (floerPoint (u 0) z₀.2) (floerPoint (u (γ z₀.1)) z₀.2)
      hz₀U ((σ (γ 0) z₀.2).symm : T.E →L[ℝ] T.E) (σ (γ z₀.1) z₀.2 : T.E →L[ℝ] T.E)
    simpa only [g₁, g₂, hinv] using hcomp

variable (F : FloerDataFamily m n t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1))
  (γ : unitInterval → unitInterval)

def loopFamily (hγ : Continuous γ) (he : γ 1 = γ 0) :
    FloerDataFamily (datum t F (γ 0)) (datum t F (γ 0)) t.W t.Y
      (F.Φ (γ 0)).symm (F.Ψ (γ 0)).symm (F.Φ (γ 0)).symm (F.Ψ (γ 0)).symm
      (fun s => (t.path (γ s)).1) where
  weight s := F.weight (γ s)
  continuous_weight := F.continuous_weight.comp hγ
  weight_zero := rfl
  weight_one := congrArg _ he
  R := F.R
  stage s := F.stage (γ s)
  path_zero := rfl
  map_zero := rfl
  path_one := by dsimp only; rw [he]; rfl
  map_one := by dsimp only; rw [he]; rfl
  minWeight := F.minWeight
  minWeight_pos := F.minWeight_pos
  minWeight_le t := F.minWeight_le (γ t)
  continuous_data := by
    letI : TopologicalSpace (FloerPair T p q) :=
      TopologicalSpace.generateFrom
        {s | FloerBasic (T := T) (p := p) (q := q) k F.minWeight (fun _ => Set.univ) 0 s}
    exact F.continuous_data.comp hγ
  Ws t := F.Ws (γ t)
  normedWs t := F.normedWs (γ t)
  spaceWs t := F.spaceWs (γ t)
  Ys t := F.Ys (γ t)
  normedYs t := F.normedYs (γ t)
  spaceYs t := F.spaceYs (γ t)
  src t := F.src (γ t)
  tgt t := F.tgt (γ t)
  op t := F.op (γ t)
  models t := F.models (γ t)
  Φ t := F.Φ (γ t)
  Ψ t := F.Ψ (γ t)
  srcTransport t y := (F.srcTransport (γ 0) y).symm.trans (F.srcTransport (γ t) y)
  tgtTransport t y := (F.tgtTransport (γ 0) y).symm.trans (F.tgtTransport (γ t) y)
  srcTransport_zero y := by
    dsimp only
    ext v
    exact (F.srcTransport (γ 0) y).apply_symm_apply v
  tgtTransport_zero y := by
    dsimp only
    ext v
    exact (F.tgtTransport (γ 0) y).apply_symm_apply v
  continuous_srcTransport :=
    fibre_reparam γ hγ (fun t => (F.stage t).map) F.srcTransport F.continuous_srcTransport
  continuous_tgtTransport :=
    fibre_reparam γ hγ (fun t => (F.stage t).map) F.tgtTransport F.continuous_tgtTransport
  src_rep t w ξ hξ := by
    letI := F.normedWs
    letI := F.spaceWs
    dsimp only at hξ ⊢
    obtain ⟨ξ₀, hξ₀⟩ := (F.src 0).isRealization.exists_rep (F.Φ 0 w)
    have h1 := F.src_rep (γ 0) w ξ₀ hξ₀
    have hae := sourceModel_rel_ae_eq (F.src (γ 0)) h1 hξ
    have ht := F.src_rep (γ t) w ξ₀ hξ₀
    refine sourceModel_rel_of_ae (F.src (γ t)) ht ?_
    filter_upwards [hae] with y hy
    change F.srcTransport (γ t) y (ξ₀ y) =
      F.srcTransport (γ t) y ((F.srcTransport (γ 0) y).symm (ξ y))
    rw [← hy, (F.srcTransport (γ 0) y).symm_apply_apply]
  tgt_rep t w η hη := by
    letI := F.normedYs
    letI := F.spaceYs
    dsimp only at hη ⊢
    obtain ⟨η₀, hη₀⟩ := (F.tgt 0).isRealization.exists_rep (F.Ψ 0 w)
    have h1 := F.tgt_rep (γ 0) w η₀ hη₀
    have hae := targetModel_rel_ae_eq (F.tgt (γ 0)) h1 hη
    have ht := F.tgt_rep (γ t) w η₀ hη₀
    refine targetModel_rel_of_ae (F.tgt (γ t)) ht ?_
    filter_upwards [hae] with y hy
    ext v
    change F.tgtTransport (γ t) y (η₀ y v) =
      F.tgtTransport (γ t) y ((F.tgtTransport (γ 0) y).symm (η y v))
    have hyv : F.tgtTransport (γ 0) y (η₀ y v) = η y v := congrArg (fun L => L v) hy
    rw [← hyv, (F.tgtTransport (γ 0) y).symm_apply_apply]

  entry_rep w ξ h := by
    dsimp only
    exact Eq.mpr (congrArg (fun v : F.Ws (γ 0) => (F.src (γ 0)).rel v ξ)
      ((F.Φ (γ 0)).apply_symm_apply w)) h
  exit_rep w η h := by
    dsimp only
    exact Eq.mpr (congrArg (fun v : F.Ys (γ 0) => (F.tgt (γ 0)).rel v η)
      ((F.Ψ (γ 0)).apply_symm_apply w)) h
  entry_rep' w ξ h := by
    dsimp only
    rw [he]
    exact Eq.mpr (congrArg (fun v : F.Ws (γ 0) => (F.src (γ 0)).rel v ξ)
      ((F.Φ (γ 0)).apply_symm_apply w)) h
  exit_rep' w η h := by
    dsimp only
    rw [he]
    exact Eq.mpr (congrArg (fun v : F.Ys (γ 0) => (F.tgt (γ 0)).rel v η)
      ((F.Ψ (γ 0)).apply_symm_apply w)) h
  path_eq s := F.path_eq (γ s)

def loopTransport (hγ : Continuous γ) (he : γ 1 = γ 0) : FloerTransport (datum t F (γ 0)) (datum t F (γ 0)) where
  W := t.W
  Y := t.Y
  entry := (F.Φ (γ 0)).symm
  exit := (F.Ψ (γ 0)).symm
  entry' := (F.Φ (γ 0)).symm
  exit' := (F.Ψ (γ 0)).symm
  conj := conjOfEquiv _ _ _ (datum t F (γ 0)).fredholm
  conj' := conjOfEquiv _ _ _ (datum t F (γ 0)).fredholm
  path := { toFun := fun s => t.path (γ s)
            continuous_toFun := t.path.continuous.comp hγ
            source' := Subtype.ext (F.path_eq _)
            target' := Subtype.ext (by dsimp only; rw [he]; exact F.path_eq _) }
  geometric := ⟨loopFamily F γ hγ he⟩

/-- A small loop about any parameter exhausts a relative neighborhood and
admits a continuous local right inverse, including at the endpoints. -/
theorem localize (a : unitInterval) {V : Set unitInterval} (hV : V ∈ 𝓝 a) :
    ∃ γ : unitInterval → unitInterval, Continuous γ ∧ γ 0 = a ∧ γ 1 = γ 0 ∧
      (∀ s, γ s ∈ V) ∧ ∃ σ : unitInterval → unitInterval,
        Continuous σ ∧ (∀ᶠ s in 𝓝 a, γ (σ s) = s) := by
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hV
  let r := min (ε/2) (1/8)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr' : r ≤ 1/8 := min_le_right _ _
  have hrε : r < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  let h : unitInterval → ℝ := fun s => min (1-s.val) (max (-s.val) (s.val - 1/2))
  let d : unitInterval → ℝ := fun s => min r (max (-r) (h s))
  let clip : ℝ → unitInterval := fun x => ⟨min 1 (max 0 x),
    le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hc : Continuous clip := by unfold clip; fun_prop
  have hc' (b : unitInterval) : clip b = b := Subtype.ext
    ((congrArg (min 1) (max_eq_right b.property.1)).trans (min_eq_right b.property.2))
  let γ := fun s => clip (a.val + d s)
  let σ : unitInterval → unitInterval := fun s => clip (1/2 + s.val - a.val)
  have hzero : γ 0 = a := by
    have h0 : h 0 = 0 := by norm_num [h]
    simp only [γ,d,h0,max_eq_right (neg_nonpos.mpr hr.le),min_eq_right hr.le,add_zero,hc']
  refine ⟨γ, by unfold γ d h; fun_prop, hzero, ?_, ?_, σ, by unfold σ; fun_prop, ?_⟩
  · have h1 : h 1 = 0 := by norm_num [h]
    rw [hzero]
    simp only [γ,d,h1,max_eq_right (neg_nonpos.mpr hr.le),min_eq_right hr.le,add_zero,hc']
  · intro s
    apply hsub
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    have hu : d s ≤ r := min_le_left _ _
    have hl : -r ≤ d s := le_min (by linarith) (le_max_left _ _)
    change -ε < min 1 (max 0 (a.val + d s)) - a.val ∧ min 1 (max 0 (a.val + d s)) - a.val < ε
    rcases a.property with ⟨h0,h1⟩
    constructor
    · rw [lt_sub_iff_add_lt, lt_min_iff]
      exact ⟨by linarith, lt_max_of_lt_right (by linarith)⟩
    · rw [sub_lt_iff_lt_add]
      exact lt_of_le_of_lt (min_le_right _ _) (max_lt (by linarith) (by linarith))
  · filter_upwards [Metric.ball_mem_nhds a hr] with s hs
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt] at hs
    have hs' : (σ s).val = 1/2 + s.val - a.val := by
      change min 1 (max 0 _) = _
      rw [max_eq_right (by linarith), min_eq_right (by linarith)]
    have hd : d (σ s) = s.val - a.val := by
      have hh : h (σ s) = s.val - a.val := by
        unfold h
        rw [hs',max_eq_right (by linarith),min_eq_right (by linarith)]
        ring
      unfold d
      rw [hh, max_eq_right hs.1.le, min_eq_right hs.2.le]
    unfold γ
    rw [hd, show a.val + (s.val - a.val) = s.val by ring, hc']

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3
end

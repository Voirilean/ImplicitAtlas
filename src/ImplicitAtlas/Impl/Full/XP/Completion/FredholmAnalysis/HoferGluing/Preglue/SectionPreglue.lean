import ImplicitAtlas.Specs.Full.EL.FloerHoferOrientation
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.SobolevHelpers
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.FamilyOps
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage.PointEval
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models.Local
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel.Glue

/-!
# Section pregluing `preglue : m₁.W × m₂.W →ₗ[ℝ] glued.W`

For any `glued : FloerModelledDatum T p r k δ` whose underlying map agrees with the shifted maps
of `m₁` on `s ≥ 1` and `m₂` on `s ≤ -1`, constructs the linear pregluing map
`preglue : m₁.W × m₂.W →ₗ[ℝ] glued.W` realized on representatives by
`y ↦ floerCut (y 1) • ξ₁ (y + shift) + floerCut (-(y 1)) • ξ₂ (y - shift)` where `shift = !₂[0, -L]`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
  (sourceSpace sourceSpace_sub)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
  (sourceModel_rel_ae_eq)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
  (canonicalPatch)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models
  (isChartSobolev_of_compact_local)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel
  (isChartSobolevVec_zero)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped Manifold ContDiff

section SectionPreglue

variable {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- The canonical shift vector `!₂[0, -L]`. -/
def preglueShift (L : ℝ) : PlaneCoord := !₂[0, -L]

/-- The pointwise representative formula for section pregluing. -/
def preglueRep (L : ℝ) (ξ₁ ξ₂ : PlaneCoord → T.E) (y : PlaneCoord) : T.E :=
  floerCut (y 1) • ξ₁ (y + preglueShift L) + floerCut (-(y 1)) • ξ₂ (y - preglueShift L)

theorem contDiff_floerCut : ContDiff ℝ ∞ floerCut :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

theorem floerCut_zero_of_le_one {x : ℝ} (hx : x ≤ 1) : floerCut x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem floerCut_one_of_two_le {x : ℝ} (hx : 2 ≤ x) : floerCut x = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Build a `FloerNormChoice` for `glued` using the outer tubes of `m₁` (positive end) and `m₂`
(negative end) and a sufficiently large cut `M`. -/
private def mkGluedNormChoice (m₁ : FloerModelledDatum T p q k δ)
    (m₂ : FloerModelledDatum T q r k δ) (glued : FloerModelledDatum T p r k δ)
    (L : ℝ) (_hL : 0 ≤ L)
    (hmap_pos : ∀ (t : FloerTime) (s : ℝ), 1 ≤ s → glued.stage.map.u (t, s) = m₁.stage.map.u (t, s - L))
    (hmap_neg : ∀ (t : FloerTime) (s : ℝ), s ≤ -1 → glued.stage.map.u (t, s) = m₂.stage.map.u (t, s + L)) :
    { c' : FloerNormChoice glued.stage.includeData.1.raw //
      max 2 (max (m₁.src.choice.cut + L) (m₂.src.choice.cut + L)) ≤ c'.cut ∧
      c'.tube true = m₁.src.choice.tube true ∧
      c'.tube false = m₂.src.choice.tube false } := by
  let x := glued.stage.includeData.1
  let M : ℝ := max 2 (max (m₁.src.choice.cut + L) (m₂.src.choice.cut + L))
  have hM0 : 0 ≤ M := le_trans (by norm_num) (le_max_left _ _)
  let K : Set PlaneCoord := {y : PlaneCoord | 0 ≤ y 0 ∧ y 0 ≤ 1 ∧ |y 1| ≤ M}
  have hKc : IsCompact K := by
    let e : PlaneCoord ≃L[ℝ] (ℝ × ℝ) :=
      { toFun := fun y => (y 0, y 1)
        invFun := fun z => z.1 • planeDir 0 + z.2 • planeDir 1
        left_inv := fun y => by ext i; fin_cases i <;> simp [planeDir]
        right_inv := fun z => by ext <;> simp [planeDir]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        continuous_toFun := (EuclideanSpace.proj (0 : Fin 2)).continuous.prod_mk
          (EuclideanSpace.proj (1 : Fin 2)).continuous
        continuous_invFun := (continuous_fst.smul continuous_const).add
          (continuous_snd.smul continuous_const) }
    have hKeq : K = e.symm '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-M) M) := by
      ext y
      constructor
      · intro hy
        refine ⟨(y 0, y 1), ⟨⟨hy.1, hy.2.1⟩, abs_le.mp hy.2.2⟩, e.left_inv y⟩
      · rintro ⟨z, ⟨⟨h0, h1⟩, h2, h3⟩, rfl⟩
        have hz0 : (e.symm z) 0 = z.1 := by
          change (z.1 • planeDir 0 + z.2 • planeDir 1) 0 = z.1; simp [planeDir]
        have hz1 : (e.symm z) 1 = z.2 := by
          change (z.1 • planeDir 0 + z.2 • planeDir 1) 1 = z.2; simp [planeDir]
        exact ⟨by linarith, by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    rw [hKeq]
    exact (isCompact_Icc.prod isCompact_Icc).image e.symm.continuous
  have hcov := hKc.elim_finite_subcover (fun y : PlaneCoord => (canonicalPatch x y).1.region)
    (fun y => (canonicalPatch x y).1.isOpen_region)
    (fun y _ => Set.mem_iUnion.mpr ⟨y, (canonicalPatch x y).2⟩)
  let t := Classical.choose hcov
  have ht := Classical.choose_spec hcov
  let eqv := t.equivFin
  let c' : FloerNormChoice x.raw :=
    { cut := M
      zero_le_cut := hM0
      tube := fun b => match b with
        | true => m₁.src.choice.tube true
        | false => m₂.src.choice.tube false
      inTube := fun b y hy => by
        cases b with
        | true =>
          have h1 : 1 ≤ y 1 := by
            have := (le_max_left 2 _).trans hy
            linarith
          have hcut : m₁.src.choice.cut ≤ y 1 - L := by
            have := ((le_max_left _ _).trans (le_max_right 2 _)).trans hy
            linarith
          have hpt : glued.stage.map.outward true y = m₁.stage.map.outward true (y + preglueShift L) := by
            change glued.stage.map.u ((y 0 : FloerTime), y 1) =
              m₁.stage.map.u (((y + preglueShift L) 0 : FloerTime), (y + preglueShift L) 1)
            have h0 : (y + preglueShift L) 0 = y 0 := by simp [preglueShift]
            have h1' : (y + preglueShift L) 1 = y 1 - L := by simp [preglueShift]; ring
            rw [h0, h1', hmap_pos _ _ h1]
          have h0 : (y + preglueShift L) 0 = y 0 := by simp [preglueShift]
          have h1' : (y + preglueShift L) 1 = y 1 - L := by simp [preglueShift]; ring
          change glued.stage.map.outward true y ∈ (m₁.src.choice.tube true).image (y 0 : FloerTime)
          rw [hpt, ← h0]
          exact m₁.src.choice.inTube true (y + preglueShift L) (by rw [h1']; exact hcut)
        | false =>
          have h1 : -(y 1) ≤ -1 := by
            have := (le_max_left 2 _).trans hy
            linarith
          have hcut : m₂.src.choice.cut ≤ y 1 - L := by
            have := ((le_max_right _ _).trans (le_max_right 2 _)).trans hy
            linarith
          have h0 : (y + preglueShift L) 0 = y 0 := by simp [preglueShift]
          have h1' : (y + preglueShift L) 1 = y 1 - L := by simp [preglueShift]; ring
          have hpt : glued.stage.map.outward false y = m₂.stage.map.outward false (y + preglueShift L) := by
            change glued.stage.map.u ((y 0 : FloerTime), -(y 1)) =
              m₂.stage.map.u (((y + preglueShift L) 0 : FloerTime), -((y + preglueShift L) 1))
            rw [h0, h1', hmap_neg _ _ h1]
            congr 2; ring
          change glued.stage.map.outward false y ∈ (m₂.src.choice.tube false).image (y 0 : FloerTime)
          rw [hpt, ← h0]
          exact m₂.src.choice.inTube false (y + preglueShift L) (by rw [h1']; exact hcut)
      m := t.card
      patch := fun j => (canonicalPatch x (eqv.symm j).val).1
      covers := fun y hy => by
        obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.mp (ht hy)
        refine Set.mem_iUnion.mpr ⟨eqv ⟨z, hz⟩, ?_⟩
        have hsub : (eqv.symm (eqv ⟨z, hz⟩)).val = z := congrArg Subtype.val (eqv.symm_apply_apply ⟨z, hz⟩)
        change y ∈ (canonicalPatch x (eqv.symm (eqv ⟨z, hz⟩)).val).1.region
        rw [hsub]
        exact hyz }
  exact ⟨c', le_rfl, rfl, rfl⟩

/-- `preglueRep L ξ₁ ξ₂` belongs to `glued.src.choice.sourceCarrier` whenever `ξ₁` and `ξ₂`
belong to the source carriers of `m₁` and `m₂`. -/
theorem preglueRep_mem_sourceCarrier (m₁ : FloerModelledDatum T p q k δ)
    (m₂ : FloerModelledDatum T q r k δ) (glued : FloerModelledDatum T p r k δ)
    (L : ℝ) (hL : 0 ≤ L)
    (hmap_pos : ∀ (t : FloerTime) (s : ℝ), 1 ≤ s → glued.stage.map.u (t, s) = m₁.stage.map.u (t, s - L))
    (hmap_neg : ∀ (t : FloerTime) (s : ℝ), s ≤ -1 → glued.stage.map.u (t, s) = m₂.stage.map.u (t, s + L))
    {ξ₁ : FloerAlong m₁.stage.includeData.1.raw} {ξ₂ : FloerAlong m₂.stage.includeData.1.raw}
    (hξ₁ : ξ₁ ∈ m₁.src.choice.sourceCarrier) (hξ₂ : ξ₂ ∈ m₂.src.choice.sourceCarrier) :
    preglueRep L ξ₁ ξ₂ ∈ glued.src.choice.sourceCarrier := by
  let c'pack := mkGluedNormChoice m₁ m₂ glued L hL hmap_pos hmap_neg
  let c' := c'pack.1
  have hM : max 2 (max (m₁.src.choice.cut + L) (m₂.src.choice.cut + L)) ≤ c'.cut := c'pack.2.1
  have ht_pos : c'.tube true = m₁.src.choice.tube true := c'pack.2.2.1
  have ht_neg : c'.tube false = m₂.src.choice.tube false := c'pack.2.2.2
  -- Show membership in `c'.sourceCarrier`, then transfer via `sourceSpace_sub`
  have hmem_c' : preglueRep L ξ₁ ξ₂ ∈ c'.sourceCarrier := by
    refine ⟨?_, ?_, ?_⟩
    · -- 1. `IsPeriodicAE`
      have h1 : ∀ᵐ y : PlaneCoord, ξ₁ (y + preglueShift L + planeDir 0) = ξ₁ (y + preglueShift L) :=
        (measurePreserving_add_right volume (preglueShift L)).quasiMeasurePreserving.ae hξ₁.1
      have h2 : ∀ᵐ y : PlaneCoord, ξ₂ (y + (-preglueShift L) + planeDir 0) = ξ₂ (y + (-preglueShift L)) :=
        (measurePreserving_add_right volume (-preglueShift L)).quasiMeasurePreserving.ae hξ₂.1
      filter_upwards [h1, h2] with y hy1 hy2
      have hy1' : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
      have hc1 : y + planeDir 0 + preglueShift L = y + preglueShift L + planeDir 0 := by abel
      have hc2 : y + planeDir 0 - preglueShift L = y + (-preglueShift L) + planeDir 0 := by
        simp only [sub_eq_add_neg]; abel
      have hc2' : y - preglueShift L = y + (-preglueShift L) := sub_eq_add_neg _ _
      simp only [preglueRep, hy1', hc1, hc2, hc2', hy1, hy2]
    · -- 2. `IsLocalSobolev k`
      intro P i
      refine isChartSobolev_of_compact_local P.isOpen_region P.isCompact_closure fun y₀ hy₀ => ?_
      by_cases hmid : |y₀ 1| < 1
      · obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1
          (isOpen_lt (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).continuous.abs continuous_const) y₀ hmid
        refine ⟨ball y₀ r₀, isOpen_ball, mem_ball_self hr₀, ?_⟩
        have hzero : (fun y => P.expr (preglueRep L ξ₁ ξ₂) y i) =ᵐ[volume.restrict (ball y₀ r₀)]
            fun _ => (0 : ℝ) := by
          filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
          have habs : |y 1| < 1 := hball hy
          have h1 : floerCut (y 1) = 0 := floerCut_zero_of_le_one (abs_lt.1 habs).2.le
          have h2 : floerCut (-(y 1)) = 0 := floerCut_zero_of_le_one (by linarith [(abs_lt.1 habs).1])
          simp [FloerPatch.expr, preglueRep, h1, h2]
        obtain ⟨G, hG⟩ := isChartSobolevVec_zero (ι := Fin 1) (ball y₀ r₀) k 0
        refine ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ _ hzero _).2 (hG ab hab).1, (hG ab hab).2⟩⟩
      · have hge : 1 ≤ |y₀ 1| := not_lt.1 hmid
        by_cases hpos : 0 ≤ y₀ 1
        · -- Positive side: `y₀ 1 ≥ 1`
          let baseM : T.M := P.base
          have hy₀1 : 1 ≤ y₀ 1 := by rwa [abs_of_nonneg hpos] at hge
          have hpt₀ : m₁.stage.map.outward true (y₀ + preglueShift L) ∈ (extChartAt T.I baseM).source := by
            have h0 : (y₀ + preglueShift L) 0 = y₀ 0 := by simp [preglueShift]
            have h1 : (y₀ + preglueShift L) 1 = y₀ 1 - L := by simp [preglueShift]; ring
            have heq : glued.stage.map.outward true y₀ = m₁.stage.map.outward true (y₀ + preglueShift L) := by
              change glued.stage.map.u ((y₀ 0 : FloerTime), y₀ 1) =
                m₁.stage.map.u (((y₀ + preglueShift L) 0 : FloerTime), (y₀ + preglueShift L) 1)
              rw [h0, h1, hmap_pos _ _ hy₀1]
            rw [← heq]
            exact P.inPatch hy₀
          have hopen : IsOpen ((fun y : PlaneCoord => m₁.stage.map.outward true (y + preglueShift L)) ⁻¹'
              (extChartAt T.I baseM).source) :=
            (isOpen_extChartAt_source baseM).preimage
              ((Tube.outward_cont m₁.stage.map true).comp (continuous_id.add continuous_const))
          obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 hopen y₀ hpt₀
          let ρ : ℝ := min (r₁ / 2) (1 / 2)
          have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
          have hcl_sub : closure (ball y₀ ρ) ⊆ ball y₀ r₁ := by
            intro y hy
            rw [closure_ball y₀ hρ.ne'] at hy
            exact mem_ball.2 ((mem_closedBall.1 hy).trans_lt
              ((min_le_left _ _).trans_lt (by linarith)))
          -- Build shifted patch `P₁` for `m₁`
          let B : Set PlaneCoord := ball y₀ ρ
          let B₁ : Set PlaneCoord := (fun y => y + preglueShift L) '' B
          have hB₁_eq : B₁ = ball (y₀ + preglueShift L) ρ := by
            ext x
            constructor
            · rintro ⟨y, hy, rfl⟩
              simpa [mem_ball, dist_eq_norm, add_sub_add_right_eq_sub] using hy
            · intro hx
              refine ⟨x - preglueShift L, ?_, sub_add_cancel _ _⟩
              rw [mem_ball, dist_eq_norm] at hx ⊢
              have hsub : (x - preglueShift L) - y₀ = x - (y₀ + preglueShift L) := by abel
              rwa [hsub]
          have hP₁_in : m₁.stage.map.inPatch P.base B₁ := by
            intro x hx
            rw [hB₁_eq, closure_ball _ hρ.ne'] at hx
            have hy : x - preglueShift L ∈ closure B := by
              rw [closure_ball _ hρ.ne', mem_closedBall, dist_eq_norm]
              rw [mem_closedBall, dist_eq_norm] at hx
              have hsub : (x - preglueShift L) - y₀ = x - (y₀ + preglueShift L) := by abel
              rwa [hsub]
            have := hball₁ (hcl_sub hy)
            simpa [sub_add_cancel] using this
          let P₁ : FloerPatch m₁.stage.includeData.1.raw :=
            { base := P.base
              dim := P.dim
              frame := P.frame
              region := B₁
              isOpen_region := by rw [hB₁_eq]; exact isOpen_ball
              isCompact_closure := by
                rw [hB₁_eq, closure_ball _ hρ.ne']; exact isCompact_closedBall _ _
              inPatch := hP₁_in }
          have hsob₁ : IsChartSobolevVec B₁ k 2 (P₁.expr ξ₁) := hξ₁.2.1 P₁
          have hshift : IsChartSobolevVec B k 2 (fun y => P₁.expr ξ₁ (y + preglueShift L)) :=
            fun j => isChartSobolev_comp_add_right (hsob₁ j)
          have hsmul : IsChartSobolevVec B k 2 (fun y => floerCut (y 1) • P₁.expr ξ₁ (y + preglueShift L)) :=
            isChartSobolevVec_smul_smooth isOpen_ball
              (by rw [closure_ball _ hρ.ne']; exact isCompact_closedBall _ _)
              (contDiff_floerCut.comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff)
              hshift
          refine ⟨B, isOpen_ball, mem_ball_self hρ, ?_⟩
          obtain ⟨G, hG⟩ := hsmul i
          refine ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩⟩
          filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
          have hy1_gt : 0 < y 1 := by
            have hdist : |y 1 - y₀ 1| ≤ ‖y - y₀‖ := by
              have := abs_real_inner_le_norm (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (y - y₀)
              simpa [EuclideanSpace.inner_single_left] using this
            have hlt : ‖y - y₀‖ < 1 / 2 := by
              have hy' : ‖y - y₀‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hy
              exact hy'.trans_le (min_le_right _ _)
            linarith [(abs_le.1 (hdist.trans hlt.le)).1]
          have hneg_zero : floerCut (-(y 1)) = 0 := floerCut_zero_of_le_one (by linarith)
          show P.expr (preglueRep L ξ₁ ξ₂) y i = (floerCut (y 1) • P₁.expr ξ₁ (y + preglueShift L)) i
          by_cases hy1 : 1 ≤ y 1
          · have h0 : (y + preglueShift L) 0 = y 0 := by simp [preglueShift]
            have h1 : (y + preglueShift L) 1 = y 1 - L := by simp [preglueShift]; ring
            have heq : glued.stage.map.u ((y 0 : FloerTime), y 1) =
                m₁.stage.map.u (((y + preglueShift L) 0 : FloerTime), (y + preglueShift L) 1) := by
              rw [h0, h1, hmap_pos _ _ hy1]
            simp only [FloerPatch.expr, preglueRep, hneg_zero, zero_smul, add_zero, _root_.map_smul,
              Pi.smul_apply, smul_eq_mul]
            congr 1
            change P.frame (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I baseM)
                (glued.stage.map.u ((y 0 : FloerTime), y 1)) (ξ₁ (y + preglueShift L))) i =
              P.frame (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I baseM)
                (m₁.stage.map.u (((y + preglueShift L) 0 : FloerTime), (y + preglueShift L) 1))
                (ξ₁ (y + preglueShift L))) i
            rw [heq]
          · have hpos_zero : floerCut (y 1) = 0 := floerCut_zero_of_le_one (le_of_not_ge hy1)
            simp [FloerPatch.expr, preglueRep, hpos_zero, hneg_zero]
        · -- Negative side: `y₀ 1 ≤ -1`
          let baseM : T.M := P.base
          have hy₀1 : y₀ 1 ≤ -1 := by linarith [abs_of_neg (not_le.1 hpos)]
          have hpt₀ : m₂.stage.map.outward true (y₀ + (-preglueShift L)) ∈ (extChartAt T.I baseM).source := by
            have h0 : (y₀ + (-preglueShift L)) 0 = y₀ 0 := by simp [preglueShift]
            have h1 : (y₀ + (-preglueShift L)) 1 = y₀ 1 + L := by simp [preglueShift]
            have heq : glued.stage.map.outward true y₀ = m₂.stage.map.outward true (y₀ + (-preglueShift L)) := by
              change glued.stage.map.u ((y₀ 0 : FloerTime), y₀ 1) =
                m₂.stage.map.u (((y₀ + (-preglueShift L)) 0 : FloerTime), (y₀ + (-preglueShift L)) 1)
              rw [h0, h1, hmap_neg _ _ hy₀1]
            rw [← heq]
            exact P.inPatch hy₀
          have hopen : IsOpen ((fun y : PlaneCoord => m₂.stage.map.outward true (y + (-preglueShift L))) ⁻¹'
              (extChartAt T.I baseM).source) :=
            (isOpen_extChartAt_source baseM).preimage
              ((Tube.outward_cont m₂.stage.map true).comp (continuous_id.add continuous_const))
          obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 hopen y₀ hpt₀
          let ρ : ℝ := min (r₁ / 2) (1 / 2)
          have hρ : 0 < ρ := lt_min (by positivity) (by norm_num)
          have hcl_sub : closure (ball y₀ ρ) ⊆ ball y₀ r₁ := by
            intro y hy
            rw [closure_ball y₀ hρ.ne'] at hy
            exact mem_ball.2 ((mem_closedBall.1 hy).trans_lt
              ((min_le_left _ _).trans_lt (by linarith)))
          let B : Set PlaneCoord := ball y₀ ρ
          let B₂ : Set PlaneCoord := (fun y => y + (-preglueShift L)) '' B
          have hB₂_eq : B₂ = ball (y₀ + (-preglueShift L)) ρ := by
            ext x
            constructor
            · rintro ⟨y, hy, rfl⟩
              simpa [mem_ball, dist_eq_norm, add_sub_add_right_eq_sub] using hy
            · intro hx
              refine ⟨x - (-preglueShift L), ?_, sub_add_cancel _ _⟩
              rw [mem_ball, dist_eq_norm] at hx ⊢
              have hsub : (x - (-preglueShift L)) - y₀ = x - (y₀ + (-preglueShift L)) := by abel
              rwa [hsub]
          have hP₂_in : m₂.stage.map.inPatch P.base B₂ := by
            intro x hx
            rw [hB₂_eq, closure_ball _ hρ.ne'] at hx
            have hy : x - (-preglueShift L) ∈ closure B := by
              rw [closure_ball _ hρ.ne', mem_closedBall, dist_eq_norm]
              rw [mem_closedBall, dist_eq_norm] at hx
              have hsub : (x - (-preglueShift L)) - y₀ = x - (y₀ + (-preglueShift L)) := by abel
              rwa [hsub]
            have := hball₁ (hcl_sub hy)
            simpa [sub_add_cancel] using this
          let P₂ : FloerPatch m₂.stage.includeData.1.raw :=
            { base := P.base
              dim := P.dim
              frame := P.frame
              region := B₂
              isOpen_region := by rw [hB₂_eq]; exact isOpen_ball
              isCompact_closure := by
                rw [hB₂_eq, closure_ball _ hρ.ne']; exact isCompact_closedBall _ _
              inPatch := hP₂_in }
          have hsob₂ : IsChartSobolevVec B₂ k 2 (P₂.expr ξ₂) := hξ₂.2.1 P₂
          have hshift : IsChartSobolevVec B k 2 (fun y => P₂.expr ξ₂ (y + (-preglueShift L))) :=
            fun j => isChartSobolev_comp_add_right (hsob₂ j)
          have hsmul : IsChartSobolevVec B k 2
              (fun y => floerCut (-(y 1)) • P₂.expr ξ₂ (y + (-preglueShift L))) :=
            isChartSobolevVec_smul_smooth isOpen_ball
              (by rw [closure_ball _ hρ.ne']; exact isCompact_closedBall _ _)
              (contDiff_floerCut.comp (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.neg)
              hshift
          refine ⟨B, isOpen_ball, mem_ball_self hρ, ?_⟩
          obtain ⟨G, hG⟩ := hsmul i
          refine ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩⟩
          filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
          have hy1_lt : y 1 < 0 := by
            have hdist : |y 1 - y₀ 1| ≤ ‖y - y₀‖ := by
              have := abs_real_inner_le_norm (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (y - y₀)
              simpa [EuclideanSpace.inner_single_left] using this
            have hlt : ‖y - y₀‖ < 1 / 2 := by
              have hy' : ‖y - y₀‖ < ρ := by simpa [mem_ball, dist_eq_norm] using hy
              exact hy'.trans_le (min_le_right _ _)
            linarith [(abs_le.1 (hdist.trans hlt.le)).2]
          have hpos_zero : floerCut (y 1) = 0 := floerCut_zero_of_le_one (by linarith)
          show P.expr (preglueRep L ξ₁ ξ₂) y i =
            (floerCut (-(y 1)) • P₂.expr ξ₂ (y + (-preglueShift L))) i
          by_cases hy1 : y 1 ≤ -1
          · have h0 : (y + (-preglueShift L)) 0 = y 0 := by simp [preglueShift]
            have h1 : (y + (-preglueShift L)) 1 = y 1 + L := by simp [preglueShift]
            have heq : glued.stage.map.u ((y 0 : FloerTime), y 1) =
                m₂.stage.map.u (((y + (-preglueShift L)) 0 : FloerTime), (y + (-preglueShift L)) 1) := by
              rw [h0, h1, hmap_neg _ _ hy1]
            have hsub : y - preglueShift L = y + (-preglueShift L) := sub_eq_add_neg _ _
            simp only [FloerPatch.expr, preglueRep, hpos_zero, zero_smul, zero_add, hsub,
              _root_.map_smul, Pi.smul_apply, smul_eq_mul]
            congr 1
            change P.frame (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I baseM)
                (glued.stage.map.u ((y 0 : FloerTime), y 1)) (ξ₂ (y + (-preglueShift L)))) i =
              P.frame (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I baseM)
                (m₂.stage.map.u (((y + (-preglueShift L)) 0 : FloerTime), (y + (-preglueShift L)) 1))
                (ξ₂ (y + (-preglueShift L)))) i
            rw [heq]
          · have hneg_zero : floerCut (-(y 1)) = 0 := floerCut_zero_of_le_one (by linarith)
            simp [FloerPatch.expr, preglueRep, hpos_zero, hneg_zero]
    · -- 3. `IsFloerTail` on both ends using `c'.tube`
      intro b
      cases b with
      | true =>
        have hshift := isFloerTail_shift (δ := δ) hL
          (((le_max_left _ _).trans (le_max_right 2 _)).trans hM) (hξ₁.2.2 true)
        obtain ⟨G, hG, hfin⟩ := hshift
        refine ⟨G, fun i ab hab => ?_, hfin⟩
        refine ⟨?_, (hG i ab hab).2.1, (hG i ab hab).2.2⟩
        refine (chartWeakDerivWord_congr _ _ ?_ _).2 (hG i ab hab).1
        filter_upwards [ae_restrict_mem
          (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet] with y hy
        have hy2 : 2 ≤ y 1 := ((le_max_left 2 _).trans hM).trans hy.le
        have hcut1 : floerCut (y 1) = 1 := floerCut_one_of_two_le hy2
        have hcut2 : floerCut (-(y 1)) = 0 := floerCut_zero_of_le_one (by linarith)
        have h0 : (y + preglueShift L) 0 = y 0 := by simp [preglueShift]
        have h1 : (y + preglueShift L) 1 = y 1 - L := by simp [preglueShift]; ring
        have hpt : glued.stage.map.outward true y = m₁.stage.map.outward true (y + preglueShift L) := by
          change glued.stage.map.u ((y 0 : FloerTime), y 1) =
            m₁.stage.map.u (((y + preglueShift L) 0 : FloerTime), (y + preglueShift L) 1)
          rw [h0, h1, hmap_pos _ _ (by linarith)]
        show glued.stage.includeData.1.raw.tubeExpr true (c'.tube true) (preglueRep L ξ₁ ξ₂) y i =
          m₁.stage.includeData.1.raw.tubeExpr true (m₁.src.choice.tube true) ξ₁ (y + preglueShift L) i
        simp only [FloerCylinderInput.tubeExpr, reflectAt, ↓reduceIte, preglueRep, hcut1, hcut2,
          one_smul, zero_smul, add_zero]
        dsimp only [FloerStage.includeData, c', c'pack, mkGluedNormChoice]
        rw [h0, hpt]
      | false =>
        have hshift := isFloerTail_shift (δ := δ) hL
          (((le_max_right _ _).trans (le_max_right 2 _)).trans hM) (hξ₂.2.2 false)
        obtain ⟨G, hG, hfin⟩ := hshift
        refine ⟨G, fun i ab hab => ?_, hfin⟩
        refine ⟨?_, (hG i ab hab).2.1, (hG i ab hab).2.2⟩
        refine (chartWeakDerivWord_congr _ _ ?_ _).2 (hG i ab hab).1
        filter_upwards [ae_restrict_mem
          (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet] with y hy
        have hy2 : 2 ≤ y 1 := ((le_max_left 2 _).trans hM).trans hy.le
        have hr1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
        have hcut1 : floerCut ((reflectAt false y) 1) = 0 := floerCut_zero_of_le_one (by linarith)
        have hcut2 : floerCut (-((reflectAt false y) 1)) = 1 :=
          floerCut_one_of_two_le (by linarith)
        have h0 : (y + preglueShift L) 0 = y 0 := by simp [preglueShift]
        have h1 : (y + preglueShift L) 1 = y 1 - L := by simp [preglueShift]; ring
        have hpt : glued.stage.map.outward false y = m₂.stage.map.outward false (y + preglueShift L) := by
          change glued.stage.map.u ((y 0 : FloerTime), -(y 1)) =
            m₂.stage.map.u (((y + preglueShift L) 0 : FloerTime), -((y + preglueShift L) 1))
          rw [h0, h1, hmap_neg _ _ (by linarith)]
          congr 2; ring
        have hrefl_shift : reflectAt false y - preglueShift L = reflectAt false (y + preglueShift L) := by
          ext j
          fin_cases j
          · simp [reflectAt, planeDir, preglueShift]
          · simp [reflectAt, planeDir, preglueShift]; ring
        show glued.stage.includeData.1.raw.tubeExpr false (c'.tube false) (preglueRep L ξ₁ ξ₂) y i =
          m₂.stage.includeData.1.raw.tubeExpr false (m₂.src.choice.tube false) ξ₂ (y + preglueShift L) i
        simp only [FloerCylinderInput.tubeExpr, preglueRep, hcut1, hcut2, zero_smul, one_smul,
          zero_add, hrefl_shift]
        dsimp only [FloerStage.includeData, c', c'pack, mkGluedNormChoice]
        rw [h0, hpt]
  have hsub := sourceSpace_sub (x := glued.stage.includeData.1) c' glued.src.choice
  exact SetLike.ext_iff.1 hsub (preglueRep L ξ₁ ξ₂) |>.1 hmem_c'

/-- The linear section pregluing map `m₁.W × m₂.W →ₗ[ℝ] glued.W`. -/
def preglueLinear (m₁ : FloerModelledDatum T p q k δ)
    (m₂ : FloerModelledDatum T q r k δ) (glued : FloerModelledDatum T p r k δ)
    (L : ℝ) (hL : 0 ≤ L)
    (hmap_pos : ∀ (t : FloerTime) (s : ℝ), 1 ≤ s → glued.stage.map.u (t, s) = m₁.stage.map.u (t, s - L))
    (hmap_neg : ∀ (t : FloerTime) (s : ℝ), s ≤ -1 → glued.stage.map.u (t, s) = m₂.stage.map.u (t, s + L)) :
    m₁.W × m₂.W →ₗ[ℝ] glued.W :=
  let toFun : m₁.W × m₂.W → glued.W := fun w =>
    let ξ₁ := Classical.choose (m₁.src.isRealization.exists_rep w.1)
    let ξ₂ := Classical.choose (m₂.src.isRealization.exists_rep w.2)
    let hmem := preglueRep_mem_sourceCarrier m₁ m₂ glued L hL hmap_pos hmap_neg
      (m₁.src.isRealization.rep_mem w.1 ξ₁ (Classical.choose_spec (m₁.src.isRealization.exists_rep w.1)))
      (m₂.src.isRealization.rep_mem w.2 ξ₂ (Classical.choose_spec (m₂.src.isRealization.exists_rep w.2)))
    Classical.choose (glued.src.isRealization.surj (preglueRep L ξ₁ ξ₂) hmem)
  have hrel : ∀ (w₁ : m₁.W) (w₂ : m₂.W) (ξ₁ ξ₂ : PlaneCoord → T.E),
      m₁.src.rel w₁ ξ₁ → m₂.src.rel w₂ ξ₂ →
      glued.src.rel (toFun (w₁, w₂)) (preglueRep L ξ₁ ξ₂) := by
    intro w₁ w₂ ξ₁ ξ₂ h₁ h₂
    let ξ₁' := Classical.choose (m₁.src.isRealization.exists_rep w₁)
    let ξ₂' := Classical.choose (m₂.src.isRealization.exists_rep w₂)
    have h₁' := Classical.choose_spec (m₁.src.isRealization.exists_rep w₁)
    have h₂' := Classical.choose_spec (m₂.src.isRealization.exists_rep w₂)
    have hae₁ := sourceModel_rel_ae_eq m₁.src h₁' h₁
    have hae₂ := sourceModel_rel_ae_eq m₂.src h₂' h₂
    have hae_rep : AEEqOnPlane (preglueRep L ξ₁' ξ₂') (preglueRep L ξ₁ ξ₂) := by
      have hae₁' := (measurePreserving_add_right volume (preglueShift L)).quasiMeasurePreserving.ae hae₁
      have hae₂' := (measurePreserving_add_right volume (-preglueShift L)).quasiMeasurePreserving.ae hae₂
      filter_upwards [hae₁', hae₂'] with y hy1 hy2
      have hsub : y - preglueShift L = y + (-preglueShift L) := sub_eq_add_neg _ _
      dsimp only [preglueRep, ξ₁', ξ₂']
      rw [hsub, hy1, hy2]
    have hmem' := preglueRep_mem_sourceCarrier m₁ m₂ glued L hL hmap_pos hmap_neg
      (m₁.src.isRealization.rep_mem w₁ ξ₁' h₁') (m₂.src.isRealization.rep_mem w₂ ξ₂' h₂')
    have hmem := preglueRep_mem_sourceCarrier m₁ m₂ glued L hL hmap_pos hmap_neg
      (m₁.src.isRealization.rep_mem w₁ ξ₁ h₁) (m₂.src.isRealization.rep_mem w₂ ξ₂ h₂)
    exact glued.src.ae_rep (toFun (w₁, w₂)) _ _
      (Classical.choose_spec (glued.src.isRealization.surj _ hmem')) hae_rep hmem
  { toFun := toFun
    map_add' := fun x y => by
      obtain ⟨ξ₁, hξ₁⟩ := m₁.src.isRealization.exists_rep x.1
      obtain ⟨ξ₂, hξ₂⟩ := m₂.src.isRealization.exists_rep x.2
      obtain ⟨ζ₁, hζ₁⟩ := m₁.src.isRealization.exists_rep y.1
      obtain ⟨ζ₂, hζ₂⟩ := m₂.src.isRealization.exists_rep y.2
      have hx := hrel x.1 x.2 ξ₁ ξ₂ hξ₁ hξ₂
      have hy := hrel y.1 y.2 ζ₁ ζ₂ hζ₁ hζ₂
      have hxy := hrel (x.1 + y.1) (x.2 + y.2) (ξ₁ + ζ₁) (ξ₂ + ζ₂)
        (m₁.src.isRealization.rel_add x.1 y.1 ξ₁ ζ₁ hξ₁ hζ₁)
        (m₂.src.isRealization.rel_add x.2 y.2 ξ₂ ζ₂ hξ₂ hζ₂)
      have hsum : preglueRep L (ξ₁ + ζ₁) (ξ₂ + ζ₂) = preglueRep L ξ₁ ξ₂ + preglueRep L ζ₁ ζ₂ := by
        ext u
        simp only [preglueRep, Pi.add_apply, smul_add]
        abel
      rw [hsum] at hxy
      exact glued.src.rel_injective hxy (glued.src.isRealization.rel_add _ _ _ _ hx hy)
    map_smul' := fun c x => by
      obtain ⟨ξ₁, hξ₁⟩ := m₁.src.isRealization.exists_rep x.1
      obtain ⟨ξ₂, hξ₂⟩ := m₂.src.isRealization.exists_rep x.2
      have hx := hrel x.1 x.2 ξ₁ ξ₂ hξ₁ hξ₂
      have hcx := hrel (c • x.1) (c • x.2) (c • ξ₁) (c • ξ₂)
        (m₁.src.isRealization.rel_smul c x.1 ξ₁ hξ₁)
        (m₂.src.isRealization.rel_smul c x.2 ξ₂ hξ₂)
      have hsm : preglueRep L (c • ξ₁) (c • ξ₂) = c • preglueRep L ξ₁ ξ₂ := by
        ext u
        simp only [preglueRep, Pi.smul_apply, smul_add, smul_comm c]
      rw [hsm] at hcx
      exact glued.src.rel_injective hcx (glued.src.isRealization.rel_smul c _ _ hx) }

theorem preglueLinear_rep (m₁ : FloerModelledDatum T p q k δ)
    (m₂ : FloerModelledDatum T q r k δ) (glued : FloerModelledDatum T p r k δ)
    (L : ℝ) (hL : 0 ≤ L)
    (hmap_pos : ∀ (t : FloerTime) (s : ℝ), 1 ≤ s → glued.stage.map.u (t, s) = m₁.stage.map.u (t, s - L))
    (hmap_neg : ∀ (t : FloerTime) (s : ℝ), s ≤ -1 → glued.stage.map.u (t, s) = m₂.stage.map.u (t, s + L))
    (w₁ : m₁.W) (w₂ : m₂.W) (ξ₁ ξ₂ : PlaneCoord → T.E)
    (h₁ : m₁.src.rel w₁ ξ₁) (h₂ : m₂.src.rel w₂ ξ₂) :
    ∃ ξ₃ : PlaneCoord → T.E,
      glued.src.rel (preglueLinear m₁ m₂ glued L hL hmap_pos hmap_neg (w₁, w₂)) ξ₃ ∧
      AEEqOnPlane ξ₃
        (fun y => floerCut (y 1) • ξ₁ (y + preglueShift L) +
          floerCut (-(y 1)) • ξ₂ (y - preglueShift L)) := by
  refine ⟨preglueRep L ξ₁ ξ₂, ?_, Filter.Eventually.of_forall fun _ => rfl⟩
  let ξ₁' := Classical.choose (m₁.src.isRealization.exists_rep w₁)
  let ξ₂' := Classical.choose (m₂.src.isRealization.exists_rep w₂)
  have h₁' := Classical.choose_spec (m₁.src.isRealization.exists_rep w₁)
  have h₂' := Classical.choose_spec (m₂.src.isRealization.exists_rep w₂)
  have hae₁ := sourceModel_rel_ae_eq m₁.src h₁' h₁
  have hae₂ := sourceModel_rel_ae_eq m₂.src h₂' h₂
  have hae_rep : AEEqOnPlane (preglueRep L ξ₁' ξ₂') (preglueRep L ξ₁ ξ₂) := by
    have hae₁' := (measurePreserving_add_right volume (preglueShift L)).quasiMeasurePreserving.ae hae₁
    have hae₂' := (measurePreserving_add_right volume (-preglueShift L)).quasiMeasurePreserving.ae hae₂
    filter_upwards [hae₁', hae₂'] with y hy1 hy2
    have hsub : y - preglueShift L = y + (-preglueShift L) := sub_eq_add_neg _ _
    dsimp only [preglueRep, ξ₁', ξ₂']
    rw [hsub, hy1, hy2]
  have hmem' := preglueRep_mem_sourceCarrier m₁ m₂ glued L hL hmap_pos hmap_neg
    (m₁.src.isRealization.rep_mem w₁ ξ₁' h₁') (m₂.src.isRealization.rep_mem w₂ ξ₂' h₂')
  have hmem := preglueRep_mem_sourceCarrier m₁ m₂ glued L hL hmap_pos hmap_neg
    (m₁.src.isRealization.rep_mem w₁ ξ₁ h₁) (m₂.src.isRealization.rep_mem w₂ ξ₂ h₂)
  exact glued.src.ae_rep _ _ _
    (Classical.choose_spec (glued.src.isRealization.surj _ hmem')) hae_rep hmem

end SectionPreglue

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue

end

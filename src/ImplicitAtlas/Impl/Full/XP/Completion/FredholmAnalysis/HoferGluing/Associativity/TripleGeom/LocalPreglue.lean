import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom.LocalStab
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.SectionPreglue
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.FamilyOps
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage.PointEval
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel.Glue

/-!
# Continuous triple-preglued section family `G(τ)` inside a geometric trivialization

1. `mkTripleNormChoice`: builds a `FloerNormChoice` for `tripleStage D c hc` with outer end tubes
   equal to `D.m₁.src.choice.tube true` and `D.m₃.src.choice.tube false` and arbitrarily large cut.
2. `triplePreglueRep_mem_sourceCarrier`: shows `triplePreglueRep c ξ₁ ξ₂ ξ₃` belongs to any
   `FloerNormChoice.sourceCarrier` for `tripleStage D c hc`.
3. `exists_continuous_triplePreglue`: constructs a continuous curve `unitInterval → g.W` realizing
   `triplePreglueRep (c (α τ)) ξ₁ ξ₂ ξ₃` inside a `FloerGeometricTrivialization g`.
4. `exists_localG`: assembles `G : unitInterval → (D.K →L[ℝ] Aux D.n × g.W)` on a finite basis of
   `D.K`, proving `Continuous G`, `G_aux`, and `G_rep`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom

open Filter Topology Set MeasureTheory Metric
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Full.EL.FloerGluingAssoc
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels
  (sourceSpace sourceSpace_sub)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue
  (contDiff_floerCut floerCut_zero_of_le_one floerCut_one_of_two_le
    isChartSobolev_comp_add_right isChartSobolevVec_smul_smooth isFloerTail_shift)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
  (sourceModel_rel_ae_eq sourceModel_rel_of_ae)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage
  (canonicalPatch)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Approximation.Perturbation.Models
  (isChartSobolev_of_compact_local)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Cokernel
  (isChartSobolevVec_zero)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Connection
  (fromCoords_toCoords)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
open scoped Manifold ContDiff unitInterval ENNReal BigOperators

section TripleNormChoice

variable {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Build a `FloerNormChoice` for `tripleStage D c hc` with outer tubes equal to
`D.m₁.src.choice.tube true` and `D.m₃.src.choice.tube false`, and cut `≥ max (R + 4) (max (cut₁ + R + 2) (cut₃ + R + 2))`. -/
private def mkTripleNormChoice (D : SmoothTripleData T p q r s k δ) {R : ℕ}
    {c : ℝ × ℝ × ℝ} (hc : ValidTripleCenter D.R₀ R c) :
    { c' : FloerNormChoice (tripleStage D c hc).includeData.1.raw //
      max ((R : ℝ) + 4) (max (D.m₁.src.choice.cut + (R : ℝ) + 2) (D.m₃.src.choice.cut + (R : ℝ) + 2)) ≤ c'.cut ∧
      c'.tube true = D.m₁.src.choice.tube true ∧
      c'.tube false = D.m₃.src.choice.tube false } := by
  let x := (tripleStage D c hc).includeData.1
  let M : ℝ := max ((R : ℝ) + 4) (max (D.m₁.src.choice.cut + (R : ℝ) + 2) (D.m₃.src.choice.cut + (R : ℝ) + 2))
  have hM0 : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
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
      · intro hy; exact ⟨(y 0, y 1), ⟨⟨hy.1, hy.2.1⟩, abs_le.mp hy.2.2⟩, e.left_inv y⟩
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
        | true => D.m₁.src.choice.tube true
        | false => D.m₃.src.choice.tube false
      inTube := fun b y hy => by
        cases b with
        | true =>
          have hyR : (R : ℝ) + 4 ≤ y 1 := (le_max_left _ _).trans hy
          have hc1_le : c.1 ≤ (R : ℝ) := by
            have := hc.bound₁; have := le_abs_self c.1; have := Nat.cast_nonneg (α := ℝ) D.R₀; linarith
          have hmid12_lt : (c.1 + c.2.1) / 2 - 2 < y 1 := by
            have := hc.bound₁; have := hc.bound₂; have := le_abs_self c.1; have := le_abs_self c.2.1
            have := Nat.cast_nonneg (α := ℝ) D.R₀; linarith
          have hcut : D.m₁.src.choice.cut ≤ y 1 - c.1 := by
            have := ((le_max_left _ _).trans (le_max_right _ _)).trans hy
            linarith
          have h0 : (y - !₂[0, c.1]) 0 = y 0 := by simp
          have h1 : (y - !₂[0, c.1]) 1 = y 1 - c.1 := by simp
          have hpt : (tripleMap D c hc).outward true y = D.m₁.stage.map.outward true (y - !₂[0, c.1]) := by
            change (tripleMap D c hc).u ((y 0 : FloerTime), y 1) =
              D.m₁.stage.map.u (((y - !₂[0, c.1]) 0 : FloerTime), (y - !₂[0, c.1]) 1)
            rw [h0, h1]
            exact tripleU_eq_one D hc _ hmid12_lt
          change (tripleMap D c hc).outward true y ∈ (D.m₁.src.choice.tube true).image (y 0 : FloerTime)
          rw [hpt, ← h0]
          exact D.m₁.src.choice.inTube true (y - !₂[0, c.1]) (by rw [h1]; exact hcut)
        | false =>
          have hyR : (R : ℝ) + 4 ≤ y 1 := (le_max_left _ _).trans hy
          have hc3_le : -c.2.2 ≤ (R : ℝ) := by
            have := hc.bound₃; have := neg_le_abs c.2.2; have := Nat.cast_nonneg (α := ℝ) D.R₀; linarith
          have hmid23_gt : -(y 1) < (c.2.1 + c.2.2) / 2 + 2 := by
            have := hc.bound₂; have := hc.bound₃; have := neg_le_abs c.2.1; have := neg_le_abs c.2.2
            have := Nat.cast_nonneg (α := ℝ) D.R₀; linarith
          have hcut : D.m₃.src.choice.cut ≤ y 1 + c.2.2 := by
            have := ((le_max_right _ _).trans (le_max_right _ _)).trans hy
            linarith
          have h0 : (y + !₂[0, c.2.2]) 0 = y 0 := by simp
          have h1 : (y + !₂[0, c.2.2]) 1 = y 1 + c.2.2 := by simp
          have hpt : (tripleMap D c hc).outward false y = D.m₃.stage.map.outward false (y + !₂[0, c.2.2]) := by
            change (tripleMap D c hc).u ((y 0 : FloerTime), -(y 1)) =
              D.m₃.stage.map.u (((y + !₂[0, c.2.2]) 0 : FloerTime), -((y + !₂[0, c.2.2]) 1))
            rw [h0, h1]
            convert tripleU_eq_three D hc _ hmid23_gt using 2
            ring
          change (tripleMap D c hc).outward false y ∈ (D.m₃.src.choice.tube false).image (y 0 : FloerTime)
          rw [hpt, ← h0]
          exact D.m₃.src.choice.inTube false (y + !₂[0, c.2.2]) (by rw [h1]; exact hcut)
      m := t.card
      patch := fun j => (canonicalPatch x (eqv.symm j).val).1
      covers := fun y hy => by
        obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.mp (ht hy)
        refine Set.mem_iUnion.mpr ⟨eqv ⟨z, hz⟩, ?_⟩
        have hsub : (eqv.symm (eqv ⟨z, hz⟩)).val = z := congrArg Subtype.val (eqv.symm_apply_apply ⟨z, hz⟩)
        change y ∈ (canonicalPatch x (eqv.symm (eqv ⟨z, hz⟩)).val).1.region
        rw [hsub]; exact hyz }
  exact ⟨c', le_rfl, rfl, rfl⟩

/-- `triplePreglueRep c ξ₁ ξ₂ ξ₃` belongs to any `FloerNormChoice.sourceCarrier` for `tripleStage D c hc`. -/
theorem triplePreglueRep_mem_sourceCarrier (D : SmoothTripleData T p q r s k δ) {R : ℕ}
    {c : ℝ × ℝ × ℝ} (hc : ValidTripleCenter D.R₀ R c)
    (hc1_nn : 0 ≤ c.1) (hc3_np : c.2.2 ≤ 0)
    (c_ch : FloerNormChoice (tripleStage D c hc).includeData.1.raw)
    {ξ₁ : FloerAlong D.m₁.stage.includeData.1.raw}
    {ξ₂ : FloerAlong D.m₂.stage.includeData.1.raw}
    {ξ₃ : FloerAlong D.m₃.stage.includeData.1.raw}
    (hξ₁ : ξ₁ ∈ D.m₁.src.choice.sourceCarrier)
    (hξ₂ : ξ₂ ∈ D.m₂.src.choice.sourceCarrier)
    (hξ₃ : ξ₃ ∈ D.m₃.src.choice.sourceCarrier) :
    triplePreglueRep c ξ₁ ξ₂ ξ₃ ∈ c_ch.sourceCarrier := by
  let c'pack := mkTripleNormChoice D hc
  let c' := c'pack.1
  have hM : max ((R : ℝ) + 4) (max (D.m₁.src.choice.cut + (R : ℝ) + 2) (D.m₃.src.choice.cut + (R : ℝ) + 2)) ≤ c'.cut :=
    c'pack.2.1
  have hmem_c' : triplePreglueRep c ξ₁ ξ₂ ξ₃ ∈ c'.sourceCarrier := by
    let mid₁₂ : ℝ := (c.1 + c.2.1) / 2
    let mid₂₃ : ℝ := (c.2.1 + c.2.2) / 2
    have hgap_mid : 4 ≤ mid₁₂ - mid₂₃ := by
      have := hc.gap₁₂; have := hc.gap₂₃; have := Nat.cast_nonneg (α := ℝ) D.R₀; dsimp only [mid₁₂, mid₂₃]; linarith
    refine ⟨?_, ?_, ?_⟩
    · -- 1. `IsPeriodicAE`
      have h1 := (measurePreserving_sub_right volume (!₂[0, c.1])).quasiMeasurePreserving.ae hξ₁.1
      have h2 := (measurePreserving_sub_right volume (!₂[0, c.2.1])).quasiMeasurePreserving.ae hξ₂.1
      have h3 := (measurePreserving_sub_right volume (!₂[0, c.2.2])).quasiMeasurePreserving.ae hξ₃.1
      filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
      have hy1' : (y + planeDir 0) 1 = y 1 := by simp [planeDir]
      have hs : ∀ a : ℝ, y + planeDir 0 - !₂[0, a] = y - !₂[0, a] + planeDir 0 := fun a => by abel
      simp only [triplePreglueRep, hy1', hs, hy1, hy2, hy3]
    · -- 2. `IsLocalSobolev k`
      intro P i
      refine isChartSobolev_of_compact_local P.isOpen_region P.isCompact_closure fun y₀ hy₀ => ?_
      -- Helper for a single active piece on a ball around `y₀`.
      have hpiece : ∀ {pᵢ qᵢ : FloerEnd T} (mᵢ : FloerModelledDatum T pᵢ qᵢ k δ)
          (cᵢ : ℝ) (ξᵢ : FloerAlong mᵢ.stage.includeData.1.raw)
          (_hξᵢ : ξᵢ ∈ mᵢ.src.choice.sourceCarrier)
          (χ : PlaneCoord → ℝ) (_hχ : ContDiff ℝ ∞ χ)
          (r₀ : ℝ) (_hr₀ : 0 < r₀)
          (_hmap : ∀ y ∈ ball y₀ r₀, (tripleMap D c hc).outward true y =
            mᵢ.stage.map.outward true (y - !₂[0, cᵢ]))
          (_hrep : ∀ y ∈ ball y₀ r₀, triplePreglueRep c ξ₁ ξ₂ ξ₃ y = χ y • ξᵢ (y - !₂[0, cᵢ])),
          ∃ U : Set PlaneCoord, IsOpen U ∧ y₀ ∈ U ∧
            IsChartSobolev U k 2 (fun y => P.expr (triplePreglueRep c ξ₁ ξ₂ ξ₃) y i) := by
        intro pᵢ qᵢ mᵢ cᵢ ξᵢ hξᵢ χ hχ r₀ hr₀ hmap hrep
        let baseP : T.M := P.base
        have hpt₀ : mᵢ.stage.map.outward true (y₀ - !₂[0, cᵢ]) ∈ (extChartAt T.I baseP).source := by
          rw [← hmap y₀ (mem_ball_self hr₀)]; exact P.inPatch hy₀
        have hopen : IsOpen ((fun y : PlaneCoord => mᵢ.stage.map.outward true (y - !₂[0, cᵢ])) ⁻¹'
            (extChartAt T.I baseP).source) :=
          (isOpen_extChartAt_source baseP).preimage
            ((outward_cont mᵢ.stage.map true).comp (continuous_id.sub continuous_const))
        obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 hopen y₀ hpt₀
        let ρ : ℝ := min (r₁ / 2) (r₀ / 2)
        have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
        let B : Set PlaneCoord := ball y₀ ρ
        let v : PlaneCoord := -!₂[0, cᵢ]
        let B₁ : Set PlaneCoord := (fun y => y + v) '' B
        have hB₁_eq : B₁ = ball (y₀ + v) ρ := by
          ext z; constructor
          · rintro ⟨y, hy, rfl⟩; simpa [mem_ball, dist_eq_norm, add_sub_add_right_eq_sub] using hy
          · intro hz; refine ⟨z - v, ?_, sub_add_cancel _ _⟩
            rw [mem_ball, dist_eq_norm] at hz ⊢
            rwa [show z - v - y₀ = z - (y₀ + v) by abel]
        let Pᵢ : FloerPatch mᵢ.stage.includeData.1.raw :=
          { base := P.base
            dim := P.dim
            frame := P.frame
            region := B₁
            isOpen_region := by rw [hB₁_eq]; exact isOpen_ball
            isCompact_closure := by rw [hB₁_eq, closure_ball _ hρ.ne']; exact isCompact_closedBall _ _
            inPatch := fun z hz => by
              rw [hB₁_eq, closure_ball _ hρ.ne'] at hz
              have hzv : z - v ∈ ball y₀ r₁ := by
                rw [mem_ball, dist_eq_norm]
                rw [mem_closedBall, dist_eq_norm] at hz
                rw [show z - v - y₀ = z - (y₀ + v) by abel]
                exact hz.trans_lt ((min_le_left _ _).trans_lt (by linarith))
              have h1 := hball₁ hzv
              simpa [v, sub_eq_add_neg] using h1 }
        have hshift : IsChartSobolevVec B k 2 (fun y => Pᵢ.expr ξᵢ (y + v)) :=
          fun j => isChartSobolev_comp_add_right (hξᵢ.2.1 Pᵢ j)
        have hsmul : IsChartSobolevVec B k 2 (fun y => χ y • Pᵢ.expr ξᵢ (y + v)) :=
          isChartSobolevVec_smul_smooth isOpen_ball
            (by rw [closure_ball _ hρ.ne']; exact isCompact_closedBall _ _) hχ hshift
        refine ⟨B, isOpen_ball, mem_ball_self hρ, ?_⟩
        obtain ⟨G, hG⟩ := hsmul i
        refine ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG ab hab).1, (hG ab hab).2⟩⟩
        filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
        have hy_r₀ : y ∈ ball y₀ r₀ := (ball_subset_ball ((min_le_right _ _).trans (by linarith))) hy
        have hsub : y + v = y - !₂[0, cᵢ] := by simp [v, sub_eq_add_neg]
        show P.expr (triplePreglueRep c ξ₁ ξ₂ ξ₃) y i = (χ y • Pᵢ.expr ξᵢ (y + v)) i
        dsimp only [FloerPatch.expr]
        rw [hrep y hy_r₀, hsub]
        simp only [_root_.map_smul, Pi.smul_apply, smul_eq_mul]
        congr 1
        change P.frame (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I baseP)
            ((tripleMap D c hc).outward true y) (ξᵢ (y - !₂[0, cᵢ]))) i =
          P.frame (mfderiv T.I 𝓘(ℝ, T.E) (extChartAt T.I baseP)
            (mᵢ.stage.map.outward true (y - !₂[0, cᵢ])) (ξᵢ (y - !₂[0, cᵢ]))) i
        rw [hmap y hy_r₀]
      -- Helper for a ball where `triplePreglueRep` vanishes identically.
      have hzero_ball : ∀ (r₀ : ℝ), 0 < r₀ →
          (∀ y ∈ ball y₀ r₀, triplePreglueRep c ξ₁ ξ₂ ξ₃ y = 0) →
          ∃ U : Set PlaneCoord, IsOpen U ∧ y₀ ∈ U ∧
            IsChartSobolev U k 2 (fun y => P.expr (triplePreglueRep c ξ₁ ξ₂ ξ₃) y i) := by
        intro r₀ hr₀ h0
        refine ⟨ball y₀ r₀, isOpen_ball, mem_ball_self hr₀, ?_⟩
        have hae : (fun y => P.expr (triplePreglueRep c ξ₁ ξ₂ ξ₃) y i) =ᵐ[volume.restrict (ball y₀ r₀)]
            fun _ => (0 : ℝ) := by
          filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with y hy
          simp [FloerPatch.expr, h0 y hy]
        obtain ⟨G, hG⟩ := isChartSobolevVec_zero (ι := Fin 1) (ball y₀ r₀) k 0
        exact ⟨G, fun ab hab => ⟨(chartWeakDerivWord_congr _ _ hae _).2 (hG ab hab).1, (hG ab hab).2⟩⟩
      have hcoord_dist : ∀ (y : PlaneCoord) (r₀ : ℝ), y ∈ ball y₀ r₀ → |y 1 - y₀ 1| < r₀ := by
        intro y r₀ hy
        have hd : ‖y - y₀‖ < r₀ := by simpa [mem_ball, dist_eq_norm] using hy
        have h1 : |y 1 - y₀ 1| ≤ ‖y - y₀‖ := by
          rw [EuclideanSpace.norm_eq]
          exact Real.le_sqrt_of_sq_le (by
            rw [Fin.sum_univ_two]
            simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
            nlinarith [sq_nonneg (y 0 - y₀ 0), sq_abs (y 1 - y₀ 1)])
        exact lt_of_le_of_lt h1 hd
      have hgap_mid : 4 ≤ mid₁₂ - mid₂₃ := by
        have := hc.gap₁₂; have := hc.gap₂₃; have := Nat.cast_nonneg (α := ℝ) D.R₀
        dsimp only [mid₁₂, mid₂₃]; linarith
      by_cases h1 : mid₁₂ + 1 / 2 < y₀ 1
      · refine hpiece D.m₁ c.1 ξ₁ hξ₁ (fun y => floerCut (y 1 - mid₁₂))
          (contDiff_floerCut.comp ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.sub contDiff_const))
          (1 / 2) (by norm_num) (fun y hy => ?_) (fun y hy => ?_)
        · have hy1 : mid₁₂ < y 1 := by linarith [(abs_lt.1 (hcoord_dist y _ hy)).1]
          have h0 : (y - !₂[0, c.1]) 0 = y 0 := by simp
          have h1' : (y - !₂[0, c.1]) 1 = y 1 - c.1 := by simp
          change tripleU D c ((y 0 : FloerTime), y 1) = D.m₁.stage.map.u (((y - !₂[0, c.1]) 0 : FloerTime), (y - !₂[0, c.1]) 1)
          rw [h0, h1']
          exact tripleU_eq_one D hc (y 0 : FloerTime) (x := y 1) (by dsimp only [mid₁₂] at hy1; linarith)
        · have hy1 : mid₁₂ < y 1 := by linarith [(abs_lt.1 (hcoord_dist y _ hy)).1]
          dsimp only [triplePreglueRep]
          rw [floerCut_zero_of_le_one (show (c.1 + c.2.1) / 2 - y 1 ≤ 1 by dsimp only [mid₁₂] at hy1; linarith),
            floerCut_zero_of_le_one (show (c.2.1 + c.2.2) / 2 - y 1 ≤ 1 by dsimp only [mid₁₂, mid₂₃] at hy1 hgap_mid; linarith)]
          simp only [zero_mul, zero_smul, add_zero]; rfl
      · by_cases h2 : mid₁₂ - 1 / 2 < y₀ 1
        · refine hzero_ball (1 / 4) (by norm_num) fun y hy => ?_
          have hd := abs_lt.1 (hcoord_dist y _ hy)
          dsimp only [triplePreglueRep]
          rw [floerCut_zero_of_le_one (show y 1 - (c.1 + c.2.1) / 2 ≤ 1 by dsimp only [mid₁₂] at h1 h2; linarith),
            floerCut_zero_of_le_one (show (c.1 + c.2.1) / 2 - y 1 ≤ 1 by dsimp only [mid₁₂] at h1 h2; linarith),
            floerCut_zero_of_le_one (show (c.2.1 + c.2.2) / 2 - y 1 ≤ 1 by dsimp only [mid₁₂, mid₂₃] at h1 h2 hgap_mid; linarith)]
          simp only [zero_mul, zero_smul, add_zero]
        · by_cases h3 : mid₂₃ + 1 / 2 < y₀ 1
          · refine hpiece D.m₂ c.2.1 ξ₂ hξ₂
              (fun y => floerCut (mid₁₂ - y 1) * floerCut (y 1 - mid₂₃))
              ((contDiff_floerCut.comp (contDiff_const.sub (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff)).mul
                (contDiff_floerCut.comp ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.sub contDiff_const)))
              (1 / 2) (by norm_num) (fun y hy => ?_) (fun y hy => ?_)
            · have hd := abs_lt.1 (hcoord_dist y _ hy)
              have h0 : (y - !₂[0, c.2.1]) 0 = y 0 := by simp
              have h1' : (y - !₂[0, c.2.1]) 1 = y 1 - c.2.1 := by simp
              change tripleU D c ((y 0 : FloerTime), y 1) =
                D.m₂.stage.map.u (((y - !₂[0, c.2.1]) 0 : FloerTime), (y - !₂[0, c.2.1]) 1)
              rw [h0, h1']
              exact tripleU_eq_two D hc (y 0 : FloerTime) (x := y 1)
                (by dsimp only [mid₂₃] at h3; linarith) (by dsimp only [mid₁₂] at h2; linarith)
            · have hd := abs_lt.1 (hcoord_dist y _ hy)
              dsimp only [triplePreglueRep]
              rw [floerCut_zero_of_le_one (show y 1 - (c.1 + c.2.1) / 2 ≤ 1 by dsimp only [mid₁₂] at h2; linarith),
                floerCut_zero_of_le_one (show (c.2.1 + c.2.2) / 2 - y 1 ≤ 1 by dsimp only [mid₂₃] at h3; linarith)]
              simp only [zero_smul, zero_add, add_zero]; rfl
          · by_cases h4 : mid₂₃ - 1 / 2 < y₀ 1
            · refine hzero_ball (1 / 4) (by norm_num) fun y hy => ?_
              have hd := abs_lt.1 (hcoord_dist y _ hy)
              dsimp only [triplePreglueRep]
              rw [floerCut_zero_of_le_one (show y 1 - (c.1 + c.2.1) / 2 ≤ 1 by dsimp only [mid₁₂, mid₂₃] at h3 h4 hgap_mid; linarith),
                floerCut_zero_of_le_one (show y 1 - (c.2.1 + c.2.2) / 2 ≤ 1 by dsimp only [mid₂₃] at h3 h4; linarith),
                floerCut_zero_of_le_one (show (c.2.1 + c.2.2) / 2 - y 1 ≤ 1 by dsimp only [mid₂₃] at h3 h4; linarith)]
              simp only [mul_zero, zero_smul, add_zero]
            · refine hpiece D.m₃ c.2.2 ξ₃ hξ₃ (fun y => floerCut (mid₂₃ - y 1))
                (contDiff_floerCut.comp (contDiff_const.sub (EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff))
                (1 / 2) (by norm_num) (fun y hy => ?_) (fun y hy => ?_)
              · have hd := abs_lt.1 (hcoord_dist y _ hy)
                have h0 : (y - !₂[0, c.2.2]) 0 = y 0 := by simp
                have h1' : (y - !₂[0, c.2.2]) 1 = y 1 - c.2.2 := by simp
                change tripleU D c ((y 0 : FloerTime), y 1) =
                  D.m₃.stage.map.u (((y - !₂[0, c.2.2]) 0 : FloerTime), (y - !₂[0, c.2.2]) 1)
                rw [h0, h1']
                exact tripleU_eq_three D hc (y 0 : FloerTime) (x := y 1) (by dsimp only [mid₂₃] at h4; linarith)
              · have hd := abs_lt.1 (hcoord_dist y _ hy)
                dsimp only [triplePreglueRep]
                rw [floerCut_zero_of_le_one (show y 1 - (c.1 + c.2.1) / 2 ≤ 1 by dsimp only [mid₁₂, mid₂₃] at h4 hgap_mid; linarith),
                  floerCut_zero_of_le_one (show y 1 - (c.2.1 + c.2.2) / 2 ≤ 1 by dsimp only [mid₂₃] at h4; linarith)]
                simp only [mul_zero, zero_smul, zero_add]; rfl
    · -- 3. `IsFloerTail` on both ends using `c'.tube`
      intro b
      cases b with
      | true =>
        have hc1_le : c.1 ≤ (R : ℝ) := by
          have := hc.bound₁; have := le_abs_self c.1; have := Nat.cast_nonneg (α := ℝ) D.R₀; linarith
        have hNM : D.m₁.src.choice.cut + c.1 ≤ c'.cut := by
          have := ((le_max_left _ _).trans (le_max_right _ _)).trans hM; linarith
        obtain ⟨G, hG, hfin⟩ := isFloerTail_shift (δ := δ) hc1_nn hNM (hξ₁.2.2 true)
        refine ⟨G, fun i ab hab => ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG i ab hab).1,
          (hG i ab hab).2.1, (hG i ab hab).2.2⟩, hfin⟩
        filter_upwards [ae_restrict_mem
          (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet] with y hy
        have hyR : (R : ℝ) + 4 < y 1 := lt_of_le_of_lt ((le_max_left _ _).trans hM) hy
        have hmid_le : mid₁₂ + 2 ≤ y 1 := by
          have := hc.bound₁; have := hc.bound₂; have := le_abs_self c.1; have := le_abs_self c.2.1
          have := Nat.cast_nonneg (α := ℝ) D.R₀; dsimp only [mid₁₂]; linarith
        have h0 : (y + !₂[0, -c.1]) 0 = y 0 := by simp
        have h1 : (y + !₂[0, -c.1]) 1 = y 1 - c.1 := by simp [sub_eq_add_neg]
        have hsub : y - !₂[0, c.1] = y + !₂[0, -c.1] := by ext j; fin_cases j <;> simp [sub_eq_add_neg]
        have hpt : (tripleMap D c hc).outward true y = D.m₁.stage.map.outward true (y + !₂[0, -c.1]) := by
          change (tripleMap D c hc).u ((y 0 : FloerTime), y 1) =
            D.m₁.stage.map.u (((y + !₂[0, -c.1]) 0 : FloerTime), (y + !₂[0, -c.1]) 1)
          rw [h0, h1]
          exact tripleU_eq_one D hc _ (by dsimp only [mid₁₂] at hmid_le; linarith)
        show (tripleStage D c hc).includeData.1.raw.tubeExpr true (c'.tube true) (triplePreglueRep c ξ₁ ξ₂ ξ₃) y i =
          D.m₁.stage.includeData.1.raw.tubeExpr true (D.m₁.src.choice.tube true) ξ₁ (y + !₂[0, -c.1]) i
        simp only [FloerCylinderInput.tubeExpr, reflectAt, ↓reduceIte, triplePreglueRep,
          floerCut_one_of_two_le (show 2 ≤ y 1 - (c.1 + c.2.1) / 2 by dsimp only [mid₁₂] at hmid_le; linarith),
          floerCut_zero_of_le_one (show (c.1 + c.2.1) / 2 - y 1 ≤ 1 by dsimp only [mid₁₂] at hmid_le; linarith),
          floerCut_zero_of_le_one (show (c.2.1 + c.2.2) / 2 - y 1 ≤ 1 by
            have := hc.bound₂; have := hc.bound₃; have := le_abs_self c.2.1; have := le_abs_self c.2.2
            have := Nat.cast_nonneg (α := ℝ) D.R₀; linarith),
          one_smul, zero_mul, zero_smul, add_zero, hsub]
        dsimp only [FloerStage.includeData, tripleStage, c', c'pack, mkTripleNormChoice]
        rw [h0, hpt]
      | false =>
        have hc3_le : -c.2.2 ≤ (R : ℝ) := by
          have := hc.bound₃; have := neg_le_abs c.2.2; have := Nat.cast_nonneg (α := ℝ) D.R₀; linarith
        have hNM : D.m₃.src.choice.cut + (-c.2.2) ≤ c'.cut := by
          have := ((le_max_right _ _).trans (le_max_right _ _)).trans hM; linarith
        obtain ⟨G, hG, hfin⟩ := isFloerTail_shift (δ := δ) (by linarith : 0 ≤ -c.2.2) hNM (hξ₃.2.2 false)
        refine ⟨G, fun i ab hab => ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (hG i ab hab).1,
          (hG i ab hab).2.1, (hG i ab hab).2.2⟩, hfin⟩
        filter_upwards [ae_restrict_mem
          (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet] with y hy
        have hyR : (R : ℝ) + 4 < y 1 := lt_of_le_of_lt ((le_max_left _ _).trans hM) hy
        have hr1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
        have hmid_ge : -(y 1) ≤ mid₂₃ - 2 := by
          have := hc.bound₂; have := hc.bound₃; have := neg_le_abs c.2.1; have := neg_le_abs c.2.2
          have := Nat.cast_nonneg (α := ℝ) D.R₀; dsimp only [mid₂₃]; linarith
        have h0 : (y + !₂[0, -(-c.2.2)]) 0 = y 0 := by simp
        have h1 : (y + !₂[0, -(-c.2.2)]) 1 = y 1 + c.2.2 := by simp
        have hpt : (tripleMap D c hc).outward false y =
            D.m₃.stage.map.outward false (y + !₂[0, -(-c.2.2)]) := by
          change tripleU D c ((y 0 : FloerTime), -(y 1)) =
            D.m₃.stage.map.u (((y + !₂[0, -(-c.2.2)]) 0 : FloerTime), -((y + !₂[0, -(-c.2.2)]) 1))
          rw [h0, h1]
          convert tripleU_eq_three D hc (y 0 : FloerTime) (x := -(y 1)) (by dsimp only [mid₂₃] at hmid_ge; linarith) using 2
          ring
        have hrefl : reflectAt false y - !₂[0, c.2.2] = reflectAt false (y + !₂[0, -(-c.2.2)]) := by
          ext j; fin_cases j
          · simp [reflectAt, planeDir]
          · simp [reflectAt, planeDir]; ring
        show (tripleStage D c hc).includeData.1.raw.tubeExpr false (c'.tube false) (triplePreglueRep c ξ₁ ξ₂ ξ₃) y i =
          D.m₃.stage.includeData.1.raw.tubeExpr false (D.m₃.src.choice.tube false) ξ₃ (y + !₂[0, -(-c.2.2)]) i
        simp only [FloerCylinderInput.tubeExpr, triplePreglueRep, hr1,
          floerCut_zero_of_le_one (show -(y 1) - (c.1 + c.2.1) / 2 ≤ 1 by
            have := hc.bound₁; have := hc.bound₂; have := neg_le_abs c.1; have := neg_le_abs c.2.1
            have := Nat.cast_nonneg (α := ℝ) D.R₀; linarith),
          floerCut_zero_of_le_one (show -(y 1) - (c.2.1 + c.2.2) / 2 ≤ 1 by dsimp only [mid₂₃] at hmid_ge; linarith),
          floerCut_one_of_two_le (show 2 ≤ (c.2.1 + c.2.2) / 2 - -(y 1) by dsimp only [mid₂₃] at hmid_ge; linarith),
          mul_zero, zero_smul, one_smul, zero_add, hrefl]
        dsimp only [FloerStage.includeData, tripleStage, c', c'pack, mkTripleNormChoice]
        rw [h0, hpt]
  have hsub := sourceSpace_sub (x := (tripleStage D c hc).includeData.1) c' c_ch
  exact (SetLike.ext_iff.1 hsub (triplePreglueRep c ξ₁ ξ₂ ξ₃)).1 hmem_c'

end TripleNormChoice

section LocalPreglueFamily

variable {T : FloerTarget} {p q r s : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- Helper: patch continuity on a small ball around `y₀` when `θ τ` reduces to a single smooth-cutoff
shifted piece `χ (t, y) • (σs τ₀ y ∘ (σs τ y)⁻¹) (ξᵢ (y - !₂[0, cᵢ t]))`. -/
private theorem tendsto_patch_cut_shift (D : SmoothTripleData T p q r s k δ) {L₁ L₂ L'₂ L'₁ : ℝ}
    (hL₁ : (D.R₀ : ℝ) + 4 ≤ L₁) (hL₂ : L₁ + (D.R₀ : ℝ) + 4 ≤ L₂)
    (hL'₂ : (D.R₀ : ℝ) + 4 ≤ L'₂) (hL'₁ : L'₂ + (D.R₀ : ℝ) + 4 ≤ L'₁)
    (a : unitInterval) {V : Set (FloerParameterFiber T p s k δ)}
    (g : FloerGeometricTrivialization
      (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ a.1)
        (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ a.1)).includeData V)
    (α : unitInterval → unitInterval) (hα : Continuous α)
    (hγV : ∀ τ : unitInterval,
      (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ (α τ).1)
        (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ (α τ).1)).includeData ∈ V)
    {τ₀ : unitInterval}
    (P : FloerPatch (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ (α τ₀).1)
      (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ (α τ₀).1)).includeData.1.raw)
    (y₀ : PlaneCoord) (hy₀ : y₀ ∈ closure P.region)
    {pᵢ qᵢ : FloerEnd T} (mᵢ : FloerModelledDatum T pᵢ qᵢ k δ)
    (cᵢ : ℝ → ℝ) (hcᵢ_cont : Continuous cᵢ)
    (χ : ℝ × PlaneCoord → ℝ) (hχ_cd : ContDiff ℝ ∞ χ)
    (ξᵢ : FloerAlong mᵢ.stage.includeData.1.raw) (hξᵢ : ξᵢ ∈ mᵢ.src.choice.sourceCarrier)
    (θ : unitInterval → FloerAlong (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ (α τ₀).1)
      (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ (α τ₀).1)).includeData.1.raw)
    (hθ_sob : ∀ τ : unitInterval, IsChartSobolevVec P.region k 2 (P.expr (θ τ - θ τ₀)))
    (δ_loc r_loc : ℝ) (hδ_loc : 0 < δ_loc) (hr_loc : 0 < r_loc)
    (hmap_loc : ∀ t : ℝ, |t - (α τ₀).1| < δ_loc → ∀ y ∈ ball y₀ r_loc,
      (tripleMap D (tripleCenter L₁ L₂ L'₂ L'₁ t)
        (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ t)).outward true y =
        mᵢ.stage.map.outward true (y - !₂[0, cᵢ t]))
    (hθ_loc : ∀ τ : unitInterval, |(α τ).1 - (α τ₀).1| < δ_loc → ∀ y ∈ ball y₀ r_loc,
      θ τ y = χ ((α τ).1, y) •
        (g.toTrivialization.srcTransport ⟨_, hγV τ₀⟩ y
          ((g.toTrivialization.srcTransport ⟨_, hγV τ⟩ y).symm (ξᵢ (y - !₂[0, cᵢ (α τ).1]))))) :
    ∃ r > 0, Tendsto (fun τ : unitInterval =>
      chartSobolevNormVec (P.region ∩ ball y₀ r) k 2 (P.expr (θ τ - θ τ₀))) (𝓝 τ₀) (𝓝 0) := by
  letI := T.σ.manifold
  letI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  let c := tripleCenter L₁ L₂ L'₂ L'₁
  have hc := validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁
  let t₀ : ℝ := (α τ₀).1
  have hk4 : 4 ≤ k := by have := D.m₁.stage.small.1; omega
  let baseP : T.M := P.base
  obtain ⟨O_tr, A_tr, hO_tr, hty₀_O, hAtr_cd, hAtr_eq⟩ :=
    smooth_srcTransport_ratio D hL₁ hL₂ hL'₂ hL'₁ a g (hγV τ₀) baseP y₀ (P.inPatch hy₀)
  have hO_y : IsOpen ({y : PlaneCoord | (t₀, y) ∈ O_tr} ∩ ball y₀ r_loc ∩
      {y : PlaneCoord | mᵢ.stage.map.outward true (y - !₂[0, cᵢ t₀]) ∈ (extChartAt T.I baseP).source}) :=
    ((hO_tr.preimage (continuous_const.prod_mk continuous_id)).inter isOpen_ball).inter
      ((isOpen_extChartAt_source baseP).preimage
        ((outward_cont mᵢ.stage.map true).comp (continuous_id.sub continuous_const)))
  have hy₀_Oy : y₀ ∈ {y : PlaneCoord | (t₀, y) ∈ O_tr} ∩ ball y₀ r_loc ∩
      {y : PlaneCoord | mᵢ.stage.map.outward true (y - !₂[0, cᵢ t₀]) ∈ (extChartAt T.I baseP).source} := by
    refine ⟨⟨hty₀_O, mem_ball_self hr_loc⟩, ?_⟩
    have hm0 := hmap_loc t₀ (by dsimp only [t₀]; simpa using hδ_loc) y₀ (mem_ball_self hr_loc)
    change mᵢ.stage.map.outward true (y₀ - !₂[0, cᵢ t₀]) ∈ (extChartAt T.I baseP).source
    rw [← hm0]
    exact P.inPatch hy₀
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.1 hO_y y₀ hy₀_Oy
  let r : ℝ := ρ / 4
  have hr_pos : 0 < r := by positivity
  let B : Set PlaneCoord := ball y₀ r
  let B' : Set PlaneCoord := ball y₀ (2 * r)
  let B'' : Set PlaneCoord := ball y₀ (3 * r)
  have hBB' : IsChartRelCompact B B' :=
    ⟨(isCompact_closedBall y₀ r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
      closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))⟩
  have hB'B'' : IsChartRelCompact B' B'' :=
    ⟨(isCompact_closedBall y₀ (2 * r)).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall,
      closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))⟩
  have hO_sub_B' : ({t₀} : Set ℝ) ×ˢ closure B' ⊆ O_tr := by
    rintro ⟨t, y⟩ ⟨ht, hy⟩
    rw [Set.mem_singleton_iff] at ht; subst ht
    exact (hρ_sub ((closure_ball_subset_closedBall.trans (closedBall_subset_ball (by dsimp only [r]; linarith))) hy)).1.1
  let P_src : FloerPatch mᵢ.stage.includeData.1.raw :=
    { base := P.base
      dim := P.dim
      frame := P.frame
      region := (fun y => y - !₂[0, cᵢ t₀]) '' B''
      isOpen_region := (Homeomorph.subRight (!₂[0, cᵢ t₀])).isOpenMap _ isOpen_ball
      isCompact_closure := by
        have hcl : closure ((fun y => y - !₂[0, cᵢ t₀]) '' B'') =
            (fun y => y - !₂[0, cᵢ t₀]) '' closure B'' :=
          (Homeomorph.subRight (!₂[0, cᵢ t₀])).image_closure B'' |>.symm
        rw [hcl]
        exact ((isCompact_closedBall y₀ (3 * r)).of_isClosed_subset isClosed_closure
          closure_ball_subset_closedBall).image (continuous_id.sub continuous_const)
      inPatch := fun w hw => by
        have hcl : closure ((fun y => y - !₂[0, cᵢ t₀]) '' B'') =
            (fun y => y - !₂[0, cᵢ t₀]) '' closure B'' :=
          (Homeomorph.subRight (!₂[0, cᵢ t₀])).image_closure B'' |>.symm
        rw [hcl] at hw
        obtain ⟨y, hy, rfl⟩ := hw
        exact (hρ_sub ((closure_ball_subset_closedBall.trans (closedBall_subset_ball (by dsimp only [r]; linarith))) hy)).2 }
  let F_src : PlaneCoord → Fin P.dim → ℝ := P_src.expr ξᵢ
  have hF_src : IsChartSobolevVec ((fun y => y - !₂[0, cᵢ t₀]) '' B'') k 2 F_src :=
    hξᵢ.2.1 P_src
  let A_fr : ℝ → PlaneCoord → ((Fin P.dim → ℝ) →L[ℝ] (Fin P.dim → ℝ)) := fun t y =>
    χ (t, y) • (P.frame.toContinuousLinearMap.comp ((A_tr t y).comp P.frame.symm.toContinuousLinearMap))
  have hAfr_cd : ContDiffOn ℝ ∞ (fun z : ℝ × PlaneCoord => A_fr z.1 z.2) O_tr :=
    hχ_cd.contDiffOn.smul (contDiffOn_const.clm_comp (hAtr_cd.clm_comp contDiffOn_const))
  obtain ⟨hsob_B, htend_B⟩ := tendsto_chartSobolevNormVec_mul_translate hk4 isOpen_ball isOpen_ball
    isOpen_ball hBB' hB'B'' hcᵢ_cont.continuousAt hF_src hO_tr hO_sub_B' hAfr_cd
  have hsob_τ := ((continuous_subtype_val.comp hα).tendsto τ₀).eventually hsob_B
  have htend_τ := htend_B.comp ((continuous_subtype_val.comp hα).tendsto τ₀)
  obtain ⟨U_t, _, hUt_o, _, ht₀U, hBV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hBB'.1 hO_tr
      (fun z hz => hO_sub_B' ⟨hz.1, (closure_mono (subset_closure.trans hBB'.2)) hz.2⟩)
  obtain ⟨δ_o, hδo_pos, hδo⟩ := Metric.isOpen_iff.1 hUt_o t₀ (ht₀U rfl)
  let δ₁ : ℝ := min δ_o δ_loc
  have hδ₁_pos : 0 < δ₁ := lt_min hδo_pos hδ_loc
  have hτ_near : ∀ᶠ τ in 𝓝 τ₀, |(α τ).1 - t₀| < δ₁ :=
    (Metric.tendsto_nhds.1 ((continuous_subtype_val.comp hα).tendsto τ₀) δ₁ hδ₁_pos).mono
      fun _ hτ => by rwa [Real.dist_eq] at hτ
  refine ⟨r, hr_pos, squeeze_zero_norm' ?_ htend_τ⟩
  filter_upwards [hτ_near, hsob_τ] with τ hτ hsob_now
  have hnn : 0 ≤ chartSobolevNormVec (P.region ∩ B) k 2 (P.expr (θ τ - θ τ₀)) :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  rw [Real.norm_of_nonneg hnn]
  have hpt_eq : ∀ y ∈ P.region ∩ B,
      P.expr (θ τ - θ τ₀) y =
        A_fr (α τ).1 y (F_src (y - !₂[0, cᵢ (α τ).1])) -
          A_fr t₀ y (F_src (y - !₂[0, cᵢ t₀])) := by
    intro y hy
    have hy_rloc : y ∈ ball y₀ r_loc := (hρ_sub ((ball_subset_ball (by dsimp only [r]; linarith)) hy.2)).1.2
    have heval : ∀ (τ' : unitInterval), |(α τ').1 - t₀| < δ₁ →
        A_fr (α τ').1 y (F_src (y - !₂[0, cᵢ (α τ').1])) = P.expr (θ τ') y := by
      intro τ' hτ'
      have hO' : ((α τ').1, y) ∈ O_tr :=
        hUV (Set.mk_mem_prod (hδo (by
          simpa [mem_ball, Real.dist_eq] using lt_of_lt_of_le hτ' (min_le_left _ _)))
          (hBV (subset_closure hy.2)))
      have hA := hAtr_eq (α τ').1 y (hγV τ') hO'
      have hm := hmap_loc (α τ').1 (lt_of_lt_of_le hτ' (min_le_right _ _)) y hy_rloc
      have hθ' := hθ_loc τ' (lt_of_lt_of_le hτ' (min_le_right _ _)) y hy_rloc
      dsimp only [A_fr, F_src, FloerPatch.expr, P_src, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
      rw [hA.2.2, hθ', _root_.map_smul, _root_.map_smul]
      congr 1
      change P.frame (T.toCoords P.base (floerPoint (tripleMap D (c t₀) (hc t₀)) y)
        ((g.toTrivialization.srcTransport ⟨_, hγV τ₀⟩ y)
          ((g.toTrivialization.srcTransport ⟨_, hγV τ'⟩ y).symm
            (T.fromCoords P.base (floerPoint (tripleMap D (c (α τ').1) (hc (α τ').1)) y)
              (P.frame.symm (P.frame
                (T.toCoords P.base (mᵢ.stage.map.outward true (y - !₂[0, cᵢ (α τ').1]))
                  (ξᵢ (y - !₂[0, cᵢ (α τ').1]))))))))) =
        P.frame (T.toCoords P.base (floerPoint (tripleMap D (c t₀) (hc t₀)) y)
          ((g.toTrivialization.srcTransport ⟨_, hγV τ₀⟩ y)
            ((g.toTrivialization.srcTransport ⟨_, hγV τ'⟩ y).symm
              (ξᵢ (y - !₂[0, cᵢ (α τ').1])))))
      rw [P.frame.symm_apply_apply]
      have hcan : T.fromCoords P.base (floerPoint (tripleMap D (c (α τ').1) (hc (α τ').1)) y)
          (T.toCoords P.base (mᵢ.stage.map.outward true (y - !₂[0, cᵢ (α τ').1]))
            (ξᵢ (y - !₂[0, cᵢ (α τ').1]))) = ξᵢ (y - !₂[0, cᵢ (α τ').1]) := by
        change T.fromCoords P.base ((tripleMap D (c (α τ').1) (hc (α τ').1)).outward true y)
          (T.toCoords P.base (mᵢ.stage.map.outward true (y - !₂[0, cᵢ (α τ').1]))
            (ξᵢ (y - !₂[0, cᵢ (α τ').1]))) = _
        rw [← hm]
        exact fromCoords_toCoords (tripleStage D (c (α τ').1) (hc (α τ').1)).includeData.1.raw P.base
          (by simpa [extChartAt_source] using hA.1) _
      rw [hcan]
    rw [heval τ hτ, heval τ₀ (by dsimp only [t₀]; simpa using hδ₁_pos)]
    simp only [FloerPatch.expr, Pi.sub_apply, map_sub]
  unfold chartSobolevNormVec
  refine Finset.sum_le_sum fun i _ => ?_
  have hae : (fun y => P.expr (θ τ - θ τ₀) y i) =ᵐ[volume.restrict (P.region ∩ B)]
      (fun y => (A_fr (α τ).1 y (F_src (y - !₂[0, cᵢ (α τ).1])) -
        A_fr t₀ y (F_src (y - !₂[0, cᵢ t₀]))) i) := by
    filter_upwards [ae_restrict_mem (P.isOpen_region.inter isOpen_ball).measurableSet] with y hy
    exact congrArg (fun v : Fin P.dim → ℝ => v i) (hpt_eq y hy)
  have hfin_B : chartSobolevENorm B k 2
      (fun y => (A_fr (α τ).1 y (F_src (y - !₂[0, cᵢ (α τ).1])) -
        A_fr t₀ y (F_src (y - !₂[0, cᵢ t₀]))) i) ≠ ⊤ :=
    HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Family.chartSobolevENorm_ne_top_of_sobolev
      (hsob_now i)
  have hinv := (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant
    (P.region ∩ B) (P.isOpen_region.inter isOpen_ball) k 2
    ⟨by norm_num, by norm_num⟩ _ _ hae
    (isChartSobolev_mono Set.inter_subset_left (hθ_sob τ i))).2.2
  rw [hinv]
  unfold chartSobolevNorm
  refine ENNReal.toReal_mono hfin_B ?_
  unfold chartSobolevENorm chartSobolevNormPow
  refine ENNReal.rpow_le_rpow (le_iInf fun G => le_iInf fun hG => ?_) (by norm_num)
  have hG_sub : HasChartWeakJet (P.region ∩ B) k 2 _ G := fun ab hab =>
    ⟨chartWeakDerivWord_mono Set.inter_subset_right (hG ab hab).1,
      (hG ab hab).2.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl)⟩
  refine (iInf₂_le G hG_sub).trans ?_
  unfold chartJetNormPow
  exact Finset.sum_le_sum fun ab _ => lintegral_mono_set Set.inter_subset_right

/-- For fixed `ξ₁, ξ₂, ξ₃` in the source carriers of `D.m₁, D.m₂, D.m₃`, the triple-preglued section
`triplePreglueRep (c (α τ)) ξ₁ ξ₂ ξ₃` defines a continuous curve `unitInterval → g.W`. -/
private theorem exists_continuous_triplePreglue (D : SmoothTripleData T p q r s k δ)
    {L₁ L₂ L'₂ L'₁ : ℝ}
    (hL₁ : (D.R₀ : ℝ) + 4 ≤ L₁) (hL₂ : L₁ + (D.R₀ : ℝ) + 4 ≤ L₂)
    (hL'₂ : (D.R₀ : ℝ) + 4 ≤ L'₂) (hL'₁ : L'₂ + (D.R₀ : ℝ) + 4 ≤ L'₁)
    (a : unitInterval) {V : Set (FloerParameterFiber T p s k δ)}
    (g : FloerGeometricTrivialization
      (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ a.1)
        (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ a.1)).includeData V)
    (α : unitInterval → unitInterval) (hα : Continuous α)
    (hγV : ∀ τ : unitInterval,
      (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ (α τ).1)
        (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ (α τ).1)).includeData ∈ V)
    {ξ₁ : FloerAlong D.m₁.stage.includeData.1.raw}
    {ξ₂ : FloerAlong D.m₂.stage.includeData.1.raw}
    {ξ₃ : FloerAlong D.m₃.stage.includeData.1.raw}
    (hξ₁ : ξ₁ ∈ D.m₁.src.choice.sourceCarrier)
    (hξ₂ : ξ₂ ∈ D.m₂.src.choice.sourceCarrier)
    (hξ₃ : ξ₃ ∈ D.m₃.src.choice.sourceCarrier) :
    ∃ w_curve : unitInterval → g.W,
      Continuous w_curve ∧
      ∀ τ : unitInterval,
        let βτ : V := ⟨(tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ (α τ).1)
          (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ (α τ).1)).includeData, hγV τ⟩
        letI := g.toTrivialization.normedWs βτ
        letI := g.toTrivialization.spaceWs βτ
        (g.toTrivialization.srcModel βτ).rel (g.toTrivialization.srcIso βτ (w_curve τ))
          (triplePreglueRep (tripleCenter L₁ L₂ L'₂ L'₁ (α τ).1) ξ₁ ξ₂ ξ₃) := by
  letI := T.σ.manifold
  letI := T.σ.finite
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  set R := tripleCutRadius D.R₀ L₁ L₂ L'₂ L'₁
  let c := tripleCenter L₁ L₂ L'₂ L'₁
  have hc := validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁
  let γ : ℝ → FloerStage T p s k δ R := fun t => tripleStage D (c t) (hc t)
  let β : unitInterval → V := fun τ => ⟨(γ (α τ).1).includeData, hγV τ⟩
  have hc1_nn : ∀ t : ℝ, 0 ≤ (c t).1 := fun t => by
    have h0 : 0 ≤ Real.smoothTransition t := Real.smoothTransition.nonneg t
    have h1 : Real.smoothTransition t ≤ 1 := Real.smoothTransition.le_one t
    have hR0 : (0 : ℝ) ≤ (D.R₀ : ℝ) := Nat.cast_nonneg _
    dsimp only [c, tripleCenter]; nlinarith
  have hc3_np : ∀ t : ℝ, (c t).2.2 ≤ 0 := fun t => by
    have h0 : 0 ≤ Real.smoothTransition t := Real.smoothTransition.nonneg t
    have h1 : Real.smoothTransition t ≤ 1 := Real.smoothTransition.le_one t
    have hR0 : (0 : ℝ) ≤ (D.R₀ : ℝ) := Nat.cast_nonneg _
    dsimp only [c, tripleCenter]; nlinarith
  have hex : ∀ τ : unitInterval, ∃ w : g.W,
      letI := g.toTrivialization.normedWs (β τ)
      letI := g.toTrivialization.spaceWs (β τ)
      (g.toTrivialization.srcModel (β τ)).rel (g.toTrivialization.srcIso (β τ) w)
        (triplePreglueRep (c (α τ).1) ξ₁ ξ₂ ξ₃) := by
    intro τ
    letI := g.toTrivialization.normedWs (β τ)
    letI := g.toTrivialization.spaceWs (β τ)
    have hmem := triplePreglueRep_mem_sourceCarrier D (hc (α τ).1) (hc1_nn (α τ).1) (hc3_np (α τ).1)
      (g.toTrivialization.srcModel (β τ)).choice hξ₁ hξ₂ hξ₃
    obtain ⟨u, hu⟩ := (g.toTrivialization.srcModel (β τ)).isRealization.surj _ hmem
    exact ⟨(g.toTrivialization.srcIso (β τ)).symm u, by simpa using hu⟩
  choose w_curve hw_rel using hex
  have hcont : Continuous w_curve := by
    rw [continuous_iff_continuousAt]
    intro τ₀
    letI := g.toTrivialization.normedWs (β τ₀)
    letI := g.toTrivialization.spaceWs (β τ₀)
    let t₀ : ℝ := (α τ₀).1
    let X₀ := (γ t₀).includeData.1.raw
    -- Build `c_src` at `t₀` with outer tubes equal to `D.m₁.src.choice.tube true` and `D.m₃.src.choice.tube false`.
    let cpack := mkTripleNormChoice D (hc t₀)
    let c_src := cpack.1
    have hcut_ge := cpack.2.1
    obtain ⟨W_src, _, _, _, m_src, hm_src_choice⟩ := FloerModels.proved.1 (γ t₀).includeData.1 c_src
    obtain ⟨eW, heW, _⟩ := FloerModels.proved.2.2.1 (γ t₀).includeData.1
      (g.toTrivialization.Ws (β τ₀)) W_src (g.toTrivialization.srcModel (β τ₀)) m_src
    let isoW : g.W ≃L[ℝ] W_src := (g.toTrivialization.srcIso (β τ₀)).trans eW
    suffices h_iso : Tendsto (fun τ : unitInterval => ‖isoW (w_curve τ - w_curve τ₀)‖) (𝓝 τ₀) (𝓝 0) by
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      have hC_pos : 0 < ‖(isoW.symm : W_src →L[ℝ] g.W)‖ + 1 := by positivity
      have h0 := Metric.tendsto_nhds.1 h_iso (ε / (‖(isoW.symm : W_src →L[ℝ] g.W)‖ + 1)) (div_pos hε hC_pos)
      filter_upwards [h0] with τ hτ
      rw [dist_eq_norm]
      have hle : ‖w_curve τ - w_curve τ₀‖ ≤ ‖(isoW.symm : W_src →L[ℝ] g.W)‖ * ‖isoW (w_curve τ - w_curve τ₀)‖ := by
        have heq : w_curve τ - w_curve τ₀ = isoW.symm (isoW (w_curve τ - w_curve τ₀)) :=
          (isoW.symm_apply_apply _).symm
        conv_lhs => rw [heq]
        exact isoW.symm.toContinuousLinearMap.le_opNorm _
      have hnorm : ‖isoW (w_curve τ - w_curve τ₀)‖ < ε / (‖(isoW.symm : W_src →L[ℝ] g.W)‖ + 1) := by
        simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hτ
      calc ‖w_curve τ - w_curve τ₀‖
          ≤ ‖(isoW.symm : W_src →L[ℝ] g.W)‖ * ‖isoW (w_curve τ - w_curve τ₀)‖ := hle
        _ ≤ (‖(isoW.symm : W_src →L[ℝ] g.W)‖ + 1) * ‖isoW (w_curve τ - w_curve τ₀)‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (‖(isoW.symm : W_src →L[ℝ] g.W)‖ + 1) * (ε / (‖(isoW.symm : W_src →L[ℝ] g.W)‖ + 1)) :=
            mul_lt_mul_of_pos_left hnorm hC_pos
        _ = ε := mul_div_cancel₀ ε hC_pos.ne'
    let σs : unitInterval → PlaneCoord → (T.E ≃L[ℝ] T.E) :=
      fun τ y => g.toTrivialization.srcTransport (β τ) y
    let θ : unitInterval → FloerAlong X₀ := fun τ y =>
      σs τ₀ y ((σs τ y).symm (triplePreglueRep (c (α τ).1) ξ₁ ξ₂ ξ₃ y))
    have hθ_rel : ∀ τ : unitInterval, m_src.rel (isoW (w_curve τ)) (θ τ) := by
      intro τ
      obtain ⟨ξ_ref, hξ_ref⟩ := g.toTrivialization.srcRef.isRealization.exists_rep (w_curve τ)
      have hτ_rep := g.toTrivialization.src_rep (β τ) (w_curve τ) ξ_ref hξ_ref
      have hτ₀_rep := g.toTrivialization.src_rep (β τ₀) (w_curve τ) ξ_ref hξ_ref
      have hae_τ := sourceModel_rel_ae_eq (g.toTrivialization.srcModel (β τ)) hτ_rep (hw_rel τ)
      have hτ₀_θ : (g.toTrivialization.srcModel (β τ₀)).rel
          (g.toTrivialization.srcIso (β τ₀) (w_curve τ)) (θ τ) := by
        refine sourceModel_rel_of_ae (g.toTrivialization.srcModel (β τ₀)) hτ₀_rep ?_
        filter_upwards [hae_τ] with y hy
        change σs τ₀ y (ξ_ref y) = σs τ₀ y ((σs τ y).symm (triplePreglueRep (c (α τ).1) ξ₁ ξ₂ ξ₃ y))
        have hy' : σs τ y (ξ_ref y) = triplePreglueRep (c (α τ).1) ξ₁ ξ₂ ξ₃ y := hy
        rw [← hy', (σs τ y).symm_apply_apply]
      exact heW (g.toTrivialization.srcIso (β τ₀) (w_curve τ)) (θ τ) hτ₀_θ
    have hsub_mem : ∀ τ : unitInterval, θ τ - θ τ₀ ∈ c_src.sourceCarrier := fun τ => by
      have h1 := m_src.isRealization.rep_mem _ _ (hθ_rel τ)
      have h0 := m_src.isRealization.rep_mem _ _ (hθ_rel τ₀)
      rw [hm_src_choice] at h1 h0
      exact (sourceSpace c_src).sub.sub_mem h1 h0
    have hnorm_eq : ∀ τ : unitInterval,
        ‖isoW (w_curve τ - w_curve τ₀)‖ =
          (∑ j : Fin c_src.m, chartSobolevNormVec (c_src.patch j).region k 2
            ((c_src.patch j).expr (θ τ - θ τ₀))) +
          ∑ b : Bool, floerTailNorm k δ c_src.cut (X₀.tubeExpr b (c_src.tube b) (θ τ - θ τ₀)) := by
      intro τ
      have hsub_rel : m_src.rel (isoW (w_curve τ - w_curve τ₀)) (θ τ - θ τ₀) := by
        rw [map_sub, sub_eq_add_neg, sub_eq_add_neg]
        simpa only [neg_one_smul] using m_src.isRealization.rel_add _ _ _ _ (hθ_rel τ)
          (m_src.isRealization.rel_smul (-1) _ _ (hθ_rel τ₀))
      rw [m_src.isRealization.norm_rep _ _ hsub_rel, hm_src_choice]
      rfl
    -- Step A: `σs τ y = id` when `|y 1| ≥ R`, since `tripleMap` is end-constant outside `|y 1| ≥ R`.
    have hσs_id : ∀ (τ : unitInterval) (y : PlaneCoord), (R : ℝ) ≤ |y 1| → ∀ v : T.E, σs τ y v = v := by
      intro τ y hy v
      have h1 := g.srcTransport_eq (β τ) y v
      have hu_eq : (tripleMap D (c (α τ).1) (hc (α τ).1)).outward true y =
          (tripleMap D (c a.1) (hc a.1)).outward true y := by
        rw [tripleMap_end_const D (c (α τ).1) (hc (α τ).1) y (by linarith),
          tripleMap_end_const D (c a.1) (hc a.1) y (by linarith)]
      change σs τ y v = v
      have h2 : σs τ y v = g.transport.map ((tripleMap D (c a.1) (hc a.1)).outward true y)
          ((tripleMap D (c (α τ).1) (hc (α τ).1)).outward true y) v := h1
      rw [h2, hu_eq, g.transport.map_diag]; rfl
    have floerTailNorm_congr_endStrip : ∀ {n : ℕ} {f₁ f₂ : PlaneCoord → Fin n → ℝ},
        (∀ y ∈ endStrip c_src.cut, f₁ y = f₂ y) →
        floerTailNorm k δ c_src.cut f₁ = floerTailNorm k δ c_src.cut f₂ := by
      intro n f₁ f₂ hfg
      have hjet : ∀ G, FloerTailJet k c_src.cut f₁ G ↔ FloerTailJet k c_src.cut f₂ G := fun G => by
        constructor <;> intro h i ab hab
        · refine ⟨(chartWeakDerivWord_congr _ _ ?_ _).1 (h i ab hab).1, (h i ab hab).2.1, (h i ab hab).2.2⟩
          filter_upwards [ae_restrict_mem (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet]
            with y hy
          exact congrArg (fun v => v i) (hfg y hy)
        · refine ⟨(chartWeakDerivWord_congr _ _ ?_ _).2 (h i ab hab).1, (h i ab hab).2.1, (h i ab hab).2.2⟩
          filter_upwards [ae_restrict_mem (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2)).continuous).measurableSet]
            with y hy
          exact congrArg (fun v => v i) (hfg y hy)
      simp only [floerTailNorm, hjet]
    -- Step B: Tail norms tend to `0` by `tendsto_floerTailNorm_translate`.
    have htail_tend : ∀ b : Bool, Tendsto (fun τ : unitInterval =>
        floerTailNorm k δ c_src.cut (X₀.tubeExpr b (c_src.tube b) (θ τ - θ τ₀))) (𝓝 τ₀) (𝓝 0) := by
      intro b
      cases b with
      | true =>
        have hNM : D.m₁.src.choice.cut + (c t₀).1 + 1 ≤ c_src.cut := by
          have hc1_le : (c t₀).1 ≤ (R : ℝ) := by
            have := (hc t₀).bound₁; have := le_abs_self (c t₀).1; have := Nat.cast_nonneg (α := ℝ) D.R₀; linarith
          have := ((le_max_left _ _).trans (le_max_right _ _)).trans hcut_ge; linarith
        have htr := (tendsto_floerTailNorm_translate hNM (hξ₁.2.2 true)).comp
          (((contDiff_tripleCenter_fst L₁ L₂ L'₂ L'₁).continuous.comp
            (continuous_subtype_val.comp hα)).tendsto τ₀)
        refine htr.congr fun τ => ?_
        -- Show `X₀.tubeExpr true (c_src.tube true) (θ τ - θ τ₀)` agrees on `endStrip c_src.cut` with the translated `D.m₁.tubeExpr`.
        have heq_end : ∀ y ∈ endStrip c_src.cut,
            X₀.tubeExpr true (c_src.tube true) (θ τ - θ τ₀) y =
              D.m₁.stage.includeData.1.raw.tubeExpr true (D.m₁.src.choice.tube true) ξ₁ (y - !₂[0, (c (α τ).1).1]) -
                D.m₁.stage.includeData.1.raw.tubeExpr true (D.m₁.src.choice.tube true) ξ₁ (y - !₂[0, (c t₀).1]) := by
          intro y hy
          have hyR : (R : ℝ) + 4 < y 1 := lt_of_le_of_lt ((le_max_left _ _).trans hcut_ge) hy
          have hy_abs : (R : ℝ) ≤ |y 1| := by rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) R])]; linarith
          have heval_τ : ∀ τ' : unitInterval, θ τ' y = ξ₁ (y - !₂[0, (c (α τ').1).1]) := fun τ' => by
            have hmid12 : ((c (α τ').1).1 + (c (α τ').1).2.1) / 2 + 2 ≤ y 1 := by
              have := (hc (α τ').1).bound₁; have := (hc (α τ').1).bound₂
              have := le_abs_self (c (α τ').1).1; have := le_abs_self (c (α τ').1).2.1
              have := Nat.cast_nonneg (α := ℝ) D.R₀; linarith
            have hmid23 : ((c (α τ').1).2.1 + (c (α τ').1).2.2) / 2 + 2 ≤ y 1 := by
              have := (hc (α τ').1).bound₂; have := (hc (α τ').1).bound₃
              have := le_abs_self (c (α τ').1).2.1; have := le_abs_self (c (α τ').1).2.2
              have := Nat.cast_nonneg (α := ℝ) D.R₀; linarith
            have hinv : (σs τ' y).symm (triplePreglueRep (c (α τ').1) ξ₁ ξ₂ ξ₃ y) =
                triplePreglueRep (c (α τ').1) ξ₁ ξ₂ ξ₃ y :=
              (σs τ' y).injective (by rw [(σs τ' y).apply_symm_apply, hσs_id τ' y hy_abs])
            dsimp only [θ]
            rw [hσs_id τ₀ y hy_abs, hinv]
            simp only [triplePreglueRep,
              floerCut_one_of_two_le (show 2 ≤ y 1 - ((c (α τ').1).1 + (c (α τ').1).2.1) / 2 by linarith),
              floerCut_zero_of_le_one (show ((c (α τ').1).1 + (c (α τ').1).2.1) / 2 - y 1 ≤ 1 by linarith),
              floerCut_zero_of_le_one (show ((c (α τ').1).2.1 + (c (α τ').1).2.2) / 2 - y 1 ≤ 1 by linarith),
              one_smul, zero_mul, zero_smul, add_zero]
          have hpt : ∀ τ' : unitInterval,
              (tripleMap D (c t₀) (hc t₀)).outward true y =
                D.m₁.stage.map.outward true (y - !₂[0, (c (α τ').1).1]) := fun τ' => by
            have h0 : (y - !₂[0, (c (α τ').1).1]) 0 = y 0 := by simp
            have h1 : (y - !₂[0, (c (α τ').1).1]) 1 = y 1 - (c (α τ').1).1 := by simp
            have hR1 : (D.R₀ : ℝ) ≤ |y 1 - (c (α τ').1).1| := by
              have := (hc (α τ').1).bound₁; have := le_abs_self (c (α τ').1).1
              have := Nat.cast_nonneg (α := ℝ) D.R₀
              rw [abs_of_nonneg (by linarith)]; linarith
            have hpos1 : 0 ≤ y 1 - (c (α τ').1).1 := by
              have := (hc (α τ').1).bound₁; have := le_abs_self (c (α τ').1).1
              have := Nat.cast_nonneg (α := ℝ) D.R₀; linarith
            rw [tripleMap_end_const D (c t₀) (hc t₀) y (by linarith),
              if_pos (by linarith [Nat.cast_nonneg (α := ℝ) R])]
            rw [D.hSmooth₁.2 (y - !₂[0, (c (α τ').1).1]) (by rw [h1]; exact hR1),
              if_pos (by rw [h1]; exact hpos1), h0]
          dsimp only [FloerCylinderInput.tubeExpr, reflectAt]
          simp only [↓reduceIte, Pi.sub_apply, heval_τ τ, heval_τ τ₀, map_sub]
          dsimp only [X₀, γ, tripleStage, FloerStage.includeData, c_src, cpack, mkTripleNormChoice]
          have h0τ : (y - !₂[0, (c (α τ).1).1]) 0 = y 0 := by simp
          have h0₀ : (y - !₂[0, (c t₀).1]) 0 = y 0 := by simp
          congr 1
          · rw [h0τ, hpt τ]
          · rw [h0₀, hpt τ₀]
        exact (floerTailNorm_congr_endStrip heq_end).symm
      | false =>
        have hNM : D.m₃.src.choice.cut + (-(c t₀).2.2) + 1 ≤ c_src.cut := by
          have hc3_le : -(c t₀).2.2 ≤ (R : ℝ) := by
            have := (hc t₀).bound₃; have := neg_le_abs (c t₀).2.2; have := Nat.cast_nonneg (α := ℝ) D.R₀; linarith
          have := ((le_max_right _ _).trans (le_max_right _ _)).trans hcut_ge; linarith
        have htr := (tendsto_floerTailNorm_translate hNM (hξ₃.2.2 false)).comp
          ((((contDiff_tripleCenter_snd_snd L₁ L₂ L'₂ L'₁).continuous.neg).comp
            (continuous_subtype_val.comp hα)).tendsto τ₀)
        refine htr.congr fun τ => ?_
        have heq_end : ∀ y ∈ endStrip c_src.cut,
            X₀.tubeExpr false (c_src.tube false) (θ τ - θ τ₀) y =
              D.m₃.stage.includeData.1.raw.tubeExpr false (D.m₃.src.choice.tube false) ξ₃
                  (y - !₂[0, -((c (α τ).1).2.2)]) -
                D.m₃.stage.includeData.1.raw.tubeExpr false (D.m₃.src.choice.tube false) ξ₃
                  (y - !₂[0, -((c t₀).2.2)]) := by
          intro y hy
          have hyR : (R : ℝ) + 4 < y 1 := lt_of_le_of_lt ((le_max_left _ _).trans hcut_ge) hy
          have hr1 : (reflectAt false y) 1 = -(y 1) := by simp [reflectAt, planeDir]; ring
          have hry_abs : (R : ℝ) ≤ |(reflectAt false y) 1| := by
            rw [hr1, abs_neg, abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) R])]; linarith
          have heval_τ : ∀ τ' : unitInterval,
              θ τ' (reflectAt false y) = ξ₃ (reflectAt false (y - !₂[0, -((c (α τ').1).2.2)])) := fun τ' => by
            have hmid12 : -(y 1) ≤ ((c (α τ').1).1 + (c (α τ').1).2.1) / 2 - 2 := by
              have := (hc (α τ').1).bound₁; have := (hc (α τ').1).bound₂
              have := neg_le_abs (c (α τ').1).1; have := neg_le_abs (c (α τ').1).2.1
              have := Nat.cast_nonneg (α := ℝ) D.R₀; linarith
            have hmid23 : -(y 1) ≤ ((c (α τ').1).2.1 + (c (α τ').1).2.2) / 2 - 2 := by
              have := (hc (α τ').1).bound₂; have := (hc (α τ').1).bound₃
              have := neg_le_abs (c (α τ').1).2.1; have := neg_le_abs (c (α τ').1).2.2
              have := Nat.cast_nonneg (α := ℝ) D.R₀; linarith
            have hinv : (σs τ' (reflectAt false y)).symm (triplePreglueRep (c (α τ').1) ξ₁ ξ₂ ξ₃ (reflectAt false y)) =
                triplePreglueRep (c (α τ').1) ξ₁ ξ₂ ξ₃ (reflectAt false y) :=
              (σs τ' (reflectAt false y)).injective
                (by rw [(σs τ' (reflectAt false y)).apply_symm_apply, hσs_id τ' _ hry_abs])
            have hrefl : reflectAt false y - !₂[0, (c (α τ').1).2.2] =
                reflectAt false (y - !₂[0, -((c (α τ').1).2.2)]) := by
              ext j; fin_cases j
              · simp [reflectAt, planeDir]
              · simp [reflectAt, planeDir]; ring
            dsimp only [θ]
            rw [hσs_id τ₀ _ hry_abs, hinv]
            simp only [triplePreglueRep, hr1,
              floerCut_zero_of_le_one (show -(y 1) - ((c (α τ').1).1 + (c (α τ').1).2.1) / 2 ≤ 1 by linarith),
              floerCut_zero_of_le_one (show -(y 1) - ((c (α τ').1).2.1 + (c (α τ').1).2.2) / 2 ≤ 1 by linarith),
              floerCut_one_of_two_le (show 2 ≤ ((c (α τ').1).2.1 + (c (α τ').1).2.2) / 2 - -(y 1) by linarith),
              mul_zero, zero_smul, one_smul, zero_add, hrefl]
          have hpt : ∀ τ' : unitInterval,
              (tripleMap D (c t₀) (hc t₀)).outward false y =
                D.m₃.stage.map.outward false (y - !₂[0, -((c (α τ').1).2.2)]) := fun τ' => by
            have h0 : (y - !₂[0, -((c (α τ').1).2.2)]) 0 = y 0 := by simp
            have h1 : (y - !₂[0, -((c (α τ').1).2.2)]) 1 = y 1 + (c (α τ').1).2.2 := by simp [sub_eq_add_neg]
            have hr0 : (reflectAt false (y - !₂[0, -((c (α τ').1).2.2)])) 0 = y 0 := by simp [reflectAt, planeDir]
            have hr1' : (reflectAt false (y - !₂[0, -((c (α τ').1).2.2)])) 1 = -(y 1 + (c (α τ').1).2.2) := by
              simp [reflectAt, planeDir]; ring
            have hR3 : (D.R₀ : ℝ) ≤ |-(y 1 + (c (α τ').1).2.2)| := by
              have := (hc (α τ').1).bound₃; have := neg_le_abs (c (α τ').1).2.2
              have := Nat.cast_nonneg (α := ℝ) D.R₀
              rw [abs_neg, abs_of_nonneg (by linarith)]; linarith
            have hneg3 : ¬ 0 ≤ -(y 1 + (c (α τ').1).2.2) := by
              have := (hc (α τ').1).bound₃; have := neg_le_abs (c (α τ').1).2.2
              have := Nat.cast_nonneg (α := ℝ) D.R₀; linarith
            have hlhs : (tripleMap D (c t₀) (hc t₀)).outward false y =
                (tripleMap D (c t₀) (hc t₀)).outward true (reflectAt false y) := by
              change (tripleMap D (c t₀) (hc t₀)).u ((y 0 : FloerTime), -(y 1)) =
                (tripleMap D (c t₀) (hc t₀)).u (((reflectAt false y) 0 : FloerTime), (reflectAt false y) 1)
              have hr00 : (reflectAt false y) 0 = y 0 := by simp [reflectAt, planeDir]
              rw [hr00, hr1]
            have hrhs : D.m₃.stage.map.outward false (y - !₂[0, -((c (α τ').1).2.2)]) =
                D.m₃.stage.map.outward true (reflectAt false (y - !₂[0, -((c (α τ').1).2.2)])) := by
              change D.m₃.stage.map.u (((y - !₂[0, -((c (α τ').1).2.2)]) 0 : FloerTime),
                  -((y - !₂[0, -((c (α τ').1).2.2)]) 1)) =
                D.m₃.stage.map.u (((reflectAt false (y - !₂[0, -((c (α τ').1).2.2)])) 0 : FloerTime),
                  (reflectAt false (y - !₂[0, -((c (α τ').1).2.2)])) 1)
              rw [h0, h1, hr0, hr1']
            rw [hlhs, tripleMap_end_const D (c t₀) (hc t₀) (reflectAt false y) (by linarith),
              if_neg (by rw [hr1]; linarith [Nat.cast_nonneg (α := ℝ) R]),
              show (reflectAt false y) 0 = y 0 by simp [reflectAt, planeDir]]
            rw [hrhs, D.hSmooth₃.2 _ (by rw [hr1']; exact hR3), if_neg (by rw [hr1']; exact hneg3), hr0]
          dsimp only [FloerCylinderInput.tubeExpr]
          simp only [Pi.sub_apply, heval_τ τ, heval_τ τ₀, map_sub]
          dsimp only [X₀, γ, tripleStage, FloerStage.includeData, c_src, cpack, mkTripleNormChoice]
          have h0τ : (y - !₂[0, -((c (α τ).1).2.2)]) 0 = y 0 := by simp
          have h0₀ : (y - !₂[0, -((c t₀).2.2)]) 0 = y 0 := by simp
          congr 1
          · rw [h0τ, hpt τ]
          · rw [h0₀, hpt τ₀]
        exact (floerTailNorm_congr_endStrip heq_end).symm
    -- Step C: Patch norms tend to `0`.
    have hpatch_tend : ∀ j : Fin c_src.m,
        Tendsto (fun τ : unitInterval =>
          chartSobolevNormVec (c_src.patch j).region k 2 ((c_src.patch j).expr (θ τ - θ τ₀)))
          (𝓝 τ₀) (𝓝 0) := by
      intro j
      let P := c_src.patch j
      let m12 : ℝ → ℝ := fun t => ((c t).1 + (c t).2.1) / 2
      let m23 : ℝ → ℝ := fun t => ((c t).2.1 + (c t).2.2) / 2
      have hm12_cd : ContDiff ℝ ∞ m12 :=
        ((contDiff_tripleCenter_fst L₁ L₂ L'₂ L'₁).add (contDiff_tripleCenter_snd_fst L₁ L₂ L'₂ L'₁)).div_const 2
      have hm23_cd : ContDiff ℝ ∞ m23 :=
        ((contDiff_tripleCenter_snd_fst L₁ L₂ L'₂ L'₁).add (contDiff_tripleCenter_snd_snd L₁ L₂ L'₂ L'₁)).div_const 2
      have hgap_m : ∀ t : ℝ, 4 ≤ m12 t - m23 t := fun t => by
        have := (hc t).gap₁₂; have := (hc t).gap₂₃; have := Nat.cast_nonneg (α := ℝ) D.R₀
        dsimp only [m12, m23]; linarith
      -- Obtain `δ_mid > 0` such that `|t - t₀| < δ_mid → |m12 t - m12 t₀| < 1/4 ∧ |m23 t - m23 t₀| < 1/4`.
      have hmid_near : ∃ δ_m > 0, ∀ t : ℝ, |t - t₀| < δ_m →
          |m12 t - m12 t₀| < 1 / 4 ∧ |m23 t - m23 t₀| < 1 / 4 := by
        have h1 : ∀ᶠ t in 𝓝 t₀, |m12 t - m12 t₀| < 1 / 4 :=
          (Metric.tendsto_nhds.1 hm12_cd.continuous.continuousAt (1 / 4) (by norm_num)).mono
            fun _ ht => by rwa [Real.dist_eq] at ht
        have h2 : ∀ᶠ t in 𝓝 t₀, |m23 t - m23 t₀| < 1 / 4 :=
          (Metric.tendsto_nhds.1 hm23_cd.continuous.continuousAt (1 / 4) (by norm_num)).mono
            fun _ ht => by rwa [Real.dist_eq] at ht
        obtain ⟨δ_m, hδm, hball⟩ := Metric.mem_nhds_iff.1 (h1.and h2)
        exact ⟨δ_m, hδm, fun t ht => hball (by simpa [mem_ball, Real.dist_eq] using ht)⟩
      obtain ⟨δ_m, hδm_pos, hδm⟩ := hmid_near
      have hcoord_dist : ∀ (y₀ y : PlaneCoord) (r₀ : ℝ), y ∈ ball y₀ r₀ → |y 1 - y₀ 1| < r₀ := by
        intro y₀ y r₀ hy
        have hd : ‖y - y₀‖ < r₀ := by simpa [mem_ball, dist_eq_norm] using hy
        have h1 : |y 1 - y₀ 1| ≤ ‖y - y₀‖ := by
          rw [EuclideanSpace.norm_eq]
          exact Real.le_sqrt_of_sq_le (by
            rw [Fin.sum_univ_two]
            simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
            nlinarith [sq_nonneg (y 0 - y₀ 0), sq_abs (y 1 - y₀ 1)])
        exact lt_of_le_of_lt h1 hd
      -- Cover `closure P.region` by small balls.
      have hball_ex : ∀ y₀ ∈ closure P.region, ∃ r > 0,
          Tendsto (fun τ : unitInterval =>
            chartSobolevNormVec (P.region ∩ ball y₀ r) k 2 (P.expr (θ τ - θ τ₀))) (𝓝 τ₀) (𝓝 0) := by
        intro y₀ hy₀
        have hzero_case : ∀ r > 0,
            (∀ τ : unitInterval, |(α τ).1 - t₀| < δ_m → ∀ y ∈ ball y₀ r,
              triplePreglueRep (c (α τ).1) ξ₁ ξ₂ ξ₃ y = 0) →
            ∃ r' > 0, Tendsto (fun τ : unitInterval =>
              chartSobolevNormVec (P.region ∩ ball y₀ r') k 2 (P.expr (θ τ - θ τ₀))) (𝓝 τ₀) (𝓝 0) := by
          intro r hr h0
          refine ⟨r, hr, tendsto_const_nhds.congr' ?_⟩
          have hτ_m : ∀ᶠ τ in 𝓝 τ₀, |(α τ).1 - t₀| < δ_m :=
            (Metric.tendsto_nhds.1 ((continuous_subtype_val.comp hα).tendsto τ₀) δ_m hδm_pos).mono
              fun _ hτ => by rwa [Real.dist_eq] at hτ
          filter_upwards [hτ_m] with τ hτ
          symm
          unfold chartSobolevNormVec
          refine Finset.sum_eq_zero fun i _ => ?_
          have hae : (fun _ : PlaneCoord => (0 : ℝ)) =ᵐ[volume.restrict (P.region ∩ ball y₀ r)]
              (fun y => P.expr (θ τ - θ τ₀) y i) := by
            filter_upwards [ae_restrict_mem (P.isOpen_region.inter isOpen_ball).measurableSet] with y hy
            have hz1 : θ τ y = 0 := by dsimp only [θ]; rw [h0 τ hτ y hy.2]; simp
            have hz0 : θ τ₀ y = 0 := by dsimp only [θ]; rw [h0 τ₀ (by dsimp only [t₀]; simpa using hδm_pos) y hy.2]; simp
            simp only [FloerPatch.expr, Pi.sub_apply, hz1, hz0, sub_self, map_zero]; rfl
          have hzero_sc : IsChartSobolev (P.region ∩ ball y₀ r) k 2 (fun _ : PlaneCoord => (0 : ℝ)) :=
            ⟨fun _ _ => 0, fun ab _ => ⟨chartWeakDerivWord_ae_zero _ (chartDirectionWord ab) EventuallyEq.rfl, Memℒp.zero⟩⟩
          have hinv := (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.aeInvariant
            (P.region ∩ ball y₀ r) (P.isOpen_region.inter isOpen_ball) k 2
            ⟨by norm_num, by norm_num⟩ _ _ hae hzero_sc).2.2
          rw [← hinv]
          unfold chartSobolevNorm
          rw [HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.Family.chartSobolevENorm_zero,
            ENNReal.zero_toReal]
        by_cases h1 : m12 t₀ + 1 / 2 < y₀ 1
        · refine tendsto_patch_cut_shift D hL₁ hL₂ hL'₂ hL'₁ a g α hα hγV P y₀ hy₀ D.m₁
            (fun t => (c t).1) (contDiff_tripleCenter_fst L₁ L₂ L'₂ L'₁).continuous
            (fun z => floerCut (z.2 1 - m12 z.1))
            (contDiff_floerCut.comp (((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.comp contDiff_snd).sub
              (hm12_cd.comp contDiff_fst)))
            ξ₁ hξ₁ θ (fun τ => (hsub_mem τ).2.1 P) δ_m (1 / 4) hδm_pos (by norm_num) ?_ ?_
          · intro t ht y hy
            have hm := abs_lt.1 (hδm t ht).1; have hd := abs_lt.1 (hcoord_dist y₀ y _ hy)
            have h0 : (y - !₂[0, (c t).1]) 0 = y 0 := by simp
            have h1' : (y - !₂[0, (c t).1]) 1 = y 1 - (c t).1 := by simp
            change tripleU D (c t) ((y 0 : FloerTime), y 1) =
              D.m₁.stage.map.u (((y - !₂[0, (c t).1]) 0 : FloerTime), (y - !₂[0, (c t).1]) 1)
            rw [h0, h1']
            exact tripleU_eq_one D (hc t) (y 0 : FloerTime) (x := y 1) (by dsimp only [m12] at h1 hm; linarith)
          · intro τ hτ y hy
            have hm1 := abs_lt.1 (hδm (α τ).1 hτ).1; have hm2 := abs_lt.1 (hδm (α τ).1 hτ).2
            have hd := abs_lt.1 (hcoord_dist y₀ y _ hy); have hgp := hgap_m (α τ).1
            dsimp only [θ, triplePreglueRep]
            rw [floerCut_zero_of_le_one (show ((c (α τ).1).1 + (c (α τ).1).2.1) / 2 - y 1 ≤ 1 by
                  dsimp only [m12] at h1 hm1; linarith),
              floerCut_zero_of_le_one (show ((c (α τ).1).2.1 + (c (α τ).1).2.2) / 2 - y 1 ≤ 1 by
                  dsimp only [m12, m23] at h1 hm1 hm2 hgp; linarith)]
            simp only [zero_mul, zero_smul, add_zero, _root_.map_smul]; rfl
        · by_cases h2 : m12 t₀ - 1 / 2 < y₀ 1
          · refine hzero_case (1 / 8) (by norm_num) fun τ hτ y hy => ?_
            have hm1 := abs_lt.1 (hδm (α τ).1 hτ).1; have hgp := hgap_m (α τ).1
            have hd := abs_lt.1 (hcoord_dist y₀ y _ hy)
            dsimp only [triplePreglueRep]
            rw [floerCut_zero_of_le_one (show y 1 - ((c (α τ).1).1 + (c (α τ).1).2.1) / 2 ≤ 1 by
                  dsimp only [m12] at h1 h2 hm1; linarith),
              floerCut_zero_of_le_one (show ((c (α τ).1).1 + (c (α τ).1).2.1) / 2 - y 1 ≤ 1 by
                  dsimp only [m12] at h1 h2 hm1; linarith),
              floerCut_zero_of_le_one (show ((c (α τ).1).2.1 + (c (α τ).1).2.2) / 2 - y 1 ≤ 1 by
                  dsimp only [m12, m23] at h1 h2 hm1 hgp; linarith)]
            simp only [zero_mul, zero_smul, add_zero]
          · by_cases h3 : m23 t₀ + 1 / 2 < y₀ 1
            · refine tendsto_patch_cut_shift D hL₁ hL₂ hL'₂ hL'₁ a g α hα hγV P y₀ hy₀ D.m₂
                (fun t => (c t).2.1) (contDiff_tripleCenter_snd_fst L₁ L₂ L'₂ L'₁).continuous
                (fun z => floerCut (m12 z.1 - z.2 1) * floerCut (z.2 1 - m23 z.1))
                ((contDiff_floerCut.comp ((hm12_cd.comp contDiff_fst).sub
                    ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.comp contDiff_snd))).mul
                  (contDiff_floerCut.comp (((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.comp contDiff_snd).sub
                    (hm23_cd.comp contDiff_fst))))
                ξ₂ hξ₂ θ (fun τ => (hsub_mem τ).2.1 P) δ_m (1 / 4) hδm_pos (by norm_num) ?_ ?_
              · intro t ht y hy
                have hm1 := abs_lt.1 (hδm t ht).1; have hm2 := abs_lt.1 (hδm t ht).2
                have hd := abs_lt.1 (hcoord_dist y₀ y _ hy)
                have h0 : (y - !₂[0, (c t).2.1]) 0 = y 0 := by simp
                have h1' : (y - !₂[0, (c t).2.1]) 1 = y 1 - (c t).2.1 := by simp
                change tripleU D (c t) ((y 0 : FloerTime), y 1) =
                  D.m₂.stage.map.u (((y - !₂[0, (c t).2.1]) 0 : FloerTime), (y - !₂[0, (c t).2.1]) 1)
                rw [h0, h1']
                exact tripleU_eq_two D (hc t) (y 0 : FloerTime) (x := y 1)
                  (by dsimp only [m23] at h3 hm2; linarith) (by dsimp only [m12] at h2 hm1; linarith)
              · intro τ hτ y hy
                have hm1 := abs_lt.1 (hδm (α τ).1 hτ).1; have hm2 := abs_lt.1 (hδm (α τ).1 hτ).2
                have hd := abs_lt.1 (hcoord_dist y₀ y _ hy)
                dsimp only [θ, triplePreglueRep]
                rw [floerCut_zero_of_le_one (show y 1 - ((c (α τ).1).1 + (c (α τ).1).2.1) / 2 ≤ 1 by
                      dsimp only [m12] at h2 hm1; linarith),
                  floerCut_zero_of_le_one (show ((c (α τ).1).2.1 + (c (α τ).1).2.2) / 2 - y 1 ≤ 1 by
                      dsimp only [m23] at h3 hm2; linarith)]
                simp only [zero_smul, zero_add, add_zero, _root_.map_smul]; rfl
            · by_cases h4 : m23 t₀ - 1 / 2 < y₀ 1
              · refine hzero_case (1 / 8) (by norm_num) fun τ hτ y hy => ?_
                have hm2 := abs_lt.1 (hδm (α τ).1 hτ).2; have hgp := hgap_m (α τ).1
                have hd := abs_lt.1 (hcoord_dist y₀ y _ hy)
                dsimp only [triplePreglueRep]
                rw [floerCut_zero_of_le_one (show y 1 - ((c (α τ).1).1 + (c (α τ).1).2.1) / 2 ≤ 1 by
                      dsimp only [m12, m23] at h3 h4 hm2 hgp; linarith),
                  floerCut_zero_of_le_one (show y 1 - ((c (α τ).1).2.1 + (c (α τ).1).2.2) / 2 ≤ 1 by
                      dsimp only [m23] at h3 h4 hm2; linarith),
                  floerCut_zero_of_le_one (show ((c (α τ).1).2.1 + (c (α τ).1).2.2) / 2 - y 1 ≤ 1 by
                      dsimp only [m23] at h3 h4 hm2; linarith)]
                simp only [mul_zero, zero_smul, add_zero]
              · refine tendsto_patch_cut_shift D hL₁ hL₂ hL'₂ hL'₁ a g α hα hγV P y₀ hy₀ D.m₃
                  (fun t => (c t).2.2) (contDiff_tripleCenter_snd_snd L₁ L₂ L'₂ L'₁).continuous
                  (fun z => floerCut (m23 z.1 - z.2 1))
                  (contDiff_floerCut.comp ((hm23_cd.comp contDiff_fst).sub
                    ((EuclideanSpace.proj (1 : Fin 2) : PlaneCoord →L[ℝ] ℝ).contDiff.comp contDiff_snd)))
                  ξ₃ hξ₃ θ (fun τ => (hsub_mem τ).2.1 P) δ_m (1 / 4) hδm_pos (by norm_num) ?_ ?_
                · intro t ht y hy
                  have hm2 := abs_lt.1 (hδm t ht).2; have hd := abs_lt.1 (hcoord_dist y₀ y _ hy)
                  have h0 : (y - !₂[0, (c t).2.2]) 0 = y 0 := by simp
                  have h1' : (y - !₂[0, (c t).2.2]) 1 = y 1 - (c t).2.2 := by simp
                  change tripleU D (c t) ((y 0 : FloerTime), y 1) =
                    D.m₃.stage.map.u (((y - !₂[0, (c t).2.2]) 0 : FloerTime), (y - !₂[0, (c t).2.2]) 1)
                  rw [h0, h1']
                  exact tripleU_eq_three D (hc t) (y 0 : FloerTime) (x := y 1) (by dsimp only [m23] at h4 hm2; linarith)
                · intro τ hτ y hy
                  have hm2 := abs_lt.1 (hδm (α τ).1 hτ).2; have hgp := hgap_m (α τ).1
                  have hd := abs_lt.1 (hcoord_dist y₀ y _ hy)
                  dsimp only [θ, triplePreglueRep]
                  rw [floerCut_zero_of_le_one (show y 1 - ((c (α τ).1).1 + (c (α τ).1).2.1) / 2 ≤ 1 by
                        dsimp only [m12, m23] at h4 hm2 hgp; linarith),
                    floerCut_zero_of_le_one (show y 1 - ((c (α τ).1).2.1 + (c (α τ).1).2.2) / 2 ≤ 1 by
                        dsimp only [m23] at h4 hm2; linarith)]
                  simp only [mul_zero, zero_smul, zero_add, _root_.map_smul]; rfl
      choose r_y hr_y htend_y using fun y : closure P.region => hball_ex y.1 y.2
      obtain ⟨S_fin, hS_cov⟩ := P.isCompact_closure.elim_finite_subcover
        (fun y : closure P.region => ball y.1 (r_y y)) (fun _ => isOpen_ball)
        (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hr_y ⟨y, hy⟩)⟩)
      have hsum_tend : Tendsto (fun τ : unitInterval =>
          ((chartMultiIndices k).card : ℝ) *
            ∑ y ∈ S_fin, chartSobolevNormVec (P.region ∩ ball y.1 (r_y y)) k 2
              (P.expr (θ τ - θ τ₀))) (𝓝 τ₀) (𝓝 0) := by
        have h := (tendsto_finset_sum S_fin fun y _ => htend_y y).const_mul ((chartMultiIndices k).card : ℝ)
        rw [Finset.sum_const_zero, mul_zero] at h
        exact h
      refine squeeze_zero_norm' ?_ hsum_tend
      refine Eventually.of_forall fun τ => ?_
      have hnn : 0 ≤ chartSobolevNormVec P.region k 2 (P.expr (θ τ - θ τ₀)) :=
        Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
      rw [Real.norm_of_nonneg hnn]
      refine chartSobolevNormVec_le_sum_cover P.isOpen_region ((hsub_mem τ).2.1 P)
        S_fin (fun y => P.region ∩ ball y.1 (r_y y))
        (fun _ _ => P.isOpen_region.inter isOpen_ball) (fun _ _ => Set.inter_subset_left) ?_
      intro z hz
      obtain ⟨y, hyS, hzy⟩ := Set.mem_iUnion₂.1 (hS_cov (subset_closure hz))
      exact Set.mem_iUnion₂.2 ⟨y, hyS, ⟨hz, hzy⟩⟩
    have htot := (tendsto_finset_sum (Finset.univ : Finset (Fin c_src.m)) fun j _ => hpatch_tend j).add
      (tendsto_finset_sum (Finset.univ : Finset Bool) fun b _ => htail_tend b)
    simpa only [Finset.sum_const_zero, add_zero] using htot.congr fun τ => (hnorm_eq τ).symm
  exact ⟨w_curve, hcont, hw_rel⟩

private lemma finiteDimensional_submodule_aux {n : ℕ} (S : Submodule ℝ (Aux n)) :
    FiniteDimensional ℝ S := inferInstance

private lemma finiteDimensional_stabilizedKernel {W Y : Type} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {D : W →L[ℝ] Y} (hD : fredholmCondition D) {n : ℕ} (L : Aux n →ₗ[ℝ] Y) :
    FiniteDimensional ℝ (stabilizedKernel D L) := by
  let φ : stabilizedKernel D L →ₗ[ℝ] Aux n :=
    { toFun := fun x => x.1.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker_fin : FiniteDimensional ℝ (LinearMap.ker φ) := by
    let ψ : LinearMap.ker φ →ₗ[ℝ] LinearMap.ker D.toLinearMap :=
      { toFun := fun x => ⟨x.1.1.2, by
          have hx0 : L x.1.1.1 + D x.1.1.2 = 0 := x.1.2
          have ha0 : x.1.1.1 = 0 := x.2
          rw [ha0, map_zero, zero_add] at hx0
          exact hx0⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hψ_inj : Function.Injective ψ := fun x y hxy => by
      apply Subtype.ext; apply Subtype.ext; apply Prod.ext
      · exact (show x.1.1.1 = 0 from x.2).trans (show y.1.1.1 = 0 from y.2).symm
      · exact congrArg Subtype.val hxy
    haveI : FiniteDimensional ℝ (LinearMap.ker D.toLinearMap) := hD.2.1
    exact FiniteDimensional.of_injective ψ hψ_inj
  haveI : FiniteDimensional ℝ (LinearMap.ker φ) := hker_fin
  haveI : FiniteDimensional ℝ (LinearMap.range φ) := finiteDimensional_submodule_aux (LinearMap.range φ)
  let φ' : stabilizedKernel D L →ₗ[ℝ] LinearMap.range φ := φ.rangeRestrict
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective φ' (LinearMap.range_rangeRestrict φ)
  let e : stabilizedKernel D L ≃ₗ[ℝ] (LinearMap.ker φ × LinearMap.range φ) :=
    { toFun := fun x => (⟨x - s (φ' x), by
        show φ (x - s (φ' x)) = 0
        have h1 : φ' (s (φ' x)) = φ' x := LinearMap.congr_fun hs (φ' x)
        have h2 : φ (s (φ' x)) = φ x := congrArg Subtype.val h1
        rw [map_sub, h2, sub_self]⟩, φ' x)
      invFun := fun p => p.1.1 + s p.2
      left_inv := fun x => by simp
      right_inv := fun p => by
        apply Prod.ext
        · apply Subtype.ext
          have hp1 : φ' p.1.1 = 0 := Subtype.ext p.1.2
          have hp2 : φ' (s p.2) = p.2 := LinearMap.congr_fun hs p.2
          simp [map_add, hp1, hp2]
        · apply Subtype.ext
          have hp1 : φ p.1.1 = 0 := p.1.2
          have hp2 : φ (s p.2) = p.2.1 := congrArg Subtype.val (LinearMap.congr_fun hs p.2)
          simp [φ', map_add, hp1, hp2]
      map_add' := fun x y => by
        apply Prod.ext
        · apply Subtype.ext; simp [map_add]; abel
        · simp [map_add]
      map_smul' := fun r x => by
        apply Prod.ext
        · apply Subtype.ext; simp [_root_.map_smul, smul_sub]
        · simp [_root_.map_smul] }
  exact Module.Finite.equiv e.symm

private lemma moduleFree_of_field {V : Type*} [AddCommGroup V] [Module ℝ V] :
    Module.Free ℝ V := inferInstance

private lemma t2Space_of_normed_pre {V : Type*} [NormedAddCommGroup V] :
    T2Space V := inferInstance

private lemma continuousAdd_clm_pre {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : ContinuousAdd (E →L[ℝ] F) := inferInstance

private lemma continuous_clm_prod_right {A E F₁ F₂ : Type*} [TopologicalSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (L₁ : E →L[ℝ] F₁) {L₂ : A → (E →L[ℝ] F₂)} (h₂ : Continuous L₂) :
    Continuous (fun a : A => L₁.prod (L₂ a)) := by
  let mkP : (E →L[ℝ] F₂) →L[ℝ] (E →L[ℝ] F₁ × F₂) :=
    LinearMap.mkContinuous
      { toFun := fun L => (0 : E →L[ℝ] F₁).prod L
        map_add' := fun a b => by ext x <;> simp
        map_smul' := fun r a => by ext x <;> simp }
      1
      (fun L => by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.zero_apply, one_mul, Prod.norm_def, norm_zero,
          max_eq_right (norm_nonneg _)]
        exact L.le_opNorm x)
  have hEq : (fun a : A => L₁.prod (L₂ a)) = fun a => L₁.prod (0 : E →L[ℝ] F₂) + mkP (L₂ a) := by
    ext a x <;> simp [mkP]
  rw [hEq]
  exact continuous_const.add (mkP.continuous.comp h₂)

private lemma sourceModel_rel_finset_sum {x : FloerOperatorDatum} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (m : FloerSourceModel x W)
    {ι : Type*} (s : Finset ι) (w : ι → W) (ξ : ι → FloerAlong x.raw)
    (h : ∀ i ∈ s, m.rel (w i) (ξ i)) :
    m.rel (∑ i ∈ s, w i) (∑ i ∈ s, ξ i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    obtain ⟨ξ₀, hξ₀⟩ := m.isRealization.exists_rep (0 : W)
    simpa only [zero_smul] using m.isRealization.rel_smul (0 : ℝ) 0 ξ₀ hξ₀
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact m.isRealization.rel_add _ _ _ _ (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma continuous_smulRight_curve_src {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {A : Type*} [TopologicalSpace A]
    (φ : X →L[ℝ] ℝ) {f : A → W} (hf : Continuous f) :
    Continuous (fun a : A => φ.smulRight (f a)) := by
  let L : W →L[ℝ] (X →L[ℝ] W) :=
    LinearMap.mkContinuous
      { toFun := fun u => φ.smulRight u
        map_add' := fun u₁ u₂ => by ext v; simp [smul_add]
        map_smul' := fun r u => by ext v; exact (smul_comm r (φ v) u).symm }
      ‖φ‖
      (fun u => by
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v => ?_
        simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.smulRight_apply, norm_smul]
        calc ‖φ v‖ * ‖u‖ ≤ (‖φ‖ * ‖v‖) * ‖u‖ := mul_le_mul_of_nonneg_right (φ.le_opNorm v) (norm_nonneg u)
          _ = ‖φ‖ * ‖u‖ * ‖v‖ := by ring)
  exact L.continuous.comp hf

/-- Continuous local triple-pregluing family `G : unitInterval → (D.K →L[ℝ] Aux D.n × g.W)`
inside a single `FloerGeometricTrivialization g`. -/
theorem exists_localG (D : SmoothTripleData T p q r s k δ) {L₁ L₂ L'₂ L'₁ : ℝ}
    (hL₁ : (D.R₀ : ℝ) + 4 ≤ L₁) (hL₂ : L₁ + (D.R₀ : ℝ) + 4 ≤ L₂)
    (hL'₂ : (D.R₀ : ℝ) + 4 ≤ L'₂) (hL'₁ : L'₂ + (D.R₀ : ℝ) + 4 ≤ L'₁)
    (a : unitInterval) {V : Set (FloerParameterFiber T p s k δ)}
    (g : FloerGeometricTrivialization
      (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ a.1)
        (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ a.1)).includeData V)
    (α : unitInterval → unitInterval) (hα : Continuous α)
    (hγV : ∀ τ : unitInterval,
      (tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ (α τ).1)
        (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ (α τ).1)).includeData ∈ V) :
    ∃ G : unitInterval → (D.K →L[ℝ] Aux D.n × g.W),
      Continuous G ∧
      (∀ (τ : unitInterval) (x : D.K),
        (G τ x).1 = tripleAuxJoin D.C₁.n D.C₂.n D.C₃.n (x.1.1.1, (x.2.1.1.1, x.2.2.1.1))) ∧
      (∀ (τ : unitInterval) (x : D.K) (ξ₁ ξ₂ ξ₃ : PlaneCoord → T.E),
        D.m₁.src.rel x.1.1.2 ξ₁ → D.m₂.src.rel x.2.1.1.2 ξ₂ → D.m₃.src.rel x.2.2.1.2 ξ₃ →
        let βτ : V := ⟨(tripleStage D (tripleCenter L₁ L₂ L'₂ L'₁ (α τ).1)
          (validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁ (α τ).1)).includeData, hγV τ⟩
        letI := g.toTrivialization.normedWs βτ
        letI := g.toTrivialization.spaceWs βτ
        ∃ ξ : PlaneCoord → T.E,
          (g.toTrivialization.srcModel βτ).rel (g.toTrivialization.srcIso βτ (G τ x).2) ξ ∧
          AEEqOnPlane ξ (triplePreglueRep (tripleCenter L₁ L₂ L'₂ L'₁ (α τ).1) ξ₁ ξ₂ ξ₃)) := by
  let c := tripleCenter L₁ L₂ L'₂ L'₁
  have hc := validTripleCenter_path hL₁ hL₂ hL'₂ hL'₁
  let β : unitInterval → V := fun τ => ⟨(tripleStage D (c (α τ).1) (hc (α τ).1)).includeData, hγV τ⟩
  haveI : FiniteDimensional ℝ (stabilizedKernel D.m₁.op D.C₁.L) :=
    finiteDimensional_stabilizedKernel D.m₁.fredholm D.C₁.L
  haveI : FiniteDimensional ℝ (stabilizedKernel D.m₂.op D.C₂.L) :=
    finiteDimensional_stabilizedKernel D.m₂.fredholm D.C₂.L
  haveI : FiniteDimensional ℝ (stabilizedKernel D.m₃.op D.C₃.L) :=
    finiteDimensional_stabilizedKernel D.m₃.fredholm D.C₃.L
  haveI : FiniteDimensional ℝ D.K := inferInstance
  haveI : Module.Free ℝ D.K := moduleFree_of_field
  haveI : Module.Free ℝ (stabilizedKernel D.m₁.op D.C₁.L) := moduleFree_of_field
  haveI : Module.Free ℝ (stabilizedKernel D.m₂.op D.C₂.L) := moduleFree_of_field
  haveI : Module.Free ℝ (stabilizedKernel D.m₃.op D.C₃.L) := moduleFree_of_field
  haveI : T2Space D.K := t2Space_of_normed_pre
  haveI : ContinuousAdd (D.K →L[ℝ] g.W) := continuousAdd_clm_pre
  let bK : Basis (Fin (Module.finrank ℝ D.K)) ℝ D.K := Module.finBasis ℝ D.K
  choose ξ₁_b hξ₁_b using fun e : Fin (Module.finrank ℝ D.K) =>
    D.m₁.src.isRealization.exists_rep (bK e).1.1.2
  choose ξ₂_b hξ₂_b using fun e : Fin (Module.finrank ℝ D.K) =>
    D.m₂.src.isRealization.exists_rep (bK e).2.1.1.2
  choose ξ₃_b hξ₃_b using fun e : Fin (Module.finrank ℝ D.K) =>
    D.m₃.src.isRealization.exists_rep (bK e).2.2.1.2
  have hw_ex : ∀ e : Fin (Module.finrank ℝ D.K), ∃ w : unitInterval → g.W, Continuous w ∧
      ∀ τ : unitInterval,
        letI := g.toTrivialization.normedWs (β τ)
        letI := g.toTrivialization.spaceWs (β τ)
        (g.toTrivialization.srcModel (β τ)).rel (g.toTrivialization.srcIso (β τ) (w τ))
          (triplePreglueRep (c (α τ).1) (ξ₁_b e) (ξ₂_b e) (ξ₃_b e)) := fun e =>
    exists_continuous_triplePreglue D hL₁ hL₂ hL'₂ hL'₁ a g α hα hγV
      (D.m₁.src.isRealization.rep_mem _ _ (hξ₁_b e))
      (D.m₂.src.isRealization.rep_mem _ _ (hξ₂_b e))
      (D.m₃.src.isRealization.rep_mem _ _ (hξ₃_b e))
  choose w_b hw_cont hw_rel using hw_ex
  let G_aux_lm : D.K →ₗ[ℝ] Aux D.n :=
    { toFun := fun x => tripleAuxJoin D.C₁.n D.C₂.n D.C₃.n (x.1.1.1, (x.2.1.1.1, x.2.2.1.1))
      map_add' := fun x y =>
        map_add (tripleAuxJoin D.C₁.n D.C₂.n D.C₃.n)
          (x.1.1.1, (x.2.1.1.1, x.2.2.1.1)) (y.1.1.1, (y.2.1.1.1, y.2.2.1.1))
      map_smul' := fun r x =>
        map_smul (tripleAuxJoin D.C₁.n D.C₂.n D.C₃.n) r (x.1.1.1, (x.2.1.1.1, x.2.2.1.1)) }
  let G_aux_clm : D.K →L[ℝ] Aux D.n :=
    ⟨G_aux_lm, LinearMap.continuous_of_finiteDimensional G_aux_lm⟩
  let coordK : Fin (Module.finrank ℝ D.K) → (D.K →L[ℝ] ℝ) := fun e =>
    ⟨bK.coord e, LinearMap.continuous_of_finiteDimensional (bK.coord e)⟩
  let G_W : unitInterval → (D.K →L[ℝ] g.W) := fun τ =>
    ∑ e : Fin (Module.finrank ℝ D.K), (coordK e).smulRight (w_b e τ)
  have hGW_cont : Continuous G_W :=
    continuous_finset_sum _ fun e _ => continuous_smulRight_curve_src (coordK e) (hw_cont e)
  let G : unitInterval → (D.K →L[ℝ] Aux D.n × g.W) := fun τ => G_aux_clm.prod (G_W τ)
  have hG_cont : Continuous G := continuous_clm_prod_right G_aux_clm hGW_cont
  refine ⟨G, hG_cont, fun _ _ => rfl, ?_⟩
  intro τ x ξ₁ ξ₂ ξ₃ hrel₁ hrel₂ hrel₃
  letI := g.toTrivialization.normedWs (β τ)
  letI := g.toTrivialization.spaceWs (β τ)
  have hx_eq : x = ∑ e : Fin (Module.finrank ℝ D.K), bK.coord e x • bK e := (bK.sum_repr x).symm
  have hGW_eval : (G τ x).2 = ∑ e : Fin (Module.finrank ℝ D.K), bK.coord e x • w_b e τ := by
    change G_W τ x = _
    simp only [G_W, coordK, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_mk']
  let ξ_sum : FloerAlong (tripleStage D (c (α τ).1) (hc (α τ).1)).includeData.1.raw :=
    ∑ e : Fin (Module.finrank ℝ D.K),
      bK.coord e x • triplePreglueRep (c (α τ).1) (ξ₁_b e) (ξ₂_b e) (ξ₃_b e)
  refine ⟨ξ_sum, ?_, ?_⟩
  · rw [hGW_eval, map_sum]
    exact sourceModel_rel_finset_sum _ _ _ _ fun e _ => by
      rw [_root_.map_smul]
      exact (g.toTrivialization.srcModel (β τ)).isRealization.rel_smul _ _ _ (hw_rel e τ)
  · have hae₁ : (∑ e, bK.coord e x • ξ₁_b e) =ᵐ[volume] ξ₁ := by
      have h1 : x.1.1.2 = ∑ e, bK.coord e x • (bK e).1.1.2 := by
        have h := congrArg (fun z : D.K => z.1.1.2) hx_eq
        simp only [Prod.fst_sum, Prod.snd_sum, AddSubmonoidClass.coe_finset_sum,
          Prod.smul_fst, Prod.smul_snd, SetLike.val_smul] at h
        exact h
      have hr : D.m₁.src.rel x.1.1.2 (∑ e, bK.coord e x • ξ₁_b e) := by
        rw [h1]
        exact sourceModel_rel_finset_sum D.m₁.src _ _ _ fun e _ =>
          D.m₁.src.isRealization.rel_smul _ _ _ (hξ₁_b e)
      exact sourceModel_rel_ae_eq D.m₁.src hr hrel₁
    have hae₂ : (∑ e, bK.coord e x • ξ₂_b e) =ᵐ[volume] ξ₂ := by
      have h2 : x.2.1.1.2 = ∑ e, bK.coord e x • (bK e).2.1.1.2 := by
        have h := congrArg (fun z : D.K => z.2.1.1.2) hx_eq
        simp only [Prod.fst_sum, Prod.snd_sum, AddSubmonoidClass.coe_finset_sum,
          Prod.smul_fst, Prod.smul_snd, SetLike.val_smul] at h
        exact h
      have hr : D.m₂.src.rel x.2.1.1.2 (∑ e, bK.coord e x • ξ₂_b e) := by
        rw [h2]
        exact sourceModel_rel_finset_sum D.m₂.src _ _ _ fun e _ =>
          D.m₂.src.isRealization.rel_smul _ _ _ (hξ₂_b e)
      exact sourceModel_rel_ae_eq D.m₂.src hr hrel₂
    have hae₃ : (∑ e, bK.coord e x • ξ₃_b e) =ᵐ[volume] ξ₃ := by
      have h3 : x.2.2.1.2 = ∑ e, bK.coord e x • (bK e).2.2.1.2 := by
        have h := congrArg (fun z : D.K => z.2.2.1.2) hx_eq
        simp only [Prod.fst_sum, Prod.snd_sum, AddSubmonoidClass.coe_finset_sum,
          Prod.smul_fst, Prod.smul_snd, SetLike.val_smul] at h
        exact h
      have hr : D.m₃.src.rel x.2.2.1.2 (∑ e, bK.coord e x • ξ₃_b e) := by
        rw [h3]
        exact sourceModel_rel_finset_sum D.m₃.src _ _ _ fun e _ =>
          D.m₃.src.isRealization.rel_smul _ _ _ (hξ₃_b e)
      exact sourceModel_rel_ae_eq D.m₃.src hr hrel₃
    have htr₁ := (measurePreserving_sub_right volume (!₂[0, (c (α τ).1).1])).quasiMeasurePreserving.ae_eq_comp hae₁
    have htr₂ := (measurePreserving_sub_right volume (!₂[0, (c (α τ).1).2.1])).quasiMeasurePreserving.ae_eq_comp hae₂
    have htr₃ := (measurePreserving_sub_right volume (!₂[0, (c (α τ).1).2.2])).quasiMeasurePreserving.ae_eq_comp hae₃
    filter_upwards [htr₁, htr₂, htr₃] with y h1 h2 h3
    dsimp only [Function.comp_apply] at h1 h2 h3
    simp only [Finset.sum_apply, Pi.smul_apply] at h1 h2 h3
    change (∑ e : Fin (Module.finrank ℝ D.K),
      bK.coord e x • triplePreglueRep (c (α τ).1) (ξ₁_b e) (ξ₂_b e) (ξ₃_b e)) y = _
    simp only [Finset.sum_apply, Pi.smul_apply, triplePreglueRep, smul_add, Finset.sum_add_distrib]
    rw [← h1, ← h2, ← h3, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl fun e _ => smul_comm _ _ _
      · refine Finset.sum_congr rfl fun e _ => smul_comm _ _ _
    · refine Finset.sum_congr rfl fun e _ => smul_comm _ _ _

end LocalPreglueFamily

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Associativity.TripleGeom

end

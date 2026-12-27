import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerNormContinuityPieces
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtPatch.Ball
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerConnectionSection.Model.Bound.Compact.Cover

/-! Continuity of the patch part of the target norms in a fixed stage (C.13). -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtPatch

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap
open scoped ENNReal ContDiff Topology Manifold

theorem abs_norm_sub {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} {f g : PlaneCoord → ℝ}
    (hf : IsChartSobolev U k 2 f) (hg : IsChartSobolev U k 2 g) :
    |chartSobolevNorm U k 2 f - chartSobolevNorm U k 2 g| ≤
      chartSobolevNorm U k 2 (fun y => f y - g y) := by
  have hfg := sob_sub hU hf hg
  have hgf := sob_sub hU hg hf
  have h1 := ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.chartNorm_add_le U hU k 2
    two_exp _ _ hfg hg
  have h2 := ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.chartNorm_add_le U hU k 2
    two_exp _ _ hgf hf
  have h3 := ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.chartNorm_smul U hU k 2
    two_exp (-1) _ hfg
  have e1 : (fun x => (f x - g x) + g x) = f := by
    funext x
    ring
  have e2 : (fun x => (g x - f x) + f x) = g := by
    funext x
    ring
  have e3 : (fun x => (-1 : ℝ) * (f x - g x)) = fun x => g x - f x := by
    funext x
    ring
  rw [e1] at h1
  rw [e2] at h2
  rw [e3, abs_neg, abs_one, one_mul] at h3
  rw [abs_sub_le_iff]
  exact ⟨by linarith, by linarith⟩

theorem proved (hl : FloerLocalMultiplierContinuity) (hc : FloerUniformCompositionBound) :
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
              |(∑ j, chartSobolevNormVec
                  ((g.toTrivialization.tgtModel ⟨b.includeData, hb⟩).choice.patch j).region
                  (k - 1) 2
                  (((g.toTrivialization.tgtModel ⟨b.includeData, hb⟩).choice.patch j).expr
                    (fun y => floerTransportForm
                      (g.toTrivialization.tgtTransport ⟨b.includeData, hb⟩) η₀ y (planeDir d)))) -
               (∑ j, chartSobolevNormVec
                  ((g.toTrivialization.tgtModel ⟨a.includeData, ha⟩).choice.patch j).region
                  (k - 1) 2
                  (((g.toTrivialization.tgtModel ⟨a.includeData, ha⟩).choice.patch j).expr
                    (fun y => floerTransportForm
                      (g.toTrivialization.tgtTransport ⟨a.includeData, ha⟩) η₀ y (planeDir d))))| ≤
                ε * ‖w‖ := by
  intro T p q k δ x₀ U
  rcases x₀ with ⟨⟨⟨T0, p0, q0, P0, u0, k0, δ0, s0⟩, w0⟩, hT, hp, hq, hk, hd⟩
  change T0 = T at hT
  subst T0
  change HEq p0 p at hp
  change HEq q0 q at hq
  have hp' : p0 = p := eq_of_heq hp
  have hq' : q0 = q := eq_of_heq hq
  subst p0
  subst q0
  change k0 = k at hk
  change δ0 = δ at hd
  subst k0
  subst δ0
  intro _ _ g R a ha ε hε
  have hk6 : 6 ≤ k := s0.1
  set c₀ := g.toTrivialization.tgtRef.choice with hc₀
  -- the patches of the model at a point of the stage
  have hpatch : ∀ (b : FloerStage T p q k δ R) (hb : b.includeData ∈ U) (j : Fin c₀.m),
      MapsTo (b.map.outward true) (closure (c₀.patch j).region)
        (extChartAt T.I (c₀.patch j).base).source := by
    intro b hb j
    obtain ⟨-, -, hm, hj⟩ := g.same_tgt_choice ⟨b.includeData, hb⟩
    obtain ⟨hbase, hreg, -, -⟩ := hj (Fin.cast hm.symm j)
    have h : b.map.inPatch
        ((g.toTrivialization.tgtModel ⟨b.includeData, hb⟩).choice.patch (Fin.cast hm.symm j)).base
        ((g.toTrivialization.tgtModel ⟨b.includeData, hb⟩).choice.patch
          (Fin.cast hm.symm j)).region :=
      ((g.toTrivialization.tgtModel ⟨b.includeData, hb⟩).choice.patch (Fin.cast hm.symm j)).inPatch
    have hbase' : ((g.toTrivialization.tgtModel ⟨b.includeData, hb⟩).choice.patch
        (Fin.cast hm.symm j)).base = (c₀.patch j).base := hbase
    have hreg' : ((g.toTrivialization.tgtModel ⟨b.includeData, hb⟩).choice.patch
        (Fin.cast hm.symm j)).region = (c₀.patch j).region := hreg
    rw [hbase', hreg'] at h
    exact h
  have htr : ∀ (b : FloerStage T p q k δ R) (hb : b.includeData ∈ U) (y : PlaneCoord)
      (v : T.E), (show T.E from g.toTrivialization.tgtTransport ⟨b.includeData, hb⟩ y v) =
        g.transport.complexMap (P0.J (y 1)) (b.path.J (y 1)) (u0.outward true y)
          (b.map.outward true y) v :=
    fun b hb y v => g.tgtTransport_eq ⟨b.includeData, hb⟩ y v
  have hdiag : ∀ (b : FloerStage T p q k δ R), b.includeData ∈ U → ∀ y,
      (u0.outward true y, b.map.outward true y) ∈ g.transport.diagNbhd :=
    fun b hb y => g.inDiagNbhd ⟨b.includeData, hb⟩ y
  -- the sums in the coordinates of the reference patches
  have hsum : ∀ (b : FloerStage T p q k δ R) (hb : b.includeData ∈ U)
      (η₀ : PlaneCoord → (PlaneCoord →L[ℝ] T.E)) (d : Fin 2),
      (∑ j, chartSobolevNormVec
          ((g.toTrivialization.tgtModel ⟨b.includeData, hb⟩).choice.patch j).region (k - 1) 2
          (((g.toTrivialization.tgtModel ⟨b.includeData, hb⟩).choice.patch j).expr
            (fun y => floerTransportForm
              (g.toTrivialization.tgtTransport ⟨b.includeData, hb⟩) η₀ y (planeDir d)))) =
        ∑ j : Fin c₀.m, ∑ i : Fin (c₀.patch j).dim,
          chartSobolevNorm (c₀.patch j).region (k - 1) 2
            (fun y => tcoord g.transport P0 b.path u0 b.map (c₀.patch j).base (c₀.patch j).frame
              (fun y => η₀ y (planeDir d)) y i) := by
    intro b hb η₀ d
    obtain ⟨-, -, hm, hj⟩ := g.same_tgt_choice ⟨b.includeData, hb⟩
    refine Fintype.sum_equiv (finCongr hm) _ _ fun j => ?_
    obtain ⟨hbase, hreg, hdim, hfr⟩ := hj j
    unfold chartSobolevNormVec
    refine Fintype.sum_equiv (finCongr hdim) _ _ fun i => ?_
    refine congrArg₂ (fun V f => chartSobolevNorm V (k - 1) 2 f) hreg ?_
    funext y
    have hbase' : ((g.toTrivialization.tgtModel ⟨b.includeData, hb⟩).choice.patch j).base =
        (c₀.patch (Fin.cast hm j)).base := hbase
    have hfr' : ∀ v : T.E,
        ((g.toTrivialization.tgtModel ⟨b.includeData, hb⟩).choice.patch j).frame v =
          (c₀.patch (Fin.cast hm j)).frame v ∘ Fin.cast hdim := hfr
    refine (congrFun (hfr' _) i).trans ?_
    show (c₀.patch (Fin.cast hm j)).frame (T.toCoords
        ((g.toTrivialization.tgtModel ⟨b.includeData, hb⟩).choice.patch j).base
        (b.map.outward true y)
        (show T.E from g.toTrivialization.tgtTransport ⟨b.includeData, hb⟩ y (η₀ y (planeDir d))))
        (Fin.cast hdim i) = _
    rw [hbase', htr b hb y]
    rfl
  -- Sobolev class of the coordinates on the reference patches
  have hsobF : ∀ (b : FloerStage T p q k δ R) (hb : b.includeData ∈ U) (w : g.Y)
      (η₀ : FloerForms (⟨T, p, q, P0, u0, k, δ, s0⟩ : FloerCylinderInput)),
      g.toTrivialization.tgtRef.rel w η₀ → ∀ (d : Fin 2) (j : Fin c₀.m)
      (i : Fin (c₀.patch j).dim),
      IsChartSobolev (c₀.patch j).region (k - 1) 2
        (fun y => tcoord g.transport P0 b.path u0 b.map (c₀.patch j).base (c₀.patch j).frame
          (fun y => η₀ y (planeDir d)) y i) := by
    intro b hb w η₀ hrel d j i
    have hmem := (g.toTrivialization.tgtModel ⟨b.includeData, hb⟩).isRealization.rep_mem _ _
      (g.toTrivialization.tgt_rep ⟨b.includeData, hb⟩ w η₀ hrel)
    set Pb : FloerPatch b.includeData.1.raw :=
      { base := (c₀.patch j).base
        dim := (c₀.patch j).dim
        frame := (c₀.patch j).frame
        region := (c₀.patch j).region
        isOpen_region := (c₀.patch j).isOpen_region
        isCompact_closure := (c₀.patch j).isCompact_closure
        inPatch := hpatch b hb j } with hPb
    have h := (hmem.2.2 d).1 Pb i
    have e : (fun y => Pb.expr (fun y => floerTransportForm
          (g.toTrivialization.tgtTransport ⟨b.includeData, hb⟩) η₀ y (planeDir d)) y i) =
        fun y => tcoord g.transport P0 b.path u0 b.map (c₀.patch j).base (c₀.patch j).frame
          (fun y => η₀ y (planeDir d)) y i := by
      funext y
      show (c₀.patch j).frame (T.toCoords (c₀.patch j).base (b.map.outward true y)
          (show T.E from g.toTrivialization.tgtTransport ⟨b.includeData, hb⟩ y
            (η₀ y (planeDir d)))) i = _
      rw [htr b hb y]
      rfl
    rw [e] at h
    exact h
  -- radii and finite covers
  have H : ∀ j : Fin c₀.m, ∃ r : ℝ, 0 < r ∧
      (∀ z ∈ closure (c₀.patch j).region, ∀ y ∈ closedBall z r,
        u0.outward true y ∈ (extChartAt T.I (c₀.patch j).base).source ∧
        a.map.outward true y ∈ (extChartAt T.I (c₀.patch j).base).source) ∧
      ∃ t : Finset PlaneCoord, (∀ z ∈ t, z ∈ closure (c₀.patch j).region) ∧
        closure (c₀.patch j).region ⊆ ⋃ z ∈ t, ball z (r / 4) := by
    intro j
    have hcpt : IsCompact (closure (c₀.patch j).region) := (c₀.patch j).isCompact_closure
    have hOo : IsOpen (u0.outward true ⁻¹' (extChartAt T.I (c₀.patch j).base).source ∩
        a.map.outward true ⁻¹' (extChartAt T.I (c₀.patch j).base).source) :=
      ((isOpen_extChartAt_source _).preimage (Tube.outward_cont u0 true)).inter
        ((isOpen_extChartAt_source _).preimage (Tube.outward_cont a.map true))
    have hsub : closure (c₀.patch j).region ⊆
        u0.outward true ⁻¹' (extChartAt T.I (c₀.patch j).base).source ∩
          a.map.outward true ⁻¹' (extChartAt T.I (c₀.patch j).base).source :=
      fun z hz => ⟨(c₀.patch j).inPatch hz, hpatch a ha j hz⟩
    obtain ⟨r, hr, hth⟩ := hcpt.exists_cthickening_subset_open hOo hsub
    obtain ⟨t, htK, hcov⟩ := hcpt.elim_nhds_subcover (fun z => ball z (r / 4))
      (fun z _ => ball_mem_nhds z (by linarith))
    exact ⟨r, hr, fun z hz y hy => hth (mem_cthickening_of_dist_le y z r _ hz
      (mem_closedBall.1 hy)), t, htK, hcov⟩
  choose r hr hsrc t htK hcov using H
  set M : ℝ := (∑ j, ((t j).card : ℝ)) + 1 with hM
  have hM0 : 0 < M := by
    have : (0 : ℝ) ≤ ∑ j, ((t j).card : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    linarith
  -- neighbourhoods for every centre
  have H2 : ∀ (j : Fin c₀.m) (z : t j), ∃ O : Set (FloerPair T p q),
      @IsOpen _ (TopologicalSpace.generateFrom
        {s | FloerBasic k δ (fun _ => Set.univ) 0 s}) O ∧ a.view ∈ O ∧
      ∀ b : FloerStage T p q k δ R, b.view ∈ O → b.includeData ∈ U → ∀ (w : g.Y)
        (η₀ : FloerForms (⟨T, p, q, P0, u0, k, δ, s0⟩ : FloerCylinderInput)),
        g.toTrivialization.tgtRef.rel w η₀ → ∀ d : Fin 2,
        (∀ i : Fin (c₀.patch j).dim, IsChartSobolev (ball z.1 (r j / 4)) (k - 1) 2
          (fun y => tcoord g.transport P0 b.path u0 b.map (c₀.patch j).base (c₀.patch j).frame
              (fun y => η₀ y (planeDir d)) y i -
            tcoord g.transport P0 a.path u0 a.map (c₀.patch j).base (c₀.patch j).frame
              (fun y => η₀ y (planeDir d)) y i)) ∧
        ∑ i : Fin (c₀.patch j).dim, chartSobolevNorm (ball z.1 (r j / 4)) (k - 1) 2
          (fun y => tcoord g.transport P0 b.path u0 b.map (c₀.patch j).base (c₀.patch j).frame
              (fun y => η₀ y (planeDir d)) y i -
            tcoord g.transport P0 a.path u0 a.map (c₀.patch j).base (c₀.patch j).frame
              (fun y => η₀ y (planeDir d)) y i) ≤ ε / M * ‖w‖ := by
    intro j z
    have hz : z.1 ∈ closure (c₀.patch j).region := htK j z.1 z.2
    have hr0 := hr j
    have hsrc0 : ∀ y ∈ closedBall z.1 (r j),
        u0.outward true y ∈ (extChartAt T.I (c₀.patch j).base).source :=
      fun y hy => (hsrc j z.1 hz y hy).1
    have hsrca : ∀ y ∈ closedBall z.1 (r j),
        a.map.outward true y ∈ (extChartAt T.I (c₀.patch j).base).source :=
      fun y hy => (hsrc j z.1 hz y hy).2
    set Pz : FloerPatch (⟨T, p, q, P0, u0, k, δ, s0⟩ : FloerCylinderInput) :=
      { base := (c₀.patch j).base
        dim := (c₀.patch j).dim
        frame := (c₀.patch j).frame
        region := ball z.1 (r j / 2)
        isOpen_region := isOpen_ball
        isCompact_closure := (isCompact_closedBall z.1 (r j / 2)).of_isClosed_subset
          isClosed_closure closure_ball_subset_closedBall
        inPatch := fun y hy => hsrc0 y (closedBall_subset_closedBall (by linarith)
          (closure_ball_subset_closedBall hy)) } with hPz
    obtain ⟨C, hC0, hC⟩ :=
      FloerConnectionSection.Model.Bound.patchBound
        (⟨⟨T, p, q, P0, u0, k, δ, s0⟩, w0⟩ : FloerOperatorDatum) c₀ (k - 1) (by omega)
        (Nat.sub_le k 1) Pz
    have hε' : 0 < ε / (M * (C + 1)) := div_pos hε (mul_pos hM0 (by linarith))
    obtain ⟨O, hOo, haO, hO⟩ := ball_est hl hc g.transport P0 s0 u0 w0.1 a (hdiag a ha)
      (c₀.patch j).base (c₀.patch j).frame z.1 hr0 hsrc0 hsrca _ hε'
    refine ⟨O, hOo, haO, fun b hbO hb w η₀ hrel d => ?_⟩
    have hmem := g.toTrivialization.tgtRef.isRealization.rep_mem w η₀ hrel
    have hper : IsPeriodicAE (fun y => η₀ y (planeDir d)) :=
      hmem.1.mono fun y hy => congrArg (fun L => L (planeDir d)) hy
    have hgS := (hmem.2.2 d).1 Pz
    have hgb := hC _ hper (hmem.2.2 d).1 (hmem.2.2 d).2
    have hnn : ∀ d' : Fin 2, 0 ≤ c₀.alongNorm (k - 1) δ (fun y => η₀ y (planeDir d')) := by
      intro d'
      unfold FloerNormChoice.alongNorm
      exact add_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        ENNReal.toReal_nonneg) (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)
    have hnorm : ‖w‖ = ∑ d' : Fin 2, c₀.alongNorm (k - 1) δ (fun y => η₀ y (planeDir d')) :=
      g.toTrivialization.tgtRef.isRealization.norm_rep w η₀ hrel
    have hle : c₀.alongNorm (k - 1) δ (fun y => η₀ y (planeDir d)) ≤ ‖w‖ := by
      rw [hnorm]
      exact Finset.single_le_sum
        (f := fun d' => c₀.alongNorm (k - 1) δ (fun y => η₀ y (planeDir d')))
        (fun d' _ => hnn d') (Finset.mem_univ d)
    have hgn : ∑ i : Fin (c₀.patch j).dim, chartSobolevNorm (ball z.1 (r j / 2)) (k - 1) 2
        (fun y => (c₀.patch j).frame (T.toCoords (c₀.patch j).base (u0.outward true y)
          (η₀ y (planeDir d))) i) ≤ C * ‖w‖ :=
      hgb.trans (mul_le_mul_of_nonneg_left hle hC0)
    obtain ⟨h1, h2⟩ := hO b hbO (hdiag b hb) (fun y => η₀ y (planeDir d)) hgS
    refine ⟨h1, h2.trans ?_⟩
    refine (mul_le_mul_of_nonneg_left hgn hε'.le).trans ?_
    have hw : 0 ≤ ‖w‖ := norm_nonneg w
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hw
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (mul_pos hM0 (by linarith)) hM0]
    nlinarith [mul_pos hε hM0]
  choose O hOo haO hO using H2
  letI : TopologicalSpace (FloerPair T p q) :=
    TopologicalSpace.generateFrom {s | FloerBasic k δ (fun _ => Set.univ) 0 s}
  have hOt : IsOpen (⋂ j, ⋂ z, O j z) :=
    isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun z => hOo j z
  refine ⟨FloerStage.view ⁻¹' (⋂ j, ⋂ z, O j z), ⟨_, hOt, rfl⟩,
    mem_iInter.2 fun j => mem_iInter.2 fun z => haO j z, ?_⟩
  intro b hbO hb w η₀ hrel d
  rw [hsum b hb η₀ d, hsum a ha η₀ d, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hj : ∀ j : Fin c₀.m,
      |(∑ i : Fin (c₀.patch j).dim, chartSobolevNorm (c₀.patch j).region (k - 1) 2
          (fun y => tcoord g.transport P0 b.path u0 b.map (c₀.patch j).base (c₀.patch j).frame
            (fun y => η₀ y (planeDir d)) y i)) -
        ∑ i : Fin (c₀.patch j).dim, chartSobolevNorm (c₀.patch j).region (k - 1) 2
          (fun y => tcoord g.transport P0 a.path u0 a.map (c₀.patch j).base (c₀.patch j).frame
            (fun y => η₀ y (planeDir d)) y i)| ≤ ((t j).card : ℝ) * (ε / M * ‖w‖) := by
    intro j
    have hR : IsOpen (c₀.patch j).region := (c₀.patch j).isOpen_region
    have Sb := hsobF b hb w η₀ hrel d j
    have Sa := hsobF a ha w η₀ hrel d j
    set h : PlaneCoord → Fin (c₀.patch j).dim → ℝ := fun y i =>
      tcoord g.transport P0 b.path u0 b.map (c₀.patch j).base (c₀.patch j).frame
          (fun y => η₀ y (planeDir d)) y i -
        tcoord g.transport P0 a.path u0 a.map (c₀.patch j).base (c₀.patch j).frame
          (fun y => η₀ y (planeDir d)) y i with hh
    have hbz : ∀ z : t j,
        (∀ i, IsChartSobolev (ball z.1 (r j / 4)) (k - 1) 2 (fun y => h y i)) ∧
          ∑ i, chartSobolevNorm (ball z.1 (r j / 4)) (k - 1) 2 (fun y => h y i) ≤
            ε / M * ‖w‖ :=
      fun z => hO j z b (mem_iInter.1 (mem_iInter.1 hbO j) z) hb w η₀ hrel d
    have hS : IsChartSobolevVec (c₀.patch j).region (k - 1) 2 h :=
      fun i => sob_sub hR (Sb i) (Sa i)
    set V : Fin (t j).card → Set PlaneCoord := fun l =>
      ball ((t j).equivFin.symm l).1 (r j / 4) ∩ (c₀.patch j).region with hV
    have hcovV : (c₀.patch j).region ⊆ ⋃ l, V l := by
      intro y hy
      obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hcov j (subset_closure hy))
      refine mem_iUnion.2 ⟨(t j).equivFin ⟨z, hz⟩, ?_, hy⟩
      rw [(t j).equivFin.symm_apply_apply]
      exact hyz
    have hfc := FloerConnectionSection.Model.Bound.Compact.Cover.finiteCoverNorm
      (c₀.patch j).dim (k - 1) (t j).card (c₀.patch j).region V hR
      (fun _ => isOpen_ball.inter hR) (fun _ => inter_subset_right) hcovV h hS
    have hV1 : ∀ l, chartSobolevNormVec (V l) (k - 1) 2 h ≤ ε / M * ‖w‖ := by
      intro l
      refine le_trans ?_ (hbz ((t j).equivFin.symm l)).2
      refine Finset.sum_le_sum fun i _ => ?_
      have hf := (hbz ((t j).equivFin.symm l)).1 i
      exact ENNReal.toReal_mono (enorm_ne isOpen_ball hf)
        (enorm_res isOpen_ball (isOpen_ball.inter hR) inter_subset_left hf)
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => abs_norm_sub hR (Sb i) (Sa i)).trans ?_
    refine hfc.trans ?_
    refine (Finset.sum_le_sum fun l _ => hV1 l).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  rw [← Finset.sum_mul]
  have h1 : (∑ j, ((t j).card : ℝ)) ≤ M := by linarith
  have h2 : 0 ≤ ε / M * ‖w‖ := mul_nonneg (div_pos hε hM0).le (norm_nonneg w)
  refine (mul_le_mul_of_nonneg_right h1 h2).trans (le_of_eq ?_)
  have hM1 : M ≠ 0 := hM0.ne'
  field_simp

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtPatch

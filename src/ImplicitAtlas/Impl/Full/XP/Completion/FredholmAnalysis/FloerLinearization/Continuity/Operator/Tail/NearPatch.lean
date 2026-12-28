import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail.NearPiece
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.Complete

/-! The compact window inside a patch of the source norm: the reference coordinates are the
geometric coordinates of the patch. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 400000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Norms.TgtTail
  (Dlog enorm_ne_top enorm_mono_set sob_restrict)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.CoreEst
  (inpt)
open scoped Manifold ContDiff Topology ENNReal

/-- **The estimate on a compact window inside a patch of the source norm.** -/
theorem near_patch {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ} {R R₀ : ℕ}
    (x0 : FloerStage T p q k δ R₀) {U : Set (FloerParameterFiber T p q k δ)}
    (g : FloerGeometricTrivialization x0.includeData U) (a : FloerStage T p q k δ R)
    (ha : a.includeData ∈ U)
    (A : ∀ b, FloerTube (floerOrbitAt p q b)) (cut : ℝ) (hcut : 0 ≤ cut)
    (b : Bool) (dd : Fin 2) (z : PlaneCoord) (aa : T.M)
    (j : Fin g.toTrivialization.srcRef.choice.m)
    (r rc : ℝ) (hr : 0 < r) (hrc : r ≤ rc)
    (hcore : ∀ ε' > 0, ∃ S : Set (FloerPair T p q),
      FloerBasic k δ (fun b' => {A b'}) cut S ∧ (∀ P, (P, a.map) ∈ S) ∧
      ∀ w ∈ S, (∀ y ∈ ball z rc, w.2.outward b y ∈ (A b).image (y 0 : FloerTime)) ∧
        ∀ l, chartSobolevENorm (ball z rc) k 2
          (fun y => w.2.logAt b (A b) y l - a.map.logAt b (A b) y l) ≤ ENNReal.ofReal ε')
    (hG : ∀ y ∈ closedBall z (2*r),
      x0.map.outward b y ∈ (A b).image (y 0 : FloerTime) ∧
      x0.map.outward b y ∈
        (extChartAt T.I
        (show T.M from (g.toTrivialization.srcRef.choice.patch j).base)).source ∧
      a.map.outward b y ∈ (A b).image (y 0 : FloerTime) ∧
      a.map.outward b y ∈ (extChartAt T.I aa).source ∧
      reflectAt b y ∈ (g.toTrivialization.srcRef.choice.patch j).region)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ c in @nhds _ (FloerStage.standard T p q k δ R) a, ∀ hc : c.includeData ∈ U,
      ∀ (w : g.W) (ξ : FloerAlong x0.includeData.1.raw), g.toTrivialization.srcRef.rel w ξ →
      ∀ (η0 η1 : PlaneCoord → (PlaneCoord →L[ℝ] T.E))
        (C : FloerConnectionData (inpt c.path c.map c.small))
        (C1 : FloerConnectionData (inpt a.path a.map a.small)),
        (∀ ξ', g.toTrivialization.srcRef.rel w ξ' →
          FloerWeakEquation C .trajectory
            (floerTransportSection (g.toTrivialization.srcTransport ⟨c.includeData, hc⟩) ξ')
            (floerTransportForm (g.toTrivialization.tgtTransport ⟨c.includeData, hc⟩) η0) ∧
          FloerWeakEquation C1 .trajectory
            (floerTransportSection (g.toTrivialization.srcTransport ⟨a.includeData, ha⟩) ξ')
            (floerTransportForm (g.toTrivialization.tgtTransport ⟨a.includeData, ha⟩) η1)) →
        (∀ i, IsChartSobolev (ball z (r/8)) (k-1) 2 (fun y =>
          x0.includeData.1.raw.tubeExpr b (A b) (fun u => (η0 u - η1 u) (planeDir dd)) y i)) ∧
        (∑ i, chartSobolevENorm (ball z (r/8)) (k-1) 2 (fun y =>
          x0.includeData.1.raw.tubeExpr b (A b) (fun u => (η0 u - η1 u) (planeDir dd)) y i)) ≤
          ENNReal.ofReal ε * (1 * ENNReal.ofReal (g.toTrivialization.srcRef.choice.sourceNorm ξ)) := by
  obtain ⟨P, hP⟩ : ∃ P : FloerPatch x0.includeData.1.raw,
      P = g.toTrivialization.srcRef.choice.patch j := ⟨_, rfl⟩
  rw [← hP] at hG
  have hsub : ball (reflectAt b z) (r/2) ⊆ P.region := by
    intro x hx
    have hx' : reflectAt b x ∈ closedBall z (2*r) :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
        (refl_mem_ball b hx)
    have h := (hG _ hx').2.2.2.2
    rwa [refl_refl] at h
  refine near_core x0 g a ha A cut hcut b dd z aa P.base
    (fun _ => ((show (Fin P.dim → ℝ) ≃L[ℝ] T.E from P.frame.symm) :
      (Fin P.dim → ℝ) →L[ℝ] T.E)) univ isOpen_univ contDiffOn_const
    r rc hr hrc hcore
    (fun y hy => ⟨(hG y hy).1, (hG y hy).2.1, (hG y hy).2.2.1, (hG y hy).2.2.2.1, mem_univ _⟩)
    (fun ξ u => P.expr ξ u) 1 ?_ ?_ ε hε
  · intro ξ hξ
    have hs : ∀ i, IsChartSobolev P.region k 2 (fun y => P.expr ξ y i) := hξ.2.1 P
    refine ⟨fun i => sob_restrict isOpen_ball P.isOpen_region hsub (hs i), ?_⟩
    rw [one_mul]
    calc ∑ i, chartSobolevENorm (ball (reflectAt b z) (r/2)) k 2 (fun y => P.expr ξ y i)
        ≤ ∑ i, chartSobolevENorm P.region k 2 (fun y => P.expr ξ y i) :=
          Finset.sum_le_sum fun i _ => enorm_mono_set isOpen_ball P.isOpen_region hsub _
      _ = ENNReal.ofReal (chartSobolevNormVec P.region k 2 (P.expr ξ)) := by
          rw [chartSobolevNormVec, ENNReal.ofReal_sum_of_nonneg
            (s := Finset.univ) (f := fun i => chartSobolevNorm P.region k 2 (fun y => P.expr ξ y i))
            (fun i _ => ENNReal.toReal_nonneg)]
          exact Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_toReal (enorm_ne_top (hs i))).symm
      _ ≤ ENNReal.ofReal (g.toTrivialization.srcRef.choice.sourceNorm ξ) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hP]
          exact ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerModels.patch_le_alongNorm
            (x := x0.includeData.1) (c := g.toTrivialization.srcRef.choice) (m := k) j ξ
  · intro ξ _ u hu
    have hu' : reflectAt b u ∈ closedBall z (2*r) :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
        (refl_mem_ball b hu)
    have h := (hG _ hu').2.1
    rw [← out_refl x0.map b u] at h
    have h2 : ((show (Fin P.dim → ℝ) ≃L[ℝ] T.E from P.frame.symm) :
        (Fin P.dim → ℝ) →L[ℝ] T.E) (P.expr ξ u) =
        T.toCoords P.base (x0.map.outward true u) (ξ u) :=
      P.frame.symm_apply_apply _
    rw [h2]
    exact (fc_tc x0.includeData.1.raw P.base _ h (ξ u)).symm

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail

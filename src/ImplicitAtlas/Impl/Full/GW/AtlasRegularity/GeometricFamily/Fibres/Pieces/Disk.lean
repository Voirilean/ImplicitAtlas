import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Plane
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Recover

noncomputable section
open scoped Manifold ContDiff ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibresSpaces ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open Set Topology Filter MeasureTheory AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 200000

variable {ι : Type} [Fintype ι] {U V : Set PlaneCoord} {k : ℕ} {f : Raw ι} {J : Jets ι}

lemma chartEv_apply (ho : IsOpen U) (hk : 2 ≤ k) (x : PlaneCoord) (hx : x ∈ U)
    (v : planeGraph ι k U ho) : chartEv ho hk x v = chartFn ho v x := by
  unfold chartEv
  split
  · rfl
  · contradiction

theorem innerRealization (hk : 2 ≤ k) :
    Realization (ι := ι) (disk 1) (InnerSq k) := by
  have ho : IsOpen (disk 1) := Metric.isOpen_ball
  let B := planeGraph ι k (disk 1) ho
  haveI : CompleteSpace B := (graphClosed (ι := ι) ho hk).completeSpace_coe
  have he : ∀ b : B, EqOn (chartFn ho b) (fun x => chartEv ho hk x b) (disk 1) :=
    fun b x hx => (chartEv_apply ho hk x hx b).symm
  refine ⟨B, inferInstance, inferInstance, inferInstance, chartEv ho hk, 0, ?_, ?_⟩
  · intro f c r
    constructor
    · rintro ⟨rfl, hf, hJ⟩
      obtain ⟨u,hu,rfl⟩ := (rep_iff (δ := 0) (k := k) (d := fun _ => 0)
        ho hf continuous_const le_rfl r).mp hJ
      let b : B := ⟨u, f, hf, hu⟩
      exact ⟨b, (Rep.agree ho hf (chartFn_spec ho b).1 hu (chartFn_spec ho b).2).trans
        (he b), rfl, rfl⟩
    · rintro ⟨b, hb, rfl, rfl⟩
      have heq := (he b).trans hb.symm
      have hf := (chartFn_spec ho b).1.congr heq.symm
      exact ⟨rfl, hf, (rep_iff ho hf continuous_const le_rfl _).mpr
        ⟨b.val, (chartFn_spec ho b).2.congr heq ho, rfl⟩⟩
  · intro a b hab _
    have h := (he a).trans (hab.trans (he b).symm)
    exact Subtype.ext (Rep.unique ho le_rfl ((chartFn_spec ho a).2.congr h ho)
      (chartFn_spec ho b).2)

theorem innerLocal {c : ι → ℝ} {r : ℝ} (h : InnerSq k f c r) :
    IsChartSobolevLocVec (disk 1) k 2 f := by
  have ho : IsOpen (disk 1) := Metric.isOpen_ball
  obtain ⟨v,hv,_⟩ := (rep_iff (δ := 0) (k := k) (d := fun _ => 0)
    ho h.2.1 continuous_const le_rfl r).mp h.2.2
  intro i W hW hrel
  have hs := (hv.chart ho h.2.1 (by simp) i).1
  exact restrictChart ho hW (subset_closure.trans hrel.2) hs

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces

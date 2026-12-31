import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Extract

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


open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative
  (representativeEmbedding)
variable {ι : Type} [Fintype ι] {k : ℕ} {U : Set PlaneCoord}
    {f : Raw ι} {J : Jets ι}
abbrev ChartH (ι : Type) [Fintype ι] (k : ℕ) (U : Set PlaneCoord) :=
  Hilbert ι k (volume.restrict U)

def planeGraph (ι : Type) [Fintype ι] (k : ℕ) (U : Set PlaneCoord) (ho : IsOpen U) :
    Submodule ℝ (ChartH ι k U) where
  carrier := {v | ∃ f : Raw ι, ContinuousOn f U ∧ Rep U 0 (fun _ => 0) f v}
  zero_mem' := ⟨0, continuousOn_const, Rep.zero⟩
  add_mem' := by
    rintro v w ⟨f,hf,hv⟩ ⟨g,hg,hw⟩
    exact ⟨f+g,hf.add hg,Rep.add ho hv hw⟩
  smul_mem' := by
    rintro c v ⟨f,hf,hv⟩
    exact ⟨c • f, hf.const_smul c, hv.smul c⟩

lemma graphClosed (ho : IsOpen U) (hk : 2 ≤ k) :
    IsClosed (planeGraph ι k U ho : Set (ChartH ι k U)) := by
  apply isClosed_of_closure_subset
  intro v hv
  obtain ⟨u,hu,hc⟩ := mem_closure_iff_seq_limit.mp hv
  have hJ := limit_jet ho hc (fun n => by
    obtain ⟨f, _, hf⟩ := hu n
    exact ⟨f,hf⟩)
  have hpt : ChartSobolevPointwiseCondition k 0 2 := by
    have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
    simp only [ChartSobolevPointwiseCondition, Nat.cast_zero, sub_zero, ENNReal.toReal_ofNat]
    linarith
  have hrep : ∀ i, HasChartCkRepresentative U 0 (fun x => rawJet v [] x i) := by
    intro i
    apply representativeEmbedding U ho k 0 2 ⟨by norm_num,by norm_num⟩ hpt
    exact ⟨_, canonicalJet hJ i (fun a _ => rawJetLp v a i)⟩
  unfold HasChartCkRepresentative at hrep
  choose F hF he using hrep
  let f : Raw ι := fun x i => F i x
  have hf : ContinuousOn f U := continuousOn_pi.mpr (fun i => (hF i).continuousOn)
  have ha : rawJet v [] =ᵐ[volume.restrict U] f := by
    have hh : ∀ᵐ x ∂volume.restrict U, ∀ i, rawJet v [] x i = F i x := ae_all_iff.mpr he
    filter_upwards [hh] with _ hx using funext hx
  exact ⟨f,hf, rawJet v, fun w hw => wordCongr ha w (hJ w hw),
    ae_of_all _ (fun x => (bundle_rawJet v x).symm)⟩

def chartFn (ho : IsOpen U) (v : planeGraph ι k U ho) : Raw ι := v.property.choose

lemma chartFn_spec (ho : IsOpen U) (v : planeGraph ι k U ho) :
    ContinuousOn (chartFn ho v) U ∧ Rep U 0 (fun _ => 0) (chartFn ho v) v.val :=
  v.property.choose_spec

def chartEv (ho : IsOpen U) (hk : 2 ≤ k) (x : PlaneCoord) :
    planeGraph ι k U ho →L[ℝ] (ι → ℝ) := by
  classical
  by_cases hx : x ∈ U
  · have hpos : ∀ᵐ _x ∂volume.restrict U, 0 ≤ (0 : ℝ) * 0 := by simp
    have H := chartEvalBound (ι := ι) (d := fun _ => 0) ho hk x hx hpos
    exact LinearMap.mkContinuous
      { toFun := fun v => chartFn ho v x
        map_add' := by
          intro v w
          exact Rep.agree ho (chartFn_spec ho (v+w)).1
            ((chartFn_spec ho v).1.add (chartFn_spec ho w).1)
            (chartFn_spec ho (v+w)).2 (Rep.add ho (chartFn_spec ho v).2 (chartFn_spec ho w).2) hx
        map_smul' := by
          intro c v
          exact Rep.agree ho (chartFn_spec ho (c • v)).1 ((chartFn_spec ho v).1.const_smul c)
            (chartFn_spec ho (c • v)).2 ((chartFn_spec ho v).2.smul c) hx }
      H.choose (fun v => H.choose_spec _ _ (chartFn_spec ho v).1 (chartFn_spec ho v).2)
  · exact 0
end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces

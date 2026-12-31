import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.CylLimit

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

open ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Bounded
open ImplicitAtlas.Impl.Full.EL.PuncturedTargetRegression (strip_add_dir_zero ae_strip_translate)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.LocalChart.Representative
  (representativeEmbedding)

variable {r : CylinderRegion} {δ : ℝ}

lemma localRepresentative (ho : IsOpen U) (hk : 2 ≤ k) (hf : IsChartSobolevLocVec U k 2 f) :
    ∃ F : Raw ι, ContinuousOn F U ∧ f =ᵐ[volume.restrict U] F := by
  classical
  have hpt : ChartSobolevPointwiseCondition k 0 2 := by
    have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
    simp only [ChartSobolevPointwiseCondition, Nat.cast_zero, sub_zero, ENNReal.toReal_ofNat]
    linarith
  obtain ⟨α,hα,W,hcov⟩ := smallCover ho
  have ex : ∀ a : α, ∃ F : Raw ι, ContinuousOn F (W a).val ∧
      f =ᵐ[volume.restrict (W a).val] F := by
    intro a
    have hh := fun i => representativeEmbedding _ (W a).property.1 k 0 2
      ⟨by norm_num,by norm_num⟩ hpt _ (hf i _ (W a).property.1 (W a).property.2)
    unfold HasChartCkRepresentative at hh
    choose F hF he using hh
    refine ⟨fun x i => F i x,continuousOn_pi.mpr fun i => (hF i).continuousOn,?_⟩
    filter_upwards [ae_all_iff.mpr he] with x hx using funext hx
  choose F hF hE using ex
  let G : Raw ι := fun x => if hx : x ∈ U then F (hcov x hx).choose x else 0
  have agree : ∀ a : α, EqOn G (F a) (W a).val := by
    intro a x hx
    have hu := smallSubset (W a) hx
    let b := (hcov x hu).choose
    have hb : x ∈ (W b).val := (hcov x hu).choose_spec
    simp only [G,dif_pos hu]
    have hba := (W b).property.1.inter (W a).property.1
    exact Measure.eqOn_open_of_ae_eq (μ := volume)
      (((hE b).symm.filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))).trans
        (ae_restrict_of_ae_restrict_of_subset inter_subset_right (hE a)))
      hba ((hF b).mono inter_subset_left) ((hF a).mono inter_subset_right) ⟨hb,hx⟩
  refine ⟨G,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha⟩ := hcov x hx
    exact (((hF a).congr (agree a)).continuousAt ((W a).property.1.mem_nhds ha)).continuousWithinAt
  · have hh : ∀ᵐ x ∂volume, ∀ a : α, x ∈ (W a).val → f x = F a x :=
      ae_all_iff.mpr fun a => (ae_restrict_iff' (W a).property.1.measurableSet).mp (hE a)
    rw [EventuallyEq,ae_restrict_iff' ho.measurableSet]
    filter_upwards [hh] with x hx hu
    obtain ⟨a,ha⟩ := hcov x hu
    exact (hx a ha).trans (agree a ha).symm

lemma liftedLocal (hδ : 0 < δ) {v : PeriodH ι k r}
    (h : HasCovJet r.strip 0 k f (lifted r δ v)) : IsChartSobolevLocVec r.strip k 2 f := by
  intro i W ho hc
  have hs : W ⊆ r.strip := subset_closure.trans hc.2
  exact ⟨_,canonicalJet (fun w hw => restrictWord r.isOpen_strip ho hs (h w hw) :
    HasCovJet W 0 k f (lifted r δ v)) i (fun w _ =>
      (liftCompact hδ v _ hc.1 hc.2 w i).mono_measure (Measure.restrict_mono subset_closure le_rfl))⟩

def cylGraph (ι : Type) [Fintype ι] (k : ℕ) (r : CylinderRegion) (δ : ℝ) :
    Submodule ℝ (PeriodH ι k r) where
  carrier := {v | ∃ f : Raw ι, ContinuousOn f r.strip ∧ IsPeriodicIn r f ∧
    Rep r.strip δ r.distance f v}
  zero_mem' := ⟨0,continuousOn_const,ae_of_all _ (fun _ => rfl),Rep.zero⟩
  add_mem' := by
    rintro v w ⟨f,hf,pf,hv⟩ ⟨g,hg,pg,hw⟩
    refine ⟨f+g,hf.add hg,?_,Rep.add r.isOpen_strip hv hw⟩
    filter_upwards [pf,pg] with x hx hy using congrArg₂ (· + ·) hx hy
  smul_mem' := by
    rintro a v ⟨f,hf,pf,hv⟩
    refine ⟨a • f,hf.const_smul a,?_,hv.smul a⟩
    filter_upwards [pf] with x hx using congrArg (a • ·) hx

def cylFn (u : cylGraph ι k r δ) : Raw ι := u.property.choose

lemma cylSpec (u : cylGraph ι k r δ) :
    ContinuousOn (cylFn u) r.strip ∧ IsPeriodicIn r (cylFn u) ∧
      Rep r.strip δ r.distance (cylFn u) u.val := u.property.choose_spec

lemma liftedLimit (hδ : 0 < δ) {u : ℕ → PeriodH ι k r} {v : PeriodH ι k r}
    (h : Tendsto u atTop (𝓝 v)) (hu : ∀ n, u n ∈ cylGraph ι k r δ) :
    HasCovJet r.strip 0 k (lifted r δ v []) (lifted r δ v) := by
  have hi : ∀ w i, LocallyIntegrableOn (fun x => lifted r δ v w x i) r.strip volume := by
    intro w i
    rw [locallyIntegrableOn_iff r.isOpen_strip.isLocallyClosed]
    intro K hs hc
    haveI : IsFiniteMeasure (volume.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact hc.measure_lt_top⟩
    exact (liftCompact hδ v K hc hs w i).integrable (by norm_num)
  intro w hw
  induction w with
  | nil => exact EventuallyEq.rfl
  | cons e w ih =>
    have hw' : w.length < k := hw
    refine ⟨_,ih hw'.le,derive_iff.mpr fun i =>
      weakDeriv_of_tendsto r.isOpen_strip ?_ (hi w i) (hi (e::w) i)
        (liftConv hδ h w i) (liftConv hδ h (e::w) i)⟩
    intro n
    obtain ⟨g,_,pg,hg⟩ := hu n
    exact liftStep r.isOpen_strip (Set.Subset.refl _) pg hg e w hw' i

lemma liftedBundle (v : PeriodH ι k r) :
    (⇑v) =ᵐ[volume.restrict r.period] bundle k δ r.distance (lifted r δ v) := by
  rw [EventuallyEq,ae_restrict_iff' (periodMeas r)]
  refine ae_of_all _ fun x hx => ?_
  refine PiLp.ext fun j => PiLp.ext fun a => PiLp.ext fun i => ?_
  have hh : Real.exp (0 * 0) * rawJet v (List.ofFn a) x i = v x j a i :=
    congrArg (fun b : Fibre ι k => b j a i) (bundle_rawJet v x)
  change v x j a i = Real.exp (δ * r.distance x) * (Real.exp (-(δ * r.distance (redPeriod x))) *
    rawJet v (List.ofFn a) (redPeriod x) i)
  rw [redFix hx,← mul_assoc,← Real.exp_add,add_neg_cancel]
  simpa using hh.symm

lemma cylClosed (r : CylinderRegion) (hk : 2 ≤ k) (hδ : 0 < δ) :
    IsClosed (cylGraph ι k r δ : Set (PeriodH ι k r)) := by
  apply isClosed_of_closure_subset
  intro v hv
  obtain ⟨u,hu,hc⟩ := mem_closure_iff_seq_limit.mp hv
  have hJ := liftedLimit hδ hc hu
  obtain ⟨F,hF,he⟩ := localRepresentative r.isOpen_strip hk (liftedLocal hδ hJ)
  refine ⟨F,hF,?_,_,fun w hw => wordCongr he w (hJ w hw),liftedBundle v⟩
  have hh := ae_strip_translate he 1
  simp only [one_smul] at hh
  filter_upwards [hh,he] with x hx hy
  rw [← hx,← hy,lifted,lifted,redPeriod_add]

lemma liftJetOfRep {v : PeriodH ι k r} (p : IsPeriodicIn r f)
    (h : Rep r.strip δ r.distance f v) : HasCovJet r.strip 0 k f (lifted r δ v) := by
  intro w hw
  induction w with
  | nil =>
    obtain ⟨G,hG,he⟩ := h
    have hh : f =ᵐ[volume.restrict r.strip] G [] := hG [] hw
    exact hh.trans (liftedAE p hG he hw).symm
  | cons e w ih =>
    have hw' : w.length < k := hw
    exact ⟨_,ih hw'.le,derive_iff.mpr (liftStep r.isOpen_strip (Set.Subset.refl _) p h e w hw')⟩

lemma openLocal {kind : PieceKind} {src : Bool} {c : ι → ℝ} {t : ℝ}
    (hδ : 0 < δ) (h : OpenPiece src k δ kind f c t) :
    IsChartSobolevLocVec kind.region.strip k 2 f := by
  obtain ⟨hf,hp,_,h⟩ := h
  let r := kind.region
  obtain ⟨v,hv,_⟩ := (offset_iff (k := k) (δ := δ) r.isOpen_strip hf (distanceCont r)
    (periodLE r) c t).mp h
  have p : IsPeriodicIn r (fun x => f x - c) := by
    filter_upwards [hp] with x hx using congrArg (· - c) hx
  have hL := liftJetOfRep p hv
  have hF : HasCovJet r.strip 0 k f (lifted r δ v + constJet c) := by
    have hh : HasCovJet r.strip 0 k (fun x => f x - c + c) (lifted r δ v + constJet c) :=
      fun w hw => wordAdd r.isOpen_strip w (hL w hw) (constHasJet r.isOpen_strip c w hw)
    simpa only [sub_add_cancel] using hh
  intro i W ho hc
  have hs : W ⊆ r.strip := subset_closure.trans hc.2
  have hW : HasCovJet W 0 k f (lifted r δ v + constJet c) :=
    fun w hw => restrictWord r.isOpen_strip ho hs (hF w hw)
  refine ⟨_,canonicalJet hW i ?_⟩
  intro w hw
  haveI : IsFiniteMeasure (volume.restrict W) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono subset_closure).trans_lt hc.1.measure_lt_top⟩
  have hconst : Memℒp (fun x => constJet c w x i) 2 (volume.restrict W) := by
    cases w with
    | nil => exact memℒp_const _
    | cons => exact memℒp_const _
  exact ((liftCompact hδ v _ hc.1 hc.2 w i).mono_measure
    (Measure.restrict_mono subset_closure le_rfl)).add hconst

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces

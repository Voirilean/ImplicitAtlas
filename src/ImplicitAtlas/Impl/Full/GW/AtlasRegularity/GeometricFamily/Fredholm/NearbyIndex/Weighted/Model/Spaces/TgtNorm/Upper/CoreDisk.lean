import Mathlib
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas.Basic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Recover
import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.JetNorm

/-!
# Target Norm Upper Bound: Core Disk Charts and `TargetSq` Extraction

Extracts nonnegativity and upper bounds for the piece norms in `g.TargetSq`, proves openness of
`puncturedCore` for `modelWeightedAtlasData`, and bounds `chartSobolevNormVec` on core disk charts
`.inl i` by `C * ‖η‖`.
-/

noncomputable section
open scoped Manifold ContDiff Topology ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.Weighted.Model
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Atlas
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach (jetNormBounds lintegral_nnnorm_rpow_eq)
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus (aeInvariant)
open Set MeasureTheory Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtNorm.Upper

set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

/-! ### Nonnegativity and extraction of `TargetSq` pieces -/
lemma weightedIntegral_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : ℕ} {δ : ℝ} {dist : Ω → ℝ} {jets : Ω → ℕ → ℝ} :
    0 ≤ weightedIntegral μ k δ dist jets :=
  integral_nonneg fun _ =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le

lemma hasWeightedNormSq_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : ℕ} {δ : ℝ} {dist : Ω → ℝ} {cSq : ℝ} {jets : Ω → ℕ → ℝ} {v : ℝ}
    (hc : 0 ≤ cSq) (h : HasWeightedNormSq μ k δ dist cSq jets v) : 0 ≤ v := by
  rw [h.2]
  exact add_nonneg hc weightedIntegral_nonneg

lemma hasPieceNormSq_nonneg {ι : Type} [Fintype ι] {r : CylinderRegion}
    {Γ : PlaneCoord → Fin 2 → Matrix ι ι ℝ} {k : ℕ} {δ : ℝ} {c : ι → ℝ}
    {ξ : PlaneCoord → ι → ℝ} {v : ℝ}
    (h : HasPieceNormSq r Γ k δ c ξ v) : 0 ≤ v := by
  obtain ⟨_, _, hw⟩ := h
  exact hasWeightedNormSq_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hw

lemma compactSq_nonneg {ι : Type} [Fintype ι] {k : ℕ} {f : PlaneCoord → ι → ℝ} {r : ℝ}
    (h : CompactSq k f r) : 0 ≤ r := by
  obtain ⟨_, _, _, hw⟩ := h
  exact hasWeightedNormSq_nonneg le_rfl hw

lemma cylSq_nonneg {ι : Type} [Fintype ι] {src : Bool} {k : ℕ} {δ : ℝ} {a : ℂ}
    {f : Bool → PlaneCoord → ι → ℝ} {v : ι → ℝ} {r : ℝ}
    (h : CylSq src k δ a f v r) : 0 ≤ r := by
  unfold CylSq at h
  split_ifs at h
  · obtain ⟨x, y, hx, hy, rfl⟩ := h
    exact add_nonneg (hasPieceNormSq_nonneg hx.2.2.2) (hasPieceNormSq_nonneg hy.2.2.2)
  · obtain ⟨c, hc⟩ := h
    exact hasPieceNormSq_nonneg hc.2.2.2
  · obtain ⟨x, y, hx, hy, rfl⟩ := h
    exact add_nonneg (hasPieceNormSq_nonneg hx.2.2.2) (hasPieceNormSq_nonneg hy.2.2.2)
  · obtain ⟨c, hc⟩ := h
    exact hasPieceNormSq_nonneg hc.2.2.2

/-- Pointwise bound of a single word derivative by `weightedIntegrand` when `c = 0`. -/
lemma jet_sq_le_weightedIntegrand {ι : Type} [Fintype ι] {U : Set PlaneCoord} {k : ℕ}
    {δ : ℝ} {dist : PlaneCoord → ℝ} {f : PlaneCoord → ι → ℝ}
    {J : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hJ : HasCovJet U 0 k f J) {w : List (Fin 2)} (hw : w.length ≤ k) (l : ι) :
    ∀ᵐ x ∂volume.restrict U,
      (J w x l) ^ 2 * Real.exp (2 * δ * dist x) ≤
        weightedIntegrand k δ dist (pieceJets 0 f J) x := by
  cases w with
  | nil =>
    have h0 : f =ᵐ[volume.restrict U] J [] := hJ [] (Nat.zero_le k)
    filter_upwards [h0] with x hx
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have hmem : (0 : ℕ) ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ k)
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => sq_nonneg (pieceJets 0 f J x j)) hmem)
    rw [pieceJets, Real.sq_sqrt (by unfold frameNormSq; exact Finset.sum_nonneg fun _ _ => sq_nonneg _),
      frameNormSq]
    have hxl : (J [] x l) ^ 2 = (f x l - 0) ^ 2 := by rw [sub_zero, congrFun hx l]
    rw [hxl]
    exact Finset.single_le_sum (fun i _ => sq_nonneg ((f x - 0) i)) (Finset.mem_univ l)
  | cons d w' =>
    refine ae_of_all _ fun x => ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    set n := w'.length
    have hmem : n + 1 ∈ Finset.range (k + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa [n] using hw))
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => sq_nonneg (pieceJets 0 f J x j)) hmem)
    rw [pieceJets, Real.sq_sqrt (by
      unfold covTensorNormSq frameNormSq
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _),
      covTensorNormSq]
    let v : Fin (n + 1) → Fin 2 := (d :: w').get
    have hv : List.ofFn v = d :: w' := List.ofFn_get _
    refine le_trans ?_ (Finset.single_le_sum (f := fun u : Fin (n + 1) → Fin 2 =>
      frameNormSq (J (List.ofFn u) x)) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.mem_univ v))
    dsimp only
    rw [hv, frameNormSq]
    exact Finset.single_le_sum (fun i _ => sq_nonneg (J (d :: w') x i)) (Finset.mem_univ l)

/-- Local measurability of any word derivative in a `HasCovJet` on an open set `U`. -/
lemma covJet_aestronglyMeasurable {ι : Type} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U)
    {k : ℕ} {f : PlaneCoord → ι → ℝ} {J : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hf : ContinuousOn f U) (hJ : HasCovJet U 0 k f J)
    {w : List (Fin 2)} (hw : w.length ≤ k) (l : ι) :
    AEStronglyMeasurable (fun x => J w x l) (volume.restrict U) := by
  cases w with
  | nil =>
    have h0 : (fun x => f x l) =ᵐ[volume.restrict U] (fun x => J [] x l) :=
      (hJ [] (Nat.zero_le k)).fun_comp (fun u => u l)
    exact ((continuous_apply l).comp_continuousOn hf).aestronglyMeasurable hU.measurableSet |>.congr h0
  | cons d w' =>
    obtain ⟨_, _, hd⟩ := hJ (d :: w') hw
    exact (derive_iff.mp hd l).2.1.aestronglyMeasurable

/-! ### Openness of `puncturedCore` -/

lemma puncturedCore_isOpen {I : Context} {g : G I} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (a : ModelChart g p) :
    IsOpen ((Atlas.Basic.modelWeightedAtlasData hg hp).dummyData.puncturedCore a) := by
  let A := Atlas.Basic.modelWeightedAtlasData hg hp
  letI : TopologicalSpace A.dummyData.Surf := inferInstanceAs (TopologicalSpace (g.D.Riem p))
  letI : T2Space A.dummyData.Surf := inferInstanceAs (T2Space (g.D.Riem p))
  have hexc_closed : IsClosed (A.dummyData.excisedSurf : Set (g.D.Riem p)) := by
    refine isClosed_iUnion_of_finite fun e => ?_
    have hcont : ContinuousOn (A.S.chart (A.endGeom e).chartIdx).symm (A.endGeom e).excised :=
      (A.contMDiffOn_symm _).continuousOn.mono (A.endGeom e).excised_sub
    exact ((A.endGeom e).isCompact_excised.image_of_continuousOn hcont).isClosed
  have h1 : IsOpen ((A.S.chart a).target ∩ (A.S.chart a).symm ⁻¹' (A.dummyData.excisedSurf : Set (g.D.Riem p))ᶜ) :=
    (A.contMDiffOn_symm a).continuousOn.isOpen_inter_preimage (A.S.isOpen_target a)
      hexc_closed.isOpen_compl
  have hEq : A.dummyData.puncturedCore a =
      A.S.core a ∩ ((A.S.chart a).target ∩ (A.S.chart a).symm ⁻¹' A.dummyData.excisedSurfᶜ) := by
    ext y
    constructor
    · intro hy
      exact ⟨hy.1, (A.S.relCompact_core a).2 (subset_closure hy.1), hy.2⟩
    · intro hy
      exact ⟨hy.1, hy.2.2⟩
  rw [hEq]
  exact (A.S.isOpen_core a).inter h1

/-! ### Core disk chart norm upper bound -/

lemma coreDisk_tgtMap_eq {I : Context} {g : G I} (w : W g) (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (i : Fin g.c.m) (η : (w.f p).H) {y : PlaneCoord} (hy : y ∈ disk 2)
    (l : G.UnitFrame (I := I)) :
    ((Atlas.Basic.modelWeightedAtlasData hg hp).tgtMap w η).1 (.inl i) y l =
      g.coreForm p (w.form p η) i y (0, l) := by
  have hrinv : coreDiskChart hg hp i ((coreDiskChart hg hp i).symm y) = y :=
    (coreDiskChart hg hp i).right_inv hy
  change g.frame i (coreDiskChart hg hp i ((coreDiskChart hg hp i).symm y))
      (w.form p η (g.c.patch p i y)
        (g.deriv p (g.c.patch p i) (coreDiskChart hg hp i ((coreDiskChart hg hp i).symm y))
          (planeDir 0))) l =
    g.frame i y (w.form p η (g.c.patch p i y) (g.deriv p (g.c.patch p i) y (planeDir 0))) l
  rw [hrinv]

lemma coreDisk_norm_bound {I : Context} {g : G I} (w : W g) (hg : g.Good) {p : g.D.P}
    (hp : p ∈ g.D.Ω) (hsp : w.SpacesAt p) (i : Fin g.c.m) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : (w.f p).H,
      chartSobolevNormVec
        ((Atlas.Basic.modelWeightedAtlasData hg hp).dummyData.puncturedCore (.inl i))
        (g.D.k - 1) 2 (((Atlas.Basic.modelWeightedAtlasData hg hp).tgtMap w η).1 (.inl i)) ≤
        C * ‖η‖ := by
  let A := Atlas.Basic.modelWeightedAtlasData hg hp
  let k' := g.D.k - 1
  let U := A.dummyData.puncturedCore (.inl i)
  have hU_open : IsOpen U := puncturedCore_isOpen hg hp (.inl i)
  have hU_sub1 : U ⊆ disk 1 := fun _ hy => hy.1
  have h1_sub2 : disk 1 ⊆ disk 2 := Metric.ball_subset_ball (by norm_num)
  have hU_sub2 : U ⊆ disk 2 := hU_sub1.trans h1_sub2
  refine ⟨(Fintype.card (G.UnitFrame (I := I)) : ℝ) * ((chartMultiIndices k').card : ℝ) + 1,
    by positivity, fun η => ?_⟩
  obtain ⟨_, a, b, ha, hb, hr⟩ := hsp.2.2.2.1 η
  have hai_nn : 0 ≤ a i := compactSq_nonneg (ha i)
  have hai_le : a i ≤ ‖η‖ ^ 2 := by
    have hsum_a : a i ≤ ∑ i', a i' :=
      Finset.single_le_sum (fun i' _ => compactSq_nonneg (ha i')) (Finset.mem_univ i)
    have hsum_b : 0 ≤ ∑ j, b j := Finset.sum_nonneg fun j _ => cylSq_nonneg (hb j)
    linarith
  obtain ⟨hf_cont, J, hJ, hwf, hweq⟩ := ha i
  have hJ_U : HasCovJet U 0 k' (g.coreForm p (w.form p η) i) J :=
    fun wd hwd => restrictWord Metric.isOpen_ball hU_open hU_sub2 (hJ wd hwd)
  have hword_lp : ∀ wd : List (Fin 2), wd.length ≤ k' → ∀ l : G.UnitFrame (I := I),
      Memℒp (fun y => J wd y (0, l)) 2 (volume.restrict U) ∧
      (eLpNorm (fun y => J wd y (0, l)) 2 (volume.restrict U)).toReal ≤ ‖η‖ := by
    intro wd hwd l
    have hm : AEStronglyMeasurable (fun y => J wd y (0, l)) (volume.restrict U) :=
      (covJet_aestronglyMeasurable Metric.isOpen_ball hf_cont hJ hwd (0, l)).mono_measure
        (Measure.restrict_mono hU_sub2 le_rfl)
    have hpt : ∀ᵐ y ∂volume.restrict (disk 1),
        (‖J wd y (0, l)‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤
          ENNReal.ofReal (weightedIntegrand k' 0 (fun _ => 0) (pieceJets 0 (g.coreForm p (w.form p η) i) J) y) := by
      have hle := ae_restrict_of_ae_restrict_of_subset h1_sub2
        (jet_sq_le_weightedIntegrand (δ := 0) (dist := fun _ => 0) hJ hwd (0, l))
      filter_upwards [hle] with y hy
      simp only [mul_zero, zero_mul, Real.exp_zero, mul_one] at hy
      rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)]
      have hsq : ‖J wd y (0, l)‖ ^ (2 : ℝ) = (J wd y (0, l)) ^ 2 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.norm_eq_abs, sq_abs]
      rw [hsq]
      exact ENNReal.ofReal_le_ofReal hy
    have hint_le : ∫⁻ y in U, (‖J wd y (0, l)‖₊ : ℝ≥0∞) ^ (2 : ℝ) ≤ ENNReal.ofReal (a i) := by
      calc ∫⁻ y in U, (‖J wd y (0, l)‖₊ : ℝ≥0∞) ^ (2 : ℝ)
          ≤ ∫⁻ y in disk 1, (‖J wd y (0, l)‖₊ : ℝ≥0∞) ^ (2 : ℝ) := lintegral_mono_set hU_sub1
        _ ≤ ∫⁻ y in disk 1, ENNReal.ofReal
              (weightedIntegrand k' 0 (fun _ => 0) (pieceJets 0 (g.coreForm p (w.form p η) i) J) y) :=
            lintegral_mono_ae hpt
        _ = ENNReal.ofReal (a i) := by
            unfold weightedIntegrand
            rw [← ofReal_integral_eq_lintegral_ofReal hwf
              (ae_of_all _ fun y => mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
                (Real.exp_pos _).le)]
            congr 1
            simpa [weightedIntegral, weightedIntegrand] using hweq.symm
    have hsq_eq : eLpNorm (fun y => J wd y (0, l)) 2 (volume.restrict U) ^ (2 : ℝ) =
        ∫⁻ y in U, (‖J wd y (0, l)‖₊ : ℝ≥0∞) ^ (2 : ℝ) := by
      have h := lintegral_nnnorm_rpow_eq (volume.restrict U)
        (show IsSobolevExponent 2 from ⟨by norm_num, by norm_num⟩) (fun y => J wd y (0, l))
      simpa only [ENNReal.toReal_ofNat] using h.symm
    have hlt : eLpNorm (fun y => J wd y (0, l)) 2 (volume.restrict U) < ⊤ :=
      (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 2)).mp
        (by rw [hsq_eq]; exact hint_le.trans_lt ENNReal.ofReal_lt_top)
    refine ⟨⟨hm, hlt⟩, ?_⟩
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsq_eq.symm ▸ hint_le)
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hai_nn] at hto
    have hsq2 : (eLpNorm (fun y => J wd y (0, l)) 2 (volume.restrict U)).toReal ^ 2 ≤ ‖η‖ ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hto
      exact hto.trans hai_le
    exact le_of_sq_le_sq hsq2 (norm_nonneg η)
  have hcomp : ∀ l : G.UnitFrame (I := I),
      chartSobolevNorm U k' 2 (fun y => (A.tgtMap w η).1 (.inl i) y l) ≤
        ((chartMultiIndices k').card : ℝ) * ‖η‖ := by
    intro l
    have hae : (fun y => g.coreForm p (w.form p η) i y (0, l)) =ᵐ[volume.restrict U]
        (fun y => (A.tgtMap w η).1 (.inl i) y l) := by
      rw [EventuallyEq, ae_restrict_iff' hU_open.measurableSet]
      exact ae_of_all _ fun y hy => (coreDisk_tgtMap_eq w hg hp i η (hU_sub2 hy) l).symm
    have hjet : HasChartWeakJet U k' 2 (fun y => g.coreForm p (w.form p η) i y (0, l))
        (fun ab y => J (canonicalWord ab) y (0, l)) :=
      canonicalJet hJ_U (0, l) (fun wd hwd => (hword_lp wd hwd l).1)
    have hinv := (aeInvariant U hU_open k' 2 ⟨by norm_num, by norm_num⟩ _ _ hae ⟨_, hjet⟩).2.2
    rw [← hinv]
    unfold chartSobolevNorm chartSobolevENorm
    rw [weakJetNormAgreement_ae U hU_open k' 2 _ _ hjet]
    refine (jetNormBounds U hU_open k' 2 ⟨by norm_num, by norm_num⟩ _
      (fun ab hab => (hjet ab hab).2)).2.trans ?_
    calc ∑ ab ∈ chartMultiIndices k',
            (eLpNorm (fun y => J (canonicalWord ab) y (0, l)) 2 (volume.restrict U)).toReal
        ≤ ∑ _ab ∈ chartMultiIndices k', ‖η‖ := Finset.sum_le_sum fun ab hab =>
          (hword_lp (canonicalWord ab) (by simpa [canonicalWord] using (Finset.mem_filter.mp hab).2) l).2
      _ = ((chartMultiIndices k').card : ℝ) * ‖η‖ := by
          rw [Finset.sum_const, nsmul_eq_mul]
  unfold chartSobolevNormVec
  calc ∑ l : G.UnitFrame (I := I), chartSobolevNorm U k' 2 (fun y => (A.tgtMap w η).1 (.inl i) y l)
      ≤ ∑ _l : G.UnitFrame (I := I), ((chartMultiIndices k').card : ℝ) * ‖η‖ :=
        Finset.sum_le_sum fun l _ => hcomp l
    _ = (Fintype.card (G.UnitFrame (I := I)) : ℝ) * ((chartMultiIndices k').card : ℝ) * ‖η‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
    _ ≤ ((Fintype.card (G.UnitFrame (I := I)) : ℝ) * ((chartMultiIndices k').card : ℝ) + 1) * ‖η‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg η)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Weighted.Model.Spaces.TgtNorm.Upper

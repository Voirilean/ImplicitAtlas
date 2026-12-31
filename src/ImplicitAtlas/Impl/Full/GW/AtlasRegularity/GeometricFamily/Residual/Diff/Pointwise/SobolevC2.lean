import ImplicitAtlas.Specs.Full.GW.AtlasFamilyResidualDiff
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise.PeriodicJet

/-!
# Pointwise `C^2` Regularity from `CompactSq` and `HasPieceNormSq`

Converts `CompactSq k` and periodic `HasPieceNormSq r 0 k δ c` (for `4 ≤ k`, `0 ≤ δ`)
into local `ContDiffOn ℝ 2` / `ContDiffAt ℝ 2` regularity via `sob_contDiffOn`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Insert
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Operator.Tail
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology ENNReal

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise

lemma frameNormSq_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ frameNormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma covTensorNormSq_nonneg {ι : Type*} [Fintype ι]
    (J : List (Fin 2) → PlaneCoord → ι → ℝ) (j : ℕ) (x : PlaneCoord) :
    0 ≤ covTensorNormSq J j x :=
  Finset.sum_nonneg fun _ _ => frameNormSq_nonneg _

lemma chartWeakCovWord_zero_to_scalar {ι : Type*} [Fintype ι] {U : Set PlaneCoord}
    {w : List (Fin 2)} {f g : PlaneCoord → ι → ℝ}
    (h : chartWeakCovWord U 0 w f g) (i : ι) :
    chartWeakDerivWord U (w.map planeDir) (fun x => f x i) (fun x => g x i) := by
  induction w generalizing g with
  | nil => exact h.mono fun x hx => congrFun hx i
  | cons d w' ih =>
    rcases h with ⟨m, hm, hd⟩
    exact ⟨fun x => m x i, ih hm, (chartWeakCovDeriv_zero_iff d m g).mp hd i⟩

def multiWord (ab : ℕ × ℕ) : List (Fin 2) :=
  List.replicate ab.1 0 ++ List.replicate ab.2 1

lemma multiWord_map (ab : ℕ × ℕ) :
    (multiWord ab).map planeDir = chartDirectionWord ab := by
  simp [multiWord, chartDirectionWord]

lemma multiWord_length (ab : ℕ × ℕ) :
    (multiWord ab).length = ab.1 + ab.2 := by
  simp [multiWord]

lemma sq_jet_le_weightedIntegrand {ι : Type*} [Fintype ι] {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {dist : PlaneCoord → ℝ} {c : ι → ℝ} {f : PlaneCoord → ι → ℝ}
    {J : List (Fin 2) → PlaneCoord → ι → ℝ} {w : List (Fin 2)} (hw : 1 ≤ w.length)
    (hwk : w.length ≤ k) (i : ι) {x : PlaneCoord} (hdist : 0 ≤ dist x) :
    (J w x i) ^ 2 ≤ weightedIntegrand k δ dist (pieceJets c f J) x := by
  have h1 : (J w x i) ^ 2 ≤ frameNormSq (J w x) := by
    unfold frameNormSq
    exact Finset.single_le_sum (f := fun j => (J w x j) ^ 2)
      (fun j _ => sq_nonneg (J w x j)) (Finset.mem_univ i)
  have h2 : frameNormSq (J w x) ≤ covTensorNormSq J w.length x := by
    unfold covTensorNormSq
    let fn : Fin w.length → Fin 2 := fun j => w.get j
    have hfn : List.ofFn fn = w := List.ofFn_get w
    have hle := Finset.single_le_sum (f := fun u : Fin w.length → Fin 2 =>
      frameNormSq (J (List.ofFn u) x)) (fun u _ => frameNormSq_nonneg _) (Finset.mem_univ fn)
    dsimp only at hle
    rwa [hfn] at hle
  have h3 : covTensorNormSq J w.length x = (pieceJets c f J x w.length) ^ 2 := by
    cases hlen : w.length with
    | zero => omega
    | succ m =>
      simp only [pieceJets]
      rw [Real.sq_sqrt (covTensorNormSq_nonneg J (m + 1) x)]
  have h4 : (pieceJets c f J x w.length) ^ 2 ≤
      ∑ j ∈ Finset.range (k + 1), (pieceJets c f J x j) ^ 2 :=
    Finset.single_le_sum (f := fun j => (pieceJets c f J x j) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hwk))
  have hexp : 1 ≤ Real.exp (2 * δ * dist x) := Real.one_le_exp (by positivity)
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range (k + 1), (pieceJets c f J x j) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  calc (J w x i) ^ 2 ≤ (pieceJets c f J x w.length) ^ 2 := by linarith
    _ ≤ ∑ j ∈ Finset.range (k + 1), (pieceJets c f J x j) ^ 2 := h4
    _ ≤ (∑ j ∈ Finset.range (k + 1), (pieceJets c f J x j) ^ 2) * Real.exp (2 * δ * dist x) :=
      le_mul_of_one_le_right hsum_nonneg hexp

lemma sq_sub_const_le_weightedIntegrand {ι : Type*} [Fintype ι] {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {dist : PlaneCoord → ℝ} {c : ι → ℝ} {f : PlaneCoord → ι → ℝ}
    {J : List (Fin 2) → PlaneCoord → ι → ℝ} (i : ι) {x : PlaneCoord} (hdist : 0 ≤ dist x) :
    (f x i - c i) ^ 2 ≤ weightedIntegrand k δ dist (pieceJets c f J) x := by
  have h1 : (f x i - c i) ^ 2 ≤ frameNormSq (f x - c) := by
    unfold frameNormSq
    exact Finset.single_le_sum (f := fun j => ((f x - c) j) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : frameNormSq (f x - c) = (pieceJets c f J x 0) ^ 2 := by
    simp only [pieceJets]
    rw [Real.sq_sqrt (frameNormSq_nonneg (f x - c))]
  have h3 : (pieceJets c f J x 0) ^ 2 ≤ ∑ j ∈ Finset.range (k + 1), (pieceJets c f J x j) ^ 2 :=
    Finset.single_le_sum (f := fun j => (pieceJets c f J x j) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_range.mpr (Nat.zero_lt_succ k))
  have hexp : 1 ≤ Real.exp (2 * δ * dist x) := Real.one_le_exp (by positivity)
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range (k + 1), (pieceJets c f J x j) ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  calc (f x i - c i) ^ 2 ≤ (pieceJets c f J x 0) ^ 2 := by linarith
    _ ≤ ∑ j ∈ Finset.range (k + 1), (pieceJets c f J x j) ^ 2 := h3
    _ ≤ (∑ j ∈ Finset.range (k + 1), (pieceJets c f J x j) ^ 2) * Real.exp (2 * δ * dist x) :=
      le_mul_of_one_le_right hsum_nonneg hexp

lemma memLp_two_of_sq_le {μ : Measure PlaneCoord} {g h : PlaneCoord → ℝ}
    (hgm : AEStronglyMeasurable g μ) (hh : Integrable h μ)
    (hle : ∀ᵐ x ∂μ, (g x) ^ 2 ≤ h x) : Memℒp g 2 μ := by
  rw [memℒp_two_iff_integrable_sq hgm]
  refine hh.mono' (hgm.pow 2) ?_
  filter_upwards [hle] with x hx
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hx

/-- Every `CompactSq k` function with `4 ≤ k` is `C^2` on `disk 1`. -/
theorem compactSq_contDiffOn {n k : ℕ} (hk : 4 ≤ k) {f : PlaneCoord → Fin n → ℝ} {r : ℝ}
    (hf : CompactSq k f r) : ContDiffOn ℝ 2 f (disk 1) := by
  rcases hf with ⟨hcont, J, hJ, hW⟩
  have hsub : disk 1 ⊆ disk 2 := Metric.ball_subset_ball (by norm_num)
  have hJ1 : HasCovJet (disk 1) 0 k f J :=
    hasCovJet_mono hsub Metric.isOpen_ball.measurableSet hJ
  have hWint : Integrable (weightedIntegrand k 0 (fun _ => 0) (pieceJets 0 f J))
      (volume.restrict (disk 1)) := hW.1
  have hcont1 : ContinuousOn f (disk 1) := hcont.mono hsub
  refine sob_contDiffOn hk Metric.isOpen_ball hcont1 fun i => ?_
  refine ⟨fun ab x => J (multiWord ab) x i, fun ab hab => ?_⟩
  have hab_le : ab.1 + ab.2 ≤ k := (Finset.mem_filter.mp hab).2
  have hlen : (multiWord ab).length ≤ k := by rw [multiWord_length]; exact hab_le
  have hword : chartWeakDerivMulti (disk 1) ab (fun x => f x i) (fun x => J (multiWord ab) x i) := by
    unfold chartWeakDerivMulti; rw [← multiWord_map]
    exact chartWeakCovWord_zero_to_scalar (hJ1 (multiWord ab) hlen) i
  refine ⟨hword, ?_⟩
  by_cases h0 : (multiWord ab).length = 0
  · have hnil : multiWord ab = [] := List.eq_nil_of_length_eq_zero h0
    have hae : (fun x => J (multiWord ab) x i) =ᵐ[volume.restrict (disk 1)] (fun x => f x i) := by
      rw [hnil]; exact (hJ1 [] (Nat.zero_le k)).symm.mono fun x hx => congrFun hx i
    have hmeas : AEStronglyMeasurable (fun x => f x i) (volume.restrict (disk 1)) :=
      ((continuous_apply i).comp_continuousOn hcont1).aestronglyMeasurable
        Metric.isOpen_ball.measurableSet
    have hmem : Memℒp (fun x => f x i) 2 (volume.restrict (disk 1)) := by
      refine memLp_two_of_sq_le hmeas hWint ?_
      filter_upwards with x
      simpa using sq_sub_const_le_weightedIntegrand (k := k) (δ := 0) le_rfl
        (dist := fun _ => 0) (c := 0) (f := f) (J := J) i (x := x) le_rfl
    exact hmem.ae_eq hae.symm
  · have hpos : 1 ≤ (multiWord ab).length := Nat.pos_of_ne_zero h0
    have hmeas : AEStronglyMeasurable (fun x => J (multiWord ab) x i) (volume.restrict (disk 1)) := by
      cases hw : multiWord ab with
      | nil => simp [hw] at h0
      | cons d w' =>
        rcases hJ1 (d :: w') (hw ▸ hlen) with ⟨m, _, hd⟩
        exact (((chartWeakCovDeriv_zero_iff d m (J (d :: w'))).mp hd i).2.1).aestronglyMeasurable
    refine memLp_two_of_sq_le hmeas hWint ?_
    filter_upwards with x
    exact sq_jet_le_weightedIntegrand le_rfl hpos hlen i le_rfl

lemma memLp_two_union_of_meas {A B : Set PlaneCoord} {g : PlaneCoord → ℝ}
    (hgm : AEStronglyMeasurable g (volume.restrict (A ∪ B)))
    (hA : Memℒp g 2 (volume.restrict A)) (hB : Memℒp g 2 (volume.restrict B)) :
    Memℒp g 2 (volume.restrict (A ∪ B)) := by
  rw [memℒp_two_iff_integrable_sq hgm]
  have hAs : IntegrableOn (fun x => g x ^ 2) A volume :=
    (memℒp_two_iff_integrable_sq hA.aestronglyMeasurable).mp hA
  have hBs : IntegrableOn (fun x => g x ^ 2) B volume :=
    (memℒp_two_iff_integrable_sq hB.aestronglyMeasurable).mp hB
  exact hAs.union hBs

private lemma pieceNormSq_memLp_zero {n k : ℕ} {r : CylinderRegion} {δ : ℝ} (hδ : 0 ≤ δ)
    {c : Fin n → ℝ} {f : PlaneCoord → Fin n → ℝ}
    {J : List (Fin 2) → PlaneCoord → Fin n → ℝ}
    {O : Set PlaneCoord} (hO_open : IsOpen O) (hO_fin : volume O < ⊤)
    (hO_sub : O ⊆ r.strip)
    (hO_split : O ⊆ r.period ∪ ((fun x => x + planeDir 0) ⁻¹' r.period))
    (hcontO : ContinuousOn f O) (hper : IsPeriodicIn r f)
    (hWint : Integrable (weightedIntegrand k δ r.distance (pieceJets c f J))
      (volume.restrict r.period))
    (hW_shift : Integrable (fun x => weightedIntegrand k δ r.distance (pieceJets c f J)
      (x + planeDir 0)) (volume.restrict ((fun x => x + planeDir 0) ⁻¹' r.period)))
    (i : Fin n) : Memℒp (fun x => f x i) 2 (volume.restrict O) := by
  have hper_meas : MeasurableSet r.period := cylinderRegion_period_measurableSet r
  have hshift_meas : MeasurableSet ((fun x : PlaneCoord => x + planeDir 0) ⁻¹' r.period) :=
    hper_meas.preimage (measurable_add_const (planeDir 0))
  have hcov : O = (O ∩ r.period) ∪ (O ∩ (fun x => x + planeDir 0) ⁻¹' r.period) := by
    ext x; constructor
    · intro hx; rcases hO_split hx with h | h <;> [left; right] <;> exact ⟨hx, h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hmeas_f : AEStronglyMeasurable (fun x => f x i - c i) (volume.restrict O) :=
    (((continuous_apply i).comp_continuousOn hcontO).sub continuousOn_const).aestronglyMeasurable
      hO_open.measurableSet
  have hmem1 : Memℒp (fun x => f x i - c i) 2 (volume.restrict (O ∩ r.period)) := by
    refine memLp_two_of_sq_le (hmeas_f.mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
      (hWint.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)) ?_
    filter_upwards [ae_restrict_mem (hO_open.measurableSet.inter hper_meas)] with x hx
    exact sq_sub_const_le_weightedIntegrand (k := k) (δ := δ) hδ (dist := r.distance)
      (c := c) (f := f) (J := J) i (x := x) (cylinderRegion_distance_nonneg r hx.2)
  have hmem2 : Memℒp (fun x => f x i - c i) 2
      (volume.restrict (O ∩ (fun x => x + planeDir 0) ⁻¹' r.period)) := by
    have hper_O : (fun x => f (x + planeDir 0) i - c i) =ᵐ[volume.restrict O]
        (fun x => f x i - c i) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hO_sub hper] with x hx
      simp [hx]
    have hmem_sh : Memℒp (fun x => f (x + planeDir 0) i - c i) 2
        (volume.restrict (O ∩ (fun x => x + planeDir 0) ⁻¹' r.period)) := by
      refine memLp_two_of_sq_le
        ((hmeas_f.congr hper_O.symm).mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
        (hW_shift.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)) ?_
      filter_upwards [ae_restrict_mem (hO_open.measurableSet.inter hshift_meas)] with x hx
      exact sq_sub_const_le_weightedIntegrand (k := k) (δ := δ) hδ (dist := r.distance)
        (c := c) (f := f) (J := J) i (x := x + planeDir 0) (cylinderRegion_distance_nonneg r hx.2)
    exact hmem_sh.ae_eq (ae_restrict_of_ae_restrict_of_subset inter_subset_left hper_O)
  have hmem_sub : Memℒp (fun x => f x i - c i) 2 (volume.restrict O) := by
    rw [hcov] at hmeas_f ⊢; exact memLp_two_union_of_meas hmeas_f hmem1 hmem2
  have hmem_c : Memℒp (fun _ : PlaneCoord => c i) 2 (volume.restrict O) := by
    haveI : IsFiniteMeasure (volume.restrict O) := ⟨by rw [Measure.restrict_apply_univ]; exact hO_fin⟩
    exact memℒp_const (c i)
  exact (hmem_sub.add hmem_c).ae_eq (Filter.Eventually.of_forall fun x => by
    change f x i - c i + c i = f x i; ring)

private lemma pieceNormSq_memLp_pos {n k : ℕ} {r : CylinderRegion} {δ : ℝ} (hδ : 0 ≤ δ)
    {c : Fin n → ℝ} {f : PlaneCoord → Fin n → ℝ}
    {J : List (Fin 2) → PlaneCoord → Fin n → ℝ}
    {O : Set PlaneCoord} (hO_open : IsOpen O) (hO_sub : O ⊆ r.strip)
    (hO_split : O ⊆ r.period ∪ ((fun x => x + planeDir 0) ⁻¹' r.period))
    (hper : IsPeriodicIn r f) (hJ : HasCovJet r.strip 0 k f J)
    (hWint : Integrable (weightedIntegrand k δ r.distance (pieceJets c f J))
      (volume.restrict r.period))
    (hW_shift : Integrable (fun x => weightedIntegrand k δ r.distance (pieceJets c f J)
      (x + planeDir 0)) (volume.restrict ((fun x => x + planeDir 0) ⁻¹' r.period)))
    (i : Fin n) {w : List (Fin 2)} (hpos : 1 ≤ w.length) (hlen : w.length ≤ k) :
    Memℒp (fun x => J w x i) 2 (volume.restrict O) := by
  have hper_meas : MeasurableSet r.period := cylinderRegion_period_measurableSet r
  have hshift_meas : MeasurableSet ((fun x : PlaneCoord => x + planeDir 0) ⁻¹' r.period) :=
    hper_meas.preimage (measurable_add_const (planeDir 0))
  have hcov : O = (O ∩ r.period) ∪ (O ∩ (fun x => x + planeDir 0) ⁻¹' r.period) := by
    ext x; constructor
    · intro hx; rcases hO_split hx with h | h <;> [left; right] <;> exact ⟨hx, h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hJO : HasCovJet O 0 k f J := hasCovJet_mono hO_sub hO_open.measurableSet hJ
  have hmeas : AEStronglyMeasurable (fun x => J w x i) (volume.restrict O) := by
    cases hw : w with
    | nil => simp [hw] at hpos
    | cons d w' =>
      rcases hJO (d :: w') (hw ▸ hlen) with ⟨m, _, hd⟩
      exact (((chartWeakCovDeriv_zero_iff d m (J (d :: w'))).mp hd i).2.1).aestronglyMeasurable
  have hmem1 : Memℒp (fun x => J w x i) 2 (volume.restrict (O ∩ r.period)) := by
    refine memLp_two_of_sq_le (hmeas.mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
      (hWint.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)) ?_
    filter_upwards [ae_restrict_mem (hO_open.measurableSet.inter hper_meas)] with x hx
    exact sq_jet_le_weightedIntegrand (k := k) (δ := δ) hδ (dist := r.distance)
      (c := c) (f := f) (J := J) hpos hlen i (x := x) (cylinderRegion_distance_nonneg r hx.2)
  have hmem2 : Memℒp (fun x => J w x i) 2
      (volume.restrict (O ∩ (fun x => x + planeDir 0) ⁻¹' r.period)) := by
    have hperJ := ae_restrict_of_ae_restrict_of_subset hO_sub (hasCovJet_region_periodic_ae hper hJ w hlen)
    have hperJ_i : (fun x => J w (x + planeDir 0) i) =ᵐ[volume.restrict O] (fun x => J w x i) :=
      hperJ.mono fun x hx => congrFun hx i
    have hmem_sh : Memℒp (fun x => J w (x + planeDir 0) i) 2
        (volume.restrict (O ∩ (fun x => x + planeDir 0) ⁻¹' r.period)) := by
      refine memLp_two_of_sq_le
        ((hmeas.congr hperJ_i.symm).mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
        (hW_shift.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)) ?_
      filter_upwards [ae_restrict_mem (hO_open.measurableSet.inter hshift_meas)] with x hx
      exact sq_jet_le_weightedIntegrand (k := k) (δ := δ) hδ (dist := r.distance)
        (c := c) (f := f) (J := J) hpos hlen i (x := x + planeDir 0)
        (cylinderRegion_distance_nonneg r hx.2)
    exact hmem_sh.ae_eq (ae_restrict_of_ae_restrict_of_subset inter_subset_left hperJ_i)
  rw [hcov] at hmeas ⊢; exact memLp_two_union_of_meas hmeas hmem1 hmem2

/-- Every `HasPieceNormSq` function with `4 ≤ k`, `0 ≤ δ`, continuous and periodic on `r.strip`
is `C^2` at every point `y₀ ∈ r.strip` with `0 ≤ y₀ 0 < 1`. -/
theorem pieceNormSq_contDiffAt {n k : ℕ} (hk : 4 ≤ k) {r : CylinderRegion} {δ : ℝ} (hδ : 0 ≤ δ)
    {c : Fin n → ℝ} {f : PlaneCoord → Fin n → ℝ} {s : ℝ}
    (hcont : ContinuousOn f r.strip) (hper : IsPeriodicIn r f)
    (hP : HasPieceNormSq r 0 k δ c f s) {y₀ : PlaneCoord} (hy₀ : y₀ ∈ r.strip)
    (hy0_lo : 0 ≤ y₀ 0) (hy0_hi : y₀ 0 < 1) : ContDiffAt ℝ 2 f y₀ := by
  rcases hP with ⟨J, hJ, hW⟩
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp r.isOpen_strip y₀ hy₀
  let ρ' : ℝ := min ρ (min (1 / 4) ((1 - y₀ 0) / 2))
  have hρ'_pos : 0 < ρ' := lt_min hρ_pos (lt_min (by norm_num) (by linarith))
  have hO_sub : Metric.ball y₀ ρ' ⊆ r.strip :=
    Subset.trans (Metric.ball_subset_ball (min_le_left _ _)) hρ_sub
  have hJO : HasCovJet (Metric.ball y₀ ρ') 0 k f J :=
    hasCovJet_mono hO_sub Metric.isOpen_ball.measurableSet hJ
  have hO_split : Metric.ball y₀ ρ' ⊆ r.period ∪ ((fun x => x + planeDir 0) ⁻¹' r.period) :=
    ball_subset_period_union r hO_sub hy0_lo hy0_hi
      (le_trans (min_le_right _ _) (min_le_left _ _))
      (le_trans (min_le_right _ _) (min_le_right _ _))
  have hshift_mp : MeasurePreserving (fun x : PlaneCoord => x + planeDir 0)
      (volume.restrict ((fun x => x + planeDir 0) ⁻¹' r.period)) (volume.restrict r.period) :=
    (measurePreserving_add_right volume (planeDir 0)).restrict_preimage
      (cylinderRegion_period_measurableSet r)
  have hW_shift : Integrable (fun x => weightedIntegrand k δ r.distance (pieceJets c f J)
      (x + planeDir 0)) (volume.restrict ((fun x => x + planeDir 0) ⁻¹' r.period)) :=
    (hshift_mp.integrable_comp_emb (MeasurableEquiv.addRight (planeDir 0)).measurableEmbedding).mpr hW.1
  have hcd : ContDiffOn ℝ 2 f (Metric.ball y₀ ρ') := by
    refine sob_contDiffOn hk Metric.isOpen_ball (hcont.mono hO_sub) fun i => ?_
    refine ⟨fun ab x => J (multiWord ab) x i, fun ab hab => ?_⟩
    have hlen : (multiWord ab).length ≤ k := by
      rw [multiWord_length]; exact (Finset.mem_filter.mp hab).2
    refine ⟨?_, ?_⟩
    · unfold chartWeakDerivMulti; rw [← multiWord_map]
      exact chartWeakCovWord_zero_to_scalar (hJO (multiWord ab) hlen) i
    by_cases h0 : (multiWord ab).length = 0
    · have hnil : multiWord ab = [] := List.eq_nil_of_length_eq_zero h0
      have hae : (fun x => J (multiWord ab) x i) =ᵐ[volume.restrict (Metric.ball y₀ ρ')]
          (fun x => f x i) := by
        rw [hnil]; exact (hJO [] (Nat.zero_le k)).symm.mono fun x hx => congrFun hx i
      exact (pieceNormSq_memLp_zero hδ Metric.isOpen_ball measure_ball_lt_top hO_sub hO_split
        (hcont.mono hO_sub) hper hW.1 hW_shift i).ae_eq hae.symm
    · exact pieceNormSq_memLp_pos hδ Metric.isOpen_ball hO_sub hO_split hper hJ hW.1 hW_shift
        i (Nat.pos_of_ne_zero h0) hlen
  exact hcd.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hρ'_pos))

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Pointwise
end

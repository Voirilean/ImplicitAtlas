import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits.Weak
import ImplicitAtlas.Specs.Full.GW.AtlasFamily

/-!
Classical jets of smooth coordinate fields: they are weak jets, weak jets are unique almost
everywhere, and the weighted norms of `CompactSq` and `HasPieceNormSq` are classical integrals.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits

open MeasureTheory Filter Metric Set
open scoped Topology ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion

variable {ι : Type*} [Fintype ι]

/-- Componentwise classical derivative along a word. -/
def jw (f : PlaneCoord → ι → ℝ) (w : List (Fin 2)) : PlaneCoord → ι → ℝ :=
  fun x i => wd w (fun y => f y i) x

/-- Componentwise smoothness on a set. -/
def SmoothOn (U : Set PlaneCoord) (f : PlaneCoord → ι → ℝ) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (fun y => f y i) U

theorem one_le_smooth : (1 : WithTop ℕ∞) ≤ ∞ := by
  exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)

theorem chartWeakCovWord_jw {U : Set PlaneCoord} (hU : IsOpen U) {f : PlaneCoord → ι → ℝ}
    (hf : SmoothOn U f) : ∀ w, chartWeakCovWord U 0 w f (jw f w)
  | [] => Filter.EventuallyEq.rfl
  | d :: w => by
    refine ⟨jw f w, chartWeakCovWord_jw hU hf w, jw f (d :: w), fun i => ?_,
      Eventually.of_forall fun x => ?_⟩
    · exact chartWeakDeriv_of_contDiffOn hU ((wd_contDiffOn hU (hf i) w).of_le one_le_smooth) d
    · simp [Matrix.zero_mulVec]

theorem hasCovJet_jw {U : Set PlaneCoord} (hU : IsOpen U) {f : PlaneCoord → ι → ℝ}
    (hf : SmoothOn U f) (k : ℕ) : HasCovJet U 0 k f (jw f) :=
  fun w _ => chartWeakCovWord_jw hU hf w

theorem integrable_mul_test {U : Set PlaneCoord} {g φ : PlaneCoord → ℝ}
    (hg : LocallyIntegrableOn g U volume) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ U) : Integrable (fun x => g x * φ x) volume := by
  have h1 : IntegrableOn g (tsupport φ) volume := hg.integrableOn_compact_subset hφs hφc
  have h2 : IntegrableOn (fun x => g x * φ x) (tsupport φ) volume :=
    h1.mul_continuousOn hφ.continuousOn hφc
  refine h2.integrable_of_forall_not_mem_eq_zero fun x hx => ?_
  rw [image_eq_zero_of_nmem_tsupport hx, mul_zero]

/-- Weak jets of a smooth field agree almost everywhere with its classical derivatives. -/
theorem ae_eq_jw {U : Set PlaneCoord} (hU : IsOpen U) {f : PlaneCoord → ι → ℝ}
    (hf : SmoothOn U f) : ∀ (w : List (Fin 2)) (g : PlaneCoord → ι → ℝ),
    chartWeakCovWord U 0 w f g → g =ᵐ[volume.restrict U] jw f w
  | [], _, h => h.symm
  | d :: w, g, ⟨h, h1, h', h2, h3⟩ => by
    have ih := ae_eq_jw hU hf w h h1
    have key : ∀ i, ∀ᵐ x ∂volume.restrict U, h' x i = jw f (d :: w) x i := by
      intro i
      obtain ⟨-, hl, htest⟩ := h2 i
      have hc : ContinuousOn (fun x => jw f (d :: w) x i) U :=
        (wd_contDiffOn hU (hf i) (d :: w)).continuousOn
      have hzero := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
        (f := fun x => h' x i - jw f (d :: w) x i)
        (hl.sub (hc.locallyIntegrableOn hU.measurableSet)) (fun φ hφ hφc hφs => by
          have hφt : IsChartTestFunction U φ :=
            ⟨fun m => hφ.of_le (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤)), hφc, hφs⟩
          have h0 : ∀ x ∉ U, φ x = 0 :=
            fun x hx => image_eq_zero_of_nmem_tsupport fun h => hx (hφs h)
          have e1 : (∫ x in U, h x i * fderiv ℝ φ x (planeDir d)) =
              ∫ x in U, jw f w x i * fderiv ℝ φ x (planeDir d) :=
            integral_congr_ae (by filter_upwards [ih] with x hx; rw [hx])
          have e2 := htest φ hφt
          have e3 : (∫ x in U, jw f w x i * fderiv ℝ φ x (planeDir d)) =
              -∫ x in U, jw f (d :: w) x i * φ x :=
            (chartWeakDeriv_of_contDiffOn hU
              ((wd_contDiffOn hU (hf i) w).of_le one_le_smooth) d).2.2 φ hφt
          have e4 : (∫ x in U, h' x i * φ x) = ∫ x in U, jw f (d :: w) x i * φ x :=
            neg_injective (e2.symm.trans (e1.trans e3))
          have i1 : IntegrableOn (fun x => h' x i * φ x) U volume :=
            (integrable_mul_test hl hφ.continuous hφc hφs).integrableOn
          have i2 : IntegrableOn (fun x => jw f (d :: w) x i * φ x) U volume :=
            (integrable_mul_test (hc.locallyIntegrableOn hU.measurableSet)
              hφ.continuous hφc hφs).integrableOn
          rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
            (fun x hx => by simp [h0 x hx])]
          have e5 : (∫ x in U, φ x • (h' x i - jw f (d :: w) x i)) =
              ∫ x in U, (h' x i * φ x - jw f (d :: w) x i * φ x) :=
            integral_congr_ae (Eventually.of_forall fun x => by
              simp only [smul_eq_mul]; ring)
          rw [e5, integral_sub i1 i2, e4, sub_self])
      rw [ae_restrict_iff' hU.measurableSet]
      filter_upwards [hzero] with x hx hxU
      exact sub_eq_zero.1 (hx hxU)
    filter_upwards [h3, eventually_all.2 key] with x hx hk
    funext i
    rw [hx]
    simp [hk i, Matrix.zero_mulVec]

/-- Sum of the squared frame norms of all derivatives up to order `k`. -/
def energy (k : ℕ) (f : PlaneCoord → ι → ℝ) (y : PlaneCoord) : ℝ :=
  ∑ w : Word k, frameNormSq (jw f w.1 y)

theorem frameNormSq_nonneg' (v : ι → ℝ) : 0 ≤ frameNormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_nonneg (k : ℕ) (f : PlaneCoord → ι → ℝ) (y : PlaneCoord) : 0 ≤ energy k f y :=
  Finset.sum_nonneg fun _ _ => frameNormSq_nonneg' _

theorem wd_sub_const (g : PlaneCoord → ℝ) (c : ℝ) : ∀ w : List (Fin 2), w ≠ [] →
    wd w (fun x => g x - c) = wd w g
  | [], h => absurd rfl h
  | [d], _ => by
    funext x
    show fderiv ℝ (fun x => g x - c) x (planeDir d) = fderiv ℝ g x (planeDir d)
    rw [fderiv_sub_const]
  | d :: d' :: w, _ => by
    funext x
    show fderiv ℝ (wd (d' :: w) (fun x => g x - c)) x (planeDir d) =
      fderiv ℝ (wd (d' :: w) g) x (planeDir d)
    rw [wd_sub_const g c (d' :: w) (List.cons_ne_nil _ _)]

theorem jw_sub_const (f : PlaneCoord → ι → ℝ) (c : ι → ℝ) {w : List (Fin 2)} (hw : w ≠ []) :
    jw (fun x => f x - c) w = jw f w := by
  funext x i
  exact congrFun (wd_sub_const (fun y => f y i) (c i) w hw) x

theorem sum_pieceJets_sq (k : ℕ) (c : ι → ℝ) (f : PlaneCoord → ι → ℝ)
    (G : List (Fin 2) → PlaneCoord → ι → ℝ) (y : PlaneCoord)
    (hG : ∀ w : List (Fin 2), w.length ≤ k → G w y = jw f w y) :
    ∑ j ∈ Finset.range (k + 1), (pieceJets c f G y j) ^ 2 = energy k (fun x => f x - c) y := by
  rw [energy, ← sum_words k (fun w => frameNormSq (jw (fun x => f x - c) w y))]
  refine Finset.sum_congr rfl fun j hj => ?_
  cases j with
  | zero =>
    simp only [pieceJets]
    rw [Real.sq_sqrt (frameNormSq_nonneg' _), Fintype.sum_unique, List.ofFn_zero]
    rfl
  | succ j =>
    simp only [pieceJets, covTensorNormSq]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => frameNormSq_nonneg' _)]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hv : (List.ofFn v) ≠ [] := by simp
    have hl : (List.ofFn v).length ≤ k := by
      rw [List.length_ofFn]
      exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [hG _ hl, jw_sub_const f c hv]

theorem SmoothOn.sub_const {U : Set PlaneCoord} {f : PlaneCoord → ι → ℝ} (hf : SmoothOn U f)
    (c : ι → ℝ) : SmoothOn U (fun x => f x - c) :=
  fun i => (hf i).sub contDiffOn_const

theorem SmoothOn.continuousOn {U : Set PlaneCoord} {f : PlaneCoord → ι → ℝ} (hf : SmoothOn U f) :
    ContinuousOn f U :=
  continuousOn_pi.2 fun i => (hf i).continuousOn

theorem continuousOn_energy {U : Set PlaneCoord} (hU : IsOpen U) {f : PlaneCoord → ι → ℝ}
    (hf : SmoothOn U f) (k : ℕ) : ContinuousOn (energy k f) U := by
  refine continuousOn_finset_sum _ fun w _ => continuousOn_finset_sum _ fun i _ => ?_
  exact ((wd_contDiffOn hU (hf i) w.1).continuousOn).pow 2

/-! ### Measure zero boundary lines -/

theorem volume_line (a : ℝ) : volume {x : PlaneCoord | x 1 = a} = 0 := by
  let L : PlaneCoord →ₗ[ℝ] ℝ := (EuclideanSpace.proj (1 : Fin 2)).toLinearMap
  have h0 : volume (LinearMap.ker L : Set PlaneCoord) = 0 := by
    refine Measure.addHaar_submodule volume _ fun h => ?_
    have h1 : planeDir 1 ∈ LinearMap.ker L := h ▸ Submodule.mem_top
    have h2 : (planeDir 1 : PlaneCoord) 1 = 0 := h1
    simp [planeDir] at h2
  have hset : {x : PlaneCoord | x 1 = a} =
      (fun x => x + (-a) • planeDir 1) ⁻¹' (LinearMap.ker L : Set PlaneCoord) := by
    ext x
    have e : L (x + (-a) • planeDir 1) = x 1 + (-a) * (planeDir 1 : PlaneCoord) 1 := by
      rw [map_add, LinearMap.map_smul]; rfl
    show x 1 = a ↔ L (x + (-a) • planeDir 1) = 0
    rw [e]
    simp [planeDir, add_neg_eq_zero]
  rw [hset, measure_preimage_add_right, h0]

theorem restrict_period_eq (r : CylinderRegion) :
    volume.restrict r.period = volume.restrict (r.period ∩ r.strip) := by
  refine Measure.restrict_congr_set
    (Filter.EventuallyLE.antisymm ?_ inter_subset_left.eventuallyLE)
  rw [ae_le_set, diff_self_inter]
  cases r with
  | positive a =>
    refine measure_mono_null (t := {x : PlaneCoord | x 1 = a}) (fun x hx => ?_) (volume_line a)
    have h : a ≤ x 1 := hx.1.2.2
    have h' : ¬ a < x 1 := hx.2
    exact le_antisymm (not_lt.1 h') h
  | negative b =>
    refine measure_mono_null (t := {x : PlaneCoord | x 1 = b}) (fun x hx => ?_) (volume_line b)
    have h : x 1 ≤ b := hx.1.2.2
    have h' : ¬ x 1 < b := hx.2
    exact le_antisymm h (not_lt.1 h')
  | finite a b =>
    refine measure_mono_null (t := {x : PlaneCoord | x 1 = a} ∪ {x | x 1 = b}) (fun x hx => ?_)
      (measure_union_null (volume_line a) (volume_line b))
    have h : a ≤ x 1 ∧ x 1 ≤ b := hx.1.2.2
    have h' : ¬ (a < x 1 ∧ x 1 < b) := hx.2
    rcases lt_or_eq_of_le h.1 with h1 | h1
    · exact Or.inr (le_antisymm h.2 (not_lt.1 fun h2 => h' ⟨h1, h2⟩))
    · exact Or.inl h1.symm

theorem ae_period_of_ae_strip {r : CylinderRegion} {P : PlaneCoord → Prop}
    (h : ∀ᵐ x ∂volume.restrict r.strip, P x) : ∀ᵐ x ∂volume.restrict r.period, P x := by
  rw [restrict_period_eq]
  exact ae_restrict_of_ae_restrict_of_subset inter_subset_right h

/-- The piece norm of a smooth field is the classical weighted integral. -/
theorem hasPieceNormSq_iff {r : CylinderRegion} {k : ℕ} {δ : ℝ} {c : ι → ℝ}
    {f : PlaneCoord → ι → ℝ} (hf : SmoothOn r.strip f) {v : ℝ} :
    HasPieceNormSq r 0 k δ c f v ↔
      IntegrableOn (fun y => energy k (fun x => f x - c) y * Real.exp (2 * δ * r.distance y))
        r.period volume ∧
      v = frameNormSq c +
        ∫ y in r.period, energy k (fun x => f x - c) y * Real.exp (2 * δ * r.distance y) := by
  have key : ∀ G, HasCovJet r.strip 0 k f G →
      (fun y => (∑ j ∈ Finset.range (k + 1), (pieceJets c f G y j) ^ 2) *
          Real.exp (2 * δ * r.distance y))
        =ᵐ[volume.restrict r.period]
      fun y => energy k (fun x => f x - c) y * Real.exp (2 * δ * r.distance y) := by
    intro G hG
    have h1 : ∀ᵐ y ∂volume.restrict r.strip, ∀ w : Word k, G w.1 y = jw f w.1 y :=
      eventually_all.2 fun w => ae_eq_jw r.isOpen_strip hf w.1 (G w.1) (hG w.1 w.2)
    filter_upwards [ae_period_of_ae_strip h1] with y hy
    rw [sum_pieceJets_sq k c f G y (fun w hw => hy ⟨w, hw⟩)]
  constructor
  · rintro ⟨G, hG, hfin, hv⟩
    unfold weightedFinite at hfin
    unfold weightedIntegral at hv
    exact ⟨hfin.congr (key G hG), hv.trans (by rw [integral_congr_ae (key G hG)])⟩
  · rintro ⟨hint, hv⟩
    have hG := hasCovJet_jw r.isOpen_strip hf k
    refine ⟨jw f, hG, ?_, ?_⟩
    · exact Integrable.congr hint (key _ hG).symm
    · rw [hv]
      unfold weightedIntegral
      rw [integral_congr_ae (key _ hG)]

theorem integrableOn_energy_disk {κ : Type*} [Fintype κ] {f : PlaneCoord → κ → ℝ}
    (hf : SmoothOn (disk 2) f) (k : ℕ) : IntegrableOn (energy k f) (disk 1) volume := by
  have h : closedBall (0 : PlaneCoord) 1 ⊆ disk 2 := closedBall_subset_ball (by norm_num)
  exact (((continuousOn_energy (U := disk 2) isOpen_ball hf k).mono h).integrableOn_compact
    (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

/-- The compact part norm of a smooth field is the classical integral over the unit disk. -/
theorem compactSq_iff {κ : Type} [Fintype κ] {k : ℕ} {f : PlaneCoord → κ → ℝ} {v : ℝ}
    (hf : SmoothOn (disk 2) f) :
    CompactSq k f v ↔ v = ∫ y in disk 1, energy k f y := by
  have hopen : IsOpen (disk 2) := isOpen_ball
  have key : ∀ G, HasCovJet (disk 2) 0 k f G →
      (fun y => (∑ j ∈ Finset.range (k + 1), (pieceJets 0 f G y j) ^ 2) *
          Real.exp (2 * (0 : ℝ) * (fun _ : PlaneCoord => (0 : ℝ)) y))
        =ᵐ[volume.restrict (disk 1)] energy k f := by
    intro G hG
    have h1 : ∀ᵐ y ∂volume.restrict (disk 2), ∀ w : Word k, G w.1 y = jw f w.1 y :=
      eventually_all.2 fun w => ae_eq_jw hopen hf w.1 (G w.1) (hG w.1 w.2)
    have h2 := ae_restrict_of_ae_restrict_of_subset
      (show disk 1 ⊆ disk 2 from ball_subset_ball (by norm_num)) h1
    filter_upwards [h2] with y hy
    rw [sum_pieceJets_sq k 0 f G y (fun w hw => hy ⟨w, hw⟩)]
    simp
  constructor
  · rintro ⟨-, G, hG, hfin, hv⟩
    unfold weightedIntegral at hv
    rw [hv, zero_add, integral_congr_ae (key G hG)]
  · intro hv
    have hG := hasCovJet_jw hopen hf k
    refine ⟨hf.continuousOn, jw f, hG, ?_, ?_⟩
    · exact Integrable.congr (integrableOn_energy_disk hf k) (key _ hG).symm
    · rw [hv, zero_add]
      unfold weightedIntegral
      rw [integral_congr_ae (key _ hG)]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits

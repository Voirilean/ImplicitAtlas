import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits.Assemble

/-!
The `SourceSq` value of a field is unique, it satisfies the parallelogram identity on fields with
vanishing thickening coefficient, and bounded sequences in the fibre spaces therefore have weakly
convergent subsequences.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits

open MeasureTheory Filter Metric Set
open scoped Topology ContDiff InnerProductSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical ImplicitAtlas.Full.GW.AtlasFamily

variable {κ : Type} [Fintype κ]

/-! ### Linear operations on weak jets -/

theorem word_smul {U : Set PlaneCoord} (hU : IsOpen U) (c : ℝ) : ∀ (w : List (Fin 2))
    {f g : PlaneCoord → κ → ℝ}, chartWeakCovWord U 0 w f g →
    chartWeakCovWord U 0 w (fun x i => c * f x i) (fun x i => c * g x i)
  | [], f, g, h => by
    have h0 : f =ᵐ[volume.restrict U] g := h
    show (fun x i => c * f x i) =ᵐ[volume.restrict U] fun x i => c * g x i
    filter_upwards [h0] with x hx
    rw [hx]
  | _ :: w, _, _, ⟨_, hw, hd⟩ =>
    ⟨_, word_smul hU c w hw, cov_iff.2 ((cov_iff.1 hd).smul hU c)⟩

theorem hasCovJet_sub {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} {f g : PlaneCoord → κ → ℝ}
    {F G : List (Fin 2) → PlaneCoord → κ → ℝ} (hF : HasCovJet U 0 k f F)
    (hG : HasCovJet U 0 k g G) :
    HasCovJet U 0 k (fun y i => f y i - g y i) (fun w y i => F w y i - G w y i) := by
  intro w hw
  have h := word_add hU w (hF w hw) (word_smul hU (-1) w (hG w hw))
  have e1 : (fun (x : PlaneCoord) (i : κ) => f x i + -1 * g x i) = fun x i => f x i - g x i := by
    funext x i; ring
  have e2 : (fun (x : PlaneCoord) (i : κ) => F w x i + -1 * G w x i)
      = fun x i => F w x i - G w x i := by
    funext x i; ring
  rwa [e1, e2] at h

theorem frameNormSq_parallelogram (a b : κ → ℝ) :
    frameNormSq (fun i => a i + b i) + frameNormSq (fun i => a i - b i)
      = 2 * frameNormSq a + 2 * frameNormSq b := by
  unfold frameNormSq
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem jE_parallelogram (k : ℕ) (F G : List (Fin 2) → PlaneCoord → κ → ℝ) (y : PlaneCoord) :
    jE k (fun w y i => F w y i + G w y i) y + jE k (fun w y i => F w y i - G w y i) y
      = 2 * jE k F y + 2 * jE k G y := by
  unfold jE
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ => frameNormSq_parallelogram _ _

theorem jE_unique {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} {f : PlaneCoord → κ → ℝ}
    {F G : List (Fin 2) → PlaneCoord → κ → ℝ} (hF : HasCovJet U 0 k f F)
    (hG : HasCovJet U 0 k f G) : jE k F =ᵐ[volume.restrict U] jE k G := by
  have key : ∀ᵐ y ∂volume.restrict U, ∀ w : Word k, F w.1 y = G w.1 y :=
    eventually_all.2 fun w => word_unique hU w.1 (hF w.1 w.2) (hG w.1 w.2)
  filter_upwards [key] with y hy
  exact Finset.sum_congr rfl fun w _ => by rw [hy w]

/-- A weighted jet energy of a sum and a difference. -/
theorem integral_jE_parallelogram {k : ℕ} {μ : Measure PlaneCoord}
    {F G : List (Fin 2) → PlaneCoord → κ → ℝ} {e : PlaneCoord → ℝ} (he : ∀ y, 0 ≤ e y)
    (hF : Integrable (fun y => jE k F y * e y) μ) (hG : Integrable (fun y => jE k G y * e y) μ)
    (hp : AEStronglyMeasurable (fun y => jE k (fun w y i => F w y i + G w y i) y * e y) μ)
    (hm : AEStronglyMeasurable (fun y => jE k (fun w y i => F w y i - G w y i) y * e y) μ) :
    Integrable (fun y => jE k (fun w y i => F w y i + G w y i) y * e y) μ ∧
    Integrable (fun y => jE k (fun w y i => F w y i - G w y i) y * e y) μ ∧
    (∫ y, jE k (fun w y i => F w y i + G w y i) y * e y ∂μ)
        + (∫ y, jE k (fun w y i => F w y i - G w y i) y * e y ∂μ)
      = 2 * (∫ y, jE k F y * e y ∂μ) + 2 * ∫ y, jE k G y * e y ∂μ := by
  have hsum : ∀ y, jE k (fun w y i => F w y i + G w y i) y * e y
      + jE k (fun w y i => F w y i - G w y i) y * e y
      = 2 * (jE k F y * e y) + 2 * (jE k G y * e y) := by
    intro y
    rw [← add_mul, jE_parallelogram]; ring
  have hbound : Integrable (fun y => 2 * (jE k F y * e y) + 2 * (jE k G y * e y)) μ :=
    (hF.const_mul 2).add (hG.const_mul 2)
  have h1 : Integrable (fun y => jE k (fun w y i => F w y i + G w y i) y * e y) μ := by
    refine hbound.mono' hp (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (jE_nonneg _ _ _) (he y)), ← hsum y]
    exact le_add_of_nonneg_right (mul_nonneg (jE_nonneg _ _ _) (he y))
  have h2 : Integrable (fun y => jE k (fun w y i => F w y i - G w y i) y * e y) μ := by
    refine hbound.mono' hm (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (jE_nonneg _ _ _) (he y)), ← hsum y]
    exact le_add_of_nonneg_left (mul_nonneg (jE_nonneg _ _ _) (he y))
  refine ⟨h1, h2, ?_⟩
  rw [← integral_add h1 h2, integral_congr_ae (Eventually.of_forall hsum),
    integral_add (hF.const_mul 2) (hG.const_mul 2), integral_mul_left, integral_mul_left]

/-! ### The compact parts -/

theorem pieceJets_zero_sum {k : ℕ} {f : PlaneCoord → κ → ℝ}
    {H : List (Fin 2) → PlaneCoord → κ → ℝ} (hH : HasCovJet (disk 2) 0 k f H) :
    (fun y => (∑ j ∈ Finset.range (k + 1), (pieceJets 0 f H y j) ^ 2) *
        Real.exp (2 * (0 : ℝ) * (fun _ : PlaneCoord => (0 : ℝ)) y))
      =ᵐ[volume.restrict (disk 1)] jE k H := by
  have h0 : f =ᵐ[volume.restrict (disk 2)] H [] := hH [] (Nat.zero_le _)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (show disk 1 ⊆ disk 2 from ball_subset_ball (by norm_num)) h0] with y hy
  rw [sum_pieceJets_eq_jE k 0 f H H y (by rw [sub_zero]; exact hy.symm) (fun _ _ _ => rfl)]
  simp

theorem compactSq_elim {k : ℕ} {f : PlaneCoord → κ → ℝ} {v : ℝ} (h : CompactSq k f v) :
    ContinuousOn f (disk 2) ∧ ∃ H, HasCovJet (disk 2) 0 k f H ∧
      IntegrableOn (jE k H) (disk 1) volume ∧ v = ∫ y in disk 1, jE k H y := by
  obtain ⟨hc, J, hJ, hfin, hv⟩ := h
  have key := pieceJets_zero_sum hJ
  unfold weightedFinite at hfin
  unfold weightedIntegral at hv
  refine ⟨hc, J, hJ, hfin.congr key, ?_⟩
  rw [hv, zero_add, integral_congr_ae key]

theorem compactSq_intro {k : ℕ} {f : PlaneCoord → κ → ℝ} {H : List (Fin 2) → PlaneCoord → κ → ℝ}
    (hc : ContinuousOn f (disk 2)) (hH : HasCovJet (disk 2) 0 k f H)
    (hint : IntegrableOn (jE k H) (disk 1) volume) :
    CompactSq k f (∫ y in disk 1, jE k H y) := by
  have key := pieceJets_zero_sum hH
  refine ⟨hc, H, hH, Integrable.congr hint key.symm, ?_⟩
  rw [zero_add]
  unfold weightedIntegral
  rw [integral_congr_ae key]

theorem compactSq_unique {k : ℕ} {f : PlaneCoord → κ → ℝ} {v v' : ℝ} (h : CompactSq k f v)
    (h' : CompactSq k f v') : v = v' := by
  obtain ⟨-, H, hH, -, hv⟩ := compactSq_elim h
  obtain ⟨-, H', hH', -, hv'⟩ := compactSq_elim h'
  rw [hv, hv']
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
    (show disk 1 ⊆ disk 2 from ball_subset_ball (by norm_num))
    (jE_unique (show IsOpen (disk 2) from isOpen_ball) hH hH'))

theorem jE_aesm_disk {k : ℕ} {f : PlaneCoord → κ → ℝ} {H : List (Fin 2) → PlaneCoord → κ → ℝ}
    (hc : ContinuousOn f (disk 2)) (hH : HasCovJet (disk 2) 0 k f H) :
    AEStronglyMeasurable (jE k H) (volume.restrict (disk 1)) := by
  have hf : ∀ i, AEStronglyMeasurable (fun y => f y i) (volume.restrict (disk 2)) := fun i =>
    ((continuous_apply i).comp_continuousOn hc).aestronglyMeasurable
      (show IsOpen (disk 2) from isOpen_ball).measurableSet
  exact (jE_aesm hf hH).mono_measure
    (Measure.restrict_mono (show disk 1 ⊆ disk 2 from ball_subset_ball (by norm_num)) le_rfl)

theorem compactSq_parallelogram {k : ℕ} {f g : PlaneCoord → κ → ℝ} {a b : ℝ}
    (hf : CompactSq k f a) (hg : CompactSq k g b) :
    ∃ s t, CompactSq k (fun y i => f y i + g y i) s ∧
      CompactSq k (fun y i => f y i - g y i) t ∧ s + t = 2 * a + 2 * b := by
  obtain ⟨hfc, F, hF, hFi, ha⟩ := compactSq_elim hf
  obtain ⟨hgc, G, hG, hGi, hb⟩ := compactSq_elim hg
  have hopen : IsOpen (disk 2) := isOpen_ball
  have hpc : ContinuousOn (fun y i => f y i + g y i) (disk 2) := hfc.add hgc
  have hmc : ContinuousOn (fun y i => f y i - g y i) (disk 2) := hfc.sub hgc
  have hP := hasCovJet_add hopen hF hG
  have hM := hasCovJet_sub hopen hF hG
  have key := integral_jE_parallelogram (k := k) (μ := volume.restrict (disk 1)) (F := F) (G := G)
    (e := fun _ => (1 : ℝ)) (fun _ => zero_le_one) (by simpa only [mul_one] using hFi)
    (by simpa only [mul_one] using hGi)
    (by simpa only [mul_one] using jE_aesm_disk hpc hP)
    (by simpa only [mul_one] using jE_aesm_disk hmc hM)
  simp only [mul_one] at key
  obtain ⟨h1, h2, h3⟩ := key
  refine ⟨_, _, compactSq_intro hpc hP h1, compactSq_intro hmc hM h2, ?_⟩
  rw [ha, hb]
  exact h3

/-! ### One cylindrical piece -/

theorem isConstant_unique {S : ℝ} {kind : PieceKind} (hk : kind = .bubbleEnd ∨ kind = .bubbleNeck S)
    {f : PlaneCoord → κ → ℝ} {c c' : κ → ℝ} (h : kind.IsConstant f c)
    (h' : kind.IsConstant f c') : c = c' := by
  rcases hk with rfl | rfl
  · change (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y : PlaneCoord, 0 < y 1 → R ≤ y 1 →
      ‖f y - c‖ < ε) at h
    change (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y : PlaneCoord, 0 < y 1 → R ≤ y 1 →
      ‖f y - c'‖ < ε) at h'
    by_contra hne
    have hd : 0 < ‖c - c'‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    obtain ⟨R, hR⟩ := h (‖c - c'‖ / 2) (by positivity)
    obtain ⟨R', hR'⟩ := h' (‖c - c'‖ / 2) (by positivity)
    set y : PlaneCoord := !₂[0, max (max R R') 1] with hy
    have hy1 : y 1 = max (max R R') 1 := by simp [hy]
    have h0 : 0 < y 1 := by rw [hy1]; exact lt_max_of_lt_right one_pos
    have a1 := hR y h0 (by rw [hy1]; exact le_trans (le_max_left _ _) (le_max_left _ _))
    have a2 := hR' y h0 (by rw [hy1]; exact le_trans (le_max_right _ _) (le_max_left _ _))
    have h3 : ‖c - c'‖ ≤ ‖f y - c‖ + ‖f y - c'‖ := by
      have e : c - c' = (f y - c') - (f y - c) := by abel
      rw [e, add_comm]; exact norm_sub_le _ _
    linarith
  · exact h.2.2.trans h'.2.2.symm

theorem isConstant_add {S : ℝ} {kind : PieceKind} (hk : kind = .bubbleEnd ∨ kind = .bubbleNeck S)
    {f g : PlaneCoord → κ → ℝ} {c d : κ → ℝ} (h : kind.IsConstant f c)
    (h' : kind.IsConstant g d) :
    kind.IsConstant (fun y i => f y i + g y i) (fun i => c i + d i) ∧
      kind.IsConstant (fun y i => f y i - g y i) (fun i => c i - d i) := by
  rcases hk with rfl | rfl
  · change (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y : PlaneCoord, 0 < y 1 → R ≤ y 1 →
      ‖f y - c‖ < ε) at h
    change (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y : PlaneCoord, 0 < y 1 → R ≤ y 1 →
      ‖g y - d‖ < ε) at h'
    constructor
    · change ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y : PlaneCoord, 0 < y 1 → R ≤ y 1 →
        ‖(f y + g y) - (c + d)‖ < ε
      intro ε hε
      obtain ⟨R, hR⟩ := h (ε / 2) (by positivity)
      obtain ⟨R', hR'⟩ := h' (ε / 2) (by positivity)
      refine ⟨max R R', fun y h0 h1 => ?_⟩
      have a1 := hR y h0 (le_trans (le_max_left _ _) h1)
      have a2 := hR' y h0 (le_trans (le_max_right _ _) h1)
      have e : (f y + g y) - (c + d) = (f y - c) + (g y - d) := by abel
      rw [e]
      exact (norm_add_le _ _).trans_lt (by linarith)
    · change ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ y : PlaneCoord, 0 < y 1 → R ≤ y 1 →
        ‖(f y - g y) - (c - d)‖ < ε
      intro ε hε
      obtain ⟨R, hR⟩ := h (ε / 2) (by positivity)
      obtain ⟨R', hR'⟩ := h' (ε / 2) (by positivity)
      refine ⟨max R R', fun y h0 h1 => ?_⟩
      have a1 := hR y h0 (le_trans (le_max_left _ _) h1)
      have a2 := hR' y h0 (le_trans (le_max_right _ _) h1)
      have e : (f y - g y) - (c - d) = (f y - c) - (g y - d) := by abel
      rw [e]
      exact (norm_sub_le _ _).trans_lt (by linarith)
  · obtain ⟨hS, hfi, hc⟩ := h
    obtain ⟨-, hgi, hd⟩ := h'
    constructor
    · refine ⟨hS, hfi.add hgi, ?_⟩
      show c + d = ∫ t in Set.Ioc (0 : ℝ) 1, (f !₂[t, 3 * S] + g !₂[t, 3 * S])
      rw [integral_add hfi hgi, ← hc, ← hd]
    · refine ⟨hS, hfi.sub hgi, ?_⟩
      show c - d = ∫ t in Set.Ioc (0 : ℝ) 1, (f !₂[t, 3 * S] - g !₂[t, 3 * S])
      rw [integral_sub hfi hgi, ← hc, ← hd]

/-- The data of one source piece of `CylSq`. -/
def PieceSq (kind : PieceKind) (k : ℕ) (δ : ℝ) (U : Set PlaneCoord) (f : PlaneCoord → κ → ℝ)
    (c : κ → ℝ) (s : ℝ) : Prop :=
  ContinuousOn f U ∧ IsPeriodicIn kind.region f ∧ kind.IsConstant f c ∧
    HasPieceNormSq kind.region 0 k δ c f s

theorem pieceSq_unique {kind : PieceKind} {k : ℕ} {δ : ℝ} {U : Set PlaneCoord}
    {f : PlaneCoord → κ → ℝ} {c : κ → ℝ} {s s' : ℝ} (h : PieceSq kind k δ U f c s)
    (h' : PieceSq kind k δ U f c s') : s = s' := by
  obtain ⟨H, hH, -, hs⟩ := piece_elim h.2.2.2
  obtain ⟨H', hH', -, hs'⟩ := piece_elim h'.2.2.2
  rw [hs, hs']
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_period_of_ae_strip (jE_unique kind.region.isOpen_strip hH hH')] with y hy
  rw [hy]

theorem jE_aesm_period {r : CylinderRegion} {k : ℕ} {δ : ℝ} {U : Set PlaneCoord}
    (hU : r.strip ⊆ U) {f : PlaneCoord → κ → ℝ} (hc : ContinuousOn f U) (c : κ → ℝ)
    {H : List (Fin 2) → PlaneCoord → κ → ℝ} (hH : HasCovJet r.strip 0 k (fun y => f y - c) H) :
    AEStronglyMeasurable (fun y => jE k H y * Real.exp (2 * δ * r.distance y))
      (volume.restrict r.period) := by
  have hf : ∀ i, AEStronglyMeasurable (fun y => (f y - c) i) (volume.restrict r.strip) := by
    intro i
    have h1 : ContinuousOn (fun y => (f y - c) i) U :=
      (continuous_apply i).comp_continuousOn (hc.sub continuousOn_const)
    exact (h1.mono hU).aestronglyMeasurable r.isOpen_strip.measurableSet
  have h2 : AEStronglyMeasurable (jE k H) (volume.restrict r.period) := by
    rw [restrict_period_eq]
    exact (jE_aesm hf hH).mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
  have h3 : Continuous fun y : PlaneCoord => r.distance y := by
    have h1c : Continuous fun z : PlaneCoord => z 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    cases r with
    | positive a => exact h1c.sub continuous_const
    | negative b => exact continuous_const.sub h1c
    | finite a b => exact (h1c.sub continuous_const).min (continuous_const.sub h1c)
  exact h2.mul (Real.continuous_exp.comp (continuous_const.mul h3)).aestronglyMeasurable

theorem pieceSq_parallelogram {S : ℝ} {kind : PieceKind}
    (hk : kind = .bubbleEnd ∨ kind = .bubbleNeck S) {k : ℕ} {δ : ℝ} {U : Set PlaneCoord}
    (hU : kind.region.strip ⊆ U) {f g : PlaneCoord → κ → ℝ} {c d : κ → ℝ} {a b : ℝ}
    (hf : PieceSq kind k δ U f c a) (hg : PieceSq kind k δ U g d b) :
    ∃ s t, PieceSq kind k δ U (fun y i => f y i + g y i) (fun i => c i + d i) s ∧
      PieceSq kind k δ U (fun y i => f y i - g y i) (fun i => c i - d i) t ∧
      s + t = 2 * a + 2 * b := by
  obtain ⟨hfc, hfp, hfk, hfn⟩ := hf
  obtain ⟨hgc, hgp, hgk, hgn⟩ := hg
  obtain ⟨F, hF, hFi, ha⟩ := piece_elim hfn
  obtain ⟨G, hG, hGi, hb⟩ := piece_elim hgn
  have hopen := kind.region.isOpen_strip
  have hpc : ContinuousOn (fun y i => f y i + g y i) U := hfc.add hgc
  have hmc : ContinuousOn (fun y i => f y i - g y i) U := hfc.sub hgc
  have hP : HasCovJet kind.region.strip 0 k
      (fun y => (fun i => f y i + g y i) - fun i => c i + d i)
      (fun w y i => F w y i + G w y i) := by
    have h := hasCovJet_add hopen hF hG
    have e : (fun (y : PlaneCoord) (i : κ) => (f y - c) i + (g y - d) i)
        = fun y => (fun i => f y i + g y i) - fun i => c i + d i := by
      funext y i; simp only [Pi.sub_apply]; ring
    rwa [e] at h
  have hM : HasCovJet kind.region.strip 0 k
      (fun y => (fun i => f y i - g y i) - fun i => c i - d i)
      (fun w y i => F w y i - G w y i) := by
    have h := hasCovJet_sub hopen hF hG
    have e : (fun (y : PlaneCoord) (i : κ) => (f y - c) i - (g y - d) i)
        = fun y => (fun i => f y i - g y i) - fun i => c i - d i := by
      funext y i; simp only [Pi.sub_apply]; ring
    rwa [e] at h
  obtain ⟨h1, h2, h3⟩ := integral_jE_parallelogram (k := k)
    (μ := volume.restrict kind.region.period) (F := F) (G := G)
    (e := fun y => Real.exp (2 * δ * kind.region.distance y)) (fun _ => (Real.exp_pos _).le)
    hFi hGi (jE_aesm_period hU hpc _ hP) (jE_aesm_period hU hmc _ hM)
  have hper : IsPeriodicIn kind.region (fun y i => f y i + g y i) ∧
      IsPeriodicIn kind.region (fun y i => f y i - g y i) := by
    constructor
    · change ∀ᵐ y ∂volume.restrict kind.region.strip, _
      filter_upwards [(show ∀ᵐ y ∂volume.restrict kind.region.strip,
        f (y + planeDir 0) = f y from hfp), (show ∀ᵐ y ∂volume.restrict kind.region.strip,
        g (y + planeDir 0) = g y from hgp)] with y e1 e2
      rw [e1, e2]
    · change ∀ᵐ y ∂volume.restrict kind.region.strip, _
      filter_upwards [(show ∀ᵐ y ∂volume.restrict kind.region.strip,
        f (y + planeDir 0) = f y from hfp), (show ∀ᵐ y ∂volume.restrict kind.region.strip,
        g (y + planeDir 0) = g y from hgp)] with y e1 e2
      rw [e1, e2]
  obtain ⟨hc1, hc2⟩ := isConstant_add hk hfk hgk
  refine ⟨_, _, ⟨hpc, hper.1, hc1, piece_intro hP h1⟩, ⟨hmc, hper.2, hc2, piece_intro hM h2⟩, ?_⟩
  have h4 : frameNormSq (fun i => c i + d i) + frameNormSq (fun i => c i - d i)
      = 2 * frameNormSq c + 2 * frameNormSq d := frameNormSq_parallelogram _ _
  rw [ha, hb]
  linear_combination h4 + h3

/-! ### `CylSq` -/

theorem cylSq_zero_iff {k : ℕ} {δ : ℝ} {f : Bool → PlaneCoord → κ → ℝ} {v : κ → ℝ} {r : ℝ} :
    CylSq true k δ 0 f v r ↔ ∃ x y,
      PieceSq .bubbleEnd k δ {y | valid 0 (y 1)} (f true) v x ∧
      PieceSq .bubbleEnd k δ {y | valid 0 (y 1)} (f false) v y ∧ r = x + y := by
  simp only [CylSq, if_pos rfl, ↓reduceIte, PieceSq]

theorem cylSq_neck_iff {k : ℕ} {δ : ℝ} {a : ℂ} (ha : a ≠ 0) {f : Bool → PlaneCoord → κ → ℝ}
    {v : κ → ℝ} {r : ℝ} :
    CylSq true k δ a f v r ↔
      ∃ c, PieceSq (.bubbleNeck (length a)) k δ {y | valid a (y 1)} (f true) c r := by
  simp only [CylSq, if_neg ha, ↓reduceIte, PieceSq]

theorem strip_end_subset : (PieceKind.bubbleEnd).region.strip ⊆ {y : PlaneCoord | valid 0 (y 1)} :=
  fun _ hy => ⟨le_of_lt hy, Or.inl rfl⟩

theorem strip_neck_subset (a : ℂ) :
    (PieceKind.bubbleNeck (length a)).region.strip ⊆ {y : PlaneCoord | valid a (y 1)} :=
  fun _ hy => ⟨le_of_lt hy.1, Or.inr (le_of_lt hy.2)⟩

theorem cylSq_unique {k : ℕ} {δ : ℝ} {a : ℂ} {f : Bool → PlaneCoord → κ → ℝ} {v : κ → ℝ}
    {r r' : ℝ} (h : CylSq true k δ a f v r) (h' : CylSq true k δ a f v r') : r = r' := by
  by_cases ha : a = 0
  · subst ha
    obtain ⟨x, y, hx, hy, rfl⟩ := cylSq_zero_iff.1 h
    obtain ⟨x', y', hx', hy', rfl⟩ := cylSq_zero_iff.1 h'
    rw [pieceSq_unique hx hx', pieceSq_unique hy hy']
  · obtain ⟨c, hc⟩ := (cylSq_neck_iff ha).1 h
    obtain ⟨c', hc'⟩ := (cylSq_neck_iff ha).1 h'
    have e : c = c' := isConstant_unique (S := length a) (Or.inr rfl) hc.2.2.1 hc'.2.2.1
    subst e
    exact pieceSq_unique hc hc'

theorem cylSq_parallelogram {k : ℕ} {δ : ℝ} {a : ℂ} {f g : Bool → PlaneCoord → κ → ℝ}
    {v u : κ → ℝ} {r q : ℝ} (hf : CylSq true k δ a f v r) (hg : CylSq true k δ a g u q) :
    ∃ s t, CylSq true k δ a (fun b y i => f b y i + g b y i) (fun i => v i + u i) s ∧
      CylSq true k δ a (fun b y i => f b y i - g b y i) (fun i => v i - u i) t ∧
      s + t = 2 * r + 2 * q := by
  by_cases ha : a = 0
  · subst ha
    obtain ⟨x, y, hx, hy, rfl⟩ := cylSq_zero_iff.1 hf
    obtain ⟨x', y', hx', hy', rfl⟩ := cylSq_zero_iff.1 hg
    obtain ⟨s1, t1, p1, m1, e1⟩ := pieceSq_parallelogram (S := 0) (Or.inl rfl) strip_end_subset
      hx hx'
    obtain ⟨s2, t2, p2, m2, e2⟩ := pieceSq_parallelogram (S := 0) (Or.inl rfl) strip_end_subset
      hy hy'
    refine ⟨s1 + s2, t1 + t2, cylSq_zero_iff.2 ⟨s1, s2, p1, p2, rfl⟩,
      cylSq_zero_iff.2 ⟨t1, t2, m1, m2, rfl⟩, by linarith⟩
  · obtain ⟨c, hc⟩ := (cylSq_neck_iff ha).1 hf
    obtain ⟨d, hd⟩ := (cylSq_neck_iff ha).1 hg
    obtain ⟨s, t, p, m, e⟩ := pieceSq_parallelogram (S := length a) (Or.inr rfl)
      (strip_neck_subset a) hc hd
    exact ⟨s, t, (cylSq_neck_iff ha).2 ⟨_, p⟩, (cylSq_neck_iff ha).2 ⟨_, m⟩, e⟩

/-! ### `SourceSq` -/

variable {I : Context} {g : G I}

theorem sourceSq_unique {p : g.D.P} {v : g.Field p} {e : g.D.S.E} {r r' : ℝ}
    (h : g.SourceSq p v e r) (h' : g.SourceSq p v e r') : r = r' := by
  obtain ⟨-, a, b, ha, hb, rfl⟩ := h
  obtain ⟨-, a', b', ha', hb', rfl⟩ := h'
  have e1 : a = a' := funext fun i => compactSq_unique (ha i) (ha' i)
  have e2 : b = b' := funext fun j => cylSq_unique (hb j) (hb' j)
  rw [e1, e2]

theorem sourceSq_parallelogram {p : g.D.P} {v u : g.Field p} {r q : ℝ}
    (hv : g.SourceSq p v 0 r) (hu : g.SourceSq p u 0 q) :
    ∃ s t, g.SourceSq p (v + u) 0 s ∧ g.SourceSq p (v - u) 0 t ∧ s + t = 2 * r + 2 * q := by
  obtain ⟨htv, a, b, ha, hb, rfl⟩ := hv
  obtain ⟨htu, a', b', ha', hb', rfl⟩ := hu
  have hcore : ∀ i, ∃ s t, CompactSq g.D.k (g.coreField p (v + u) i) s ∧
      CompactSq g.D.k (g.coreField p (v - u) i) t ∧ s + t = 2 * a i + 2 * a' i := by
    intro i
    obtain ⟨s, t, hs, ht, e⟩ := compactSq_parallelogram (ha i) (ha' i)
    have e1 : g.coreField p (v + u) i
        = fun y l => g.coreField p v i y l + g.coreField p u i y l := by
      funext y l
      simp only [G.coreField, Pi.add_apply, map_add]
    have e2 : g.coreField p (v - u) i
        = fun y l => g.coreField p v i y l - g.coreField p u i y l := by
      funext y l
      simp only [G.coreField, Pi.sub_apply, map_sub]
    exact ⟨s, t, e1 ▸ hs, e2 ▸ ht, e⟩
  have hneck : ∀ j, ∃ s t,
      CylSq true g.D.k g.D.δ (p.1 j) (g.neckField p (v + u) j)
        (g.nodeFrame j ((v + u) (g.c.pair p j 0))) s ∧
      CylSq true g.D.k g.D.δ (p.1 j) (g.neckField p (v - u) j)
        (g.nodeFrame j ((v - u) (g.c.pair p j 0))) t ∧ s + t = 2 * b j + 2 * b' j := by
    intro j
    obtain ⟨s, t, hs, ht, e⟩ := cylSq_parallelogram (hb j) (hb' j)
    have e1 : g.neckField p (v + u) j
        = fun d y l => g.neckField p v j d y l + g.neckField p u j d y l := by
      funext d y l
      simp only [G.neckField, G.anchored, Pi.add_apply, map_add]
    have e2 : g.neckField p (v - u) j
        = fun d y l => g.neckField p v j d y l - g.neckField p u j d y l := by
      funext d y l
      simp only [G.neckField, G.anchored, Pi.sub_apply, map_sub]
    have e3 : g.nodeFrame j ((v + u) (g.c.pair p j 0))
        = fun l => g.nodeFrame j (v (g.c.pair p j 0)) l
          + g.nodeFrame j (u (g.c.pair p j 0)) l := by
      funext l
      simp only [Pi.add_apply, map_add]
    have e4 : g.nodeFrame j ((v - u) (g.c.pair p j 0))
        = fun l => g.nodeFrame j (v (g.c.pair p j 0)) l
          - g.nodeFrame j (u (g.c.pair p j 0)) l := by
      funext l
      simp only [Pi.sub_apply, map_sub]
    refine ⟨s, t, ?_, ?_, e⟩
    · rw [e1, e3]; exact hs
    · rw [e2, e4]; exact ht
  choose s t hs ht he using hcore
  choose s' t' hs' ht' he' using hneck
  refine ⟨‖(0 : g.D.S.E)‖ ^ 2 + (∑ i, s i) + ∑ j, s' j,
    ‖(0 : g.D.S.E)‖ ^ 2 + (∑ i, t i) + ∑ j, t' j,
    ⟨fun i => Submodule.add_mem _ (htv i) (htu i), s, s', hs, hs', rfl⟩,
    ⟨fun i => Submodule.sub_mem _ (htv i) (htu i), t, t', ht, ht', rfl⟩, ?_⟩
  have h1 : (∑ i, s i) + ∑ i, t i = 2 * (∑ i, a i) + 2 * ∑ i, a' i := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => he i
  have h2 : (∑ j, s' j) + ∑ j, t' j = 2 * (∑ j, b j) + 2 * ∑ j, b' j := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => he' j
  simp only [norm_zero]
  linear_combination h1 + h2

/-! ### Weak limits -/

/-- Bounded sequences converge weakly along a subsequence when the norm satisfies the
parallelogram identity on the kernel of a map to a finite dimensional space. -/
theorem exists_weak_dual_limit {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (c : X →L[ℝ] E)
    (hpar : ∀ x y : X, c x = 0 → c y = 0 →
      ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2)
    (F : ℕ → X) (M : ℝ) (hM : ∀ n, ‖F n‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ G : X, ‖G‖ ≤ M ∧
      ∀ l : X →L[ℝ] ℝ, Tendsto (fun n => l (F (φ n))) atTop (𝓝 (l G)) := by
  set R := LinearMap.range (c : X →ₗ[ℝ] E) with hR
  set cr : X →L[ℝ] R := c.codRestrict R (fun x => ⟨x, rfl⟩) with hcr
  have hsurj : LinearMap.range (cr : X →ₗ[ℝ] R) = ⊤ := by
    rw [LinearMap.range_eq_top]
    rintro ⟨e, x, rfl⟩
    exact ⟨x, rfl⟩
  obtain ⟨s0, hs0⟩ := (cr : X →ₗ[ℝ] R).exists_rightInverse_of_surjective hsurj
  set s : R →L[ℝ] X := LinearMap.toContinuousLinearMap s0 with hs
  have hcs : ∀ e : R, cr (s e) = e := fun e => by
    have := congrFun (congrArg DFunLike.coe hs0) e
    simpa [hs] using this
  have hbound : ∀ n, cr (F n) ∈ closedBall (0 : R) (‖cr‖ * M) := by
    intro n
    rw [mem_closedBall_zero_iff]
    exact (cr.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hM n) (norm_nonneg _))
  haveI : ProperSpace R := FiniteDimensional.proper ℝ R
  obtain ⟨e, -, φ1, hφ1, he⟩ :=
    (isCompact_closedBall (0 : R) (‖cr‖ * M)).tendsto_subseq hbound
  set V := LinearMap.ker (c : X →ₗ[ℝ] E) with hV
  have hmem : ∀ n, F n - s (cr (F n)) ∈ V := by
    intro n
    have h1 : cr (F n - s (cr (F n))) = 0 := by rw [map_sub, hcs, sub_self]
    have h2 := congrArg Subtype.val h1
    simpa [V, hcr] using h2
  set K : ℕ → V := fun n => ⟨F (φ1 n) - s (cr (F (φ1 n))), hmem _⟩ with hK
  have hKb : ∀ n, ‖K n‖ ≤ M + ‖s‖ * (‖cr‖ * M) := by
    intro n
    show ‖F (φ1 n) - s (cr (F (φ1 n)))‖ ≤ _
    refine (norm_sub_le _ _).trans (add_le_add (hM _) ?_)
    refine (s.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact mem_closedBall_zero_iff.1 (hbound _)
  have hVclosed : IsClosed (V : Set X) := ContinuousLinearMap.isClosed_ker c
  haveI : CompleteSpace V := hVclosed.completeSpace_coe
  have hparV : ∀ x y : V, ‖x + y‖ * ‖x + y‖ + ‖x - y‖ * ‖x - y‖
      = 2 * (‖x‖ * ‖x‖ + ‖y‖ * ‖y‖) := by
    intro x y
    have h := hpar x.1 y.1 (LinearMap.mem_ker.1 x.2) (LinearMap.mem_ker.1 y.2)
    simp only [sq] at h
    show ‖x.1 + y.1‖ * ‖x.1 + y.1‖ + ‖x.1 - y.1‖ * ‖x.1 - y.1‖
      = 2 * (‖x.1‖ * ‖x.1‖ + ‖y.1‖ * ‖y.1‖)
    linear_combination h
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofNorm ℝ hparV
  obtain ⟨φ2, hφ2, K0, hK0⟩ := exists_weak_limit (H := V) K _ hKb
  refine ⟨φ1 ∘ φ2, hφ1.comp hφ2, s e + K0.1, ?_⟩
  have hlim : ∀ l : X →L[ℝ] ℝ,
      Tendsto (fun n => l (F ((φ1 ∘ φ2) n))) atTop (𝓝 (l (s e + K0.1))) := by
    intro l
    have h1 : Tendsto (fun n => l (s (cr (F (φ1 (φ2 n)))))) atTop (𝓝 (l (s e))) :=
      ((l.continuous.comp s.continuous).tendsto e).comp (he.comp hφ2.tendsto_atTop)
    have h2 : Tendsto (fun n => l (K (φ2 n)).1) atTop (𝓝 (l K0.1)) := by
      set y : V := (InnerProductSpace.toDual ℝ V).symm (l.comp V.subtypeL) with hy
      have hy' : ∀ x : V, ⟪x, y⟫_ℝ = l x.1 := by
        intro x
        rw [real_inner_comm, hy, InnerProductSpace.toDual_symm_apply]
        rfl
      have := hK0 y
      simpa only [hy'] using this
    have h3 := h1.add h2
    rw [map_add]
    refine h3.congr fun n => ?_
    show l (s (cr (F (φ1 (φ2 n))))) + l (F (φ1 (φ2 n)) - s (cr (F (φ1 (φ2 n))))) = _
    rw [← map_add, add_sub_cancel]
    rfl
  refine ⟨?_, hlim⟩
  obtain ⟨l, hl, hlG⟩ := exists_dual_vector'' ℝ (s e + K0.1)
  have h := hlim l
  rw [hlG] at h
  refine le_of_tendsto' h fun n => ?_
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (l.le_opNorm _).trans ?_
  exact (mul_le_of_le_one_left (norm_nonneg _) hl).trans (hM _)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits

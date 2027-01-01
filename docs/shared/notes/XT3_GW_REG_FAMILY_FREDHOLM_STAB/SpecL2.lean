import ImplicitAtlas.Specs.Full.GW.AtlasFamily

/-! The abstract derivative of the Fredholm map is identified pointwise, almost everywhere, with
derivatives of the realized forms. -/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.SpecL2

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

lemma ae_tendsto_of_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} (g : ℕ → α → ℝ)
    (h0 : ∀ n x, 0 ≤ g n x) (hint : ∀ n, Integrable (g n) μ)
    (hle : ∀ n, ∫ x, g n x ∂μ ≤ (1/2 : ℝ)^n) :
    ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 0) := by
  have hm : ∀ n, AEMeasurable (fun x => ENNReal.ofReal (g n x)) μ := fun n =>
    (hint n).aemeasurable.ennreal_ofReal
  have htot : ∫⁻ x, ∑' n, ENNReal.ofReal (g n x) ∂μ ≠ ⊤ := by
    rw [lintegral_tsum hm]
    have hb : ∀ n, ∫⁻ x, ENNReal.ofReal (g n x) ∂μ ≤ ENNReal.ofReal ((1/2 : ℝ)^n) := by
      intro n
      rw [← ofReal_integral_eq_lintegral_ofReal (hint n) (Eventually.of_forall (h0 n))]
      exact ENNReal.ofReal_le_ofReal (hle n)
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hb)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) summable_geometric_two]
    exact ENNReal.ofReal_ne_top
  have hae := ae_lt_top' (AEMeasurable.ennreal_tsum hm) htot
  filter_upwards [hae] with x hx
  have h := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  simpa [Function.comp_def, ENNReal.toReal_ofReal (h0 _ x)] using h2

lemma frameNormSq_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ frameNormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma continuous_frameNormSq {ι : Type*} [Fintype ι] :
    Continuous (frameNormSq : (ι → ℝ) → ℝ) :=
  continuous_finset_sum _ fun i _ => (continuous_apply i).pow 2

lemma tendsto_of_frameNormSq {ι : Type*} [Fintype ι] (x : ℕ → ι → ℝ)
    (h : Tendsto (fun n => frameNormSq (x n)) atTop (𝓝 0)) : Tendsto x atTop (𝓝 0) := by
  rw [tendsto_pi_nhds]
  intro i
  have h1 : Tendsto (fun n => Real.sqrt (frameNormSq (x n))) atTop (𝓝 0) := by
    simpa using h.sqrt
  refine squeeze_zero_norm (fun n => ?_) h1
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  exact Finset.single_le_sum (f := fun j => (x n j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma weightedIntegral_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (k : ℕ) (δ : ℝ)
    (dist : Ω → ℝ) (jets : Ω → ℕ → ℝ) : 0 ≤ weightedIntegral μ k δ dist jets :=
  integral_nonneg fun _ =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_nonneg _)

/-- The zero order part of a weighted norm is controlled by the whole norm. -/
lemma order_zero {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} {k : ℕ} {δ : ℝ}
    {dist : Ω → ℝ} {jets : Ω → ℕ → ℝ} {f : Ω → ι → ℝ} {v : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ᵐ x ∂μ, 0 ≤ dist x) (hj : ∀ x, (jets x 0)^2 = frameNormSq (f x))
    (hf : AEStronglyMeasurable f μ) (h : HasWeightedNormSq μ k δ dist 0 jets v) :
    0 ≤ v ∧ Integrable (fun x => frameNormSq (f x)) μ ∧ ∫ x, frameNormSq (f x) ∂μ ≤ v := by
  obtain ⟨hfin, hv⟩ := h
  have hle : ∀ᵐ x ∂μ, frameNormSq (f x) ≤
      (∑ j ∈ Finset.range (k + 1), (jets x j) ^ 2) * Real.exp (2 * δ * dist x) := by
    filter_upwards [hd] with x hx
    have h1 : frameNormSq (f x) ≤ ∑ j ∈ Finset.range (k + 1), (jets x j) ^ 2 := by
      rw [← hj x]
      exact Finset.single_le_sum (f := fun j => (jets x j)^2) (fun _ _ => sq_nonneg _)
        (Finset.mem_range.mpr (Nat.succ_pos k))
    have h2 : 1 ≤ Real.exp (2 * δ * dist x) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg zero_le_two hδ) hx)
    exact h1.trans (le_mul_of_one_le_right (Finset.sum_nonneg fun _ _ => sq_nonneg _) h2)
  have hint : Integrable (fun x => frameNormSq (f x)) μ := by
    refine Integrable.mono' hfin (continuous_frameNormSq.comp_aestronglyMeasurable hf) ?_
    filter_upwards [hle] with x hx
    rwa [Real.norm_of_nonneg (frameNormSq_nonneg _)]
  refine ⟨?_, hint, ?_⟩
  · rw [hv, zero_add]
    exact weightedIntegral_nonneg _ _ _ _ _
  · rw [hv, zero_add]
    exact integral_mono_ae hint hfin hle

lemma compact_bound {ι : Type} [Fintype ι] {k : ℕ} {f : PlaneCoord → ι → ℝ} {r : ℝ}
    (h : CompactSq k f r) : 0 ≤ r ∧
      Integrable (fun z => frameNormSq (f z)) (volume.restrict (disk 1)) ∧
      ∫ z in disk 1, frameNormSq (f z) ≤ r := by
  obtain ⟨hc, J, -, hw⟩ := h
  have hsub : disk 1 ⊆ disk 2 := Metric.ball_subset_ball one_le_two
  refine order_zero (f := f) le_rfl (Eventually.of_forall fun _ => le_rfl) (fun z => ?_)
    ((hc.mono hsub).aestronglyMeasurable Metric.isOpen_ball.measurableSet)
    (by simpa [frameNormSq] using hw)
  change (Real.sqrt (frameNormSq (f z - 0)))^2 = _
  rw [sub_zero, Real.sq_sqrt (frameNormSq_nonneg _)]

/-- The piece carrying a neck or an end. -/
def kindOf (a : ℂ) : PieceKind := if a = 0 then .bubbleEnd else .bubbleNeck (length a)

lemma measurable_period (a : ℂ) : MeasurableSet (kindOf a).region.period := by
  have h0 : Measurable (fun x : PlaneCoord => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
  have h1 : Measurable (fun x : PlaneCoord => x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
  unfold kindOf
  split
  · exact (measurableSet_le measurable_const h0).inter
      ((measurableSet_lt h0 measurable_const).inter (measurableSet_le measurable_const h1))
  · exact (measurableSet_le measurable_const h0).inter
      ((measurableSet_lt h0 measurable_const).inter
        ((measurableSet_le measurable_const h1).inter (measurableSet_le h1 measurable_const)))

lemma period_facts (a : ℂ) (x : PlaneCoord) (hx : x ∈ (kindOf a).region.period) :
    0 ≤ (kindOf a).region.distance x ∧ valid a (x 1) := by
  unfold kindOf at hx ⊢
  unfold valid
  split at hx
  · rename_i ha
    rw [if_pos ha]
    have h : (0:ℝ) ≤ x 1 := hx.2.2
    exact ⟨by simpa [PieceKind.region, CylinderRegion.distance] using h, h, Or.inl ha⟩
  · rename_i ha
    rw [if_neg ha]
    have h : (0:ℝ) ≤ x 1 ∧ x 1 ≤ 6 * length a := hx.2.2
    refine ⟨?_, h.1, Or.inr h.2⟩
    change (0:ℝ) ≤ min (x 1 - 0) (6 * length a - x 1)
    exact le_min (by linarith [h.1]) (by linarith [h.2])

lemma piece_bound {ι : Type} [Fintype ι] {a : ℂ} {k : ℕ} {δ : ℝ} {f : PlaneCoord → ι → ℝ} {s : ℝ}
    {Γ : PlaneCoord → Fin 2 → Matrix ι ι ℝ} (hδ : 0 ≤ δ)
    (hc : ContinuousOn f {y | valid a (y 1)})
    (h : HasPieceNormSq (kindOf a).region Γ k δ 0 f s) : 0 ≤ s ∧
      Integrable (fun y => frameNormSq (f y)) (volume.restrict (kindOf a).region.period) ∧
      ∫ y in (kindOf a).region.period, frameNormSq (f y) ≤ s := by
  obtain ⟨G, -, hw⟩ := h
  have hsub : (kindOf a).region.period ⊆ {y | valid a (y 1)} := fun y hy => (period_facts a y hy).2
  refine order_zero (f := f) hδ ?_ (fun z => ?_)
    ((hc.mono hsub).aestronglyMeasurable (measurable_period a)) (by simpa [frameNormSq] using hw)
  · exact (ae_restrict_mem (measurable_period a)).mono fun y hy => (period_facts a y hy).1
  · change (Real.sqrt (frameNormSq (f z - 0)))^2 = _
    rw [sub_zero, Real.sq_sqrt (frameNormSq_nonneg _)]

lemma cyl_bound {ι : Type} [Fintype ι] {k : ℕ} {δ : ℝ} {a : ℂ} {f : Bool → PlaneCoord → ι → ℝ}
    {r : ℝ} (hδ : 0 ≤ δ) (h : CylSq false k δ a f 0 r) : 0 ≤ r ∧
      ∀ b, (a = 0 ∨ b = true) →
        Integrable (fun y => frameNormSq (f b y)) (volume.restrict (kindOf a).region.period) ∧
        ∫ y in (kindOf a).region.period, frameNormSq (f b y) ≤ r := by
  unfold CylSq at h
  dsimp only at h
  split at h
  · rename_i ha
    obtain ⟨x, y, ⟨hc1, -, -, h1⟩, ⟨hc2, -, -, h2⟩, hr⟩ := h
    have hk : kindOf a = .bubbleEnd := if_pos ha
    have b1 := piece_bound (a := a) (f := f true) hδ hc1 (by rw [hk]; exact h1)
    have b2 := piece_bound (a := a) (f := f false) hδ hc2 (by rw [hk]; exact h2)
    refine ⟨by rw [hr]; linarith [b1.1, b2.1], fun b _ => ?_⟩
    cases b
    · exact ⟨b2.2.1, b2.2.2.trans (by rw [hr]; linarith [b1.1])⟩
    · exact ⟨b1.2.1, b1.2.2.trans (by rw [hr]; linarith [b2.1])⟩
  · rename_i ha
    obtain ⟨c, hc1, -, hc, h1⟩ := h
    have hk : kindOf a = .bubbleNeck (length a) := if_neg ha
    simp only [Bool.false_eq_true, if_false] at hc
    subst hc
    have b1 := piece_bound (a := a) (f := f true) hδ hc1 (by rw [hk]; exact h1)
    refine ⟨b1.1, fun b hb => ?_⟩
    have hb' : b = true := hb.resolve_left ha
    subst hb'
    exact ⟨b1.2.1, b1.2.2⟩

/-- Difference quotients along the integers, for any reindexing going to infinity. -/
lemma tendsto_quot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {f' : E}
    (hf : HasDerivAt f f' 0) (h0 : f 0 = 0) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop) :
    Tendsto (fun n => ((φ n : ℝ) + 1) • f (((φ n : ℝ) + 1)⁻¹)) atTop (𝓝 f') := by
  have ht : Tendsto (fun n => ((φ n : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h := tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ
      simpa [Function.comp_def, one_div] using h
    · have h : (0:ℝ) < ((φ n : ℝ) + 1)⁻¹ := by positivity
      exact h.ne'
  have h := (hasDerivAt_iff_tendsto_slope_zero.mp hf).comp ht
  refine h.congr fun n => ?_
  simp [h0]

variable {I : Context} {g : G I}

/-- Frame components going to zero along a local frame of the domain force the whole linear
form to go to zero. -/
lemma form_to_zero (E : I.V ≃ₗ[ℝ] I.R) (l : ℕ → ℂ →ₗ[ℝ] I.V) (d : PlaneCoord →L[ℝ] ℂ)
    (hd : Function.Surjective d)
    (ha : ∀ e : Fin 2, Tendsto (fun n => E (l n (d (planeDir e)))) atTop (𝓝 0)) (v : ℂ) :
    Tendsto (fun n => l n v) atTop (𝓝 0) := by
  have h1 : ∀ e : Fin 2, Tendsto (fun n => l n (d (planeDir e))) atTop (𝓝 0) := by
    intro e
    have hc : Continuous E.symm.toLinearMap := E.symm.toLinearMap.continuous_of_finiteDimensional
    have h := (hc.tendsto 0).comp (ha e)
    simpa [Function.comp_def] using h
  obtain ⟨u, rfl⟩ := hd v
  have hu : u = u 0 • planeDir 0 + u 1 • planeDir 1 := by
    ext i
    fin_cases i <;> simp [planeDir, PiLp.add_apply, PiLp.smul_apply]
  have h2 := ((h1 0).const_smul (u 0)).add ((h1 1).const_smul (u 1))
  simp only [smul_zero, add_zero] at h2
  refine h2.congr fun n => ?_
  conv_rhs => rw [hu]
  simp only [map_add, _root_.map_smul]

variable (w : W g)

theorem ae_identify (hδ : 0 ≤ g.D.δ) (p : g.D.P) (hsp : w.SpacesAt p) (ξ ζ : (w.f p).X)
    (hF : DifferentiableAt ℝ (w.f p).F ξ) (h0 : (w.f p).F ξ = 0) :
    (∀ i, ∀ᵐ z ∂(volume.restrict (disk 1)),
      Function.Surjective (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (g.c.patch p i) z) → ∀ v D,
        HasDerivAt (fun s : ℝ => w.form p ((w.f p).F (ξ + s • ζ)) (g.c.patch p i z) v) D 0 →
        D = w.form p (fderiv ℝ (w.f p).F ξ ζ) (g.c.patch p i z) v) ∧
    (∀ j b, (p.1 j = 0 ∨ b = true) →
      ∀ᵐ y ∂(volume.restrict (kindOf (p.1 j)).region.period),
      Function.Surjective (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (g.c.cyl p j b) y) → ∀ v D,
        HasDerivAt (fun s : ℝ => w.form p ((w.f p).F (ξ + s • ζ)) (g.c.cyl p j b y) v) D 0 →
        D = w.form p (fderiv ℝ (w.f p).F ξ ζ) (g.c.cyl p j b y) v) := by
  set h : (w.f p).H := fderiv ℝ (w.f p).F ξ ζ with hh
  set η : ℕ → (w.f p).H := fun n =>
    ((n:ℝ) + 1) • (w.f p).F (ξ + (((n:ℝ) + 1)⁻¹) • ζ) - h with hη
  have hline : HasDerivAt (fun s : ℝ => (w.f p).F (ξ + s • ζ)) h 0 := by
    have h1 : HasDerivAt (fun s : ℝ => ξ + s • ζ) ζ 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const ζ).const_add ξ
    have h2 : HasFDerivAt (w.f p).F (fderiv ℝ (w.f p).F ξ) (ξ + (0:ℝ) • ζ) := by
      simpa using hF.hasFDerivAt
    exact h2.comp_hasDerivAt (0:ℝ) h1
  have hη0 : Tendsto η atTop (𝓝 0) := by
    have h1 := tendsto_quot hline (by simpa using h0) id tendsto_id
    have h2 := h1.sub_const h
    rwa [sub_self] at h2
  have hsq : Tendsto (fun n => ‖η n‖^2) atTop (𝓝 0) := by
    have h1 := hη0.norm.pow 2
    simpa using h1
  have hex : ∀ n : ℕ, ∃ m, n ≤ m ∧ ‖η m‖^2 ≤ (1/2 : ℝ)^n := by
    intro n
    have h1 : ∀ᶠ m in atTop, ‖η m‖^2 < (1/2 : ℝ)^n :=
      hsq.eventually (gt_mem_nhds (by positivity))
    obtain ⟨m, hm, hm'⟩ := ((eventually_ge_atTop n).and h1).exists
    exact ⟨m, hm, hm'.le⟩
  choose φ hφge hφle using hex
  have hφ : Tendsto φ atTop atTop := tendsto_atTop_mono hφge tendsto_id
  have htarget : ∀ n, g.TargetSq p (w.form p (η (φ n))) (‖η (φ n)‖^2) := fun n => hsp.2.2.2.1 _
  -- the linear maps represented by the forms
  have hlin : ∀ (n : ℕ) (q : g.D.Riem p), ∃ l : ℂ →ₗ[ℝ] I.V, w.form p (η (φ n)) q = ⇑l :=
    fun n q => ((htarget n).1 q).1
  have hsplit : ∀ n q v, w.form p (η (φ n)) q v =
      ((φ n : ℝ) + 1) • w.form p ((w.f p).F (ξ + (((φ n : ℝ) + 1)⁻¹) • ζ)) q v
        - w.form p h q v := by
    intro n q v
    simp only [hη, map_sub, _root_.map_smul, Pi.sub_apply, Pi.smul_apply]
  have hfin : ∀ (q : g.D.Riem p) (v : ℂ) (D : I.V),
      HasDerivAt (fun s : ℝ => w.form p ((w.f p).F (ξ + s • ζ)) q v) D 0 →
      Tendsto (fun n => w.form p (η (φ n)) q v) atTop (𝓝 0) → D = w.form p h q v := by
    intro q v D hD hz
    have h1 := tendsto_quot hD (by
      change w.form p ((w.f p).F (ξ + (0:ℝ) • ζ)) q v = 0
      rw [zero_smul, add_zero, h0, map_zero]
      rfl) φ hφ
    have h2 := h1.sub_const (w.form p h q v)
    have h3 : Tendsto (fun n => w.form p (η (φ n)) q v) atTop (𝓝 (D - w.form p h q v)) :=
      h2.congr fun n => (hsplit n q v).symm
    exact sub_eq_zero.mp (tendsto_nhds_unique h3 hz)
  have key : ∀ (E : I.V ≃ₗ[ℝ] I.R) (q : g.D.Riem p) (d : PlaneCoord →L[ℝ] ℂ),
      Function.Surjective d →
      (∀ e : Fin 2, Tendsto (fun n => E (w.form p (η (φ n)) q (d (planeDir e)))) atTop (𝓝 0)) →
      ∀ v D, HasDerivAt (fun s : ℝ => w.form p ((w.f p).F (ξ + s • ζ)) q v) D 0 →
        D = w.form p h q v := by
    intro E q d hd ha v D hD
    choose l hl using fun n => hlin n q
    have hz := form_to_zero E l d hd (fun e => by simpa only [hl] using ha e) v
    exact hfin q v D hD (by simpa only [hl] using hz)
  have htot : ∀ n, ∃ a : Fin g.c.m → ℝ, ∃ b : Fin g.D.N → ℝ,
      (∀ i, CompactSq (g.D.k-1) (g.coreForm p (w.form p (η (φ n))) i) (a i)) ∧
      (∀ j, CylSq false (g.D.k-1) g.D.δ (p.1 j) (g.neckForm p (w.form p (η (φ n))) j) 0 (b j)) ∧
      (∀ i, a i ≤ (1/2 : ℝ)^n) ∧ (∀ j, b j ≤ (1/2 : ℝ)^n) := by
    intro n
    obtain ⟨-, a, b, ha, hb, hsum⟩ := htarget n
    have ha0 : ∀ i, 0 ≤ a i := fun i => (compact_bound (ha i)).1
    have hb0 : ∀ j, 0 ≤ b j := fun j => (cyl_bound hδ (hb j)).1
    have hle : (∑ i, a i) + ∑ j, b j ≤ (1/2 : ℝ)^n := hsum ▸ hφle n
    refine ⟨a, b, ha, hb, fun i => ?_, fun j => ?_⟩
    · have h1 := Finset.single_le_sum (f := a) (fun i _ => ha0 i) (Finset.mem_univ i)
      have h2 : 0 ≤ ∑ j, b j := Finset.sum_nonneg fun j _ => hb0 j
      linarith
    · have h1 := Finset.single_le_sum (f := b) (fun j _ => hb0 j) (Finset.mem_univ j)
      have h2 : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => ha0 i
      linarith
  choose a b ha hb hale hble using htot
  refine ⟨fun i => ?_, fun j c hc => ?_⟩
  · have hae := ae_tendsto_of_integral_le
      (μ := volume.restrict (disk 1))
      (fun n z => frameNormSq (g.coreForm p (w.form p (η (φ n))) i z))
      (fun n z => frameNormSq_nonneg _)
      (fun n => (compact_bound (ha n i)).2.1)
      (fun n => (compact_bound (ha n i)).2.2.trans (hale n i))
    filter_upwards [hae] with z hz hd v D hD
    have hc := tendsto_of_frameNormSq _ hz
    rw [tendsto_pi_nhds] at hc
    refine key (g.frame i z) (g.c.patch p i z)
      (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (g.c.patch p i) z) hd (fun e => ?_) v D hD
    rw [tendsto_pi_nhds]
    exact fun m => hc (e, m)
  · have hae := ae_tendsto_of_integral_le
      (μ := volume.restrict (kindOf (p.1 j)).region.period)
      (fun n y => frameNormSq (g.neckForm p (w.form p (η (φ n))) j c y))
      (fun n y => frameNormSq_nonneg _)
      (fun n => ((cyl_bound hδ (hb n j)).2 c hc).1)
      (fun n => ((cyl_bound hδ (hb n j)).2 c hc).2.trans (hble n j))
    filter_upwards [hae] with y hy hd v D hD
    have hcc := tendsto_of_frameNormSq _ hy
    rw [tendsto_pi_nhds] at hcc
    refine key ((g.tube.pt (g.u p (g.c.endPt p j c y)) (g.node j)).trans (g.nodeFrame j))
      (g.c.cyl p j c y) (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (g.c.cyl p j c) y) hd (fun e => ?_) v D hD
    rw [tendsto_pi_nhds]
    exact fun m => hcc (e, m)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.SpecL2

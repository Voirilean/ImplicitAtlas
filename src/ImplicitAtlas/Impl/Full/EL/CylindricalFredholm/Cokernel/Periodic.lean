import ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel.End

/-!
# Periodic functions on the plane and gluing of weak derivatives

Periodization in the angle, the decomposition of the plane into the translates of one period, and
gluing of weak derivatives over a countable open cover.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
open ImplicitAtlas.Full.EL MeasureTheory Filter Set Matrix Metric KernelRange
open scoped ENNReal Topology ContDiff Manifold

/-! ### Slabs and periodization -/

def fold (y : PlaneCoord) : PlaneCoord := y - (⌊y 0⌋ : ℝ) • planeDir 0

def slab (n : ℤ) : Set PlaneCoord := {y | ⌊y 0⌋ = n}

theorem coord_add_smul (y : PlaneCoord) (a : ℝ) : (y + a • planeDir 0 : PlaneCoord) 0 = y 0 + a := by
  simp [planeDir, EuclideanSpace.single_apply]

theorem slab_zero : slab 0 = strip01 := by
  ext y
  simp only [slab, strip01, mem_setOf_eq, Int.floor_eq_iff, Int.cast_zero, zero_add, mem_Ico]

theorem measurableSet_slab (n : ℤ) : MeasurableSet (slab n) :=
  (continuous_coord 0).measurable.floor (measurableSet_singleton n)

theorem fold_of_mem_slab {n : ℤ} {y : PlaneCoord} (h : y ∈ slab n) :
    fold y = y - (n : ℝ) • planeDir 0 := by
  unfold fold
  rw [show ⌊y 0⌋ = n from h]

theorem fold_of_mem_strip {y : PlaneCoord} (h : y ∈ strip01) : fold y = y := by
  rw [← slab_zero] at h
  rw [fold_of_mem_slab h, Int.cast_zero, zero_smul, sub_zero]

theorem measurable_fold : Measurable fold :=
  measurable_id.sub ((measurable_from_top.comp
    ((continuous_coord 0).measurable.floor)).smul_const (planeDir 0))

theorem fold_add_period (y : PlaneCoord) : fold (y + planeDir 0) = fold y := by
  have e : (y + planeDir 0 : PlaneCoord) 0 = y 0 + 1 := by
    have := coord_add_smul y 1
    rwa [one_smul] at this
  unfold fold
  rw [e, Int.floor_add_one, Int.cast_add, Int.cast_one, add_smul, one_smul]
  abel

theorem mp_add (c : PlaneCoord) : MeasurePreserving (fun y : PlaneCoord => y + c) volume volume :=
  measurePreserving_add_right volume c

theorem ae_comp_add {α : Type*} {f g : PlaneCoord → α} (h : f =ᵐ[volume] g) (c : PlaneCoord) :
    (fun y => f (y + c)) =ᵐ[volume] fun y => g (y + c) :=
  (mp_add c).quasiMeasurePreserving.ae_eq h

theorem ae_fold {α : Type*} {f g : PlaneCoord → α} (h : f =ᵐ[volume] g) :
    (fun y => f (fold y)) =ᵐ[volume] fun y => g (fold y) := by
  have all : ∀ᵐ y : PlaneCoord, ∀ n : ℤ, f (y + -((n : ℝ) • planeDir 0)) =
      g (y + -((n : ℝ) • planeDir 0)) := ae_all_iff.2 fun n => ae_comp_add h _
  filter_upwards [all] with y hy
  have := hy ⌊y 0⌋
  rwa [← sub_eq_add_neg] at this

theorem ae_shift_int {α : Type*} {f : PlaneCoord → α}
    (h : (fun y => f (y + planeDir 0)) =ᵐ[volume] f) (n : ℤ) :
    (fun y => f (y + (n : ℝ) • planeDir 0)) =ᵐ[volume] f := by
  have back : (fun y => f (y + -planeDir 0)) =ᵐ[volume] f := by
    have := ae_comp_add h (-planeDir 0)
    simp only [neg_add_cancel_right] at this
    exact this.symm
  induction n using Int.induction_on with
  | hz => simp
  | hp i ih =>
      have h1 := (ae_comp_add ih (planeDir 0)).trans h
      refine EventuallyEq.trans (Eventually.of_forall fun y => ?_) h1
      congr 1
      push_cast
      rw [add_smul, one_smul]
      abel
  | hn i ih =>
      have h1 := (ae_comp_add ih (-planeDir 0)).trans back
      refine EventuallyEq.trans (Eventually.of_forall fun y => ?_) h1
      congr 1
      push_cast
      rw [sub_smul, one_smul]
      abel

theorem fold_ae {α : Type*} {f : PlaneCoord → α}
    (h : (fun y => f (y + planeDir 0)) =ᵐ[volume] f) : (fun y => f (fold y)) =ᵐ[volume] f := by
  have all : ∀ᵐ y : PlaneCoord, ∀ n : ℤ, f (y + ((n : ℤ) : ℝ) • planeDir 0) = f y :=
    ae_all_iff.2 fun n => ae_shift_int h n
  filter_upwards [all] with y hy
  have := hy (-⌊y 0⌋)
  rwa [Int.cast_neg, neg_smul, ← sub_eq_add_neg] at this

theorem periodic_int {α : Type*} {h : PlaneCoord → α} (hp : ∀ y, h (y + planeDir 0) = h y)
    (n : ℤ) (y : PlaneCoord) : h (y + (n : ℝ) • planeDir 0) = h y := by
  have P : Function.Periodic h (planeDir 0) := hp
  rw [Int.cast_smul_eq_zsmul ℝ]
  exact P.zsmul n y

theorem lintegral_slab {h : PlaneCoord → ℝ≥0∞} (hp : ∀ y, h (y + planeDir 0) = h y) (n : ℤ) :
    ∫⁻ y in slab n, h y = ∫⁻ y in strip01, h y := by
  have e : (fun y : PlaneCoord => y + (n : ℝ) • planeDir 0) ⁻¹' slab n = strip01 := by
    rw [← slab_zero]
    ext y
    simp only [mem_preimage, slab, mem_setOf_eq, coord_add_smul, Int.floor_add_int]
    exact add_left_eq_self
  have emb : MeasurableEmbedding fun y : PlaneCoord => y + (n : ℝ) • planeDir 0 :=
    (MeasurableEquiv.addRight ((n : ℝ) • planeDir 0)).measurableEmbedding
  have := (mp_add ((n : ℝ) • planeDir 0)).setLIntegral_comp_preimage_emb emb h (slab n)
  rw [e] at this
  rw [← this]
  exact setLIntegral_congr_fun measurableSet_strip01 (Eventually.of_forall fun y _ =>
    periodic_int hp n y)

theorem memℒp_slabs {f : PlaneCoord → ℝ} (hm : AEStronglyMeasurable f volume)
    (hp : ∀ y, f (y + planeDir 0) = f y) (h : Memℒp f 2 (volume.restrict strip01))
    (s : Finset ℤ) : Memℒp f 2 (volume.restrict (⋃ n ∈ s, slab n)) := by
  refine ⟨hm.restrict, ?_⟩
  have h0 := (eLpNorm_lt_top_iff_lintegral_rpow_nnnorm_lt_top (μ := volume.restrict strip01)
    (f := f) (p := 2) (by norm_num) (by norm_num)).1 h.2
  rw [eLpNorm_lt_top_iff_lintegral_rpow_nnnorm_lt_top (by norm_num) (by norm_num)]
  have disj : Set.PairwiseDisjoint (↑s) slab := fun a _ b _ hab =>
    Set.disjoint_left.2 fun y ha hb => hab (ha.symm.trans hb)
  rw [lintegral_biUnion_finset disj fun n _ => measurableSet_slab n]
  refine ENNReal.sum_lt_top.2 fun n _ => ?_
  rw [lintegral_slab (fun y => by rw [hp]) n]
  exact h0

theorem bounded_subset_slabs {s : Set PlaneCoord} (h : Bornology.IsBounded s) :
    ∃ t : Finset ℤ, s ⊆ ⋃ n ∈ t, slab n := by
  obtain ⟨R, hR⟩ := h.exists_norm_le
  refine ⟨Finset.Icc ⌊-R⌋ ⌊R⌋, fun y hy => ?_⟩
  have h1 : |y 0| ≤ R := (abs_coord_le y 0).trans (hR y hy)
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_Icc.2
    ⟨Int.floor_le_floor h2, Int.floor_le_floor h3⟩)) rfl

theorem memℒp_bounded {f : PlaneCoord → ℝ} (hm : AEStronglyMeasurable f volume)
    (hp : ∀ y, f (y + planeDir 0) = f y) (h : Memℒp f 2 (volume.restrict strip01))
    {s : Set PlaneCoord} (hs : Bornology.IsBounded s) : Memℒp f 2 (volume.restrict s) := by
  obtain ⟨t, ht⟩ := bounded_subset_slabs hs
  exact (memℒp_slabs hm hp h t).mono_measure (Measure.restrict_mono ht le_rfl)

theorem locallyIntegrable_periodic {f : PlaneCoord → ℝ} (hm : AEStronglyMeasurable f volume)
    (hp : ∀ y, f (y + planeDir 0) = f y) (h : Memℒp f 2 (volume.restrict strip01)) :
    LocallyIntegrableOn f univ volume := by
  rw [locallyIntegrableOn_univ, locallyIntegrable_iff]
  intro K hK
  have : IsFiniteMeasure (volume.restrict K) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top
  exact (memℒp_bounded hm hp h hK.isBounded).integrable one_le_two

/-- Unfolding the plane into the translates of one period. -/
theorem integral_unfold {h : PlaneCoord → ℝ} (hi : Integrable h) (t : Finset ℤ)
    (hs : ∀ y, (⌊y 0⌋ ∉ t) → h y = 0) :
    ∫ y, h y = ∫ y in strip01, ∑ n ∈ t, h (y + (n : ℝ) • planeDir 0) := by
  have e1 : ∫ y, h y = ∫ y in ⋃ n ∈ t, slab n, h y := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => hs y fun hm => hy ?_).symm
    exact mem_biUnion (Finset.mem_coe.2 hm) rfl
  have disj : Set.Pairwise (↑t) (Function.onFun Disjoint slab) := by
    intro a _ b _ hab
    exact Set.disjoint_left.2 fun y ha hb => hab (ha.symm.trans hb)
  have shift : ∀ n : ℤ, ∫ y in slab n, h y = ∫ y in strip01, h (y + (n : ℝ) • planeDir 0) := by
    intro n
    have e : (fun y : PlaneCoord => y + (n : ℝ) • planeDir 0) ⁻¹' slab n = strip01 := by
      rw [← slab_zero]
      ext y
      simp only [mem_preimage, slab, mem_setOf_eq, coord_add_smul, Int.floor_add_int]
      exact add_left_eq_self
    have emb : MeasurableEmbedding fun y : PlaneCoord => y + (n : ℝ) • planeDir 0 :=
      (MeasurableEquiv.addRight ((n : ℝ) • planeDir 0)).measurableEmbedding
    rw [← (mp_add ((n : ℝ) • planeDir 0)).setIntegral_preimage_emb emb h (slab n), e]
  have ii : ∀ n : ℤ, IntegrableOn (fun y => h (y + (n : ℝ) • planeDir 0)) strip01 := fun n =>
    (hi.comp_add_right ((n : ℝ) • planeDir 0)).integrableOn
  rw [e1, integral_finset_biUnion t (fun n _ => measurableSet_slab n) disj
    (fun n _ => hi.integrableOn), integral_finset_sum _ fun n _ => ii n]
  exact Finset.sum_congr rfl fun n _ => shift n

/-! ### Gluing weak derivatives -/

theorem locInt_congr' {U : Set PlaneCoord} {f f' : PlaneCoord → ℝ}
    (hf : LocallyIntegrableOn f U volume) (h : f =ᵐ[volume.restrict U] f') :
    LocallyIntegrableOn f' U volume := by
  intro x hx
  obtain ⟨s, hs, hint⟩ := hf x hx
  refine ⟨s ∩ U, inter_mem hs self_mem_nhdsWithin,
    (hint.mono_set inter_subset_left).congr_fun_ae ?_⟩
  exact ae_restrict_of_ae_restrict_of_subset inter_subset_right h

theorem glue_deriv {α : Type*} [Countable α] [Nonempty α] (V : α → Set PlaneCoord)
    (hV : ∀ a, IsOpen (V a)) (hcov : ∀ y, ∃ a, y ∈ V a) {v : PlaneCoord} {f : PlaneCoord → ℝ}
    (G : α → PlaneCoord → ℝ) (h : ∀ a, chartWeakDeriv (V a) v f (G a)) :
    ∃ H, chartWeakDeriv univ v f H ∧ ∀ a, H =ᵐ[volume.restrict (V a)] G a := by
  classical
  obtain ⟨en, hen⟩ := exists_surjective_nat α
  have hex : ∀ y, ∃ n, y ∈ V (en n) := fun y => by
    obtain ⟨a, ha⟩ := hcov y
    obtain ⟨n, hn⟩ := hen a
    exact ⟨n, hn ▸ ha⟩
  set H : PlaneCoord → ℝ := fun y => G (en (Nat.find (hex y))) y with hH
  have over : ∀ a b, ∀ᵐ y : PlaneCoord, y ∈ V a → y ∈ V b → G a y = G b y := by
    intro a b
    have hab : IsOpen (V a ∩ V b) := (hV a).inter (hV b)
    have wa : chartWeakDerivWord (V a ∩ V b) [v] f (G a) :=
      ⟨f, EventuallyEq.rfl, weak_restrict (hV a) hab inter_subset_left (h a)⟩
    have wb : chartWeakDerivWord (V a ∩ V b) [v] f (G b) :=
      ⟨f, EventuallyEq.rfl, weak_restrict (hV b) hab inter_subset_right (h b)⟩
    have := weakWordUnique_ae _ hab _ _ _ _ _ EventuallyEq.rfl wa wb
    rw [EventuallyEq, ae_restrict_iff' hab.measurableSet] at this
    filter_upwards [this] with y hy h1 h2
    exact hy ⟨h1, h2⟩
  have heq : ∀ b, H =ᵐ[volume.restrict (V b)] G b := by
    intro b
    rw [EventuallyEq, ae_restrict_iff' (hV b).measurableSet]
    have all : ∀ᵐ y : PlaneCoord, ∀ n : ℕ, y ∈ V (en n) → y ∈ V b → G (en n) y = G b y :=
      ae_all_iff.2 fun n => over (en n) b
    filter_upwards [all] with y hy hyb
    exact hy (Nat.find (hex y)) (Nat.find_spec (hex y)) hyb
  have locf : LocallyIntegrableOn f univ volume := by
    intro x _
    obtain ⟨a, ha⟩ := hcov x
    obtain ⟨s, hs, hi⟩ := (h a).1 x ha
    rw [(hV a).nhdsWithin_eq ha] at hs
    exact ⟨s, by rwa [nhdsWithin_univ], hi⟩
  have locH : LocallyIntegrableOn H univ volume := by
    intro x _
    obtain ⟨a, ha⟩ := hcov x
    obtain ⟨s, hs, hi⟩ := (h a).2.1 x ha
    rw [(hV a).nhdsWithin_eq ha] at hs
    refine ⟨s ∩ V a, by rw [nhdsWithin_univ]; exact inter_mem hs ((hV a).mem_nhds ha), ?_⟩
    refine (hi.mono_set inter_subset_left).congr_fun_ae ?_
    exact ae_restrict_of_ae_restrict_of_subset inter_subset_right (heq a).symm
  refine ⟨H, ⟨locf, locH, fun φ hφ => ?_⟩, heq⟩
  obtain ⟨t, ht⟩ := hφ.2.1.elim_finite_subcover V hV fun y _ => mem_iUnion.2 (hcov y)
  have ht' : tsupport φ ⊆ ⋃ a : t, V a := by
    refine ht.trans fun y hy => ?_
    obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 hy
    exact mem_iUnion.2 ⟨⟨a, ha⟩, hya⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, PlaneCoord)
    (isClosed_tsupport φ) (fun a : t => V a) (fun a => hV a) ht'
  set ψ : t → PlaneCoord → ℝ := fun a x => ρ a x * φ x with hψ
  have hψt : ∀ a : t, IsChartTestFunction (V a) (ψ a) := by
    intro a
    have hs : ContDiff ℝ ∞ (ρ a) := contMDiff_iff_contDiff.1 (ρ a).contMDiff
    exact ⟨fun m => ((contDiff_infty.1 hs) m).mul (hφ.1 m), hφ.2.1.mul_left,
      tsupport_mul_subset_left.trans (hρ a)⟩
  have hsum : φ = fun x => ∑ a, ψ a x := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · have h1 := ρ.sum_eq_one hx
      rw [finsum_eq_sum_of_fintype] at h1
      simp only [hψ, ← Finset.sum_mul, h1, one_mul]
    · simp [hψ, image_eq_zero_of_nmem_tsupport hx]
  have hdiff : ∀ a x, DifferentiableAt ℝ (ψ a) x := fun a x =>
    (((hψt a).1 1).differentiable le_rfl) x
  have hfd : ∀ x, fderiv ℝ φ x v = ∑ a, fderiv ℝ (ψ a) x v := by
    intro x
    conv_lhs => rw [hsum]
    rw [fderiv_sum fun a _ => hdiff a x, ContinuousLinearMap.sum_apply]
  have cd : ∀ a, Continuous fun x => fderiv ℝ (ψ a) x v := fun a =>
    (((hψt a).1 1).continuous_fderiv le_rfl).clm_apply continuous_const
  have csd : ∀ a, HasCompactSupport fun x => fderiv ℝ (ψ a) x v := fun a =>
    (hψt a).2.1.fderiv_apply (𝕜 := ℝ) v
  have I1 : ∀ a, Integrable fun x => f x * fderiv ℝ (ψ a) x v := fun a => by
    have := (locallyIntegrableOn_univ.1 locf).integrable_smul_right_of_hasCompactSupport
      (cd a) (csd a)
    simpa only [smul_eq_mul] using this
  have I2 : ∀ a, Integrable fun x => H x * ψ a x := fun a => by
    have := (locallyIntegrableOn_univ.1 locH).integrable_smul_right_of_hasCompactSupport
      ((hψt a).1 0).continuous (hψt a).2.1
    simpa only [smul_eq_mul] using this
  have key : ∀ a : t, (∫ x, f x * fderiv ℝ (ψ a) x v) = -∫ x, H x * ψ a x := by
    intro a
    have e1 : (∫ x, f x * fderiv ℝ (ψ a) x v) = ∫ x in V a, f x * fderiv ℝ (ψ a) x v := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
      have : fderiv ℝ (ψ a) x = 0 := by
        by_contra hh
        exact hx ((hψt a).2.2 (support_fderiv_subset ℝ hh))
      simp [this]
    have z : ∀ x ∉ V a, ψ a x = 0 := fun x hx =>
      image_eq_zero_of_nmem_tsupport fun hh => hx ((hψt a).2.2 hh)
    have e2 : (∫ x, H x * ψ a x) = ∫ x in V a, G a x * ψ a x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := V a)
        (fun x hx => by rw [z x hx, mul_zero])]
      refine integral_congr_ae ?_
      filter_upwards [heq a] with x hx
      rw [hx]
    rw [e1, e2]
    exact (h a).2.2 (ψ a) (hψt a)
  simp only [Measure.restrict_univ]
  calc (∫ x, f x * fderiv ℝ φ x v) = ∫ x, ∑ a, f x * fderiv ℝ (ψ a) x v := by
        congr 1
        funext x
        rw [hfd x, Finset.mul_sum]
    _ = ∑ a, ∫ x, f x * fderiv ℝ (ψ a) x v := integral_finset_sum _ fun a _ => I1 a
    _ = ∑ a, -∫ x, H x * ψ a x := Finset.sum_congr rfl fun a _ => key a
    _ = -∫ x, ∑ a, H x * ψ a x := by
        rw [Finset.sum_neg_distrib, integral_finset_sum _ fun a _ => I2 a]
    _ = -∫ x, H x * φ x := by
        congr 2
        funext x
        rw [← Finset.mul_sum]
        exact congrArg (H x * ·) (congrFun hsum x).symm

theorem glue_word {α : Type*} [Countable α] [Nonempty α] (V : α → Set PlaneCoord)
    (hV : ∀ a, IsOpen (V a)) (hcov : ∀ y, ∃ a, y ∈ V a) (f : PlaneCoord → ℝ) :
    ∀ (w : List PlaneCoord) (G : α → PlaneCoord → ℝ), (∀ a, chartWeakDerivWord (V a) w f (G a)) →
      ∃ H, chartWeakDerivWord univ w f H ∧ ∀ a, H =ᵐ[volume.restrict (V a)] G a
  | [], G, h => ⟨f, EventuallyEq.rfl, h⟩
  | v :: w, G, h => by
    choose m hm hd using h
    obtain ⟨M, hM, hMm⟩ := glue_word V hV hcov f w m hm
    have hd' : ∀ a, chartWeakDeriv (V a) v M (G a) := by
      intro a
      have eq := hMm a
      refine ⟨locInt_congr' (hd a).1 eq.symm, (hd a).2.1, fun φ hφ => ?_⟩
      rw [← (hd a).2.2 φ hφ]
      refine integral_congr_ae ?_
      filter_upwards [eq] with x hx
      rw [hx]
    obtain ⟨H, hH, hHG⟩ := glue_deriv V hV hcov G hd'
    exact ⟨H, ⟨M, hM, hH⟩, hHG⟩

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Cokernel
end

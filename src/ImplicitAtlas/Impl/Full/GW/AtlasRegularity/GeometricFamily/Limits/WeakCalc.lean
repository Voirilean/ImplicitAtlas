import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits.Jets
import ImplicitAtlas.Impl.Full.EL.WeakDerivatives.Uniqueness

/-!
Weak jets for the flat connection on the plane: congruence, uniqueness, sums, constants,
affine point maps `y ↦ ±y + c`, and multiplication by a smooth cutoff whose support lies inside
the domain.  The cutoff statement is local, so it moves a jet from one domain to another.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits

open MeasureTheory Filter Metric Set
open scoped Topology ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.Inclusion

variable {ι : Type*} [Fintype ι]

/-- Componentwise weak derivative in the coordinate direction `d`. -/
def WD (U : Set PlaneCoord) (d : Fin 2) (f g : PlaneCoord → ι → ℝ) : Prop :=
  chartWeakDerivVec U (planeDir d) f g

theorem locallyIntegrableOn_congr {U : Set PlaneCoord} {f g : PlaneCoord → ℝ}
    (hf : LocallyIntegrableOn f U volume) (e : f =ᵐ[volume.restrict U] g) :
    LocallyIntegrableOn g U volume := by
  intro x hx
  obtain ⟨s, hs, hi⟩ := hf x hx
  refine ⟨s ∩ U, inter_mem hs self_mem_nhdsWithin, ?_⟩
  exact (hi.mono_set inter_subset_left).congr_fun_ae
    (ae_mono (Measure.restrict_mono inter_subset_right le_rfl) e)

theorem ae_component {U : Set PlaneCoord} {f g : PlaneCoord → ι → ℝ}
    (e : f =ᵐ[volume.restrict U] g) (i : ι) :
    (fun x => f x i) =ᵐ[volume.restrict U] fun x => g x i :=
  e.mono fun _ hx => congrFun hx i

theorem WD.congr {U : Set PlaneCoord} {d : Fin 2} {f g f' g' : PlaneCoord → ι → ℝ}
    (h : WD U d f g) (ef : f =ᵐ[volume.restrict U] f') (eg : g =ᵐ[volume.restrict U] g') :
    WD U d f' g' := by
  intro i
  obtain ⟨hf, hg, ht⟩ := h i
  refine ⟨locallyIntegrableOn_congr hf (ae_component ef i),
    locallyIntegrableOn_congr hg (ae_component eg i), fun φ hφ => ?_⟩
  have e1 : (∫ x in U, f' x i * (fderiv ℝ φ x) (planeDir d)) =
      ∫ x in U, f x i * (fderiv ℝ φ x) (planeDir d) :=
    integral_congr_ae ((ae_component ef i).mono fun x hx => by simp only [hx])
  have e2 : (∫ x in U, g' x i * φ x) = ∫ x in U, g x i * φ x :=
    integral_congr_ae ((ae_component eg i).mono fun x hx => by simp only [hx])
  rw [e1, e2]
  exact ht φ hφ

theorem WD.unique {U : Set PlaneCoord} (hU : IsOpen U) {d : Fin 2}
    {f g g' : PlaneCoord → ι → ℝ} (h : WD U d f g) (h' : WD U d f g') :
    g =ᵐ[volume.restrict U] g' := by
  have : ∀ i, ∀ᵐ x ∂volume.restrict U, g x i = g' x i := fun i =>
    chartWeakDeriv.ae_unique hU (h i) (h' i)
  filter_upwards [eventually_all.2 this] with x hx
  exact funext hx

theorem cov_iff {U : Set PlaneCoord} {d : Fin 2} {f g : PlaneCoord → ι → ℝ} :
    chartWeakCovDeriv U 0 d f g ↔ WD U d f g := by
  constructor
  · rintro ⟨h, h1, h2⟩
    have e : g =ᵐ[volume.restrict U] h :=
      h2.mono fun x hx => by rw [hx]; simp [Matrix.zero_mulVec]
    exact WD.congr (show WD U d f h from h1) EventuallyEq.rfl e.symm
  · intro h
    exact ⟨g, h, Eventually.of_forall fun x => by simp [Matrix.zero_mulVec]⟩

theorem word_congr {U : Set PlaneCoord} : ∀ (w : List (Fin 2))
    {f g f' g' : PlaneCoord → ι → ℝ}, chartWeakCovWord U 0 w f g →
    f =ᵐ[volume.restrict U] f' → g =ᵐ[volume.restrict U] g' → chartWeakCovWord U 0 w f' g'
  | [], _, _, _, _, h, ef, eg => ef.symm.trans (EventuallyEq.trans h eg)
  | _ :: w, _, _, _, _, ⟨h, hw, hd⟩, ef, eg =>
    ⟨h, word_congr w hw ef EventuallyEq.rfl,
      cov_iff.2 ((cov_iff.1 hd).congr EventuallyEq.rfl eg)⟩

theorem word_unique {U : Set PlaneCoord} (hU : IsOpen U) : ∀ (w : List (Fin 2))
    {f g g' : PlaneCoord → ι → ℝ}, chartWeakCovWord U 0 w f g → chartWeakCovWord U 0 w f g' →
    g =ᵐ[volume.restrict U] g'
  | [], _, _, _, h, h' => EventuallyEq.trans (EventuallyEq.symm h) h'
  | _ :: w, _, _, _, ⟨_, hw, hd⟩, ⟨_, hw', hd'⟩ =>
    WD.unique hU ((cov_iff.1 hd).congr (word_unique hU w hw hw') EventuallyEq.rfl)
      (cov_iff.1 hd')

theorem word_snoc {U : Set PlaneCoord} (d : Fin 2) : ∀ (w : List (Fin 2))
    (f g : PlaneCoord → ι → ℝ),
    chartWeakCovWord U 0 (w ++ [d]) f g ↔ ∃ h, WD U d f h ∧ chartWeakCovWord U 0 w h g
  | [], f, g => by
    constructor
    · rintro ⟨h, hw, hd⟩
      exact ⟨g, (cov_iff.1 hd).congr (EventuallyEq.symm hw) EventuallyEq.rfl, EventuallyEq.rfl⟩
    · rintro ⟨h, hd, hw⟩
      exact ⟨f, EventuallyEq.rfl, cov_iff.2 (hd.congr EventuallyEq.rfl hw)⟩
  | e :: w, f, g => by
    constructor
    · rintro ⟨h, hw, hd⟩
      obtain ⟨k, hk, hkw⟩ := (word_snoc d w f h).1 hw
      exact ⟨k, hk, h, hkw, hd⟩
    · rintro ⟨k, hk, h, hkw, hd⟩
      exact ⟨h, (word_snoc d w f h).2 ⟨k, hk, hkw⟩, hd⟩

/-! ### Linear operations -/

theorem tsupport_fderiv_dir_subset (φ : PlaneCoord → ℝ) (v : PlaneCoord) :
    tsupport (fun x => fderiv ℝ φ x v) ⊆ tsupport φ :=
  closure_minimal (fun x hx => support_fderiv_subset ℝ
    (show fderiv ℝ φ x ≠ 0 from fun h => hx (by simp [h]))) (isClosed_tsupport φ)

theorem integrable_deriv_test {U : Set PlaneCoord} {g φ : PlaneCoord → ℝ}
    (hg : LocallyIntegrableOn g U volume) (hφ : IsChartTestFunction U φ) (v : PlaneCoord) :
    Integrable (fun x => g x * fderiv ℝ φ x v) (volume.restrict U) := by
  refine (integrable_mul_test hg ?_ ?_ ?_).integrableOn
  · exact ((hφ.1 1).continuous_fderiv le_rfl).clm_apply continuous_const
  · exact (hφ.2.1.fderiv ℝ).comp_left (g := fun L : PlaneCoord →L[ℝ] ℝ => L v) (by simp)
  · exact (tsupport_fderiv_dir_subset φ v).trans hφ.2.2

theorem li_mul_of_tsupport {U V : Set PlaneCoord} (hV : IsOpen V) {ψ f : PlaneCoord → ℝ}
    (hψ : Continuous ψ) (hs : tsupport ψ ∩ V ⊆ U) (hf : LocallyIntegrableOn f U volume) :
    LocallyIntegrableOn (fun y => ψ y * f y) V volume := by
  rw [locallyIntegrableOn_iff hV.isLocallyClosed]
  intro K hKV hK
  have hc : IsCompact (K ∩ tsupport ψ) := hK.inter_right (isClosed_tsupport ψ)
  have h1 : IntegrableOn f (K ∩ tsupport ψ) volume :=
    hf.integrableOn_compact_subset (fun y hy => hs ⟨hy.2, hKV hy.1⟩) hc
  have h2 : IntegrableOn (fun y => f y * ψ y) (K ∩ tsupport ψ) volume :=
    h1.mul_continuousOn hψ.continuousOn hc
  have h3 : IntegrableOn (fun y => f y * ψ y) K volume :=
    h2.of_forall_diff_eq_zero hK.measurableSet fun y hy => by
      rw [image_eq_zero_of_nmem_tsupport (fun h => hy.2 ⟨hy.1, h⟩), mul_zero]
  simpa only [mul_comm] using h3

theorem WD.add {U : Set PlaneCoord} (hU : IsOpen U) {d : Fin 2}
    {f g f' g' : PlaneCoord → ι → ℝ} (h : WD U d f g) (h' : WD U d f' g') :
    WD U d (fun x i => f x i + f' x i) (fun x i => g x i + g' x i) := by
  intro i
  obtain ⟨hf, hg, ht⟩ := h i
  obtain ⟨hf', hg', ht'⟩ := h' i
  refine ⟨hf.add hf', hg.add hg', fun φ hφ => ?_⟩
  have a1 := integrable_deriv_test hf hφ (planeDir d)
  have a2 := integrable_deriv_test hf' hφ (planeDir d)
  have b1 := hφ.integrableOn_mul hU hg
  have b2 := hφ.integrableOn_mul hU hg'
  simp only [add_mul]
  rw [integral_add a1 a2, integral_add b1 b2, ht φ hφ, ht' φ hφ, neg_add]

theorem WD.smul {U : Set PlaneCoord} (hU : IsOpen U) {d : Fin 2}
    {f g : PlaneCoord → ι → ℝ} (h : WD U d f g) (c : ℝ) :
    WD U d (fun y i => c * f y i) (fun y i => c * g y i) := by
  intro i
  obtain ⟨hf, hg, ht⟩ := h i
  refine ⟨li_mul_of_tsupport hU continuous_const inter_subset_right hf,
    li_mul_of_tsupport hU continuous_const inter_subset_right hg, fun φ hφ => ?_⟩
  simp only [mul_assoc]
  rw [integral_mul_left, integral_mul_left, ht φ hφ, mul_neg]

theorem WD_const {U : Set PlaneCoord} (hU : IsOpen U) (d : Fin 2) (c : ι → ℝ) :
    WD U d (fun _ => c) (fun _ => 0) := by
  intro i
  have h := chartWeakDeriv_of_contDiffOn (U := U) hU (f := fun _ => c i) contDiffOn_const d
  have e : (fun x : PlaneCoord => fderiv ℝ (fun _ : PlaneCoord => c i) x (planeDir d)) =
      fun _ => (0 : ℝ) := by
    funext x; simp
  rw [e] at h
  exact h

theorem word_add {U : Set PlaneCoord} (hU : IsOpen U) : ∀ (w : List (Fin 2))
    {f g f' g' : PlaneCoord → ι → ℝ}, chartWeakCovWord U 0 w f g →
    chartWeakCovWord U 0 w f' g' →
    chartWeakCovWord U 0 w (fun x i => f x i + f' x i) (fun x i => g x i + g' x i)
  | [], f, g, f', g', h, h' => by
    have h0 : f =ᵐ[volume.restrict U] g := h
    have h0' : f' =ᵐ[volume.restrict U] g' := h'
    show (fun x i => f x i + f' x i) =ᵐ[volume.restrict U] fun x i => g x i + g' x i
    filter_upwards [h0, h0'] with x hx hx'
    simp only [hx, hx']
  | _ :: w, _, _, _, _, ⟨_, hw, hd⟩, ⟨_, hw', hd'⟩ =>
    ⟨_, word_add hU w hw hw', cov_iff.2 (WD.add hU (cov_iff.1 hd) (cov_iff.1 hd'))⟩

theorem word_const {U : Set PlaneCoord} (hU : IsOpen U) (c : ι → ℝ) : ∀ w : List (Fin 2),
    chartWeakCovWord U 0 w (fun _ => c) (fun _ => if w = [] then c else 0)
  | [] => EventuallyEq.rfl
  | d :: w => by
    refine ⟨_, word_const hU c w, cov_iff.2 ?_⟩
    have e : (fun _ : PlaneCoord => if d :: w = [] then c else (0 : ι → ℝ)) = fun _ => 0 := by
      funext _; exact if_neg (List.cons_ne_nil _ _)
    rw [e]
    exact WD_const hU d _

theorem word_aesm {U : Set PlaneCoord} : ∀ (w : List (Fin 2)) {f g : PlaneCoord → ι → ℝ},
    chartWeakCovWord U 0 w f g →
    (∀ i, AEStronglyMeasurable (fun y => f y i) (volume.restrict U)) →
    ∀ i, AEStronglyMeasurable (fun y => g y i) (volume.restrict U)
  | [], _, _, h, hf, i => (hf i).congr (ae_component h i)
  | _ :: _, _, _, ⟨_, _, hd⟩, _, i => ((cov_iff.1 hd) i).2.1.aestronglyMeasurable

/-! ### Affine point maps -/

set_option maxHeartbeats 600000 in
theorem WD.comp {W : Set PlaneCoord} (hW : IsOpen W) {d : Fin 2} {f g : PlaneCoord → ι → ℝ}
    (h : WD W d f g) (T : PlaneCoord ≃ₜ PlaneCoord) (hT : MeasurePreserving T volume volume)
    (ε : ℝ) (hd : ∀ y, HasFDerivAt T (ε • ContinuousLinearMap.id ℝ PlaneCoord) y)
    (hsm : ∀ m : ℕ, ContDiff ℝ m T.symm) :
    WD (T ⁻¹' W) d (fun y => f (T y)) (fun y i => ε * g (T y) i) := by
  intro i
  obtain ⟨hf, hg, ht⟩ := h i
  have hW' : IsOpen (T ⁻¹' W) := hW.preimage T.continuous
  have hli : ∀ q : PlaneCoord → ℝ, LocallyIntegrableOn q W volume →
      LocallyIntegrableOn (fun y => q (T y)) (T ⁻¹' W) volume := by
    intro q hq
    rw [locallyIntegrableOn_iff hW'.isLocallyClosed]
    intro K hKW hK
    have hi : IntegrableOn q (T '' K) volume :=
      hq.integrableOn_compact_subset (image_subset_iff.2 hKW) (hK.image T.continuous)
    have := (hT.integrableOn_comp_preimage T.measurableEmbedding).2 hi
    rw [preimage_image_eq K T.injective] at this
    exact this
  have hf' : LocallyIntegrableOn (fun y => f (T y) i) (T ⁻¹' W) volume :=
    hli (fun x => f x i) hf
  have hg0 : LocallyIntegrableOn (fun y => g (T y) i) (T ⁻¹' W) volume :=
    hli (fun x => g x i) hg
  have hg' : LocallyIntegrableOn (fun y => ε * g (T y) i) (T ⁻¹' W) volume :=
    li_mul_of_tsupport (U := T ⁻¹' W) (V := T ⁻¹' W) (ψ := fun _ => ε)
      (f := fun y => g (T y) i) hW' continuous_const inter_subset_right hg0
  refine ⟨hf', hg', fun φ hφ => ?_⟩
  obtain ⟨ψ, hψdef⟩ : ∃ ψ : PlaneCoord → ℝ, ψ = fun x => φ (T.symm x) := ⟨_, rfl⟩
  have hts : tsupport ψ ⊆ T.symm ⁻¹' tsupport φ := by
    refine closure_minimal (fun x hx => ?_) ((isClosed_tsupport φ).preimage T.symm.continuous)
    refine subset_tsupport φ ?_
    rw [hψdef] at hx
    exact hx
  have hψ : IsChartTestFunction W ψ := by
    refine ⟨fun m => ?_, ?_, fun x hx => ?_⟩
    · rw [hψdef]; exact (hφ.1 m).comp (hsm m)
    · rw [hψdef]; exact hφ.2.1.comp_homeomorph T.symm
    · have := hφ.2.2 (hts hx)
      simpa using this
  have hder : ∀ y, fderiv ℝ φ y (planeDir d) = ε * fderiv ℝ ψ (T y) (planeDir d) := by
    intro y
    have hψd : HasFDerivAt ψ (fderiv ℝ ψ (T y)) (T y) :=
      ((hψ.1 1).differentiable le_rfl (T y)).hasFDerivAt
    have hc := hψd.comp y (hd y)
    have e : ψ ∘ T = φ := funext fun z => by simp [hψdef]
    rw [e] at hc
    rw [hc.fderiv]
    simp
  have cv : ∀ F : PlaneCoord → ℝ, (∫ y in T ⁻¹' W, F (T y)) = ∫ x in W, F x := fun F =>
    hT.setIntegral_preimage_emb T.measurableEmbedding F W
  have e1 : (∫ y in T ⁻¹' W, f (T y) i * fderiv ℝ φ y (planeDir d)) =
      ε * ∫ x in W, f x i * fderiv ℝ ψ x (planeDir d) := by
    have s1 : (∫ y in T ⁻¹' W, f (T y) i * fderiv ℝ φ y (planeDir d)) =
        ∫ y in T ⁻¹' W, ε * (f (T y) i * fderiv ℝ ψ (T y) (planeDir d)) :=
      integral_congr_ae (Eventually.of_forall fun y => by
        show f (T y) i * fderiv ℝ φ y (planeDir d) =
          ε * (f (T y) i * fderiv ℝ ψ (T y) (planeDir d))
        rw [hder y]; ring)
    have s2 := cv (fun x => ε * (f x i * fderiv ℝ ψ x (planeDir d)))
    exact s1.trans (s2.trans (integral_mul_left ε _))
  have e2 : (∫ y in T ⁻¹' W, ε * g (T y) i * φ y) = ε * ∫ x in W, g x i * ψ x := by
    have s1 : (∫ y in T ⁻¹' W, ε * g (T y) i * φ y) =
        ∫ y in T ⁻¹' W, ε * (g (T y) i * ψ (T y)) :=
      integral_congr_ae (Eventually.of_forall fun y => by
        show ε * g (T y) i * φ y = ε * (g (T y) i * ψ (T y))
        have : ψ (T y) = φ y := by rw [hψdef]; simp
        rw [this]; ring)
    have s2 := cv (fun x => ε * (g x i * ψ x))
    exact s1.trans (s2.trans (integral_mul_left ε _))
  rw [e1, e2, ht ψ hψ]
  ring

theorem word_comp {W : Set PlaneCoord} (hW : IsOpen W) (T : PlaneCoord ≃ₜ PlaneCoord)
    (hT : MeasurePreserving T volume volume) (ε : ℝ)
    (hd : ∀ y, HasFDerivAt T (ε • ContinuousLinearMap.id ℝ PlaneCoord) y)
    (hsm : ∀ m : ℕ, ContDiff ℝ m T.symm) : ∀ (w : List (Fin 2)) {f g : PlaneCoord → ι → ℝ},
    chartWeakCovWord W 0 w f g →
    chartWeakCovWord (T ⁻¹' W) 0 w (fun y => f (T y)) (fun y i => ε ^ w.length * g (T y) i)
  | [], f, g, h => by
    have h0 : f =ᵐ[volume.restrict W] g := h
    have := (hT.restrict_preimage_emb T.measurableEmbedding W).quasiMeasurePreserving.ae_eq h0
    show (fun y => f (T y)) =ᵐ[volume.restrict (T ⁻¹' W)] fun y i => ε ^ 0 * g (T y) i
    filter_upwards [this] with y hy
    funext i
    rw [pow_zero, one_mul]
    exact congrFun hy i
  | d :: w, f, g, ⟨h, hw, hdh⟩ => by
    refine ⟨_, word_comp hW T hT ε hd hsm w hw, cov_iff.2 ?_⟩
    have h1 := (cov_iff.1 hdh).comp hW T hT ε hd hsm
    have h2 := h1.smul (hW.preimage T.continuous) (ε ^ w.length)
    refine h2.congr EventuallyEq.rfl (Eventually.of_forall fun y => ?_)
    funext i
    simp only [List.length_cons, pow_succ]
    ring

theorem word_shift {W : Set PlaneCoord} (hW : IsOpen W) (c : PlaneCoord) (w : List (Fin 2))
    {f g : PlaneCoord → ι → ℝ} (h : chartWeakCovWord W 0 w f g) :
    chartWeakCovWord ((fun y => y + c) ⁻¹' W) 0 w (fun y => f (y + c)) (fun y => g (y + c)) := by
  have := word_comp hW (Homeomorph.addRight c) (measurePreserving_add_right volume c) 1
    (fun y => by rw [one_smul]; exact (hasFDerivAt_id y).add_const c)
    (fun m => by
      rw [Homeomorph.addRight_symm]
      exact contDiff_id.add contDiff_const) w h
  simp only [one_pow, one_mul] at this
  exact this

theorem word_reflect {W : Set PlaneCoord} (hW : IsOpen W) (c : PlaneCoord) (w : List (Fin 2))
    {f g : PlaneCoord → ι → ℝ} (h : chartWeakCovWord W 0 w f g) :
    chartWeakCovWord ((fun y => c - y) ⁻¹' W) 0 w (fun y => f (c - y))
      (fun y i => (-1 : ℝ) ^ w.length * g (c - y) i) :=
  word_comp hW (Homeomorph.subLeft c) (Measure.measurePreserving_sub_left volume c) (-1)
    (fun y => ((hasFDerivAt_id y).const_sub c).congr_fderiv
      (ContinuousLinearMap.ext fun v => by simp))
    (fun m => by
      show ContDiff ℝ m fun x : PlaneCoord => -x + c
      exact contDiff_id.neg.add contDiff_const) w h

/-! ### Cutoffs -/

/-- Partial derivative of a scalar cutoff. -/
def pd (d : Fin 2) (χ : PlaneCoord → ℝ) : PlaneCoord → ℝ := fun y => fderiv ℝ χ y (planeDir d)

theorem contDiff_pd {χ : PlaneCoord → ℝ} (hχ : ContDiff ℝ ∞ χ) (d : Fin 2) :
    ContDiff ℝ ∞ (pd d χ) :=
  (hχ.fderiv_right (by simp)).clm_apply contDiff_const

theorem WD.cut {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V) {d : Fin 2}
    {f g : PlaneCoord → ι → ℝ} {χ : PlaneCoord → ℝ} (h : WD U d f g) (hχ : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ∩ V ⊆ U) :
    WD V d (fun y i => χ y * f y i) (fun y i => χ y * g y i + pd d χ y * f y i) := by
  intro i
  obtain ⟨hf, hg, ht⟩ := h i
  have hpc : Continuous (pd d χ) := (contDiff_pd hχ d).continuous
  have hps : tsupport (pd d χ) ∩ V ⊆ U := fun y hy =>
    hs ⟨tsupport_fderiv_dir_subset χ (planeDir d) hy.1, hy.2⟩
  have l1 := li_mul_of_tsupport hV hχ.continuous hs hf
  have l2 := li_mul_of_tsupport hV hχ.continuous hs hg
  have l3 := li_mul_of_tsupport hV hpc hps hf
  refine ⟨l1, l2.add l3, fun φ hφ => ?_⟩
  have hψ : IsChartTestFunction U (fun y => χ y * φ y) := by
    refine ⟨fun m => (hχ.of_le (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))).mul (hφ.1 m),
      hφ.2.1.mul_left, fun y hy => ?_⟩
    exact hs ⟨tsupport_mul_subset_left hy, hφ.2.2 (tsupport_mul_subset_right hy)⟩
  have hderiv : ∀ y, fderiv ℝ (fun y => χ y * φ y) y (planeDir d) =
      χ y * fderiv ℝ φ y (planeDir d) + pd d χ y * φ y := by
    intro y
    have h1 : DifferentiableAt ℝ χ y :=
      (hχ.differentiable (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) y
    have h2 : DifferentiableAt ℝ φ y := ((hφ.1 1).differentiable le_rfl) y
    rw [fderiv_mul h1 h2]
    simp [pd, mul_comm]
  have hmove : ∀ F : PlaneCoord → ℝ, (∀ x, x ∉ tsupport χ ∩ tsupport φ → F x = 0) →
      (∫ x in V, F x) = ∫ x in U, F x := by
    intro F hF
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => hF x fun h => hx (hφ.2.2 h.2)),
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => hF x fun h => hx (hs ⟨h.1, hφ.2.2 h.2⟩))]
  have hχ0 : ∀ x, x ∉ tsupport χ → χ x = 0 := fun x hx => image_eq_zero_of_nmem_tsupport hx
  have hp0 : ∀ x, x ∉ tsupport χ → pd d χ x = 0 := fun x hx =>
    image_eq_zero_of_nmem_tsupport (f := pd d χ)
      fun h => hx (tsupport_fderiv_dir_subset χ (planeDir d) h)
  have hφ0 : ∀ x, x ∉ tsupport φ → φ x = 0 := fun x hx => image_eq_zero_of_nmem_tsupport hx
  have hdφ0 : ∀ x, x ∉ tsupport φ → fderiv ℝ φ x (planeDir d) = 0 := fun x hx =>
    image_eq_zero_of_nmem_tsupport (f := fun x => fderiv ℝ φ x (planeDir d))
      fun h => hx (tsupport_fderiv_dir_subset φ (planeDir d) h)
  have i1 : IntegrableOn (fun x => f x i * (χ x * fderiv ℝ φ x (planeDir d))) U volume := by
    refine (integrable_mul_test hf ?_ ?_ ?_).integrableOn
    · exact hχ.continuous.mul (((hφ.1 1).continuous_fderiv le_rfl).clm_apply continuous_const)
    · exact ((hφ.2.1.fderiv ℝ).comp_left
        (g := fun L : PlaneCoord →L[ℝ] ℝ => L (planeDir d)) (by simp)).mul_left
    · exact fun y hy => hs ⟨tsupport_mul_subset_left hy, hφ.2.2
        (tsupport_fderiv_dir_subset φ (planeDir d) (tsupport_mul_subset_right hy))⟩
  have i2 : IntegrableOn (fun x => f x i * (pd d χ x * φ x)) U volume := by
    refine (integrable_mul_test hf ?_ ?_ ?_).integrableOn
    · exact hpc.mul (hφ.1 0).continuous
    · exact hφ.2.1.mul_left
    · exact fun y hy => hs ⟨tsupport_fderiv_dir_subset χ (planeDir d)
        (tsupport_mul_subset_left (f := pd d χ) hy), hφ.2.2 (tsupport_mul_subset_right hy)⟩
  have i3 : IntegrableOn (fun x => g x i * (χ x * φ x)) U volume := hψ.integrableOn_mul hU hg
  have key := ht _ hψ
  have eL : (∫ x in U, f x i * fderiv ℝ (fun y => χ y * φ y) x (planeDir d)) =
      (∫ x in U, f x i * (χ x * fderiv ℝ φ x (planeDir d))) +
        ∫ x in U, f x i * (pd d χ x * φ x) := by
    rw [← integral_add i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hderiv x]
    ring
  rw [eL] at key
  have e1 : (∫ x in V, χ x * f x i * fderiv ℝ φ x (planeDir d)) =
      ∫ x in U, f x i * (χ x * fderiv ℝ φ x (planeDir d)) := by
    rw [hmove _ fun x hx => ?_]
    · exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    · by_cases h : x ∈ tsupport χ
      · rw [hdφ0 x (fun h' => hx ⟨h, h'⟩), mul_zero]
      · rw [hχ0 x h, zero_mul, zero_mul]
  have e2 : (∫ x in V, (χ x * g x i + pd d χ x * f x i) * φ x) =
      (∫ x in U, g x i * (χ x * φ x)) + ∫ x in U, f x i * (pd d χ x * φ x) := by
    rw [hmove _ fun x hx => ?_, ← integral_add i3 i2]
    · exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    · by_cases h : x ∈ tsupport χ
      · rw [hφ0 x (fun h' => hx ⟨h, h'⟩), mul_zero]
      · rw [hχ0 x h, hp0 x h, zero_mul, zero_mul, add_zero, zero_mul]
  rw [e1, e2]
  linarith

/-! ### Leibniz jets -/

/-- The jet of `χ f`; the word is stored reversed (first letter of the list acts first). -/
def leibR : List (Fin 2) → (PlaneCoord → ℝ) → (List (Fin 2) → PlaneCoord → ι → ℝ) →
    PlaneCoord → ι → ℝ
  | [], χ, J => fun y i => χ y * J [] y i
  | d :: r, χ, J => fun y i => leibR r χ (fun w => J (w ++ [d])) y i + leibR r (pd d χ) J y i

theorem leib_jet {U V : Set PlaneCoord} (hU : IsOpen U) (hV : IsOpen V) :
    ∀ (r : List (Fin 2)) (χ : PlaneCoord → ℝ) (f : PlaneCoord → ι → ℝ)
      (J : List (Fin 2) → PlaneCoord → ι → ℝ), ContDiff ℝ ∞ χ → tsupport χ ∩ V ⊆ U →
      HasCovJet U 0 r.length f J →
      chartWeakCovWord V 0 r.reverse (fun y i => χ y * f y i) (leibR r χ J)
  | [], χ, f, J, _, hs, hJ => by
    have h0 : f =ᵐ[volume.restrict U] J [] := hJ [] le_rfl
    show (fun y i => χ y * f y i) =ᵐ[volume.restrict V] fun y i => χ y * J [] y i
    rw [Filter.EventuallyEq, ae_restrict_iff' hV.measurableSet]
    filter_upwards [(ae_restrict_iff' hU.measurableSet).1 h0] with y hy hyV
    funext i
    by_cases hc : χ y = 0
    · simp [hc]
    · rw [hy (hs ⟨subset_tsupport χ hc, hyV⟩)]
  | d :: r, χ, f, J, hχ, hs, hJ => by
    have hd : WD U d f (J [d]) := by
      obtain ⟨h, h1, h2⟩ := (word_snoc d [] f (J [d])).1 (hJ [d] (by simp))
      exact h1.congr EventuallyEq.rfl h2
    have hJ' : HasCovJet U 0 r.length (J [d]) (fun w => J (w ++ [d])) := by
      intro w hw
      obtain ⟨h, h1, h2⟩ := (word_snoc d w f _).1
        (hJ (w ++ [d]) (by simpa using hw))
      exact word_congr w h2 (WD.unique hU h1 hd) EventuallyEq.rfl
    have hps : tsupport (pd d χ) ∩ V ⊆ U := fun y hy =>
      hs ⟨tsupport_fderiv_dir_subset χ (planeDir d) hy.1, hy.2⟩
    rw [List.reverse_cons]
    refine (word_snoc d r.reverse _ _).2 ⟨_, hd.cut hU hV hχ hs, ?_⟩
    exact word_add hV r.reverse (leib_jet hU hV r χ (J [d]) _ hχ hs hJ')
      (leib_jet hU hV r (pd d χ) f J (contDiff_pd hχ d) hps
        (fun w hw => hJ w (le_trans hw (by simp))))

/-- Iterated partial derivative of a cutoff. -/
def dword : List (Fin 2) → (PlaneCoord → ℝ) → PlaneCoord → ℝ
  | [], χ => χ
  | d :: r, χ => dword r (pd d χ)

/-- All derivatives of order at most `n` are bounded by `M`. -/
def DB (n : ℕ) (χ : PlaneCoord → ℝ) (M : ℝ) : Prop :=
  ∀ r : List (Fin 2), r.length ≤ n → ∀ y, |dword r χ y| ≤ M

theorem DB.nonneg {n : ℕ} {χ : PlaneCoord → ℝ} {M : ℝ} (h : DB n χ M) : 0 ≤ M :=
  (abs_nonneg _).trans (h [] (Nat.zero_le _) 0)

theorem leibR_bound : ∀ (r : List (Fin 2)) (χ : PlaneCoord → ℝ)
    (J : List (Fin 2) → PlaneCoord → ι → ℝ) (y : PlaneCoord) (i : ι) (M B : ℝ),
    DB r.length χ M → 0 ≤ B → (∀ w : List (Fin 2), w.length ≤ r.length → |J w y i| ≤ B) →
    |leibR r χ J y i| ≤ 2 ^ r.length * M * B
  | [], χ, J, y, i, M, B, hM, _, h => by
    simp only [leibR, abs_mul, List.length_nil, pow_zero, one_mul]
    exact mul_le_mul (hM [] le_rfl y) (h [] le_rfl) (abs_nonneg _) hM.nonneg
  | d :: r, χ, J, y, i, M, B, hM, hB, h => by
    have h1 := leibR_bound r χ (fun w => J (w ++ [d])) y i M B
      (fun s hs => hM s (le_trans hs (by simp))) hB (fun w hw => h _ (by simpa using hw))
    have h2 := leibR_bound r (pd d χ) J y i M B
      (fun s hs z => hM (d :: s) (by simpa using hs) z) hB
      (fun w hw => h w (le_trans hw (by simp)))
    simp only [leibR, List.length_cons, pow_succ]
    exact (abs_add _ _).trans (by linarith)

theorem leibR_zero : ∀ (r : List (Fin 2)) (χ : PlaneCoord → ℝ)
    (J : List (Fin 2) → PlaneCoord → ι → ℝ) (y : PlaneCoord) (i : ι),
    y ∉ tsupport χ → leibR r χ J y i = 0
  | [], χ, J, y, i, h => by simp [leibR, image_eq_zero_of_nmem_tsupport h]
  | d :: r, χ, J, y, i, h => by
    have h' : y ∉ tsupport (pd d χ) := fun hh =>
      h (tsupport_fderiv_dir_subset χ (planeDir d) hh)
    simp [leibR, leibR_zero r χ _ y i h, leibR_zero r (pd d χ) J y i h']

/-! ### Cutoffs depending on the longitudinal coordinate only -/

/-- `h (y 1 - s)`. -/
def prof (h : ℝ → ℝ) (s : ℝ) : PlaneCoord → ℝ := fun y => h (y 1 - s)

theorem contDiff_prof {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (s : ℝ) : ContDiff ℝ ∞ (prof h s) :=
  hh.comp (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).sub contDiff_const)

theorem pd_prof {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (s : ℝ) (d : Fin 2) :
    pd d (prof h s) = if d = 1 then prof (deriv h) s else fun _ => 0 := by
  funext y
  have h1 : HasFDerivAt (fun y : PlaneCoord => y 1 - s)
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.sub_const s
  have h2 : HasDerivAt h (deriv h (y 1 - s)) (y 1 - s) :=
    (hh.differentiable (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)) _).hasDerivAt
  have e : fderiv ℝ (prof h s) y =
      deriv h (y 1 - s) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) :=
    (h2.comp_hasFDerivAt y h1).fderiv
  simp only [pd, e]
  fin_cases d <;> simp [planeDir, prof]

theorem dword_zero : ∀ (r : List (Fin 2)) (y : PlaneCoord), dword r (fun _ => 0) y = 0
  | [], _ => rfl
  | d :: r, y => by
    have : pd d (fun _ : PlaneCoord => (0 : ℝ)) = fun _ => 0 := by
      funext z; simp [pd]
    rw [dword, this, dword_zero r y]

theorem dword_prof : ∀ (r : List (Fin 2)) (h : ℝ → ℝ), ContDiff ℝ ∞ h → ∀ (s : ℝ)
    (y : PlaneCoord), |dword r (prof h s) y| ≤ |iteratedDeriv r.length h (y 1 - s)|
  | [], h, _, s, y => by simp [dword, prof]
  | d :: r, h, hh, s, y => by
    rw [dword, pd_prof hh]
    split
    · refine (dword_prof r (deriv h) (contDiff_infty_iff_deriv.1 hh).2 s y).trans_eq ?_
      rw [List.length_cons, iteratedDeriv_succ']
    · rw [dword_zero]; simp

theorem abs_iteratedDeriv_const_le (m : ℕ) (c x : ℝ) :
    |iteratedDeriv m (fun _ : ℝ => c) x| ≤ |c| := by
  have hz : ∀ m, iteratedDeriv m (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
    intro m
    induction m with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ', show deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 by funext; simp, ih]
  cases m with
  | zero => simp
  | succ m =>
    rw [iteratedDeriv_succ', show deriv (fun _ : ℝ => c) = fun _ => 0 by funext; simp, hz]
    simp

/-- A smooth function which is constant outside `[-1, 1]` has bounded derivatives. -/
theorem bounded_iteratedDeriv {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {α β : ℝ}
    (hl : ∀ x, x < -1 → h x = α) (hr : ∀ x, 1 < x → h x = β) (k : ℕ) :
    ∃ M, ∀ m ≤ k, ∀ x, |iteratedDeriv m h x| ≤ M := by
  have key : ∀ m : ℕ, ∃ M, 0 ≤ M ∧ ∀ x, |iteratedDeriv m h x| ≤ M := by
    intro m
    have hc : Continuous (iteratedDeriv m h) :=
      hh.continuous_iteratedDeriv m (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤))
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
      hc.continuousOn
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨by norm_num, by norm_num⟩)
    refine ⟨C + |α| + |β|, by positivity, fun x => ?_⟩
    have ha := abs_nonneg α
    have hb := abs_nonneg β
    by_cases h1 : x < -2
    · have e : h =ᶠ[𝓝 x] fun _ => α := by
        filter_upwards [Iio_mem_nhds (show x < -1 by linarith)] with z hz
        exact hl z hz
      rw [e.iteratedDeriv_eq]
      exact (abs_iteratedDeriv_const_le m α x).trans (by linarith)
    by_cases h2 : 2 < x
    · have e : h =ᶠ[𝓝 x] fun _ => β := by
        filter_upwards [Ioi_mem_nhds (show 1 < x by linarith)] with z hz
        exact hr z hz
      rw [e.iteratedDeriv_eq]
      exact (abs_iteratedDeriv_const_le m β x).trans (by linarith)
    have := hC x ⟨not_lt.1 h1, not_lt.1 h2⟩
    rw [Real.norm_eq_abs] at this
    linarith
  choose M h0 hM using key
  exact ⟨∑ m ∈ Finset.range (k + 1), M m, fun m hm x => (hM m x).trans
    (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_range.2 (Nat.lt_succ_of_le hm)))⟩

theorem DB_prof {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) {k : ℕ} {M : ℝ}
    (hM : ∀ m ≤ k, ∀ x, |iteratedDeriv m h x| ≤ M) (s : ℝ) : DB k (prof h s) M :=
  fun r hr y => (dword_prof r h hh s y).trans (hM _ hr _)

theorem tsupport_prof_le {h : ℝ → ℝ} {s : ℝ} (hh : ∀ x, 1 ≤ x → h x = 0) :
    tsupport (prof h s) ⊆ {y : PlaneCoord | y 1 ≤ s + 1} := by
  refine closure_minimal (fun y hy => ?_)
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous continuous_const)
  by_contra hc
  have hc' : s + 1 < y 1 := not_le.1 hc
  exact hy (hh _ (by linarith))

theorem tsupport_prof_ge {h : ℝ → ℝ} {s : ℝ} (hh : ∀ x, x ≤ -1 → h x = 0) :
    tsupport (prof h s) ⊆ {y : PlaneCoord | s - 1 ≤ y 1} := by
  refine closure_minimal (fun y hy => ?_)
    (isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)
  by_contra hc
  have hc' : y 1 < s - 1 := not_le.1 hc
  exact hy (hh _ (by linarith))

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits

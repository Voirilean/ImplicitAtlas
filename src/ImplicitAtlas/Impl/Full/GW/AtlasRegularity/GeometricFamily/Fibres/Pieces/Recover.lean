import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Ordered
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Basic

noncomputable section
open scoped Manifold ContDiff ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibresSpaces ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open Set Topology Filter MeasureTheory AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

variable {ι : Type} [Fintype ι] {U V : Set PlaneCoord} {k : ℕ} {f : Raw ι} {J : Jets ι}

-- Scalar restrictions and a.e. invariance adapted from EL/SobolevChartCalculus/Locality.
private theorem deriv_restrict {U V : Set PlaneCoord} (hV : IsOpen V) (hU : IsOpen U)
    (h : V ⊆ U) {v : PlaneCoord} {f g : PlaneCoord → ℝ} (hd : chartWeakDeriv U v f g) :
    chartWeakDeriv V v f g := by
  obtain ⟨hf, hg, hid⟩ := hd
  refine ⟨hf.mono_set h, hg.mono_set h, fun φ hφ => ?_⟩
  have hφU : IsChartTestFunction U φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans h⟩
  have e1 : (∫ x in U, f x * (fderiv ℝ φ x) v) = ∫ x in V, f x * (fderiv ℝ φ x) v := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hU.measurableSet h fun x hx => ?_
    have : fderiv ℝ φ x = 0 := by
      by_contra hh
      exact hx.2 (hφ.2.2 (support_fderiv_subset ℝ hh))
    simp [this]
  have e2 : (∫ x in U, g x * φ x) = ∫ x in V, g x * φ x := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hU.measurableSet h fun x hx => ?_
    have : φ x = 0 := image_eq_zero_of_nmem_tsupport fun hh => hx.2 (hφ.2.2 hh)
    simp [this]
  rw [← e1, ← e2]
  exact hid φ hφU

private theorem word_restrict {U V : Set PlaneCoord} (hV : IsOpen V) (hU : IsOpen U) (h : V ⊆ U) :
    ∀ (w : List PlaneCoord) (f g : PlaneCoord → ℝ), chartWeakDerivWord U w f g →
      chartWeakDerivWord V w f g
  | [], f, g, hw => show f =ᵐ[volume.restrict V] g from ae_restrict_of_ae_restrict_of_subset h hw
  | _ :: w, f, _, ⟨k, hk, hd⟩ =>
    ⟨k, word_restrict hV hU h w f k hk, deriv_restrict hV hU h hd⟩

private theorem locInt_congr {U : Set PlaneCoord} {f f' : PlaneCoord → ℝ}
    (hf : LocallyIntegrableOn f U volume) (h : f =ᵐ[volume.restrict U] f') :
    LocallyIntegrableOn f' U volume := by
  intro x hx
  obtain ⟨s, hs, hint⟩ := hf x hx
  refine ⟨s ∩ U, inter_mem hs self_mem_nhdsWithin,
    (hint.mono_set inter_subset_left).congr_fun_ae ?_⟩
  exact ae_restrict_of_ae_restrict_of_subset inter_subset_right h

private theorem deriv_congr {U : Set PlaneCoord} {v : PlaneCoord} {f f' g g' : PlaneCoord → ℝ}
    (hd : chartWeakDeriv U v f g) (hf : f =ᵐ[volume.restrict U] f')
    (hg : g =ᵐ[volume.restrict U] g') : chartWeakDeriv U v f' g' := by
  refine ⟨locInt_congr hd.1 hf, locInt_congr hd.2.1 hg, fun φ hφ => ?_⟩
  have e1 : (∫ x in U, f' x * (fderiv ℝ φ x) v) = ∫ x in U, f x * (fderiv ℝ φ x) v := by
    refine integral_congr_ae ?_
    filter_upwards [hf] with x hx
    rw [hx]
  have e2 : (∫ x in U, g' x * φ x) = ∫ x in U, g x * φ x := by
    refine integral_congr_ae ?_
    filter_upwards [hg] with x hx
    rw [hx]
  rw [e1, e2]
  exact hd.2.2 φ hφ


lemma restrictChart {g : PlaneCoord → ℝ} (ho : IsOpen U) (hv : IsOpen V)
    (hs : V ⊆ U) (h : IsChartSobolev U k 2 g) : IsChartSobolev V k 2 g := by
  obtain ⟨G,hG⟩ := h
  exact ⟨G, fun a ha => ⟨word_restrict hv ho hs _ _ _ (hG a ha).1,
    (hG a ha).2.mono_measure (Measure.restrict_mono hs le_rfl)⟩⟩

lemma restrictWord {g : Raw ι} {w : List (Fin 2)} (ho : IsOpen U) (hv : IsOpen V)
    (hs : V ⊆ U) (h : chartWeakCovWord U 0 w f g) : chartWeakCovWord V 0 w f g := by
  induction w generalizing g with
  | nil => exact ae_restrict_of_ae_restrict_of_subset hs h
  | cons e w ih =>
    obtain ⟨a,ha,hda⟩ := h
    exact ⟨a,ih ha,derive_iff.mpr fun i => deriv_restrict hv ho hs (derive_iff.mp hda i)⟩

lemma stepJet (ho : IsOpen U) (h : HasCovJet U 0 k f J)
    (e : Fin 2) (w : List (Fin 2)) (hw : w.length < k) (i : ι) :
    chartWeakDeriv U (planeDir e) (fun x => J w x i) (fun x => J (e :: w) x i) := by
  obtain ⟨a,ha,hda⟩ := h (e :: w) hw
  exact deriv_congr (derive_iff.mp hda i)
    ((wordUnique ho w ha (h w hw.le)).fun_comp (fun v => v i)) EventuallyEq.rfl

abbrev SmallOpen (U : Set PlaneCoord) :=
  {W : Set PlaneCoord // IsOpen W ∧ IsChartRelCompact W U}

lemma smallSubset (W : SmallOpen U) : W.val ⊆ U := subset_closure.trans W.property.2.2

lemma localDeriv (ho : IsOpen U) {v : PlaneCoord} {a b : PlaneCoord → ℝ}
    (h : ∀ W : SmallOpen U, chartWeakDeriv W.val v a b) : chartWeakDeriv U v a b := by
  have hi : ∀ u : PlaneCoord → ℝ, (∀ W : SmallOpen U, LocallyIntegrableOn u W.val volume) →
      LocallyIntegrableOn u U volume := by
    intro u hu
    rw [locallyIntegrableOn_iff ho.isLocallyClosed]
    intro K hKU hK
    obtain ⟨W, hw, hs, hc, hcomp⟩ := exists_open_between_and_isCompact_closure hK ho hKU
    exact (locallyIntegrableOn_iff hw.isLocallyClosed).mp (hu ⟨W,hw,hcomp,hc⟩) K hs hK
  refine ⟨hi _ fun W => (h W).1, hi _ fun W => (h W).2.1, fun φ hφ => ?_⟩
  obtain ⟨W, hw, hs, hc, hcomp⟩ := exists_open_between_and_isCompact_closure
    (show IsCompact (tsupport φ) from hφ.2.1) ho hφ.2.2
  have hsub : W ⊆ U := subset_closure.trans hc
  have e1 : (∫ x in U, a x * (fderiv ℝ φ x) v) = ∫ x in W, a x * (fderiv ℝ φ x) v := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero ho.measurableSet hsub fun x hx => ?_
    have : fderiv ℝ φ x = 0 := by
      by_contra hh
      exact hx.2 (hs (support_fderiv_subset ℝ hh))
    simp [this]
  have e2 : (∫ x in U, b x * φ x) = ∫ x in W, b x * φ x := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero ho.measurableSet hsub fun x hx => ?_
    have : φ x = 0 := image_eq_zero_of_nmem_tsupport fun hh => hx.2 (hs hh)
    simp [this]
  rw [e1, e2]
  exact (h ⟨W,hw,hcomp,hc⟩).2.2 φ ⟨hφ.1,hφ.2.1,hs⟩

open TopologicalSpace

lemma smallCover (ho : IsOpen U) :
    ∃ (α : Type) (_ : Countable α) (W : α → SmallOpen U), ∀ x ∈ U, ∃ i, x ∈ (W i).val := by
  let B := countableBasis PlaneCoord
  let A := {s : Set PlaneCoord | s ∈ B ∧ IsChartRelCompact s U}
  have hc : A.Countable := (countable_countableBasis PlaneCoord).mono fun _ h => h.1
  have hb := isBasis_countableBasis PlaneCoord
  refine ⟨A, hc.to_subtype, fun s => ⟨s.val,hb.isOpen s.property.1,s.property.2⟩, ?_⟩
  intro x hx
  obtain ⟨W,hw,hxw,hwU,hcW⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := x)) ho (singleton_subset_iff.mpr hx)
  obtain ⟨s,hs,hxs,hsW⟩ := hb.mem_nhds_iff.mp (hw.mem_nhds (hxw (mem_singleton x)))
  exact ⟨⟨s,hs,hcW.of_isClosed_subset isClosed_closure (closure_mono hsW),
    (closure_mono hsW).trans hwU⟩,hxs⟩

lemma glueOrdered (ho : IsOpen U) (hf : IsChartSobolevLocVec U k 2 f) :
    ∃ G, HasCovJet U 0 k f G := by
  classical
  have hex : ∀ W : SmallOpen U, ∃ G, HasCovJet W.val 0 k f G := by
    intro W
    obtain ⟨G,hG,_⟩ := (ordered_iff W.property.1).mpr
      (fun i => hf i W.val W.property.1 W.property.2)
    exact ⟨G,hG⟩
  choose G hG using hex
  obtain ⟨α,hα,W,hcov⟩ := smallCover ho
  let pick (x : PlaneCoord) (h : x ∈ U) := (hcov x h).choose
  let H : Jets ι := fun a x => if hx : x ∈ U then G (W (pick x hx)) a x else 0
  have he : ∀ (V : SmallOpen U) (a : List (Fin 2)), a.length ≤ k →
      H a =ᵐ[volume.restrict V.val] G V a := by
    intro V a ha
    have hh : ∀ᵐ x ∂volume, ∀ i : α, x ∈ (W i).val ∩ V.val → G (W i) a x = G V a x := by
      refine ae_all_iff.mpr fun i => ?_
      have hi := (W i).property.1.inter V.property.1
      apply (ae_restrict_iff' hi.measurableSet).mp
      exact wordUnique hi a
        (restrictWord (W i).property.1 hi inter_subset_left (hG _ a ha))
        (restrictWord V.property.1 hi inter_subset_right (hG V a ha))
    rw [EventuallyEq, ae_restrict_iff' V.property.1.measurableSet]
    filter_upwards [hh] with x hx hv
    have hu := smallSubset V hv
    simp only [H, dif_pos hu]
    exact hx _ ⟨(hcov x hu).choose_spec,hv⟩
  refine ⟨H, fun a ha => ?_⟩
  induction a with
  | nil =>
    have hh : ∀ᵐ x ∂volume, ∀ i : α, x ∈ (W i).val → f x = H [] x := by
      refine ae_all_iff.mpr fun i => (ae_restrict_iff' (W i).property.1.measurableSet).mp ?_
      have h0 : f =ᵐ[volume.restrict (W i).val] G (W i) [] := hG _ [] ha
      exact h0.trans (he _ [] ha).symm
    change f =ᵐ[volume.restrict U] H []
    rw [EventuallyEq, ae_restrict_iff' ho.measurableSet]
    filter_upwards [hh] with x hx hu using hx _ (hcov x hu).choose_spec
  | cons e w ih =>
    have hw : w.length < k := ha
    refine ⟨H w, ih hw.le, derive_iff.mpr fun i => localDeriv ho fun V => ?_⟩
    exact deriv_congr (stepJet V.property.1 (hG V) e w hw i)
      ((he V w hw.le).symm.fun_comp (fun u => u i))
      ((he V (e :: w) ha).symm.fun_comp (fun u => u i))

lemma prescribeJet {D : Set PlaneCoord} (ho : IsOpen U) (hd : IsOpen D) (hs : D ⊆ U)
    (hf : IsChartSobolevLocVec U k 2 f) (hJ : HasCovJet D 0 k f J) :
    ∃ K, HasCovJet U 0 k f K ∧ ∀ w, w.length ≤ k → EqOn (K w) (J w) D := by
  classical
  obtain ⟨G,hG⟩ := glueOrdered ho hf
  let K : Jets ι := fun w => D.piecewise (J w) (G w)
  have he : ∀ w : List (Fin 2), w.length ≤ k → G w =ᵐ[volume.restrict U] K w := by
    intro w hw
    have h := wordUnique hd w (restrictWord ho hd hs (hG w hw)) (hJ w hw)
    have heq := (ae_restrict_iff' hd.measurableSet).mp h
    apply ae_restrict_of_ae
    filter_upwards [heq] with x hx
    by_cases hxd : x ∈ D
    · simpa [K,hxd] using hx hxd
    · simp [K,hxd]
  refine ⟨K, ?_, fun w _ x hx => by simp [K,hx]⟩
  intro w hw
  cases w with
  | nil =>
    have h : f =ᵐ[volume.restrict U] G [] := hG [] hw
    exact h.trans (he [] hw)
  | cons e w =>
    have hw' : w.length < k := hw
    exact ⟨G w, hG w hw'.le, derive_iff.mpr fun i =>
      deriv_congr (stepJet ho hG e w hw' i) EventuallyEq.rfl
        ((he (e :: w) hw).fun_comp (fun u => u i))⟩

open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus

lemma localFromCover (h : ∀ x ∈ U, ∃ W : Set PlaneCoord,
    x ∈ W ∧ IsOpen W ∧ IsChartSobolevVec W k 2 f) : IsChartSobolevLocVec U k 2 f := by
  classical
  choose W hx ho hs using fun x : U => h x x.property
  intro i V hv hrel
  have hcov : closure V ⊆ ⋃ x : U, W x :=
    fun x h => mem_iUnion.mpr ⟨⟨x,hrel.2 h⟩,hx _⟩
  obtain ⟨t,ht⟩ := hrel.1.elim_finite_subcover W ho hcov
  have hc : V ⊆ ⋃ x : t, W x.val := by
    intro x h
    obtain ⟨y,hy⟩ := mem_iUnion.mp (ht (subset_closure h))
    obtain ⟨hyt,hy⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨⟨y,hyt⟩,hy⟩
  exact (finiteCover t V hv (fun x => W x.val) (fun x => ho _) hc k 2
    ⟨by norm_num,by norm_num⟩ (fun _ y => f y i) (fun x => hs x.val i)
    _ (fun _ => EventuallyEq.rfl)).1

theorem recover : Recover ι k := by
  intro U f ho h D hd hs J hJ
  refine prescribeJet ho hd hs (localFromCover ?_) hJ
  intro z hz
  obtain ⟨W,V,Φ,Ψ,M,g,hzW,_,htr,hM,hg,he⟩ := h z hz
  obtain ⟨hW,hV,hΦ,hΨ,hl,hr,hdΦ,hdΨ⟩ := htr
  have him : Φ '' W = V := Set.Subset.antisymm hΦ.image_subset
    fun y hy => ⟨Ψ y,hΨ hy,hr hy⟩
  have hinv : HasSmoothChartInverse W Φ := by
    rw [HasSmoothChartInverse,him]
    exact ⟨hV,Ψ,fun n => (contDiffOn_infty.mp hdΨ) n,hl⟩
  obtain ⟨A,ha,hza,hcl,hc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := z)) hW (singleton_subset_iff.mpr hzW)
  have hrel : IsChartRelCompact A W := ⟨hc,hcl⟩
  have hp : IsSobolevExponent 2 := ⟨by norm_num,by norm_num⟩
  obtain ⟨_,_,T,ht,hrelT,_,hpull⟩ := pullback ι W V hW hV Φ
    (fun n => (contDiffOn_infty.mp hdΦ) n) hΦ hinv k 2 hp A ha hrel
  obtain ⟨_,_,hmul⟩ := matrixMultiplier ι W hW M (fun n => (contDiffOn_infty.mp hM) n)
    k 2 hp A ha hrel
  have hprod := (hmul _ (hpull g (fun i => hg i T ht hrelT)).1).1
  refine ⟨A,hza (mem_singleton z),ha,fun i => ?_⟩
  have heq : (fun x => (M x).mulVec (g (Φ x)) i) =ᵐ[volume.restrict A]
      (fun x => f x i) := (ae_restrict_iff' ha.measurableSet).mpr
    (ae_of_all _ fun x hx => congrFun (he (hcl (subset_closure hx))).symm i)
  exact (aeInvariant A ha k 2 hp _ _ heq (hprod i)).1

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces

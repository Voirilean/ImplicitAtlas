import ImplicitAtlas.Specs.Full.EL.SobolevLegality
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.ChartChange
import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.JetNorm

/-! Locality of the chart Sobolev spaces for finite open covers (Pardon arXiv:1309.2370v6,
B.1.6 and B.4).  Weak derivative jets on the members of the cover agree on overlaps, so they glue
to a jet on `U`; the integration by parts identities follow from a smooth partition of unity. -/

noncomputable section

namespace ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus

open MeasureTheory Set Filter
open scoped ENNReal Manifold ContDiff Topology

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

private theorem test_fderiv {U : Set PlaneCoord} {φ : PlaneCoord → ℝ}
    (hφ : IsChartTestFunction U φ) (v : PlaneCoord) :
    IsChartTestFunction U (fun x => fderiv ℝ φ x v) := by
  have hsupp : tsupport (fun x => fderiv ℝ φ x v) ⊆ tsupport φ :=
    closure_minimal (fun x hx => support_fderiv_subset ℝ fun h => hx (by simp [h]))
      (isClosed_tsupport φ)
  refine ⟨fun m => ?_, hφ.2.1.fderiv_apply (𝕜 := ℝ) v, hsupp.trans hφ.2.2⟩
  exact ((hφ.1 (m + 1)).fderiv_right (m := (m : WithTop ℕ∞))
    (by exact_mod_cast le_rfl)).clm_apply contDiff_const

variable {ι : Type} [Fintype ι]

/-- Weak derivatives are local: the identity on each member of an open cover gives it on `U`. -/
private theorem deriv_local {U : Set PlaneCoord} (hU : IsOpen U) (W : ι → Set PlaneCoord)
    (hW : ∀ i, IsOpen (W i)) (hcov : U ⊆ ⋃ i, W i) {v : PlaneCoord} {f g : PlaneCoord → ℝ}
    (h : ∀ i, chartWeakDeriv (W i ∩ U) v f g) : chartWeakDeriv U v f g := by
  have loc : ∀ u : PlaneCoord → ℝ, (∀ i, LocallyIntegrableOn u (W i ∩ U) volume) →
      LocallyIntegrableOn u U volume := by
    intro u hu x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
    have := hu i x ⟨hi, hx⟩
    rwa [nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds ((hW i).mem_nhds hi))] at this
  have hf := loc f fun i => (h i).1
  have hg := loc g fun i => (h i).2.1
  refine ⟨hf, hg, fun φ hφ => ?_⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, PlaneCoord)
    (isClosed_tsupport φ) W hW (hφ.2.2.trans hcov)
  set ψ : ι → PlaneCoord → ℝ := fun i x => ρ i x * φ x with hψ
  have hψt : ∀ i, IsChartTestFunction (W i ∩ U) (ψ i) := by
    intro i
    have hs : ContDiff ℝ ∞ (ρ i) := contMDiff_iff_contDiff.1 (ρ i).contMDiff
    refine ⟨fun m => ((contDiff_infty.1 hs) m).mul (hφ.1 m), hφ.2.1.mul_left, subset_inter ?_ ?_⟩
    · exact tsupport_mul_subset_left.trans (hρ i)
    · exact tsupport_mul_subset_right.trans hφ.2.2
  have hψU : ∀ i, IsChartTestFunction U (ψ i) := fun i =>
    ⟨(hψt i).1, (hψt i).2.1, (hψt i).2.2.trans inter_subset_right⟩
  have hsum : φ = fun x => ∑ i, ψ i x := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · have h1 := ρ.sum_eq_one hx
      rw [finsum_eq_sum_of_fintype] at h1
      simp only [hψ, ← Finset.sum_mul, h1, one_mul]
    · simp [hψ, image_eq_zero_of_nmem_tsupport hx]
  have hdiff : ∀ i x, DifferentiableAt ℝ (ψ i) x := fun i x =>
    (((hψt i).1 1).differentiable le_rfl) x
  have hfd : ∀ x, fderiv ℝ φ x v = ∑ i, fderiv ℝ (ψ i) x v := by
    intro x
    conv_lhs => rw [hsum]
    rw [fderiv_sum fun i _ => hdiff i x, ContinuousLinearMap.sum_apply]
  have I1 : ∀ i, IntegrableOn (fun x => f x * fderiv ℝ (ψ i) x v) U volume := fun i =>
    (test_fderiv (hψU i) v).integrableOn_mul hU hf
  have I2 : ∀ i, IntegrableOn (fun x => g x * ψ i x) U volume := fun i =>
    (hψU i).integrableOn_mul hU hg
  have key : ∀ i, (∫ x in U, f x * fderiv ℝ (ψ i) x v) = -∫ x in U, g x * ψ i x := by
    intro i
    have e1 : (∫ x in U, f x * fderiv ℝ (ψ i) x v) =
        ∫ x in W i ∩ U, f x * fderiv ℝ (ψ i) x v := by
      refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hU.measurableSet inter_subset_right
        fun x hx => ?_
      have : fderiv ℝ (ψ i) x = 0 := by
        by_contra hh
        exact hx.2 ((hψt i).2.2 (support_fderiv_subset ℝ hh))
      simp [this]
    have e2 : (∫ x in U, g x * ψ i x) = ∫ x in W i ∩ U, g x * ψ i x := by
      refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hU.measurableSet inter_subset_right
        fun x hx => ?_
      have : ψ i x = 0 := image_eq_zero_of_nmem_tsupport fun hh => hx.2 ((hψt i).2.2 hh)
      simp [this]
    rw [e1, e2]
    exact (h i).2.2 (ψ i) (hψt i)
  calc (∫ x in U, f x * fderiv ℝ φ x v)
      = ∫ x in U, ∑ i, f x * fderiv ℝ (ψ i) x v := by
        congr 1
        funext x
        rw [hfd x, Finset.mul_sum]
    _ = ∑ i, ∫ x in U, f x * fderiv ℝ (ψ i) x v := integral_finset_sum _ fun i _ => I1 i
    _ = ∑ i, -∫ x in U, g x * ψ i x := Finset.sum_congr rfl fun i _ => key i
    _ = -∑ i, ∫ x in U, g x * ψ i x := Finset.sum_neg_distrib
    _ = -∫ x in U, ∑ i, g x * ψ i x := by
        rw [integral_finset_sum _ fun i _ => I2 i]
    _ = -∫ x in U, g x * φ x := by
        congr 2
        funext x
        rw [← Finset.mul_sum]
        exact congrArg (g x * ·) (congrFun hsum x).symm

/-- A disjoint measurable refinement of the cover, restricted to `U`. -/
private theorem exists_pieces (U : Set PlaneCoord) (hU : IsOpen U) (W : ι → Set PlaneCoord)
    (hW : ∀ i, IsOpen (W i)) (hcov : U ⊆ ⋃ i, W i) :
    ∃ A : ι → Set PlaneCoord, (∀ i, MeasurableSet (A i)) ∧ (∀ i, A i ⊆ W i ∩ U) ∧
      (∀ x ∈ U, ∃ i, x ∈ A i) ∧ ∀ i j x, x ∈ A i → x ∈ A j → i = j := by
  classical
  set e := Fintype.equivFin ι with he
  refine ⟨fun i => (W i ∩ U) \ ⋃ j, ⋃ (_ : e j < e i), W j, fun i => ?_, fun i => diff_subset,
    fun x hx => ?_, fun i j x hi hj => ?_⟩
  · exact ((hW i).inter hU).measurableSet.diff
      (isOpen_iUnion fun j => isOpen_iUnion fun _ => hW j).measurableSet
  · obtain ⟨i0, hi0⟩ := mem_iUnion.1 (hcov hx)
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun i => x ∈ W i) e
      ⟨i0, by simpa using hi0⟩
    refine ⟨i, ⟨(Finset.mem_filter.1 hi).2, hx⟩, fun hmem => ?_⟩
    simp only [mem_iUnion] at hmem
    obtain ⟨j, hj, hxj⟩ := hmem
    exact absurd (hmin j (by simpa using hxj)) (not_le.2 hj)
  · rcases lt_trichotomy (e i) (e j) with h | h | h
    · exact absurd (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨h, hi.1.1⟩⟩) hj.2
    · exact e.injective h
    · exact absurd (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨h, hj.1.1⟩⟩) hi.2

/-- Functions agreeing on overlaps glue almost everywhere. -/
private theorem exists_glue (U : Set PlaneCoord) (hU : IsOpen U) (W : ι → Set PlaneCoord)
    (hW : ∀ i, IsOpen (W i)) (hcov : U ⊆ ⋃ i, W i) (G : ι → PlaneCoord → ℝ)
    (hG : ∀ i j, G i =ᵐ[volume.restrict (W i ∩ W j)] G j) :
    ∃ H : PlaneCoord → ℝ, ∀ i, H =ᵐ[volume.restrict (W i ∩ U)] G i := by
  classical
  obtain ⟨A, -, hAs, hAc, hAd⟩ := exists_pieces U hU W hW hcov
  refine ⟨fun x => ∑ j, (A j).indicator (G j) x, fun i => ?_⟩
  have h1 : ∀ᵐ x ∂volume, ∀ j, x ∈ W i ∩ W j → G i x = G j x :=
    eventually_all.2 fun j =>
      (ae_restrict_iff' ((hW i).inter (hW j)).measurableSet).1 (hG i j)
  rw [EventuallyEq, ae_restrict_iff' ((hW i).inter hU).measurableSet]
  filter_upwards [h1] with x hx hxi
  obtain ⟨j, hj⟩ := hAc x hxi.2
  rw [Finset.sum_eq_single j]
  · rw [indicator_of_mem hj]
    exact (hx j ⟨hxi.1, (hAs j hj).1⟩).symm
  · exact fun l _ hl => indicator_of_not_mem (fun hxl => hl (hAd l j x hxl hj)) _
  · exact fun h => absurd (Finset.mem_univ _) h

private theorem glue_lp (U : Set PlaneCoord) (hU : IsOpen U) (W : ι → Set PlaneCoord)
    (hW : ∀ i, IsOpen (W i)) (hcov : U ⊆ ⋃ i, W i) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (H : PlaneCoord → ℝ) (G : ι → PlaneCoord → ℝ)
    (hH : ∀ i, H =ᵐ[volume.restrict (W i ∩ U)] G i)
    (hG : ∀ i, Memℒp (G i) p (volume.restrict (W i))) :
    Memℒp H p (volume.restrict U) ∧
      eLpNorm H p (volume.restrict U) ≤ ∑ i, eLpNorm (G i) p (volume.restrict (W i)) := by
  classical
  obtain ⟨A, hAm, hAs, hAc, hAd⟩ := exists_pieces U hU W hW hcov
  have hle : ∀ i, (volume.restrict U).restrict (A i) ≤ volume.restrict (W i) := by
    intro i
    rw [Measure.restrict_restrict (hAm i)]
    exact Measure.restrict_mono (inter_subset_left.trans ((hAs i).trans inter_subset_left)) le_rfl
  have hmem : ∀ i, Memℒp ((A i).indicator (G i)) p (volume.restrict U) := fun i =>
    (memℒp_indicator_iff_restrict (hAm i)).2 ((hG i).mono_measure (hle i))
  have heq : H =ᵐ[volume.restrict U] ∑ i, (A i).indicator (G i) := by
    have h1 : ∀ᵐ x ∂volume, ∀ i, x ∈ W i ∩ U → H x = G i x :=
      eventually_all.2 fun i => (ae_restrict_iff' ((hW i).inter hU).measurableSet).1 (hH i)
    rw [EventuallyEq, ae_restrict_iff' hU.measurableSet]
    filter_upwards [h1] with x hx hxU
    obtain ⟨j, hj⟩ := hAc x hxU
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · rw [indicator_of_mem hj]
      exact hx j (hAs j hj)
    · exact fun l _ hl => indicator_of_not_mem (fun hxl => hl (hAd l j x hxl hj)) _
    · exact fun h => absurd (Finset.mem_univ _) h
  have hsum : Memℒp (∑ i, (A i).indicator (G i)) p (volume.restrict U) :=
    memℒp_finset_sum' _ fun i _ => hmem i
  refine ⟨(memℒp_congr_ae heq).2 hsum, ?_⟩
  rw [eLpNorm_congr_ae heq]
  refine (eLpNorm_sum_le (fun i _ => (hmem i).1) hp).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [eLpNorm_indicator_eq_eLpNorm_restrict (hAm i)]
  exact eLpNorm_mono_measure _ (hle i)

/-- Weak derivatives along a word, known on every member of the cover, exist on `U`. -/
private theorem glue_word (U : Set PlaneCoord) (hU : IsOpen U) (W : ι → Set PlaneCoord)
    (hW : ∀ i, IsOpen (W i)) (hcov : U ⊆ ⋃ i, W i) (f : PlaneCoord → ℝ) :
    ∀ (w : List PlaneCoord) (g G : ι → PlaneCoord → ℝ),
      (∀ i, chartWeakDerivWord (W i) w (g i) (G i)) →
      (∀ i, f =ᵐ[volume.restrict (W i)] g i) →
      ∃ H, chartWeakDerivWord U w f H ∧ ∀ i, H =ᵐ[volume.restrict (W i ∩ U)] G i
  | [], g, G, hw, hf => by
    refine ⟨f, show f =ᵐ[volume.restrict U] f from EventuallyEq.rfl, fun i => ?_⟩
    exact ae_restrict_of_ae_restrict_of_subset inter_subset_left ((hf i).trans (hw i))
  | v :: w, g, G, hw, hf => by
    choose k hk hd using hw
    obtain ⟨H', hH', hagree⟩ := glue_word U hU W hW hcov f w g k hk hf
    have compat : ∀ i j, G i =ᵐ[volume.restrict (W i ∩ W j)] G j := by
      intro i j
      have ho := (hW i).inter (hW j)
      have h1 : f =ᵐ[volume.restrict (W i ∩ W j)] g i :=
        ae_restrict_of_ae_restrict_of_subset inter_subset_left (hf i)
      have h2 : f =ᵐ[volume.restrict (W i ∩ W j)] g j :=
        ae_restrict_of_ae_restrict_of_subset inter_subset_right (hf j)
      have hfg : g i =ᵐ[volume.restrict (W i ∩ W j)] g j := h1.symm.trans h2
      exact weakWordUnique_ae _ ho (v :: w) (g i) (g j) (G i) (G j) hfg
        (word_restrict ho (hW i) inter_subset_left (v :: w) _ _ ⟨k i, hk i, hd i⟩)
        (word_restrict ho (hW j) inter_subset_right (v :: w) _ _ ⟨k j, hk j, hd j⟩)
    obtain ⟨H, hH⟩ := exists_glue U hU W hW hcov G compat
    refine ⟨H, ⟨H', hH', deriv_local hU W hW hcov fun i => ?_⟩, hH⟩
    exact deriv_congr (deriv_restrict ((hW i).inter hU) (hW i) inter_subset_left (hd i))
      (hagree i).symm (hH i).symm

/-- Locality of `W^{k,p}` for finite open covers. -/
theorem finiteCover :
    ∀ (ι : Type) [Fintype ι] (U : Set PlaneCoord), IsOpen U →
      ∀ W : ι → Set PlaneCoord, (∀ i, IsOpen (W i)) → U ⊆ ⋃ i, W i →
      ∀ k : ℕ, ∀ p : ℝ≥0∞, IsSobolevExponent p →
      ∀ g : ι → PlaneCoord → ℝ, (∀ i, IsChartSobolev (W i) k p (g i)) →
      ∀ f : PlaneCoord → ℝ, (∀ i, f =ᵐ[volume.restrict (W i)] g i) →
        IsChartSobolev U k p f ∧ ∃ C : ι → ℝ, (∀ i, 0 < C i) ∧
          chartSobolevNorm U k p f ≤ ∑ i, C i * chartSobolevNorm (W i) k p (g i) := by
  intro ι _ U hU W hW hcov k p hp g hg f hf
  choose G hG using hg
  have ex : ∀ ab, ∃ H : PlaneCoord → ℝ, ab ∈ chartMultiIndices k →
      chartWeakDerivMulti U ab f H ∧ ∀ i, H =ᵐ[volume.restrict (W i ∩ U)] G i ab := by
    intro ab
    by_cases h : ab ∈ chartMultiIndices k
    · obtain ⟨H, h1, h2⟩ := glue_word U hU W hW hcov f (chartDirectionWord ab) g
        (fun i => G i ab) (fun i => (hG i ab h).1) hf
      exact ⟨H, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose H hH using ex
  have hlp : ∀ ab ∈ chartMultiIndices k, Memℒp (H ab) p (volume.restrict U) ∧
      eLpNorm (H ab) p (volume.restrict U) ≤
        ∑ i, eLpNorm (G i ab) p (volume.restrict (W i)) := fun ab hab =>
    glue_lp U hU W hW hcov hp.1.le (H ab) (fun i => G i ab) (hH ab hab).2
      (fun i => (hG i ab hab).2)
  have hjet : HasChartWeakJet U k p f H := fun ab hab => ⟨(hH ab hab).1, (hlp ab hab).1⟩
  set N : ℝ := ((chartMultiIndices k).card : ℝ) with hN
  refine ⟨⟨H, hjet⟩, fun _ => N + 1, fun _ => by positivity, ?_⟩
  have normU : chartSobolevNorm U k p f = (chartJetNormPow U k p H ^ (1 / p.toReal)).toReal := by
    unfold chartSobolevNorm chartSobolevENorm
    rw [weakJetNormAgreement_ae U hU k p f H hjet]
  have normW : ∀ i, chartSobolevNorm (W i) k p (g i) =
      (chartJetNormPow (W i) k p (G i) ^ (1 / p.toReal)).toReal := by
    intro i
    unfold chartSobolevNorm chartSobolevENorm
    rw [weakJetNormAgreement_ae (W i) (hW i) k p (g i) (G i) (hG i)]
  have hcomp : ∀ i, ∀ ab ∈ chartMultiIndices k,
      (eLpNorm (G i ab) p (volume.restrict (W i))).toReal ≤
        chartSobolevNorm (W i) k p (g i) := by
    intro i ab hab
    rw [normW i]
    exact (SobolevChartBanach.jetNormBounds (W i) (hW i) k p hp (G i)
      (fun ab hab => (hG i ab hab).2)).1 ab hab
  have hH' : ∀ ab ∈ chartMultiIndices k, (eLpNorm (H ab) p (volume.restrict U)).toReal ≤
      ∑ i, chartSobolevNorm (W i) k p (g i) := by
    intro ab hab
    have hfin : ∀ i ∈ Finset.univ, eLpNorm (G i ab) p (volume.restrict (W i)) ≠ ∞ :=
      fun i _ => (hG i ab hab).2.eLpNorm_ne_top
    calc (eLpNorm (H ab) p (volume.restrict U)).toReal
        ≤ (∑ i, eLpNorm (G i ab) p (volume.restrict (W i))).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_lt_top.2 fun i hi => (hfin i hi).lt_top).ne
            (hlp ab hab).2
      _ = ∑ i, (eLpNorm (G i ab) p (volume.restrict (W i))).toReal := ENNReal.toReal_sum hfin
      _ ≤ ∑ i, chartSobolevNorm (W i) k p (g i) :=
          Finset.sum_le_sum fun i _ => hcomp i ab hab
  have hnonneg : 0 ≤ ∑ i, chartSobolevNorm (W i) k p (g i) :=
    Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg
  calc chartSobolevNorm U k p f
      = (chartJetNormPow U k p H ^ (1 / p.toReal)).toReal := normU
    _ ≤ ∑ ab ∈ chartMultiIndices k, (eLpNorm (H ab) p (volume.restrict U)).toReal :=
        (SobolevChartBanach.jetNormBounds U hU k p hp H (fun ab hab => (hlp ab hab).1)).2
    _ ≤ ∑ _ab ∈ chartMultiIndices k, ∑ i, chartSobolevNorm (W i) k p (g i) :=
        Finset.sum_le_sum hH'
    _ = N * ∑ i, chartSobolevNorm (W i) k p (g i) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N + 1) * ∑ i, chartSobolevNorm (W i) k p (g i) :=
        mul_le_mul_of_nonneg_right (by linarith) hnonneg
    _ = ∑ i, (N + 1) * chartSobolevNorm (W i) k p (g i) := Finset.mul_sum _ _ _

end ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus

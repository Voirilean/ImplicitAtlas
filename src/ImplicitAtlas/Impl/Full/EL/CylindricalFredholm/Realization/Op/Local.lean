import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization.Extension.Basic

/-!
# Local nature of weak derivatives

A function which has a weak derivative near every point of an open set of the plane has a weak
derivative on the whole set, and the weak equation of a first order operator with smooth
coefficients follows from the existence of the weak first derivatives.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op

open MeasureTheory Set Filter
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Normalization
  (extWd_unique extWd_congr)
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.CompactFredholm.Regularity
  (deriv_restrict)
open scoped ENNReal Topology ContDiff Manifold

/-- Differentiating a test function in a fixed direction gives a test function. -/
theorem test_fderiv {U : Set PlaneCoord} {φ : PlaneCoord → ℝ}
    (hφ : IsChartTestFunction U φ) (v : PlaneCoord) :
    IsChartTestFunction U (fun x => fderiv ℝ φ x v) := by
  have hsupp : tsupport (fun x => fderiv ℝ φ x v) ⊆ tsupport φ :=
    closure_minimal (fun x hx => support_fderiv_subset ℝ fun h => hx (by simp [h]))
      (isClosed_tsupport φ)
  refine ⟨fun m => ?_, hφ.2.1.fderiv_apply (𝕜 := ℝ) v, hsupp.trans hφ.2.2⟩
  exact ((hφ.1 (m + 1)).fderiv_right (m := (m : WithTop ℕ∞))
    (by exact_mod_cast le_rfl)).clm_apply contDiff_const

/-- Weak derivatives are local: the identity on each member of a finite open cover gives it on
`U`. -/
private theorem deriv_local_finite {ι : Type*} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U)
    (W : ι → Set PlaneCoord) (hW : ∀ i, IsOpen (W i)) (hcov : U ⊆ ⋃ i, W i)
    {v : PlaneCoord} {f g : PlaneCoord → ℝ}
    (h : ∀ i, chartWeakDeriv (W i ∩ U) v f g)
    (hf : LocallyIntegrableOn f U volume) (hg : LocallyIntegrableOn g U volume) :
    ∀ φ : PlaneCoord → ℝ, IsChartTestFunction U φ →
      (∫ x in U, f x * (fderiv ℝ φ x) v) = -(∫ x in U, g x * φ x) := by
  intro φ hφ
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

/-- A function with a weak derivative near every point of an open set has one on the set. -/
theorem weakDeriv_of_local {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    {f : PlaneCoord → ℝ}
    (h : ∀ x ∈ U, ∃ W : Set PlaneCoord, IsOpen W ∧ x ∈ W ∧ W ⊆ U ∧
      ∃ g, chartWeakDeriv W v f g) :
    ∃ g, chartWeakDeriv U v f g := by
  classical
  rcases U.eq_empty_or_nonempty with hUe | ⟨x0, hx0⟩
  · refine ⟨0, ?_, ?_, fun φ hφ => ?_⟩
    · subst hUe; exact fun x hx => hx.elim
    · subst hUe; exact fun x hx => hx.elim
    · subst hUe; simp
  choose W hWo hxW hWU g hg using h
  obtain ⟨T, hT, hTu⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : U => W x.1 x.2) (fun x => hWo x.1 x.2)
  have hTne : T.Nonempty := by
    have : x0 ∈ ⋃ i, ⋃ (_ : i ∈ T), W i.1 i.2 := by
      rw [hTu]
      exact mem_iUnion.2 ⟨⟨x0, hx0⟩, hxW x0 hx0⟩
    simp only [mem_iUnion] at this
    obtain ⟨i, hi, _⟩ := this
    exact ⟨i, hi⟩
  obtain ⟨e, he⟩ := hT.exists_eq_range hTne
  set V : ℕ → Set PlaneCoord := fun n => W (e n).1 (e n).2 with hV
  set G : ℕ → PlaneCoord → ℝ := fun n => g (e n).1 (e n).2 with hG
  have hVo : ∀ n, IsOpen (V n) := fun n => hWo _ _
  have hVU : ∀ n, V n ⊆ U := fun n => hWU _ _
  have hGd : ∀ n, chartWeakDeriv (V n) v f (G n) := fun n => hg _ _
  have hcov : U ⊆ ⋃ n, V n := by
    intro x hx
    have : x ∈ ⋃ i, ⋃ (_ : i ∈ T), W i.1 i.2 := by
      rw [hTu]
      exact mem_iUnion.2 ⟨⟨x, hx⟩, hxW x hx⟩
    simp only [mem_iUnion] at this
    obtain ⟨i, hi, hxi⟩ := this
    rw [he] at hi
    obtain ⟨n, rfl⟩ := hi
    exact mem_iUnion.2 ⟨n, hxi⟩
  set A : ℕ → Set PlaneCoord := fun n => V n \ ⋃ m ∈ Finset.range n, V m with hA
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    (hVo n).measurableSet.diff
      (Finset.measurableSet_biUnion _ fun m _ => (hVo m).measurableSet)
  have hAV : ∀ n, A n ⊆ V n := fun n => diff_subset
  have hAd : ∀ n m x, x ∈ A n → x ∈ A m → n = m := by
    intro n m x hn hm
    rcases lt_trichotomy n m with hlt | heq | hlt
    · exact absurd (mem_iUnion₂.2 ⟨n, Finset.mem_range.2 hlt, hn.1⟩) hm.2
    · exact heq
    · exact absurd (mem_iUnion₂.2 ⟨m, Finset.mem_range.2 hlt, hm.1⟩) hn.2
  have hAc : ∀ x n, x ∈ V n → ∃ m, x ∈ A m := by
    intro x n hn
    have hex : ∃ m, x ∈ V m := ⟨n, hn⟩
    refine ⟨Nat.find hex, Nat.find_spec hex, fun hmem => ?_⟩
    obtain ⟨m, hm, hxm⟩ := mem_iUnion₂.1 hmem
    exact Nat.find_min hex (Finset.mem_range.1 hm) hxm
  set H : PlaneCoord → ℝ := fun x => ∑' n, (A n).indicator (G n) x with hH
  have hHA : ∀ n x, x ∈ A n → H x = G n x := by
    intro n x hx
    rw [hH]
    simp only
    rw [tsum_eq_single n]
    · exact indicator_of_mem hx _
    · exact fun m hm => indicator_of_not_mem (fun hxm => hm (hAd m n x hxm hx)) _
  have hHG : ∀ n, H =ᵐ[volume.restrict (V n)] G n := by
    intro n
    have compat : ∀ᵐ x ∂volume, ∀ m, x ∈ V m ∩ V n → G m x = G n x := by
      refine ae_all_iff.2 fun m => ?_
      have ho := (hVo m).inter (hVo n)
      have h1 := deriv_restrict ho (hVo m) inter_subset_left (hGd m)
      have h2 := deriv_restrict ho (hVo n) inter_subset_right (hGd n)
      exact (ae_restrict_iff' ho.measurableSet).1 (extWd_unique ho h1 h2)
    rw [EventuallyEq, ae_restrict_iff' (hVo n).measurableSet]
    filter_upwards [compat] with x hx hxn
    obtain ⟨m, hm⟩ := hAc x n hxn
    rw [hHA m x hm]
    exact hx m ⟨hAV m hm, hxn⟩
  have hdn : ∀ n, chartWeakDeriv (V n) v f H := fun n =>
    extWd_congr (hGd n) EventuallyEq.rfl (hHG n).symm
  have loc : ∀ u : PlaneCoord → ℝ, (∀ n, LocallyIntegrableOn u (V n) volume) →
      LocallyIntegrableOn u U volume := by
    intro u hu x hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hcov hx)
    have h1 := hu n x hn
    rw [(hVo n).nhdsWithin_eq hn] at h1
    exact h1.filter_mono nhdsWithin_le_nhds
  have hf : LocallyIntegrableOn f U volume := loc f fun n => (hdn n).1
  have hHint : LocallyIntegrableOn H U volume := loc H fun n => (hdn n).2.1
  refine ⟨H, hf, hHint, fun φ hφ => ?_⟩
  obtain ⟨s, hs⟩ := hφ.2.1.elim_finite_subcover V hVo (hφ.2.2.trans hcov)
  set U' : Set PlaneCoord := ⋃ n ∈ s, V n with hU'
  have hU'o : IsOpen U' := isOpen_biUnion fun n _ => hVo n
  have hU'U : U' ⊆ U := iUnion₂_subset fun n _ => hVU n
  have hφ' : IsChartTestFunction U' φ := ⟨hφ.1, hφ.2.1, hs⟩
  have key := deriv_local_finite (ι := s) hU'o (fun n => V n.1) (fun n => hVo n.1)
    (by
      intro x hx
      obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.1 hx
      exact mem_iUnion.2 ⟨⟨n, hn⟩, hxn⟩)
    (v := v) (f := f) (g := H)
    (fun n => by
      have : V n.1 ∩ U' = V n.1 :=
        inter_eq_left.2 (subset_biUnion_of_mem (u := V) n.2)
      rw [this]
      exact hdn n.1)
    (hf.mono_set hU'U) (hHint.mono_set hU'U) φ hφ'
  have e1 : (∫ x in U, f x * (fderiv ℝ φ x) v) = ∫ x in U', f x * (fderiv ℝ φ x) v := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hU.measurableSet hU'U fun x hx => ?_
    have : fderiv ℝ φ x = 0 := by
      by_contra hh
      exact hx.2 (hφ'.2.2 (support_fderiv_subset ℝ hh))
    simp [this]
  have e2 : (∫ x in U, H x * φ x) = ∫ x in U', H x * φ x := by
    refine setIntegral_eq_of_subset_of_forall_diff_eq_zero hU.measurableSet hU'U fun x hx => ?_
    have : φ x = 0 := image_eq_zero_of_nmem_tsupport fun hh => hx.2 (hφ'.2.2 hh)
    simp [this]
  rw [e1, e2]
  exact key

end ImplicitAtlas.Impl.Full.EL.CylindricalFredholm.Realization.Op

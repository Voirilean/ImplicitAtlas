import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich.Order
import ImplicitAtlas.Impl.Full.EL.SobolevChartCalculus.Basic
import ImplicitAtlas.Impl.Full.EL.SobolevSectionsBanach.Algebra

/-!
Multiplication by a smooth compactly supported cutoff on the chart Sobolev spaces
(Evans C.4--C.5; Pardon B.4 and Remark C.4.2).

The Leibniz rule bounds `χ f` on a relatively compact neighbourhood `W` of the support of `χ`.
On the whole domain the product is weakly differentiable by locality, and every jet of it vanishes
off the support of `χ`, so its norm on the domain is at most its norm on `W`.  The constant is the
constant of the Leibniz rule and does not depend on `f`.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich

open MeasureTheory Set
open scoped ENNReal
open ImplicitAtlas.Full.EL

private theorem cutoff_deriv_restrict {U V : Set PlaneCoord} (hVU : V ⊆ U) {v : PlaneCoord}
    {f g : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g) : chartWeakDeriv V v f g := by
  refine ⟨h.1.mono_set hVU, h.2.1.mono_set hVU, fun φ hφ => ?_⟩
  have hφU : IsChartTestFunction U φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hVU⟩
  have h0 : ∀ x, x ∉ V → φ x = 0 := fun x hx =>
    image_eq_zero_of_nmem_tsupport fun hm => hx (hφ.2.2 hm)
  have h1 : ∀ x, x ∉ V → fderiv ℝ φ x = 0 := fun x hx => by
    by_contra hne
    exact hx (hφ.2.2 (support_fderiv_subset ℝ hne))
  have hV1 : ∀ x, x ∉ V → f x * (fderiv ℝ φ x) v = 0 := fun x hx => by simp [h1 x hx]
  have hV2 : ∀ x, x ∉ V → g x * φ x = 0 := fun x hx => by simp [h0 x hx]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hV1,
    setIntegral_eq_integral_of_forall_compl_eq_zero hV2,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
      fun x hx => hV1 x fun hm => hx (hVU hm),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U)
      fun x hx => hV2 x fun hm => hx (hVU hm)]
  exact h.2.2 φ hφU

private theorem cutoff_word_restrict {U V : Set PlaneCoord} (hVU : V ⊆ U)
    (w : List PlaneCoord) {f g : PlaneCoord → ℝ} (h : chartWeakDerivWord U w f g) :
    chartWeakDerivWord V w f g := by
  induction w generalizing g with
  | nil =>
    change f =ᵐ[volume.restrict U] g at h
    exact ae_restrict_of_ae_restrict_of_subset hVU h
  | cons v w ih =>
    obtain ⟨f', hw, hv⟩ := h
    exact ⟨f', ih hw, cutoff_deriv_restrict hVU hv⟩

private theorem cutoff_jet_restrict {U V : Set PlaneCoord} (hVU : V ⊆ U) {k : ℕ} {p : ℝ≥0∞}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ} (h : HasChartWeakJet U k p f G) :
    HasChartWeakJet V k p f G := fun ab hab =>
  ⟨cutoff_word_restrict hVU _ (h ab hab).1,
    (h ab hab).2.mono_measure (Measure.restrict_mono hVU le_rfl)⟩

private theorem cutoff_word_zero {V : Set PlaneCoord} {f : PlaneCoord → ℝ}
    (hf : f =ᵐ[volume.restrict V] fun _ => 0) :
    ∀ w : List PlaneCoord, chartWeakDerivWord V w f (fun _ => 0)
  | [] => hf
  | v :: w =>
    ⟨fun _ => 0, cutoff_word_zero hf w, locallyIntegrable_zero.locallyIntegrableOn V,
      locallyIntegrable_zero.locallyIntegrableOn V, fun φ _ => by simp⟩

theorem chartSobolevNorm_cutoff_le_core :
    ∀ (U : Set PlaneCoord) (hU : IsOpen U) (χ : PlaneCoord → ℝ)
    (hχ : ∀ m : ℕ, ContDiff ℝ m χ) (hs : HasCompactSupport χ) (hsub : tsupport χ ⊆ U)
    {k k' : ℕ} (hk' : k' ≤ k) {p : ℝ≥0∞} (hp : IsSobolevExponent p),
    ∃ C : ℝ, ∀ f : PlaneCoord → ℝ, IsChartSobolev U k p f →
      IsChartSobolev U k' p (fun x => χ x * f x) ∧
        chartSobolevNorm U k' p (fun x => χ x * f x) ≤ C * chartSobolevNorm U k p f := by
  intro U hU χ hχ hs hsub k k' hk' p hp
  have hq : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp.1).ne' hp.2.ne
  have hK : IsCompact (tsupport χ) := hs
  obtain ⟨W, hWo, hKW, hWU, hWc⟩ := exists_open_between_and_isCompact_closure hK hU hsub
  have hVU : W ⊆ U := subset_closure.trans hWU
  have hV'o : IsOpen (U \ tsupport χ) := hU.sdiff (isClosed_tsupport χ)
  have hM : ∀ r : ℕ, ContDiffOn ℝ r (fun x (_ : Unit) (_ : Unit) => χ x) U := fun r =>
    contDiffOn_pi.2 fun _ => contDiffOn_pi.2 fun _ => (hχ r).contDiffOn
  obtain ⟨C₀, hC₀, h₀⟩ :=
    ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.chartCalculus.2.2.1 Unit U hU
      (fun x => Matrix.of fun _ _ => χ x) hM k p hp W hWo ⟨hWc, hWU⟩
  refine ⟨C₀, fun f hf => ?_⟩
  obtain ⟨F, hF⟩ := hf
  have hfW : IsChartSobolevVec W k p (fun x (_ : Unit) => f x) := fun _ =>
    ⟨F, cutoff_jet_restrict hVU hF⟩
  obtain ⟨hgv, hnv⟩ := h₀ _ hfW
  have e : (fun x => (Matrix.of fun (_ : Unit) (_ : Unit) => χ x).mulVec (fun _ => f x)) =
      fun x (_ : Unit) => χ x * f x := by
    funext x i
    simp [Matrix.mulVec, Matrix.dotProduct]
  rw [e] at hgv hnv
  simp only [chartSobolevNormVec, Finset.univ_unique, Finset.sum_singleton] at hnv
  have hgW : IsChartSobolev W k p (fun x => χ x * f x) := hgv ()
  have hvanish : (fun x => χ x * f x) =ᵐ[volume.restrict (U \ tsupport χ)] fun _ => 0 :=
    ae_restrict_of_forall_mem hV'o.measurableSet fun x hx => by
      simp [image_eq_zero_of_nmem_tsupport hx.2]
  have hz : HasChartWeakJet (U \ tsupport χ) k' p (fun x => χ x * f x) (fun _ _ => 0) :=
    fun _ _ => ⟨cutoff_word_zero hvanish _, zero_memℒp⟩
  obtain ⟨hgk', hk'W⟩ := chartSobolevNorm_mono_order hWo hk' hp hgW
  have hgU : IsChartSobolev U k' p (fun x => χ x * f x) := by
    refine (ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus.chartCalculus.2.2.2 Bool U hU
      (fun b => cond b W (U \ tsupport χ)) (fun b => by cases b <;> assumption) ?_ k' p hp
      (fun b => cond b (fun x => χ x * f x) (fun _ => 0)) (fun b => ?_)
      (fun x => χ x * f x) (fun b => ?_)).1
    · intro x hx
      by_cases h : x ∈ tsupport χ
      · exact mem_iUnion.2 ⟨true, hKW h⟩
      · exact mem_iUnion.2 ⟨false, hx, h⟩
    · cases b
      · exact ⟨fun _ _ => 0, fun _ _ =>
          ⟨cutoff_word_zero (Filter.EventuallyEq.refl _ _) _, zero_memℒp⟩⟩
      · exact hgk'
    · cases b
      · exact hvanish
      · exact Filter.EventuallyEq.refl _ _
  refine ⟨hgU, ?_⟩
  obtain ⟨H, hH⟩ := hgU
  have hHW : HasChartWeakJet W k' p (fun x => χ x * f x) H := cutoff_jet_restrict hVU hH
  have hHV : HasChartWeakJet (U \ tsupport χ) k' p (fun x => χ x * f x) H :=
    cutoff_jet_restrict diff_subset hH
  have hzero : chartJetNormPow (U \ tsupport χ) k' p H = 0 := by
    rw [← weakJetNormAgreement_ae _ hV'o k' p _ H hHV]
    refine le_antisymm ((iInf₂_le _ hz).trans (le_of_eq ?_)) zero_le'
    simp [chartJetNormPow, ENNReal.zero_rpow_of_pos hq]
  have hle : chartSobolevNormPow U k' p (fun x => χ x * f x) ≤
      chartSobolevNormPow W k' p (fun x => χ x * f x) := by
    rw [weakJetNormAgreement_ae U hU k' p _ H hH, weakJetNormAgreement_ae W hWo k' p _ H hHW]
    refine le_trans (b := chartJetNormPow W k' p H + chartJetNormPow (U \ tsupport χ) k' p H)
      ?_ (by rw [hzero, add_zero])
    unfold chartJetNormPow
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ab _ => ?_
    refine le_trans (lintegral_mono_set fun x hx => ?_) (lintegral_union_le _ _ _)
    by_cases h : x ∈ tsupport χ
    · exact Or.inl (hKW h)
    · exact Or.inr ⟨hx, h⟩
  have hfinW : chartSobolevNormPow W k' p (fun x => χ x * f x) ≠ ⊤ :=
    chartSobolevNormPow_ne_top_of_isChartSobolev hp hgk'
  have hstep : chartSobolevNorm U k' p (fun x => χ x * f x) ≤
      chartSobolevNorm W k' p (fun x => χ x * f x) := by
    unfold chartSobolevNorm chartSobolevENorm
    exact ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfinW)
      (ENNReal.rpow_le_rpow hle (by positivity))
  refine hstep.trans (hk'W.trans (hnv.trans ?_))
  exact mul_le_mul_of_nonneg_left
    (ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra.chartSobolevNorm_restrict hVU
      ⟨F, hF⟩) hC₀.le

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Elliptic.Cylindrical.Rellich

end

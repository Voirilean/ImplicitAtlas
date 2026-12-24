import ImplicitAtlas.Impl.Full.EL.SobolevChartBanach.Basic

/-!
Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
pseudo-holomorphic curves*, B.1 (B.1.6) and B.4: the elementary algebraic facts about the local
Sobolev norms and about Sobolev sections: restriction to a smaller domain, linearity, the triangle
inequality, homogeneity and definiteness of the chart norm, and the resulting facts for sections
of a bundle.
-/

noncomputable section

namespace ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra

open MeasureTheory
open scoped ENNReal
open ImplicitAtlas.Full.EL.Impl.SobolevChartBanach

/-! ### Restriction to a smaller domain -/

/-- Integrals against a function vanishing outside `W` do not depend on the domain containing
`W`. -/
private theorem setIntegral_eq_of_vanish {W : Set PlaneCoord} {h : PlaneCoord → ℝ}
    (hh : ∀ x, x ∉ W → h x = 0) : ∫ x in W, h x = ∫ x, h x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero hh

private theorem weakDeriv_restrict {U V : Set PlaneCoord} (hVU : V ⊆ U) {v : PlaneCoord}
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
  rw [setIntegral_eq_of_vanish hV1, setIntegral_eq_of_vanish hV2,
    ← setIntegral_eq_of_vanish (W := U) fun x hx => hV1 x fun hm => hx (hVU hm),
    ← setIntegral_eq_of_vanish (W := U) fun x hx => hV2 x fun hm => hx (hVU hm)]
  exact h.2.2 φ hφU

private theorem weakWord_restrict {U V : Set PlaneCoord} (hVU : V ⊆ U) (w : List PlaneCoord)
    {f g : PlaneCoord → ℝ} (h : chartWeakDerivWord U w f g) : chartWeakDerivWord V w f g := by
  induction w generalizing g with
  | nil =>
    change f =ᵐ[volume.restrict U] g at h
    exact ae_restrict_of_ae_restrict_of_subset hVU h
  | cons v w ih =>
    obtain ⟨f', hw, hv⟩ := h
    exact ⟨f', ih hw, weakDeriv_restrict hVU hv⟩

private theorem jet_restrict {U V : Set PlaneCoord} (hVU : V ⊆ U) {k : ℕ} {p : ℝ≥0∞}
    {f : PlaneCoord → ℝ} {G : ℕ × ℕ → PlaneCoord → ℝ} (h : HasChartWeakJet U k p f G) :
    HasChartWeakJet V k p f G := fun ab hab =>
  ⟨weakWord_restrict hVU _ (h ab hab).1,
    (h ab hab).2.mono_measure (Measure.restrict_mono hVU le_rfl)⟩

private theorem jetPow_mono {U V : Set PlaneCoord} (hVU : V ⊆ U) (k : ℕ) (p : ℝ≥0∞)
    (G : ℕ × ℕ → PlaneCoord → ℝ) : chartJetNormPow V k p G ≤ chartJetNormPow U k p G :=
  Finset.sum_le_sum fun _ _ => lintegral_mono' (Measure.restrict_mono hVU le_rfl) le_rfl

private theorem jetPow_ne_top {U : Set PlaneCoord} {k : ℕ} {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hpt : p ≠ ⊤) {G : ℕ × ℕ → PlaneCoord → ℝ}
    (hG : ∀ ab ∈ chartMultiIndices k, Memℒp (G ab) p (volume.restrict U)) :
    chartJetNormPow U k p G ≠ ⊤ := by
  unfold chartJetNormPow
  refine (ENNReal.sum_lt_top.2 fun ab hab => ?_).ne
  exact lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hpt (hG ab hab).eLpNorm_lt_top

/-- The chart norm does not increase under restriction of the domain.  No assumption on the
exponent is needed: for `p = 0` and `p = ∞` both sides are equal to `1`. -/
theorem chartSobolevNorm_restrict {U V : Set PlaneCoord} (hVU : V ⊆ U) {k : ℕ} {p : ℝ≥0∞}
    {f : PlaneCoord → ℝ} (hf : IsChartSobolev U k p f) :
    chartSobolevNorm V k p f ≤ chartSobolevNorm U k p f := by
  unfold chartSobolevNorm chartSobolevENorm
  by_cases hq : p.toReal = 0
  · simp [hq]
  have hq0 : 0 ≤ 1 / p.toReal := by positivity
  obtain ⟨G, hG⟩ := hf
  have hp0 : p ≠ 0 := fun h => hq (by simp [h])
  have hpt : p ≠ ⊤ := fun h => hq (by simp [h])
  have hfin : chartSobolevNormPow U k p f ≠ ⊤ :=
    ne_top_of_le_ne_top (jetPow_ne_top hp0 hpt fun ab hab => (hG ab hab).2) (iInf₂_le G hG)
  refine ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg hq0 hfin)
    (ENNReal.rpow_le_rpow ?_ hq0)
  exact le_iInf₂ fun G' hG' => (iInf₂_le G' (jet_restrict hVU hG')).trans (jetPow_mono hVU k p G')

/-- Restriction of a vector valued Sobolev function to a smaller domain. -/
theorem isChartSobolevVec_restrict {ι : Type*} [Fintype ι] (U V : Set PlaneCoord)
    (_hV : IsOpen V) (hVU : V ⊆ U) (k : ℕ) (p : ℝ≥0∞) {f : PlaneCoord → ι → ℝ}
    (hf : IsChartSobolevVec U k p f) : IsChartSobolevVec V k p f := by
  intro i
  obtain ⟨G, hG⟩ := hf i
  exact ⟨G, jet_restrict hVU hG⟩

/-- The vector valued chart norm does not increase under restriction. -/
theorem chartSobolevNormVec_restrict {ι : Type*} [Fintype ι] (U V : Set PlaneCoord)
    (_hV : IsOpen V) (hVU : V ⊆ U) (k : ℕ) (p : ℝ≥0∞) {f : PlaneCoord → ι → ℝ}
    (hf : IsChartSobolevVec U k p f) :
    chartSobolevNormVec V k p f ≤ chartSobolevNormVec U k p f :=
  Finset.sum_le_sum fun i _ => chartSobolevNorm_restrict hVU (hf i)

/-! ### The chart norm on `W^{k,p}(U)` -/

/-- The chart norm is computed by any jet of weak derivatives. -/
private theorem norm_eq_jet {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} {p : ℝ≥0∞}
    {f : PlaneCoord → ℝ} {F : ℕ × ℕ → PlaneCoord → ℝ} (hF : HasChartWeakJet U k p f F) :
    chartSobolevNorm U k p f = (chartJetNormPow U k p F ^ (1 / p.toReal)).toReal := by
  unfold chartSobolevNorm chartSobolevENorm
  rw [weakJetNormAgreement_ae U hU k p f F hF]

private theorem exponent_toReal_pos {p : ℝ≥0∞} (hp : IsSobolevExponent p) : 0 < p.toReal :=
  ENNReal.toReal_pos (zero_lt_one.trans hp.1).ne' hp.2.ne

theorem chartNorm_zero (U : Set PlaneCoord) (hU : IsOpen U) (k : ℕ) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) : chartSobolevNorm U k p (fun _ => 0) = 0 := by
  have hq := exponent_toReal_pos hp
  rw [norm_eq_jet hU (zeroJet U k p)]
  simp [chartJetNormPow, ENNReal.zero_rpow_of_pos hq, ENNReal.zero_rpow_of_pos (inv_pos.mpr hq)]

theorem chartNorm_add_le (U : Set PlaneCoord) (hU : IsOpen U) (k : ℕ) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) (f g : PlaneCoord → ℝ) (hf : IsChartSobolev U k p f)
    (hg : IsChartSobolev U k p g) :
    chartSobolevNorm U k p (fun x => f x + g x) ≤
      chartSobolevNorm U k p f + chartSobolevNorm U k p g := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨G, hG⟩ := hg
  rw [norm_eq_jet hU (addJet U hU k p hp f g F G hF hG), norm_eq_jet hU hF, norm_eq_jet hU hG]
  exact jetNormAdd U hU k p hp F G (fun ab hab => (hF ab hab).2) (fun ab hab => (hG ab hab).2)

theorem chartNorm_smul (U : Set PlaneCoord) (hU : IsOpen U) (k : ℕ) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) (c : ℝ) (f : PlaneCoord → ℝ) (hf : IsChartSobolev U k p f) :
    chartSobolevNorm U k p (fun x => c * f x) = |c| * chartSobolevNorm U k p f := by
  obtain ⟨F, hF⟩ := hf
  rw [norm_eq_jet hU (smulJet U k p c f F hF), norm_eq_jet hU hF]
  exact jetNormSmul U hU k p hp c F (fun ab hab => (hF ab hab).2)

theorem chartNorm_eq_zero_iff (U : Set PlaneCoord) (hU : IsOpen U) (k : ℕ) (p : ℝ≥0∞)
    (hp : IsSobolevExponent p) (f : PlaneCoord → ℝ) (hf : IsChartSobolev U k p f) :
    chartSobolevNorm U k p f = 0 ↔ f =ᵐ[volume.restrict U] 0 := by
  constructor
  · intro hn
    obtain ⟨F, hF⟩ := hf
    have h00 : (0, 0) ∈ chartMultiIndices k := by simp [chartMultiIndices]
    have hb := (jetNormBounds U hU k p hp F fun ab hab => (hF ab hab).2).1 (0, 0) h00
    rw [← norm_eq_jet hU hF, hn] at hb
    have hz : eLpNorm (F (0, 0)) p (volume.restrict U) = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).1 (le_antisymm hb ENNReal.toReal_nonneg) with h | h
      · exact h
      · exact absurd h (hF (0, 0) h00).2.eLpNorm_ne_top
    have hF0 : F (0, 0) =ᵐ[volume.restrict U] 0 :=
      (eLpNorm_eq_zero_iff (hF (0, 0) h00).2.aestronglyMeasurable
        (zero_lt_one.trans hp.1).ne').1 hz
    have hf0 : f =ᵐ[volume.restrict U] F (0, 0) := (hF (0, 0) h00).1
    exact hf0.trans hF0
  · intro h
    exact (chartSobolevNorm_congr_ae (g := fun _ => 0) h).trans (chartNorm_zero U hU k p hp)

/-! ### Sobolev sections -/

section Sections

variable {Surf A ι : Type*} [Fintype ι] [DecidableEq ι]
  (S : ChartSystem Surf A) (T : BundleCocycle S ι) (k : ℕ) (p : ℝ≥0∞)

private theorem sections_linear (hp : IsSobolevExponent p) : SobolevSectionsLinear S T k p := by
  refine ⟨⟨fun a b => ?_, fun a i => ?_⟩, fun s hs t ht => ⟨fun a b => ?_, fun a i => ?_⟩,
    fun c s hs => ⟨fun a b => ?_, fun a i => ?_⟩⟩
  · exact Filter.Eventually.of_forall fun y => by
      change (0 : ι → ℝ) = Matrix.mulVec _ 0
      rw [Matrix.mulVec_zero]
  · exact ⟨_, zeroJet (S.core a) k p⟩
  · filter_upwards [hs.1 a b, ht.1 a b] with y h1 h2
    simp only [Pi.add_apply, h1, h2, Matrix.mulVec_add]
  · obtain ⟨F, hF⟩ := hs.2 a i
    obtain ⟨G, hG⟩ := ht.2 a i
    exact ⟨_, addJet (S.core a) (S.isOpen_core a) k p hp _ _ F G hF hG⟩
  · filter_upwards [hs.1 a b] with y h1
    simp only [Pi.smul_apply, h1, Matrix.mulVec_smul]
  · obtain ⟨F, hF⟩ := hs.2 a i
    exact ⟨_, smulJet (S.core a) k p c _ F hF⟩

variable [Fintype A]

private theorem sections_triangle (hp : IsSobolevExponent p) : SectionNormTriangle S T k p := by
  intro s hs t ht
  unfold sobolevNorm chartSobolevNormVec
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  exact chartNorm_add_le (S.core a) (S.isOpen_core a) k p hp _ _ (hs.2 a i) (ht.2 a i)

private theorem sections_homogeneous (hp : IsSobolevExponent p) :
    SectionNormHomogeneous S T k p := by
  intro c s hs
  unfold sobolevNorm chartSobolevNormVec
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact chartNorm_smul (S.core a) (S.isOpen_core a) k p hp c _ (hs.2 a i)

/-- Linearity, the triangle inequality and homogeneity for the Sobolev sections of a bundle. -/
theorem sectionAlgebraFacts (hp : IsSobolevExponent p) :
    SobolevSectionsLinear S T k p ∧ SectionNormTriangle S T k p ∧
      SectionNormHomogeneous S T k p :=
  ⟨sections_linear S T k p hp, sections_triangle S T k p hp, sections_homogeneous S T k p hp⟩

end Sections

end ImplicitAtlas.Full.EL.Impl.SobolevSectionsBanach.Algebra

import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return.WeightedBounds

/-! Zero-extension of weak jets from a finite neck `(0, 6S)` to the half-infinite end `(0, ∞)`
when supported in `s ≤ 3S + 1`, plus seam reflection `y ↦ seam a y` on finite necks. -/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory
open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW.AtlasFamily

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return

set_option maxHeartbeats 1200000

section ZeroExt

variable {ι : Type*} [Fintype ι]

private lemma ae_restrict_union_eq {α β : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} {f g : α → β}
    (hs : f =ᵐ[μ.restrict s] g) (ht : f =ᵐ[μ.restrict t] g) :
    f =ᵐ[μ.restrict (s ∪ t)] g :=
  ae_mono (Measure.restrict_union_le s t) (ae_add_measure_iff.mpr ⟨hs, ht⟩)

/-- Extend a function on `y 1 < 6 * S` by `0` for `6 * S ≤ y 1`. -/
def extZero (S : ℝ) (f : PlaneCoord → ι → ℝ) (y : PlaneCoord) : ι → ℝ :=
  if y 1 < 6 * S then f y else 0

/-- Extend a jet on `y 1 < 6 * S` by `0` for `6 * S ≤ y 1`. -/
def extZeroJet (S : ℝ) (J : List (Fin 2) → PlaneCoord → ι → ℝ)
    (w : List (Fin 2)) (y : PlaneCoord) : ι → ℝ :=
  if y 1 < 6 * S then J w y else 0

private lemma chartWeakDeriv_extZero_scalar (cut : SmoothCutoff) {S : ℝ} (hS : 4 < S)
    {d : Fin 2} {f g : PlaneCoord → ℝ}
    (hfg : chartWeakDeriv {y : PlaneCoord | 0 < y 1 ∧ y 1 < 6 * S} (planeDir d) f g)
    (hf0 : f =ᵐ[volume.restrict {y : PlaneCoord | 3 * S + 1 < y 1 ∧ y 1 < 6 * S}] 0)
    (hg0 : g =ᵐ[volume.restrict {y : PlaneCoord | 3 * S + 1 < y 1 ∧ y 1 < 6 * S}] 0) :
    chartWeakDeriv {y : PlaneCoord | 0 < y 1} (planeDir d)
      (fun y => if y 1 < 6 * S then f y else 0)
      (fun y => if y 1 < 6 * S then g y else 0) := by
  set U₁ : Set PlaneCoord := {y | 0 < y 1 ∧ y 1 < 6 * S}
  set U₀ : Set PlaneCoord := {y | 0 < y 1}
  set Umid : Set PlaneCoord := {y | 3 * S + 1 < y 1 ∧ y 1 < 6 * S}
  set fe : PlaneCoord → ℝ := fun y => if y 1 < 6 * S then f y else 0
  set ge : PlaneCoord → ℝ := fun y => if y 1 < 6 * S then g y else 0
  have h1 : Continuous (fun y : PlaneCoord => y 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hU₁ : IsOpen U₁ := (isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)
  have hU₀ : IsOpen U₀ := isOpen_lt continuous_const h1
  have hUmid : IsOpen Umid := (isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)
  have locInt_ext : ∀ {F : PlaneCoord → ℝ}, LocallyIntegrableOn F U₁ volume →
      F =ᵐ[volume.restrict Umid] 0 →
      LocallyIntegrableOn (fun y => if y 1 < 6 * S then F y else 0) U₀ volume := by
    intro F hF hF0 x hx
    by_cases hlt : x 1 < 3 * S + 2
    · have hxU₁ : x ∈ U₁ := ⟨hx, by linarith⟩
      obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp hU₁ x hxU₁
      have hKU₁ : Metric.closedBall x (r / 2) ⊆ U₁ :=
        (Metric.closedBall_subset_ball (by linarith)).trans hbr
      refine ⟨Metric.closedBall x (r / 2),
        nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x (by linarith)), ?_⟩
      have hFi : IntegrableOn F (Metric.closedBall x (r / 2)) volume :=
        (hF.mono_set hKU₁).integrableOn_isCompact (isCompact_closedBall x (r / 2))
      refine hFi.congr_fun (fun y hy => ?_) measurableSet_closedBall
      simp [(hKU₁ hy).2]
    · have hgt : 3 * S + 1 < x 1 := by linarith
      set W : Set PlaneCoord := {y | 3 * S + 1 < y 1}
      have hW : IsOpen W := isOpen_lt continuous_const h1
      have hFe : (fun y => if y 1 < 6 * S then F y else 0) =ᵐ[volume.restrict W] 0 := by
        have hsplit : W = Umid ∪ {y | 6 * S ≤ y 1} := by
          ext y; simp only [W, Umid, mem_setOf_eq, mem_union]
          constructor
          · intro hy; by_cases h6 : y 1 < 6 * S
            · exact Or.inl ⟨hy, h6⟩
            · exact Or.inr (le_of_not_lt h6)
          · rintro (⟨hy, _⟩ | hy)
            · exact hy
            · linarith
        rw [hsplit]
        have h1' : (fun y => if y 1 < 6 * S then F y else 0) =ᵐ[volume.restrict Umid] 0 := by
          filter_upwards [hF0, ae_restrict_mem hUmid.measurableSet] with y hy hyU
          simp [hyU.2, hy]
        have h2' : (fun y => if y 1 < 6 * S then F y else 0) =ᵐ[volume.restrict {y | 6 * S ≤ y 1}] 0 := by
          filter_upwards [ae_restrict_mem (isClosed_le continuous_const h1).measurableSet] with y hy
          simp [not_lt.mpr hy]
        exact ae_restrict_union_eq h1' h2'
      refine ⟨W, nhdsWithin_le_nhds (hW.mem_nhds hgt), ?_⟩
      exact (integrableOn_zero (μ := volume) (s := W)).congr_fun_ae hFe.symm
  -- Smooth cutoff ψ(y) = cut.b (y 1 - (3*S + 3)): 1 for y 1 ≤ 3*S + 2, 0 for y 1 ≥ 3*S + 4
  let ψ : PlaneCoord → ℝ := fun y => cut.b (y 1 - (3 * S + 3))
  have hψ_smooth : ContDiff ℝ ∞ ψ :=
    cut.smooth.comp (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff).sub contDiff_const)
  refine ⟨locInt_ext hfg.1 hf0, locInt_ext hfg.2.1 hg0, fun φ hφ => ?_⟩
  let χ : PlaneCoord → ℝ := fun y => ψ y * φ y
  have hts_χ : tsupport χ ⊆ U₁ := by
    have hsub1 : tsupport χ ⊆ tsupport φ :=
      closure_minimal (fun y hy => subset_tsupport φ (Function.support_mul_subset_right ψ φ hy))
        isClosed_closure
    have hsub2 : tsupport χ ⊆ {y : PlaneCoord | y 1 ≤ 3 * S + 4} := by
      refine closure_minimal (fun y hy => ?_) (isClosed_le h1 continuous_const)
      by_contra hgt
      have hge : 1 ≤ y 1 - (3 * S + 3) := by
        have hnot : ¬ y 1 ≤ 3 * S + 4 := hgt
        linarith [not_le.mp hnot]
      have h0 : ψ y = 0 := cut.right _ hge
      exact hy (by simp [χ, h0])
    intro y hy
    have hy2 : y 1 ≤ 3 * S + 4 := hsub2 hy
    exact ⟨hφ.2.2 (hsub1 hy), by linarith⟩
  have hχ_test : IsChartTestFunction U₁ χ := by
    refine ⟨fun m => ((hψ_smooth.of_le (WithTop.coe_le_coe.mpr le_top)).mul (hφ.1 m)),
      hφ.2.1.of_isClosed_subset isClosed_closure
        (closure_minimal (fun y hy => subset_tsupport φ (Function.support_mul_subset_right ψ φ hy))
          isClosed_closure), hts_χ⟩
  have h_eq1 : (fun y => fe y * fderiv ℝ φ y (planeDir d)) =ᵐ[volume.restrict U₀]
      (fun y => if y ∈ U₁ then f y * fderiv ℝ χ y (planeDir d) else 0) := by
    have hsplit : U₀ = {y | 0 < y 1 ∧ y 1 < 3 * S + 2} ∪ Umid ∪ {y | 6 * S ≤ y 1} := by
      ext y; simp only [U₀, Umid, mem_setOf_eq, mem_union]
      constructor
      · intro hy
        by_cases hlt : y 1 < 3 * S + 2
        · exact Or.inl (Or.inl ⟨hy, hlt⟩)
        · by_cases h6 : y 1 < 6 * S
          · exact Or.inl (Or.inr ⟨by linarith, h6⟩)
          · exact Or.inr (le_of_not_lt h6)
      · rintro ((⟨hy, _⟩ | ⟨hy, _⟩) | hy) <;> linarith
    rw [hsplit]
    refine ae_restrict_union_eq (ae_restrict_union_eq ?_ ?_) ?_
    · filter_upwards [ae_restrict_mem ((isOpen_lt continuous_const h1).inter
        (isOpen_lt h1 continuous_const)).measurableSet] with y hy
      have hyU₁ : y ∈ U₁ := ⟨hy.1, by linarith [hy.2]⟩
      have hev : χ =ᶠ[𝓝 y] φ := by
        have hopen : IsOpen {z : PlaneCoord | z 1 < 3 * S + 2} := isOpen_lt h1 continuous_const
        filter_upwards [hopen.mem_nhds hy.2] with z hz
        have h1' : ψ z = 1 := cut.left _ (by linarith)
        simp [χ, h1']
      simp [fe, hyU₁, hyU₁.2, hev.fderiv_eq]
    · filter_upwards [hf0, ae_restrict_mem hUmid.measurableSet] with y hy hyU
      have hy0 : f y = 0 := hy
      simp [fe, hyU.2, hy0]
    · filter_upwards [ae_restrict_mem (isClosed_le continuous_const h1).measurableSet] with y hy
      have hnot : ¬ y 1 < 6 * S := not_lt.mpr hy
      have hnotU₁ : y ∉ U₁ := fun h => hnot h.2
      simp [fe, hnot, hnotU₁]
  have h_eq2 : (fun y => ge y * φ y) =ᵐ[volume.restrict U₀]
      (fun y => if y ∈ U₁ then g y * χ y else 0) := by
    have hsplit : U₀ = {y | 0 < y 1 ∧ y 1 < 3 * S + 2} ∪ Umid ∪ {y | 6 * S ≤ y 1} := by
      ext y; simp only [U₀, Umid, mem_setOf_eq, mem_union]
      constructor
      · intro hy
        by_cases hlt : y 1 < 3 * S + 2
        · exact Or.inl (Or.inl ⟨hy, hlt⟩)
        · by_cases h6 : y 1 < 6 * S
          · exact Or.inl (Or.inr ⟨by linarith, h6⟩)
          · exact Or.inr (le_of_not_lt h6)
      · rintro ((⟨hy, _⟩ | ⟨hy, _⟩) | hy) <;> linarith
    rw [hsplit]
    refine ae_restrict_union_eq (ae_restrict_union_eq ?_ ?_) ?_
    · filter_upwards [ae_restrict_mem ((isOpen_lt continuous_const h1).inter
        (isOpen_lt h1 continuous_const)).measurableSet] with y hy
      have hyU₁ : y ∈ U₁ := ⟨hy.1, by linarith [hy.2]⟩
      have h1' : ψ y = 1 := cut.left _ (by linarith [hy.2])
      simp [ge, χ, hyU₁, hyU₁.2, h1']
    · filter_upwards [hg0, ae_restrict_mem hUmid.measurableSet] with y hy hyU
      have hy0 : g y = 0 := hy
      simp [ge, hyU.2, hy0]
    · filter_upwards [ae_restrict_mem (isClosed_le continuous_const h1).measurableSet] with y hy
      have hnot : ¬ y 1 < 6 * S := not_lt.mpr hy
      have hnotU₁ : y ∉ U₁ := fun h => hnot h.2
      simp [ge, hnot, hnotU₁]
  rw [integral_congr_ae h_eq1, integral_congr_ae h_eq2]
  have hU₁sub : U₁ ⊆ U₀ := fun _ h => h.1
  have hI1 : (∫ y in U₀, if y ∈ U₁ then f y * fderiv ℝ χ y (planeDir d) else 0) =
      ∫ y in U₁, f y * fderiv ℝ χ y (planeDir d) := by
    have : (fun y => if y ∈ U₁ then f y * fderiv ℝ χ y (planeDir d) else 0) =
        U₁.indicator (fun y => f y * fderiv ℝ χ y (planeDir d)) :=
      funext fun y => by simp [Set.indicator]
    rw [this, setIntegral_indicator hU₁.measurableSet, inter_eq_right.mpr hU₁sub]
  have hI2 : (∫ y in U₀, if y ∈ U₁ then g y * χ y else 0) =
      ∫ y in U₁, g y * χ y := by
    have : (fun y => if y ∈ U₁ then g y * χ y else 0) =
        U₁.indicator (fun y => g y * χ y) :=
      funext fun y => by simp [Set.indicator]
    rw [this, setIntegral_indicator hU₁.measurableSet, inter_eq_right.mpr hU₁sub]
  rw [hI1, hI2]
  exact hfg.2.2 χ hχ_test

private lemma chartWeakDeriv_mono {U' U : Set PlaneCoord} (hsub : U' ⊆ U)
    {v : PlaneCoord} {f g : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g) :
    chartWeakDeriv U' v f g := by
  refine ⟨h.1.mono_set hsub, h.2.1.mono_set hsub, fun φ hφ => ?_⟩
  have hφU : IsChartTestFunction U φ := ⟨hφ.1, hφ.2.1, hφ.2.2.trans hsub⟩
  have hzero_d : ∀ x ∉ tsupport φ, fderiv ℝ φ x v = 0 := by
    intro x hx
    have hev : φ =ᶠ[𝓝 x] 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      exact image_eq_zero_of_nmem_tsupport hy
    rw [hev.fderiv_eq]
    change fderiv ℝ (fun _ : PlaneCoord => (0 : ℝ)) x v = 0
    rw [(hasFDerivAt_const (0 : ℝ) x).fderiv]; rfl
  have hI1' : ∫ x in U', f x * fderiv ℝ φ x v = ∫ x, f x * fderiv ℝ φ x v :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [hzero_d x fun h' => hx (hφ.2.2 h')]
  have hI1 : ∫ x in U, f x * fderiv ℝ φ x v = ∫ x, f x * fderiv ℝ φ x v :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [hzero_d x fun h' => hx (hsub (hφ.2.2 h'))]
  have hI2' : ∫ x in U', g x * φ x = ∫ x, g x * φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [image_eq_zero_of_nmem_tsupport fun h' => hx (hφ.2.2 h')]
  have hI2 : ∫ x in U, g x * φ x = ∫ x, g x * φ x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [image_eq_zero_of_nmem_tsupport fun h' => hx (hsub (hφ.2.2 h'))]
  rw [hI1', ← hI1, hI2', ← hI2]
  exact h.2.2 φ hφU

private lemma hasCovJet_ae_zero_on {U₁ Umid : Set PlaneCoord} (hU₁ : IsOpen U₁)
    (hUmid : IsOpen Umid) (hsub : Umid ⊆ U₁) {k : ℕ}
    {f : PlaneCoord → ι → ℝ} {J : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hJ : HasCovJet U₁ 0 k f J) (hf0 : ∀ y ∈ Umid, f y = 0) :
    ∀ w : List (Fin 2), w.length ≤ k → ∀ a : ι,
      (fun y => J w y a) =ᵐ[volume.restrict Umid] 0 := by
  intro w hw
  induction w with
  | nil =>
    intro a
    have h0 := ae_restrict_of_ae_restrict_of_subset hsub (hJ [] (Nat.zero_le k))
    filter_upwards [h0, ae_restrict_mem hUmid.measurableSet] with y hy hyU
    simp [← congrFun hy a, hf0 y hyU]
  | cons d w ih =>
    intro a
    have hstep := hasCovJet_step hU₁ hJ (d := d) (w := w) (by simp at hw; omega) a
    have hmid := chartWeakDeriv_mono hsub hstep
    have hzero := chartWeakDeriv_congr (ih (by simp at hw; omega) a) EventuallyEq.rfl hmid
    exact chartWeakDeriv.ae_unique hUmid hzero (chartWeakDeriv_zero (planeDir d))

lemma hasCovJet_extZero (cut : SmoothCutoff) {S : ℝ} (hS : 4 < S) {k : ℕ}
    {f : PlaneCoord → ι → ℝ} {J : List (Fin 2) → PlaneCoord → ι → ℝ}
    (hJ : HasCovJet (CylinderRegion.finite 0 (6 * S)).strip 0 k f J)
    (hf0 : ∀ y : PlaneCoord, 3 * S + 1 < y 1 → y 1 < 6 * S → f y = 0) :
    HasCovJet (CylinderRegion.positive 0).strip 0 k (extZero S f) (extZeroJet S J) := by
  set U₁ : Set PlaneCoord := {y | 0 < y 1 ∧ y 1 < 6 * S}
  set U₀ : Set PlaneCoord := {y | 0 < y 1}
  set Umid : Set PlaneCoord := {y | 3 * S + 1 < y 1 ∧ y 1 < 6 * S}
  have h1 : Continuous (fun y : PlaneCoord => y 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hU₁ : IsOpen U₁ := (isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)
  have hUmid : IsOpen Umid := (isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)
  have hsub : Umid ⊆ U₁ := fun y hy => ⟨by linarith [hy.1], hy.2⟩
  have hJ1 : HasCovJet U₁ 0 k f J := hJ
  have hJ0 : ∀ w : List (Fin 2), w.length ≤ k → ∀ a : ι,
      (fun y => J w y a) =ᵐ[volume.restrict Umid] 0 :=
    hasCovJet_ae_zero_on hU₁ hUmid hsub hJ1 fun y hy => hf0 y hy.1 hy.2
  intro w hw
  induction w with
  | nil =>
    show extZero S f =ᵐ[volume.restrict U₀] extZeroJet S J []
    have hsplit : U₀ = U₁ ∪ {y | 6 * S ≤ y 1} := by
      ext y; simp only [U₀, U₁, mem_setOf_eq, mem_union]
      constructor
      · intro hy; by_cases h6 : y 1 < 6 * S
        · exact Or.inl ⟨hy, h6⟩
        · exact Or.inr (le_of_not_lt h6)
      · rintro (⟨hy, _⟩ | hy)
        · exact hy
        · linarith
    rw [hsplit]
    refine ae_restrict_union_eq ?_ ?_
    · filter_upwards [hJ1 [] (Nat.zero_le k), ae_restrict_mem hU₁.measurableSet] with y hy hyU
      simp [extZeroJet, extZero, hyU.2, hy]
    · filter_upwards [ae_restrict_mem (isClosed_le continuous_const h1).measurableSet] with y hy
      simp [extZeroJet, extZero, not_lt.mpr hy]
  | cons d w ih =>
    refine ⟨extZeroJet S J w, ih (by simp at hw; omega), ?_⟩
    rw [chartWeakCovDeriv_zero_iff]
    intro a
    have hsc := chartWeakDeriv_extZero_scalar cut hS
      (hasCovJet_step hU₁ hJ1 (d := d) (w := w) (by simp at hw; omega) a)
      (hJ0 w (by simp at hw; omega) a) (hJ0 (d :: w) hw a)
    refine chartWeakDeriv_congr
      (Filter.Eventually.of_forall fun y => by simp only [extZeroJet]; split_ifs <;> rfl)
      (Filter.Eventually.of_forall fun y => by simp only [extZeroJet]; split_ifs <;> rfl) hsc

lemma hasPieceNormSq_extZero (cut : SmoothCutoff) {S : ℝ} (hS : 4 < S) {k : ℕ} {δ r : ℝ}
    {f : PlaneCoord → ι → ℝ}
    (hnorm : HasPieceNormSq (CylinderRegion.finite 0 (6 * S)) 0 k δ 0 f r)
    (hf0 : ∀ y : PlaneCoord, 3 * S + 1 < y 1 → y 1 < 6 * S → f y = 0) :
    ∃ r', HasPieceNormSq (CylinderRegion.positive 0) 0 k δ 0 (extZero S f) r' ∧
      r' ≤ Real.exp (4 * |δ|) * r := by
  obtain ⟨J, hJ, hwn⟩ := hnorm
  have hJe := hasCovJet_extZero cut hS hJ hf0
  set P₀ : Set PlaneCoord := (CylinderRegion.positive 0).period
  set P₁ : Set PlaneCoord := (CylinderRegion.finite 0 (6 * S)).period
  set P_low : Set PlaneCoord := {x : PlaneCoord | 0 ≤ x 0 ∧ x 0 < 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 3 * S + 1}
  set P_hi : Set PlaneCoord := {x : PlaneCoord | 0 ≤ x 0 ∧ x 0 < 1 ∧ 3 * S + 1 < x 1}
  set U₁ : Set PlaneCoord := {y | 0 < y 1 ∧ y 1 < 6 * S}
  set Umid : Set PlaneCoord := {y | 3 * S + 1 < y 1 ∧ y 1 < 6 * S}
  have h0 : Continuous (fun y : PlaneCoord => y 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous (fun y : PlaneCoord => y 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hU₁ : IsOpen U₁ := (isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)
  have hUmid : IsOpen Umid := (isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)
  have hP_low_m : MeasurableSet P_low :=
    (isClosed_le continuous_const h0).measurableSet.inter
      ((isOpen_lt h0 continuous_const).measurableSet.inter
        ((isClosed_le continuous_const h1).measurableSet.inter
          (isClosed_le h1 continuous_const).measurableSet))
  have hP_hi_m : MeasurableSet P_hi :=
    (isClosed_le continuous_const h0).measurableSet.inter
      ((isOpen_lt h0 continuous_const).measurableSet.inter
        (isOpen_lt continuous_const h1).measurableSet)
  have hP_split : P₀ = P_low ∪ P_hi := by
    ext x; simp only [P₀, P_low, P_hi, CylinderRegion.period, mem_setOf_eq, mem_union]
    constructor
    · rintro ⟨h0l, h0u, h1l⟩
      by_cases hle : x 1 ≤ 3 * S + 1
      · exact Or.inl ⟨h0l, h0u, h1l, hle⟩
      · exact Or.inr ⟨h0l, h0u, lt_of_not_ge hle⟩
    · rintro (⟨h0l, h0u, h1l, _⟩ | ⟨h0l, h0u, h1g⟩)
      · exact ⟨h0l, h0u, h1l⟩
      · exact ⟨h0l, h0u, by linarith⟩
  have hP_disj : Disjoint P_low P_hi :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2.2.2 h2.2.2
  have hP_low_sub : P_low ⊆ P₁ := fun x hx =>
    ⟨hx.1, hx.2.1, hx.2.2.1, by linarith [hx.2.2.2]⟩
  set I₀ := weightedIntegrand k δ (CylinderRegion.positive 0).distance
    (pieceJets 0 (extZero S f) (extZeroJet S J))
  set I₁ := weightedIntegrand k δ (CylinderRegion.finite 0 (6 * S)).distance (pieceJets 0 f J)
  set ρ : PlaneCoord → ℝ := fun x =>
    Real.exp (2 * δ * (x 1 - min (x 1 - 0) (6 * S - x 1)))
  have hρ_cont : Continuous ρ :=
    Real.continuous_exp.comp (continuous_const.mul
      (h1.sub ((h1.sub continuous_const).min (continuous_const.sub h1))))
  have hI₀_low_eq : ∀ x ∈ P_low, I₀ x = ρ x * I₁ x := by
    intro x hx
    have hlt : x 1 < 6 * S := by linarith [hx.2.2.2]
    have hpj : ∀ j, pieceJets 0 (extZero S f) (extZeroJet S J) x j = pieceJets 0 f J x j := by
      intro j; cases j with
      | zero => simp [pieceJets, extZero, hlt]
      | succ m => simp [pieceJets, covTensorNormSq, extZeroJet, hlt]
    simp only [I₀, I₁, ρ, weightedIntegrand, CylinderRegion.distance, hpj, sub_zero]
    rw [mul_left_comm, ← Real.exp_add]
    congr 2; ring
  have hρ_le : ∀ x ∈ P_low, ρ x ≤ Real.exp (4 * |δ|) := by
    intro x hx
    apply Real.exp_le_exp.mpr
    have hdiff_nonneg : 0 ≤ x 1 - min (x 1 - 0) (6 * S - x 1) := by
      simp [sub_zero, sub_nonneg, min_le_left]
    have hdiff_le : x 1 - min (x 1 - 0) (6 * S - x 1) ≤ 2 := by
      rw [sub_zero]
      by_cases hle : x 1 ≤ 6 * S - x 1
      · rw [min_eq_left hle]; linarith
      · rw [min_eq_right (le_of_not_ge hle)]; linarith [hx.2.2.2]
    have h1' : 2 * δ * (x 1 - min (x 1 - 0) (6 * S - x 1)) ≤
        2 * |δ| * (x 1 - min (x 1 - 0) (6 * S - x 1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self δ) (by norm_num)) hdiff_nonneg
    have h2' : 2 * |δ| * (x 1 - min (x 1 - 0) (6 * S - x 1)) ≤ 2 * |δ| * 2 :=
      mul_le_mul_of_nonneg_left hdiff_le (by positivity)
    linarith
  have hI₀_nonneg : ∀ x, 0 ≤ I₀ x := fun x =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le
  have hI₁_all : IntegrableOn I₁ P₁ volume := hwn.1
  have hI₁_low : IntegrableOn I₁ P_low volume := hI₁_all.mono_set hP_low_sub
  have hI₀_low : IntegrableOn I₀ P_low volume := by
    have hmeas : AEStronglyMeasurable I₀ (volume.restrict P_low) := by
      have hm1 : AEStronglyMeasurable (fun x => ρ x * I₁ x) (volume.restrict P_low) :=
        hρ_cont.aestronglyMeasurable.mul hI₁_low.aestronglyMeasurable
      exact hm1.congr ((ae_restrict_mem hP_low_m).mono fun x hx => (hI₀_low_eq x hx).symm)
    refine Integrable.mono' (hI₁_low.const_mul (Real.exp (4 * |δ|))) hmeas ?_
    filter_upwards [ae_restrict_mem hP_low_m] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hI₀_nonneg x), hI₀_low_eq x hx]
    exact mul_le_mul_of_nonneg_right (hρ_le x hx)
      (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le)
  have hI₀_hi_ae : I₀ =ᵐ[volume.restrict P_hi] 0 := by
    have hhi_split : P_hi = (P_hi ∩ Umid) ∪ (P_hi ∩ {x : PlaneCoord | 6 * S ≤ x 1}) := by
      ext x; simp only [P_hi, Umid, mem_setOf_eq, mem_union, mem_inter_iff]
      constructor
      · intro hx; by_cases h6 : x 1 < 6 * S
        · exact Or.inl ⟨hx, hx.2.2, h6⟩
        · exact Or.inr ⟨hx, le_of_not_lt h6⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    rw [hhi_split]
    refine ae_restrict_union_eq ?_ ?_
    · have hJ0 : ∀ w : List (Fin 2), w.length ≤ k → ∀ a : ι,
          (fun y => J w y a) =ᵐ[volume.restrict Umid] 0 :=
        hasCovJet_ae_zero_on hU₁ hUmid (fun y hy => ⟨by linarith [hy.1], hy.2⟩) hJ
          fun y hy => hf0 y hy.1 hy.2
      have hJ0_all : ∀ᵐ y ∂(volume.restrict Umid),
          ∀ (m : Fin (k + 1)) (w : Fin m.1 → Fin 2) (a : ι), J (List.ofFn w) y a = 0 := by
        rw [ae_all_iff]; intro m
        rw [ae_all_iff]; intro w
        rw [ae_all_iff]; intro a
        exact hJ0 (List.ofFn w) (by simp; omega) a
      have hJ0_sub := ae_restrict_of_ae_restrict_of_subset (inter_subset_right (s := P_hi)) hJ0_all
      filter_upwards [hJ0_sub, ae_restrict_mem (hP_hi_m.inter hUmid.measurableSet)] with x hx hxU
      have hpj0 : ∀ j ∈ Finset.range (k + 1),
          pieceJets 0 (extZero S f) (extZeroJet S J) x j = 0 := by
        intro j hj
        have hjk : j < k + 1 := Finset.mem_range.mp hj
        cases j with
        | zero =>
          simp [pieceJets, extZero, hxU.2.2, hf0 x hxU.2.1 hxU.2.2, frameNormSq]
        | succ m =>
          have h1' : covTensorNormSq (extZeroJet S J) (m + 1) x = 0 := by
            simp only [covTensorNormSq, extZeroJet, hxU.2.2, if_true, frameNormSq]
            exact Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun a _ => by
              rw [hx ⟨m + 1, hjk⟩ w a]; simp
          simp [pieceJets, h1']
      simp only [I₀, weightedIntegrand, Pi.zero_apply]
      rw [Finset.sum_eq_zero fun j hj => by simp [hpj0 j hj], zero_mul]
    · filter_upwards [ae_restrict_mem
        (hP_hi_m.inter (isClosed_le continuous_const h1).measurableSet)] with x hx
      have hnot : ¬ x 1 < 6 * S := not_lt.mpr hx.2
      have hpj0 : ∀ j, pieceJets 0 (extZero S f) (extZeroJet S J) x j = 0 := by
        intro j; cases j with
        | zero => simp [pieceJets, extZero, hnot, frameNormSq]
        | succ m => simp [pieceJets, extZeroJet, hnot, covTensorNormSq, frameNormSq]
      simp [I₀, weightedIntegrand, hpj0]
  have hI₀_hi : IntegrableOn I₀ P_hi volume :=
    (integrableOn_zero (μ := volume) (s := P_hi)).congr_fun_ae hI₀_hi_ae.symm
  have hI₀_all : IntegrableOn I₀ P₀ volume := by
    rw [hP_split]; exact hI₀_low.union hI₀_hi
  refine ⟨∫ x in P₀, I₀ x, ⟨extZeroJet S J, hJe, hI₀_all, by simp [frameNormSq, weightedIntegral, weightedIntegrand, I₀, P₀]⟩, ?_⟩
  have hI₀_hi_int : ∫ x in P_hi, I₀ x = 0 := by
    rw [integral_congr_ae hI₀_hi_ae]; simp
  have hI₀_split : ∫ x in P₀, I₀ x = ∫ x in P_low, I₀ x := by
    rw [hP_split, setIntegral_union hP_disj hP_hi_m hI₀_low hI₀_hi, hI₀_hi_int, add_zero]
  rw [hI₀_split, hwn.2]
  simp only [frameNormSq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, zero_add]
  have hle1 : ∫ x in P_low, I₀ x ≤ ∫ x in P_low, Real.exp (4 * |δ|) * I₁ x := by
    refine setIntegral_mono_on hI₀_low (hI₁_low.const_mul _) hP_low_m fun x hx => ?_
    rw [hI₀_low_eq x hx]
    exact mul_le_mul_of_nonneg_right (hρ_le x hx)
      (mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le)
  have hle2 : ∫ x in P_low, Real.exp (4 * |δ|) * I₁ x =
      Real.exp (4 * |δ|) * ∫ x in P_low, I₁ x := by
    simpa [smul_eq_mul] using integral_smul (μ := volume.restrict P_low) (Real.exp (4 * |δ|)) I₁
  have hle3 : ∫ x in P_low, I₁ x ≤ ∫ x in P₁, I₁ x :=
    setIntegral_mono_set hwn.1
      (Filter.Eventually.of_forall fun x =>
        mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le)
      (Filter.Eventually.of_forall hP_low_sub)
  exact hle1.trans (hle2.le.trans (mul_le_mul_of_nonneg_left hle3 (Real.exp_pos _).le))

end ZeroExt

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Return

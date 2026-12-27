import ImplicitAtlas.Specs.Full.EL.CylindricalElliptic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge.Target

/-!
# Weak derivatives and weak first order equations in the plane

Elementary facts about `chartWeakDeriv` and `ChartFirstOrder.WeakEquation` used to read the
weak equations of the Floer linearization in a chart (Pardon, arXiv:1309.2370v6, B.5 and the
proof of C.11.1): change of representative, uniqueness, translation, the strong form of the weak
equation for a function with first weak derivatives, and locality of the weak equation.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge

open MeasureTheory Set Filter ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerBridge
open ImplicitAtlas.Full.EL.Impl.SobolevChartCalculus
open scoped ENNReal Topology ContDiff

/-! ### Local integrability -/

theorem locInt_congr {U : Set PlaneCoord} (hU : IsOpen U) {f g : PlaneCoord → ℝ}
    (hf : LocallyIntegrableOn f U volume) (h : f =ᵐ[volume.restrict U] g) :
    LocallyIntegrableOn g U volume :=
  (locallyIntegrableOn_iff hU.isLocallyClosed).mpr fun K hK hKc =>
    Integrable.congr (hf.integrableOn_compact_subset hK hKc)
      (ae_mono (Measure.restrict_mono hK le_rfl) h)

theorem locInt_mul {U : Set PlaneCoord} (hU : IsOpen U) {a f : PlaneCoord → ℝ}
    (ha : ContinuousOn a U) (hf : LocallyIntegrableOn f U volume) :
    LocallyIntegrableOn (fun x => a x * f x) U volume :=
  (locallyIntegrableOn_iff hU.isLocallyClosed).mpr fun _ hK hKc =>
    (hf.integrableOn_compact_subset hK hKc).continuousOn_mul (ha.mono hK) hKc

theorem locInt_sum {α : Type*} (s : Finset α) {U : Set PlaneCoord} {f : α → PlaneCoord → ℝ}
    (hf : ∀ i ∈ s, LocallyIntegrableOn (f i) U volume) :
    LocallyIntegrableOn (fun x => ∑ i ∈ s, f i x) U volume := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact locallyIntegrableOn_zero
  | @insert a s ha ih =>
    have e : (fun x => ∑ i ∈ insert a s, f i x) = f a + fun x => ∑ i ∈ s, f i x := by
      funext x
      rw [Finset.sum_insert ha]
      rfl
    rw [e]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem locInt_comp {ι : Type*} [Fintype ι] {U : Set PlaneCoord} (hU : IsOpen U)
    {u : PlaneCoord → ι → ℝ} (hu : LocallyIntegrableOn u U volume) (a : ι) :
    LocallyIntegrableOn (fun x => u x a) U volume :=
  (locallyIntegrableOn_iff hU.isLocallyClosed).mpr fun _ hK hKc =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) a).integrable_comp
      (hu.integrableOn_compact_subset hK hKc)

theorem locInt_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Set PlaneCoord} (hU : IsOpen U)
    {u : PlaneCoord → ι → ℝ} (hu : ∀ a, LocallyIntegrableOn (fun x => u x a) U volume) :
    LocallyIntegrableOn u U volume := by
  refine (locallyIntegrableOn_iff hU.isLocallyClosed).mpr fun K hK hKc => ?_
  have e : u = fun x => ∑ a, (ContinuousLinearMap.id ℝ ℝ).smulRight
      (Pi.single a 1 : ι → ℝ) (u x a) := by
    funext x
    conv_lhs => rw [← Finset.univ_sum_single (u x)]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [e]
  exact integrable_finset_sum _ fun a _ =>
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single a 1 : ι → ℝ)).integrable_comp
      ((hu a).integrableOn_compact_subset hK hKc)

theorem int_mul_test {U : Set PlaneCoord} {h w : PlaneCoord → ℝ}
    (hh : LocallyIntegrableOn h U volume) (hw : Continuous w) (hc : HasCompactSupport w)
    (hs : tsupport w ⊆ U) : IntegrableOn (fun x => h x * w x) U volume := by
  have hK : IntegrableOn h (tsupport w) volume := hh.integrableOn_compact_subset hs hc
  have h2 : IntegrableOn (fun x => h x * w x) (tsupport w) volume :=
    hK.mul_continuousOn hw.continuousOn hc
  have hsupp : Function.support (fun x => h x * w x) ⊆ tsupport w := fun x hx =>
    subset_tsupport w (right_ne_zero_of_mul hx)
  exact ((integrableOn_iff_integrable_of_support_subset hsupp).mp h2).integrableOn

/-! ### Test functions -/

theorem fderiv_zero_of_nmem {χ : PlaneCoord → ℝ} {x : PlaneCoord}
    (h : x ∉ tsupport χ) (w : PlaneCoord) : fderiv ℝ χ x w = 0 := by
  have h0 : χ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := not_mem_tsupport_iff_eventuallyEq.mp h
  rw [h0.fderiv_eq, fderiv_const_apply]
  rfl

theorem tsupport_dir {φ : PlaneCoord → ℝ} (v : PlaneCoord) :
    tsupport (fun x => fderiv ℝ φ x v) ⊆ tsupport φ := by
  refine closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)
  by_contra h
  exact hx (fderiv_zero_of_nmem h v)

theorem test_dir_cont {U : Set PlaneCoord} {φ : PlaneCoord → ℝ} (hφ : IsChartTestFunction U φ)
    (v : PlaneCoord) : Continuous (fun x => fderiv ℝ φ x v) ∧
      HasCompactSupport (fun x => fderiv ℝ φ x v) ∧ tsupport (fun x => fderiv ℝ φ x v) ⊆ U :=
  ⟨((hφ.1 1).continuous_fderiv le_rfl).clm_apply continuous_const,
    hφ.2.1.fderiv_apply ℝ v, (tsupport_dir v).trans hφ.2.2⟩

theorem test_mul {U : Set PlaneCoord} (hU : IsOpen U) {a φ : PlaneCoord → ℝ}
    (ha : ∀ m : ℕ, ContDiffOn ℝ m a U) (hφ : IsChartTestFunction U φ) :
    IsChartTestFunction U (fun x => a x * φ x) := by
  refine ⟨fun m => ?_, hφ.2.1.mul_left, (tsupport_mul_subset_right).trans hφ.2.2⟩
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ U
  · exact ((ha m).contDiffAt (hU.mem_nhds hx)).mul (hφ.1 m).contDiffAt
  · have h0 : φ =ᶠ[𝓝 x] 0 := not_mem_tsupport_iff_eventuallyEq.mp fun h => hx (hφ.2.2 h)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [h0] with y hy
    simp [hy]

theorem setIntegral_eq_of_vanish {U W : Set PlaneCoord} (hWU : W ⊆ U) {F : PlaneCoord → ℝ}
    (hF : ∀ x, x ∉ W → F x = 0) : ∫ x in U, F x = ∫ x in W, F x := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hF x fun h => hx (hWU h),
    setIntegral_eq_integral_of_forall_compl_eq_zero hF]

/-! ### Weak derivatives -/

theorem weak_congr {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    {f f' g g' : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g)
    (hf : f =ᵐ[volume.restrict U] f') (hg : g =ᵐ[volume.restrict U] g') :
    chartWeakDeriv U v f' g' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨locInt_congr hU h1 hf, locInt_congr hU h2 hg, fun φ hφ => ?_⟩
  have e1 : (fun x => f x * fderiv ℝ φ x v) =ᵐ[volume.restrict U]
      fun x => f' x * fderiv ℝ φ x v := by
    filter_upwards [hf] with x hx
    rw [hx]
  have e2 : (fun x => g x * φ x) =ᵐ[volume.restrict U] fun x => g' x * φ x := by
    filter_upwards [hg] with x hx
    rw [hx]
  rw [← integral_congr_ae e1, ← integral_congr_ae e2]
  exact h3 φ hφ

theorem weak_restrict {U W : Set PlaneCoord} (hWU : W ⊆ U) {v : PlaneCoord}
    {f g : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g) : chartWeakDeriv W v f g := by
  obtain ⟨hf, hg, hid⟩ := h
  refine ⟨hf.mono_set hWU, hg.mono_set hWU, fun φ hφ => ?_⟩
  have key := hid φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hWU⟩
  have z1 : ∀ x, x ∉ W → f x * fderiv ℝ φ x v = 0 := fun x hx => by
    rw [fderiv_zero_of_nmem (fun h => hx (hφ.2.2 h)), mul_zero]
  have z2 : ∀ x, x ∉ W → g x * φ x = 0 := fun x hx => by
    rw [image_eq_zero_of_nmem_tsupport (fun h => hx (hφ.2.2 h)), mul_zero]
  rwa [setIntegral_eq_of_vanish hWU z1, setIntegral_eq_of_vanish hWU z2] at key

theorem weak_unique {U : Set PlaneCoord} (hU : IsOpen U) {v : PlaneCoord}
    {f g g' : PlaneCoord → ℝ} (h : chartWeakDeriv U v f g) (h' : chartWeakDeriv U v f g') :
    g =ᵐ[volume.restrict U] g' := by
  have hz : ∀ᵐ x ∂(volume : Measure PlaneCoord), x ∈ U → (g - g') x = 0 := by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (h.2.1.sub h'.2.1)
      fun φ hφ hφc hφU => ?_
    have hT : IsChartTestFunction U φ := ⟨fun m => hφ.of_le (by exact_mod_cast le_top), hφc, hφU⟩
    have I1 := int_mul_test h.2.1 (hT.1 0).continuous hφc hφU
    have I2 := int_mul_test h'.2.1 (hT.1 0).continuous hφc hφU
    have k1 := h.2.2 φ hT
    have k2 := h'.2.2 φ hT
    have k : ∫ x in U, g x * φ x = ∫ x in U, g' x * φ x := by
      have := k1.symm.trans k2
      linarith
    have e : ∫ x, φ x • (g - g') x = ∫ x in U, (g x * φ x - g' x * φ x) := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [Pi.sub_apply, smul_eq_mul]
        ring
      · intro x hx
        have h0 : φ x = 0 := image_eq_zero_of_nmem_tsupport fun hh => hx (hφU hh)
        simp [h0]
    rw [e, integral_sub I1 I2, k, sub_self]
  refine (ae_restrict_iff' hU.measurableSet).2 (hz.mono fun x hx hxU => ?_)
  exact sub_eq_zero.1 (hx hxU)

theorem weak_add {U : Set PlaneCoord} {v : PlaneCoord} {f₁ f₂ g₁ g₂ : PlaneCoord → ℝ}
    (h₁ : chartWeakDeriv U v f₁ g₁) (h₂ : chartWeakDeriv U v f₂ g₂) :
    chartWeakDeriv U v (fun x => f₁ x + f₂ x) (fun x => g₁ x + g₂ x) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun φ hφ => ?_⟩
  obtain ⟨c, cs, ct⟩ := test_dir_cont hφ v
  have e1 : ∫ x in U, (f₁ x + f₂ x) * fderiv ℝ φ x v =
      (∫ x in U, f₁ x * fderiv ℝ φ x v) + ∫ x in U, f₂ x * fderiv ℝ φ x v := by
    rw [← integral_add (int_mul_test h₁.1 c cs ct) (int_mul_test h₂.1 c cs ct)]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have e2 : ∫ x in U, (g₁ x + g₂ x) * φ x = (∫ x in U, g₁ x * φ x) + ∫ x in U, g₂ x * φ x := by
    rw [← integral_add (int_mul_test h₁.2.1 (hφ.1 0).continuous hφ.2.1 hφ.2.2)
      (int_mul_test h₂.2.1 (hφ.1 0).continuous hφ.2.1 hφ.2.2)]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [e1, e2, h₁.2.2 φ hφ, h₂.2.2 φ hφ, neg_add]

theorem weak_sum {α : Type*} (s : Finset α) {U : Set PlaneCoord} {v : PlaneCoord}
    {f g : α → PlaneCoord → ℝ} (h : ∀ i ∈ s, chartWeakDeriv U v (f i) (g i)) :
    chartWeakDeriv U v (fun x => ∑ i ∈ s, f i x) (fun x => ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact weak_zero_fn U v
  | @insert a s ha ih =>
    have h' := weak_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha]
    exact h'

theorem weak_classical {U : Set PlaneCoord} (hU : IsOpen U) (v : PlaneCoord)
    {a : PlaneCoord → ℝ} (ha : ∀ m : ℕ, ContDiffOn ℝ m a U) :
    chartWeakDeriv U v a (fun x => fderiv ℝ a x v) := by
  have h1 : chartWeakDeriv U v (fun _ : PlaneCoord => (1 : ℝ))
      (fun y => fderiv ℝ (fun _ : PlaneCoord => (1 : ℝ)) y v) := weak_smooth contDiff_const v
  have h := weakMultiplier U hU v a _ _ ha h1
  have e1 : (fun x => a x * (1 : ℝ)) = a := by
    funext x
    rw [mul_one]
  have e2 : (fun x => a x * fderiv ℝ (fun _ : PlaneCoord => (1 : ℝ)) x v +
      1 * fderiv ℝ a x v) = fun x => fderiv ℝ a x v := by
    funext x
    simp
  rwa [e1, e2] at h

theorem weak_shift {R : Set PlaneCoord} (hR : IsOpen R) {v : PlaneCoord} {h g : PlaneCoord → ℝ}
    (n : ℤ) (hw : chartWeakDeriv R v h g) :
    chartWeakDeriv (shift (-n) ⁻¹' R) v (fun y => h (shift (-n) y)) (fun y => g (shift (-n) y)) := by
  have hR' : IsOpen (shift (-n) ⁻¹' R) := hR.preimage (continuous_shift _)
  have hemb : MeasurableEmbedding (shift (-n)) :=
    (Homeomorph.addRight (((-n : ℤ) : ℝ) • planeDir 0)).measurableEmbedding
  have hmp := (measurePreserving_shift (-n)).restrict_preimage (s := R) hR.measurableSet
  have hloc : ∀ q : PlaneCoord → ℝ, LocallyIntegrableOn q R volume →
      LocallyIntegrableOn (fun y => q (shift (-n) y)) (shift (-n) ⁻¹' R) volume := by
    intro q hq
    refine (locallyIntegrableOn_iff hR'.isLocallyClosed).mpr fun K hK hKc => ?_
    have himg : shift (-n) '' K ⊆ R := by
      rintro y ⟨x, hx, rfl⟩
      exact hK hx
    have h1 := hq.integrableOn_compact_subset himg (hKc.image (continuous_shift _))
    have h2 := ((measurePreserving_shift (-n)).integrableOn_comp_preimage hemb).2 h1
    have e : shift (-n) ⁻¹' (shift (-n) '' K) = K := preimage_image_eq _ hemb.injective
    rw [e] at h2
    exact h2
  refine ⟨hloc h hw.1, hloc g hw.2.1, fun φ hφ => ?_⟩
  set ψ : PlaneCoord → ℝ := fun x => φ (shift n x) with hψdef
  have hψ : IsChartTestFunction R ψ := by
    refine ⟨fun m => (hφ.1 m).comp (contDiff_shift n m), ?_, ?_⟩
    · exact hφ.2.1.comp_homeomorph (Homeomorph.addRight ((n : ℝ) • planeDir 0))
    · intro x hx
      have h1 : shift n x ∈ tsupport φ :=
        closure_minimal (s := Function.support ψ) (t := shift n ⁻¹' tsupport φ)
          (fun y hy => subset_tsupport φ hy)
          ((isClosed_tsupport φ).preimage (continuous_shift n)) hx
      have h2 := hφ.2.2 h1
      rw [mem_preimage, shift_neg_shift] at h2
      exact h2
  have key := hw.2.2 ψ hψ
  have hd : ∀ y, fderiv ℝ ψ (shift (-n) y) v = fderiv ℝ φ y v := by
    intro y
    have e : fderiv ℝ ψ (shift (-n) y) = fderiv ℝ φ (shift n (shift (-n) y)) := by
      exact fderiv_comp_add_right (𝕜 := ℝ) (f := φ) (x := shift (-n) y) ((n : ℝ) • planeDir 0)
    rw [e, shift_shift_neg]
  have c1 : ∫ y in shift (-n) ⁻¹' R, h (shift (-n) y) * fderiv ℝ φ y v =
      ∫ x in R, h x * fderiv ℝ ψ x v := by
    rw [← hmp.integral_comp hemb (fun x => h x * fderiv ℝ ψ x v)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show _ = h (shift (-n) y) * fderiv ℝ ψ (shift (-n) y) v
    rw [hd]
  have c2 : ∫ y in shift (-n) ⁻¹' R, g (shift (-n) y) * φ y = ∫ x in R, g x * ψ x := by
    rw [← hmp.integral_comp hemb (fun x => g x * ψ x)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    show _ = g (shift (-n) y) * φ (shift n (shift (-n) y))
    rw [shift_shift_neg]
  rw [c1, c2]
  exact key

/-- A function of chart Sobolev class at least one, with its first weak derivatives in `L²`. -/
theorem weak_one {U : Set PlaneCoord} (hU : IsOpen U) {k : ℕ} (hk : 1 ≤ k) {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U k 2 f) : Memℒp f 2 (volume.restrict U) ∧
      ∀ i : Fin 2, ∃ g : PlaneCoord → ℝ, chartWeakDeriv U (planeDir i) f g ∧
        Memℒp g 2 (volume.restrict U) := by
  obtain ⟨G, hG⟩ := hf
  have m0 : ((0, 0) : ℕ × ℕ) ∈ chartMultiIndices k := by
    simp [chartMultiIndices]
  have h0 := hG (0, 0) m0
  have e0 : f =ᵐ[volume.restrict U] G (0, 0) := h0.1
  have hfL : Memℒp f 2 (volume.restrict U) := (memℒp_congr_ae e0).2 h0.2
  refine ⟨hfL, fun i => ?_⟩
  have step : ∀ ab : ℕ × ℕ, ab ∈ chartMultiIndices k → chartDirectionWord ab = [planeDir i] →
      ∃ g : PlaneCoord → ℝ, chartWeakDeriv U (planeDir i) f g ∧
        Memℒp g 2 (volume.restrict U) := by
    intro ab hab hw
    have h1 := hG ab hab
    have h2 : chartWeakDerivWord U [planeDir i] f (G ab) := by
      have := h1.1
      unfold chartWeakDerivMulti at this
      rwa [hw] at this
    obtain ⟨q, hq, hd⟩ := h2
    have hq' : f =ᵐ[volume.restrict U] q := hq
    exact ⟨G ab, weak_congr hU hd hq'.symm EventuallyEq.rfl, h1.2⟩
  have hi : i = 0 ∨ i = 1 := by
    fin_cases i <;> simp
  rcases hi with rfl | rfl
  · refine step (1, 0) ?_ rfl
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · refine step (0, 1) ?_ rfl
    simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega

/-! ### The strong form of the weak equation -/

section Equation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : ChartFirstOrder ι)

theorem adj_eq (b : ι) (φ : PlaneCoord → ℝ) (x : PlaneCoord) (a : ι) :
    D.adjointTest b φ x a =
      D.B x b a * φ x - ∑ d : Fin 2, fderiv ℝ (fun y => D.A y d b a * φ y) x (planeDir d) := by
  classical
  unfold ChartFirstOrder.adjointTest ChartFirstOrder.formalAdjoint
  simp [mul_ite, Finset.sum_ite_eq']

theorem adj_zero (b : ι) {φ : PlaneCoord → ℝ} {x : PlaneCoord} (hx : x ∉ tsupport φ) (a : ι) :
    D.adjointTest b φ x a = 0 := by
  have h0 : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := not_mem_tsupport_iff_eventuallyEq.mp hx
  have hφx : φ x = 0 := image_eq_zero_of_nmem_tsupport hx
  rw [adj_eq, hφx, mul_zero, zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun d _ => ?_
  have e : (fun y => D.A y d b a * φ y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [h0] with y hy
    rw [hy, mul_zero]
  rw [e.fderiv_eq, fderiv_const_apply]
  rfl

variable {U : Set PlaneCoord}

/-- The smoothness of the coefficients of `D` on `U`. -/
def SmoothCoeff (U : Set PlaneCoord) : Prop :=
  (∀ d i j, ∀ m : ℕ, ContDiffOn ℝ m (fun x => D.A x d i j) U) ∧
    ∀ i j, ∀ m : ℕ, ContDiffOn ℝ m (fun x => D.B x i j) U

theorem smoothCoeff_mono {W : Set PlaneCoord} (h : SmoothCoeff D U) (hW : W ⊆ U) :
    SmoothCoeff D W :=
  ⟨fun d i j m => (h.1 d i j m).mono hW, fun i j m => (h.2 i j m).mono hW⟩

theorem adj_integrable (hU : IsOpen U) (hD : SmoothCoeff D U) {u : PlaneCoord → ℝ}
    (hu : LocallyIntegrableOn u U volume) (b : ι) {φ : PlaneCoord → ℝ}
    (hφ : IsChartTestFunction U φ) (a : ι) :
    IntegrableOn (fun x => u x * D.adjointTest b φ x a) U volume := by
  have h1 := test_mul hU (hD.2 b a) hφ
  have I1 := int_mul_test hu (h1.1 0).continuous h1.2.1 h1.2.2
  have I2 : ∀ d : Fin 2, IntegrableOn
      (fun x => u x * fderiv ℝ (fun y => D.A y d b a * φ y) x (planeDir d)) U volume := by
    intro d
    obtain ⟨c, cs, ct⟩ := test_dir_cont (test_mul hU (hD.1 d b a) hφ) (planeDir d)
    exact int_mul_test hu c cs ct
  have I3 := integrable_finset_sum (Finset.univ : Finset (Fin 2)) fun d _ => I2 d
  refine (I1.sub I3).congr (Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply, adj_eq, mul_sub, Finset.mul_sum]

variable {u η : PlaneCoord → ι → ℝ} {du : Fin 2 → PlaneCoord → ι → ℝ}

theorem onJet_apply (x : PlaneCoord) (v : ι → ℝ) (dv : Fin 2 → ι → ℝ) (b : ι) :
    D.onJet x v dv b = (∑ d : Fin 2, ∑ a, D.A x d b a * dv d a) + ∑ a, D.B x b a * v a := by
  unfold ChartFirstOrder.onJet
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply]

theorem onJet_locInt (hU : IsOpen U) (hD : SmoothCoeff D U)
    (hu : ∀ d, chartWeakDerivVec U (planeDir d) u (du d)) (b : ι) :
    LocallyIntegrableOn (fun x => D.onJet x (u x) (fun d => du d x) b) U volume := by
  have e : (fun x => D.onJet x (u x) (fun d => du d x) b) = fun x =>
      (∑ d : Fin 2, ∑ a, D.A x d b a * du d x a) + ∑ a, D.B x b a * u x a := by
    funext x
    rw [onJet_apply]
  rw [e]
  have h1 := locInt_sum (Finset.univ : Finset (Fin 2)) (U := U)
    (f := fun d x => ∑ a, D.A x d b a * du d x a) fun d _ =>
      locInt_sum Finset.univ fun a _ => locInt_mul hU (hD.1 d b a 0).continuousOn (hu d a).2.1
  have h2 := locInt_sum (Finset.univ : Finset ι) (U := U)
    (f := fun a x => D.B x b a * u x a) fun a _ =>
      locInt_mul hU (hD.2 b a 0).continuousOn (hu 0 a).1
  exact h1.add h2

theorem defect_eq (hU : IsOpen U) (hD : SmoothCoeff D U)
    (hu : ∀ d, chartWeakDerivVec U (planeDir d) u (du d))
    (hη : ∀ a, LocallyIntegrableOn (fun x => η x a) U volume) (b : ι) {φ : PlaneCoord → ℝ}
    (hφ : IsChartTestFunction U φ) :
    D.defect U u η b φ =
      ∫ x in U, (D.onJet x (u x) (fun d => du d x) b - η x b) * φ x := by
  have hc : Continuous φ := (hφ.1 0).continuous
  have hui : ∀ a, LocallyIntegrableOn (fun x => u x a) U volume := fun a => (hu 0 a).1
  have IB : ∀ a, IntegrableOn (fun x => u x a * (D.B x b a * φ x)) U volume := by
    intro a
    have h1 := test_mul hU (hD.2 b a) hφ
    exact int_mul_test (hui a) (h1.1 0).continuous h1.2.1 h1.2.2
  have ID : ∀ a (d : Fin 2), IntegrableOn
      (fun x => u x a * fderiv ℝ (fun y => D.A y d b a * φ y) x (planeDir d)) U volume := by
    intro a d
    obtain ⟨c, cs, ct⟩ := test_dir_cont (test_mul hU (hD.1 d b a) hφ) (planeDir d)
    exact int_mul_test (hui a) c cs ct
  have IA : ∀ a (d : Fin 2), IntegrableOn
      (fun x => du d x a * (D.A x d b a * φ x)) U volume := by
    intro a d
    have h1 := test_mul hU (hD.1 d b a) hφ
    exact int_mul_test (hu d a).2.1 (h1.1 0).continuous h1.2.1 h1.2.2
  have hparts : ∀ a (d : Fin 2),
      ∫ x in U, u x a * fderiv ℝ (fun y => D.A y d b a * φ y) x (planeDir d) =
        -∫ x in U, du d x a * (D.A x d b a * φ x) := fun a d =>
    (hu d a).2.2 _ (test_mul hU (hD.1 d b a) hφ)
  have hL : ∫ x in U, ∑ a, u x a * D.adjointTest b φ x a =
      ∑ a, ((∫ x in U, u x a * (D.B x b a * φ x)) +
        ∑ d : Fin 2, ∫ x in U, du d x a * (D.A x d b a * φ x)) := by
    rw [integral_finset_sum _ fun a _ => adj_integrable D hU hD (hui a) b hφ a]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : (fun x => u x a * D.adjointTest b φ x a) = fun x =>
        u x a * (D.B x b a * φ x) -
          ∑ d : Fin 2, u x a * fderiv ℝ (fun y => D.A y d b a * φ y) x (planeDir d) := by
      funext x
      rw [adj_eq, mul_sub, Finset.mul_sum]
    rw [e, integral_sub (IB a) (integrable_finset_sum _ fun d _ => ID a d),
      integral_finset_sum _ fun d _ => ID a d]
    simp only [hparts, Finset.sum_neg_distrib, sub_neg_eq_add]
  have Iη : IntegrableOn (fun x => η x b * φ x) U volume :=
    int_mul_test (hη b) hc hφ.2.1 hφ.2.2
  have Io : IntegrableOn (fun x => D.onJet x (u x) (fun d => du d x) b * φ x) U volume :=
    int_mul_test (onJet_locInt D hU hD hu b) hc hφ.2.1 hφ.2.2
  have hR : ∫ x in U, D.onJet x (u x) (fun d => du d x) b * φ x =
      ∑ a, ((∫ x in U, u x a * (D.B x b a * φ x)) +
        ∑ d : Fin 2, ∫ x in U, du d x a * (D.A x d b a * φ x)) := by
    have e : (fun x => D.onJet x (u x) (fun d => du d x) b * φ x) = fun x =>
        ∑ a, (u x a * (D.B x b a * φ x) + ∑ d : Fin 2, du d x a * (D.A x d b a * φ x)) := by
      funext x
      rw [onJet_apply, Finset.sum_add_distrib, Finset.sum_comm, add_mul, Finset.sum_mul,
        Finset.sum_mul, add_comm]
      congr 1
      · exact Finset.sum_congr rfl fun a _ => by ring
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun d _ => by ring
    rw [e, integral_finset_sum]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [integral_add (IB a) (integrable_finset_sum _ fun d _ => IA a d),
        integral_finset_sum _ fun d _ => IA a d]
    · intro a _
      exact (IB a).add (integrable_finset_sum _ fun d _ => IA a d)
  unfold ChartFirstOrder.defect nodeDefectPairing
  rw [hL, ← hR, ← integral_sub Io Iη]
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

/-- For a function with first weak derivatives, the weak equation is the pointwise equation
almost everywhere. -/
theorem weakEq_iff (hU : IsOpen U) (hD : SmoothCoeff D U)
    (hu : ∀ d, chartWeakDerivVec U (planeDir d) u (du d))
    (hη : ∀ a, LocallyIntegrableOn (fun x => η x a) U volume) :
    D.WeakEquation U u η ↔
      ∀ᵐ x ∂(volume.restrict U), D.onJet x (u x) (fun d => du d x) = η x := by
  have hui : ∀ a, LocallyIntegrableOn (fun x => u x a) U volume := fun a => (hu 0 a).1
  constructor
  · intro h
    have hb : ∀ b, ∀ᵐ x ∂(volume.restrict U), D.onJet x (u x) (fun d => du d x) b = η x b := by
      intro b
      have hz : ∀ᵐ x ∂(volume : Measure PlaneCoord), x ∈ U →
          ((fun y => D.onJet y (u y) (fun d => du d y) b) - fun y => η y b) x = 0 := by
        refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
          ((onJet_locInt D hU hD hu b).sub (hη b)) fun φ hφ hφc hφU => ?_
        have hT : IsChartTestFunction U φ :=
          ⟨fun m => hφ.of_le (by exact_mod_cast le_top), hφc, hφU⟩
        have k := h.2.2 b φ hT
        rw [defect_eq D hU hD hu hη b hT] at k
        rw [← k, setIntegral_eq_integral_of_forall_compl_eq_zero]
        · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [Pi.sub_apply, smul_eq_mul]
          ring
        · intro x hx
          have h0 : φ x = 0 := image_eq_zero_of_nmem_tsupport fun hh => hx (hφU hh)
          rw [h0, mul_zero]
      refine (ae_restrict_iff' hU.measurableSet).2 (hz.mono fun x hx hxU => ?_)
      exact sub_eq_zero.1 (hx hxU)
    filter_upwards [ae_all_iff.2 hb] with x hx
    exact funext hx
  · intro h
    refine ⟨locInt_pi hU hui, locInt_pi hU hη, fun b φ hφ => ?_⟩
    rw [defect_eq D hU hD hu hη b hφ]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h] with x hx
    rw [congrFun hx b, sub_self, zero_mul, Pi.zero_apply]

/-! ### Locality -/

theorem defect_restrict {W : Set PlaneCoord} (hWU : W ⊆ U) (b : ι) {φ : PlaneCoord → ℝ}
    (hφ : tsupport φ ⊆ W) : D.defect U u η b φ = D.defect W u η b φ := by
  unfold ChartFirstOrder.defect nodeDefectPairing
  rw [setIntegral_eq_of_vanish hWU (F := fun x => ∑ a, u x a * D.adjointTest b φ x a),
    setIntegral_eq_of_vanish hWU (F := fun x => η x b * φ x)]
  · intro x hx
    rw [image_eq_zero_of_nmem_tsupport (fun h => hx (hφ h)), mul_zero]
  · intro x hx
    exact Finset.sum_eq_zero fun a _ => by
      rw [adj_zero D b (fun h => hx (hφ h)) a, mul_zero]

theorem weakEq_restrict {W : Set PlaneCoord} (hWU : W ⊆ U) (h : D.WeakEquation U u η) :
    D.WeakEquation W u η := by
  refine ⟨h.1.mono_set hWU, h.2.1.mono_set hWU, fun b φ hφ => ?_⟩
  rw [← defect_restrict D hWU b hφ.2.2]
  exact h.2.2 b φ ⟨hφ.1, hφ.2.1, hφ.2.2.trans hWU⟩

theorem weakEq_glue (hU : IsOpen U) (hD : SmoothCoeff D U)
    (hui : LocallyIntegrableOn u U volume) (hηi : LocallyIntegrableOn η U volume)
    (h : ∀ z ∈ U, ∃ W : Set PlaneCoord, IsOpen W ∧ z ∈ W ∧ W ⊆ U ∧ D.WeakEquation W u η) :
    D.WeakEquation U u η := by
  refine ⟨hui, hηi, fun b φ hφ => ?_⟩
  set K : Set PlaneCoord := tsupport φ with hK
  have hKc : IsCompact K := hφ.2.1
  choose W hWo hzW hWU hW using fun z : K => h z.1 (hφ.2.2 z.2)
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover W hWo
    (fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hzW ⟨z, hz⟩⟩)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (modelWithCornersSelf ℝ PlaneCoord) (s := K) (isClosed_tsupport φ)
    (fun i : t => W i.1) (fun i => hWo i.1) (by
      intro z hz
      obtain ⟨i, hi⟩ := mem_iUnion.1 (ht hz)
      obtain ⟨hit, hzi⟩ := mem_iUnion.1 hi
      exact mem_iUnion.2 ⟨⟨i, hit⟩, hzi⟩)
  set ψ : t → PlaneCoord → ℝ := fun i x => ρ i x * φ x with hψ
  have hψs : ∀ i, tsupport (ψ i) ⊆ W i.1 := fun i =>
    (tsupport_mul_subset_left).trans (hρ i)
  have hψT : ∀ i, IsChartTestFunction U (ψ i) := by
    intro i
    refine ⟨fun m => ?_, hφ.2.1.mul_left, (hψs i).trans (hWU i.1)⟩
    exact ((ρ i).contMDiff.contDiff.of_le (by exact_mod_cast le_top)).mul (hφ.1 m)
  have hsum : ∀ x, ∑ i, ψ i x = φ x := by
    intro x
    by_cases hx : φ x = 0
    · simp [hψ, hx]
    · have hxK : x ∈ K := subset_tsupport φ hx
      have h1 := ρ.sum_eq_one hxK
      rw [finsum_eq_sum_of_fintype] at h1
      simp only [hψ]
      rw [← Finset.sum_mul, h1, one_mul]
  have hzero : ∀ i, D.defect U u η b (ψ i) = 0 := by
    intro i
    rw [defect_restrict D (hWU i.1) b (hψs i)]
    exact (hW i.1).2.2 b (ψ i) ⟨(hψT i).1, (hψT i).2.1, hψs i⟩
  have hadj : ∀ x ∈ U, ∀ a, D.adjointTest b φ x a = ∑ i, D.adjointTest b (ψ i) x a := by
    intro x hx a
    simp only [adj_eq]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    have e : (fun y => D.A y d b a * φ y) = fun y => ∑ i, D.A y d b a * ψ i y := by
      funext y
      rw [← Finset.mul_sum, hsum]
    have hdiff : ∀ i ∈ (Finset.univ : Finset t),
        DifferentiableAt ℝ (fun y => D.A y d b a * ψ i y) x := by
      intro i _
      exact (((hD.1 d b a 1).contDiffAt (hU.mem_nhds hx)).differentiableAt le_rfl).mul
        (((hψT i).1 1).differentiable le_rfl x)
    rw [e, fderiv_sum hdiff, ContinuousLinearMap.sum_apply]
  have huc : ∀ a, LocallyIntegrableOn (fun x => u x a) U volume := fun a => locInt_comp hU hui a
  have hηc : LocallyIntegrableOn (fun x => η x b) U volume := locInt_comp hU hηi b
  have I1 : ∀ i, IntegrableOn (fun x => ∑ a, u x a * D.adjointTest b (ψ i) x a) U volume :=
    fun i => integrable_finset_sum _ fun a _ => adj_integrable D hU hD (huc a) b (hψT i) a
  have I2 : ∀ i, IntegrableOn (fun x => η x b * ψ i x) U volume := fun i =>
    int_mul_test hηc ((hψT i).1 0).continuous (hψT i).2.1 (hψT i).2.2
  have key : D.defect U u η b φ = ∑ i, D.defect U u η b (ψ i) := by
    unfold ChartFirstOrder.defect nodeDefectPairing
    rw [Finset.sum_sub_distrib, ← integral_finset_sum _ fun i _ => I1 i,
      ← integral_finset_sum _ fun i _ => I2 i]
    congr 1
    · refine setIntegral_congr_fun hU.measurableSet fun x hx => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hadj x hx a, Finset.mul_sum]
    · refine setIntegral_congr_fun hU.measurableSet fun x _ => ?_
      show η x b * φ x = ∑ i, η x b * ψ i x
      rw [← Finset.mul_sum, hsum]
  rw [key]
  exact Finset.sum_eq_zero fun i _ => hzero i

end Equation

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerThickening.Bridge

end

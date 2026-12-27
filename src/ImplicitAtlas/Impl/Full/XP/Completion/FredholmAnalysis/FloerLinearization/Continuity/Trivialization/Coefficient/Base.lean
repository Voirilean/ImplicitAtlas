import Mathlib
import ImplicitAtlas.Specs.Full.EL.FloerTrivializationPieces
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube.Basic

/-!
Chart expressions of the coefficient `A(s, m₁, m₂)` and elementary chart Sobolev helpers.
-/

noncomputable section

set_option autoImplicit false

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Coefficient

open MeasureTheory Set Filter Metric ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.FloerEndMap.Tube
open scoped Manifold ContDiff Topology ENNReal

/-! ### Chart Sobolev helpers -/

theorem enorm_ne_top {U : Set PlaneCoord} {k : ℕ} {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U k 2 f) : chartSobolevENorm U k 2 f ≠ ⊤ := by
  obtain ⟨G, hG⟩ := hf
  refine ne_top_of_le_ne_top ?_ (enorm_le_jet hG)
  refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
  rw [jetPow_eq]
  refine (ENNReal.sum_lt_top.2 fun ab hab => ?_).ne
  exact sq_finite (hG ab hab).2

theorem sob_order {U : Set PlaneCoord} {m k : ℕ} (h : m ≤ k) {f : PlaneCoord → ℝ}
    (hf : IsChartSobolev U k 2 f) : IsChartSobolev U m 2 f := by
  obtain ⟨G, hG⟩ := hf
  refine ⟨G, fun ab hab => hG ab ?_⟩
  simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab ⊢
  omega

/-- Classical iterated directional derivative along a word. -/
def dword : List PlaneCoord → (PlaneCoord → ℝ) → PlaneCoord → ℝ
  | [], f => f
  | v :: w, f => fun y => fderiv ℝ (dword w f) y v

theorem dword_smooth {f : PlaneCoord → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ w : List PlaneCoord, ContDiff ℝ ∞ (dword w f)
  | [] => hf
  | _ :: w => ((dword_smooth hf w).fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by exact le_rfl)).clm_apply
      contDiff_const

theorem weak_smooth {U : Set PlaneCoord} {g : PlaneCoord → ℝ} (hg : ContDiff ℝ ∞ g)
    (v : PlaneCoord) : chartWeakDeriv U v g (fun y => fderiv ℝ g y v) := by
  have h1 : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ ⊤)
  have hg' : Continuous fun y => fderiv ℝ g y v :=
    (hg.continuous_fderiv h1).clm_apply continuous_const
  refine ⟨hg.continuous.locallyIntegrable.locallyIntegrableOn U,
    hg'.locallyIntegrable.locallyIntegrableOn U, fun φ hφ => ?_⟩
  obtain ⟨hφs, hφc, hφU⟩ := hφ
  have hφ1 : ContDiff ℝ 1 φ := hφs 1
  have hφ' : Continuous fun y => fderiv ℝ φ y v :=
    (hφ1.continuous_fderiv le_rfl).clm_apply continuous_const
  have hφ'c : HasCompactSupport fun y => fderiv ℝ φ y v := hφc.fderiv_apply (𝕜 := ℝ) v
  have z1 : ∀ x ∉ U, g x * (fderiv ℝ φ x) v = 0 := by
    intro x hx
    have : x ∉ tsupport φ := fun h => hx (hφU h)
    rw [fderiv_of_not_mem_tsupport ℝ this]
    simp
  have z2 : ∀ x ∉ U, fderiv ℝ g x v * φ x = 0 := by
    intro x hx
    have : x ∉ tsupport φ := fun h => hx (hφU h)
    rw [image_eq_zero_of_nmem_tsupport this, mul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero z1,
    setIntegral_eq_integral_of_forall_compl_eq_zero z2]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((hg'.mul hφ1.continuous).integrable_of_hasCompactSupport (hφc.mul_left))
    ((hg.continuous.mul hφ').integrable_of_hasCompactSupport (hφ'c.mul_left))
    ((hg.continuous.mul hφ1.continuous).integrable_of_hasCompactSupport (hφc.mul_left))
    (hg.differentiable h1) (hφ1.differentiable le_rfl)

theorem word_smooth {U : Set PlaneCoord} {f : PlaneCoord → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∀ w : List PlaneCoord, chartWeakDerivWord U w f (dword w f)
  | [] => show f =ᵐ[volume.restrict U] f from EventuallyEq.rfl
  | v :: w => ⟨dword w f, word_smooth hf w, weak_smooth (dword_smooth hf w) v⟩

theorem sob_smooth {U : Set PlaneCoord} (hU : IsOpen U) (hUb : Bornology.IsBounded U) {k : ℕ}
    {f : PlaneCoord → ℝ} (hf : ContDiff ℝ ∞ f) : IsChartSobolev U k 2 f := by
  refine ⟨fun ab => dword (chartDirectionWord ab) f, fun ab _ => ⟨word_smooth hf _, ?_⟩⟩
  have hc : Continuous (dword (chartDirectionWord ab) f) := (dword_smooth hf _).continuous
  have hcomp : IsCompact (closure U) := hUb.isCompact_closure
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hc.continuousOn
  have hfin : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hUb.measure_lt_top⟩
  refine Memℒp.of_bound hc.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem hU.measurableSet] with y hy
  exact hC y (subset_closure hy)

/-! ### The coefficient in target charts -/

variable {T : FloerTarget}

/-- The domain of the chart expression of the coefficient. -/
def coeffSet (O : Set (ℝ × T.M × T.M)) (a b : T.M) : Set (ℝ × T.E × T.E) :=
  {z | z.2.1 ∈ (extChartAt T.I a).target ∧ z.2.2 ∈ (extChartAt T.I b).target ∧
    (z.1, (extChartAt T.I a).symm z.2.1, (extChartAt T.I b).symm z.2.2) ∈ O}

/-- The chart expression of the coefficient. -/
def coeffChart (A : ℝ → T.M → T.M → (T.E →L[ℝ] T.E)) (a b : T.M) (z : ℝ × T.E × T.E) :
    T.E →L[ℝ] T.E :=
  let m₁ := (extChartAt T.I a).symm z.2.1
  let m₂ := (extChartAt T.I b).symm z.2.2
  (T.toCoords b m₂).comp ((A z.1 m₁ m₂).comp (T.fromCoords a m₁))

theorem isOpen_coeffSet {O : Set (ℝ × T.M × T.M)} (hO : IsOpen O) (a b : T.M) :
    IsOpen (coeffSet O a b) := by
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  set D : Set (ℝ × T.E × T.E) :=
    {z | z.2.1 ∈ (extChartAt T.I a).target ∧ z.2.2 ∈ (extChartAt T.I b).target} with hD
  have hDo : IsOpen D :=
    ((isOpen_extChartAt_target (I := T.I) a).preimage (continuous_fst.comp continuous_snd)).inter
      ((isOpen_extChartAt_target (I := T.I) b).preimage (continuous_snd.comp continuous_snd))
  have hc : ContinuousOn (fun z : ℝ × T.E × T.E =>
      (z.1, (extChartAt T.I a).symm z.2.1, (extChartAt T.I b).symm z.2.2)) D := by
    refine continuous_fst.continuousOn.prod (ContinuousOn.prod ?_ ?_)
    · exact (continuousOn_extChartAt_symm (I := T.I) a).comp
        (continuous_fst.comp continuous_snd).continuousOn fun z hz => hz.1
    · exact (continuousOn_extChartAt_symm (I := T.I) b).comp
        (continuous_snd.comp continuous_snd).continuousOn fun z hz => hz.2
  have e : coeffSet O a b = D ∩ (fun z : ℝ × T.E × T.E =>
      (z.1, (extChartAt T.I a).symm z.2.1, (extChartAt T.I b).symm z.2.2)) ⁻¹' O := by
    ext z
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [e]
  exact hc.isOpen_inter_preimage hDo hO

/-- `fromCoords` inverts `toCoords` on the chart domain. -/
theorem from_to (a m : T.M) (hm : m ∈ (extChartAt T.I a).source) (v : T.E) :
    T.fromCoords a m (T.toCoords a m v) = v := by
  letI := T.σ.manifold
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  have d1 : MDifferentiableAt T.I 𝓘(ℝ, T.E) (extChartAt T.I a) m :=
    (contMDiffAt_extChartAt' (I := T.I) (n := ∞)
      (by rwa [extChartAt_source] at hm)).mdifferentiableAt
      (by exact WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ ⊤))
  have d2 : MDifferentiableAt 𝓘(ℝ, T.E) T.I (extChartAt T.I a).symm (extChartAt T.I a m) :=
    ((contMDiffOn_extChartAt_symm (I := T.I) (n := ∞) a).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds ((extChartAt T.I a).map_source hm))).mdifferentiableAt
      (by exact WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ ⊤))
  have hc := d2.hasMFDerivAt.comp m d1.hasMFDerivAt
  have hid := hc.congr_of_eventuallyEq (f₁ := (id : T.M → T.M)) (by
    filter_upwards [(isOpen_extChartAt_source (I := T.I) a).mem_nhds hm] with w hw
    exact ((extChartAt T.I a).left_inv hw).symm)
  have huniq := hid.mfderiv.symm.trans (mfderiv_id (I := T.I) (x := m))
  exact DFunLike.congr_fun huniq v

/-- `toCoords` inverts `fromCoords` on the chart domain. -/
theorem to_from (a m : T.M) (hm : m ∈ (extChartAt T.I a).source) (v : T.E) :
    T.toCoords a m (T.fromCoords a m v) = v := by
  letI := T.σ.manifold
  haveI : T.I.Boundaryless := ⟨T.boundaryless⟩
  have ht := (extChartAt T.I a).map_source hm
  have hs : (extChartAt T.I a).symm (extChartAt T.I a m) = m := (extChartAt T.I a).left_inv hm
  have d1 : MDifferentiableAt T.I 𝓘(ℝ, T.E) (extChartAt T.I a)
      ((extChartAt T.I a).symm (extChartAt T.I a m)) := by
    rw [hs]
    exact (contMDiffAt_extChartAt' (I := T.I) (n := ∞)
      (by rwa [extChartAt_source] at hm)).mdifferentiableAt
      (by exact WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ ⊤))
  have d2 : MDifferentiableAt 𝓘(ℝ, T.E) T.I (extChartAt T.I a).symm (extChartAt T.I a m) :=
    ((contMDiffOn_extChartAt_symm (I := T.I) (n := ∞) a).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds ht)).mdifferentiableAt
      (by exact WithTop.coe_le_coe.2 (le_top : (1 : ℕ∞) ≤ ⊤))
  have hc := d1.hasMFDerivAt.comp (extChartAt T.I a m) d2.hasMFDerivAt
  have hid := hc.congr_of_eventuallyEq (f₁ := (id : T.E → T.E)) (by
    filter_upwards [(isOpen_extChartAt_target (I := T.I) a).mem_nhds ht] with w hw
    exact ((extChartAt T.I a).right_inv hw).symm)
  have huniq := hid.mfderiv.symm.trans
    (mfderiv_id (I := 𝓘(ℝ, T.E)) (x := extChartAt T.I a m))
  have h := DFunLike.congr_fun huniq v
  have e : ∀ z : T.M, z = m → T.toCoords a z (T.fromCoords a m v) =
      T.toCoords a m (T.fromCoords a m v) := by
    rintro z rfl
    rfl
  rw [← e _ hs]
  exact h

/-- The chart expression applied to chart coordinates of a vector. -/
theorem coeffChart_toCoords (A : ℝ → T.M → T.M → (T.E →L[ℝ] T.E)) (a b : T.M) (s : ℝ)
    {m₁ m₂ : T.M} (h₁ : m₁ ∈ (extChartAt T.I a).source) (h₂ : m₂ ∈ (extChartAt T.I b).source)
    (v : T.E) :
    coeffChart A a b (s, extChartAt T.I a m₁, extChartAt T.I b m₂) (T.toCoords a m₁ v) =
      T.toCoords b m₂ (A s m₁ m₂ v) := by
  have e1 : (extChartAt T.I a).symm (extChartAt T.I a m₁) = m₁ := (extChartAt T.I a).left_inv h₁
  have e2 : (extChartAt T.I b).symm (extChartAt T.I b m₂) = m₂ := (extChartAt T.I b).left_inv h₂
  show (T.toCoords b ((extChartAt T.I b).symm (extChartAt T.I b m₂)))
    (A s ((extChartAt T.I a).symm (extChartAt T.I a m₁))
      ((extChartAt T.I b).symm (extChartAt T.I b m₂))
      (T.fromCoords a ((extChartAt T.I a).symm (extChartAt T.I a m₁)) (T.toCoords a m₁ v))) = _
  rw [e1, e2, from_to a m₁ h₁]

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerLinearization.Continuity.Trivialization.Coefficient

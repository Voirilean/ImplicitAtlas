import Mathlib
import ImplicitAtlas.Impl.Full.DM.BufferedCousinDecomposition.Geometry

/-!
# Transport of holomorphic vector fields through the normalization charts

A vector field on the normalization of the central fibre is given by its coefficient function in
the preferred charts.  For a chart `p i` of the cover, `factor C i x` is the derivative of the
parametrization `p i` read in the preferred chart at `x`; it does not vanish, and a field `f` is
holomorphic on an open set `S` contained in `U i` exactly when its coefficient
`z ↦ f (p i z) / factor C i (p i z)` in the coordinate `z` is holomorphic.  The factors of two
charts differ by the derivative of the transition function.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin

variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B}

theorem analyticAt_deriv' {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (deriv f) z :=
  ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).analyticAt _).comp h.fderiv

/-- A holomorphic vector field on `S`, given by its coefficients in the preferred charts. -/
def HolField (S : Set (F.obj b).val.curve.N) (f : (F.obj b).val.curve.N → ℂ) : Prop :=
  ∀ x ∈ S, ∃ X : ℂ → ℂ, AnalyticAt ℂ X (chartAt ℂ x x) ∧
    ∀ᶠ z in 𝓝 (chartAt ℂ x x),
      f ((chartAt ℂ x).symm z) = X z * chartFactor (F.obj b).val.curve.N x z

variable {D : WorkingCover F b}

/-- The derivative of the parametrization `p i`, read in the preferred chart at `x`. -/
def factor (C : NormalizationCharts D) (i : NI D) (x : (F.obj b).val.curve.N) : ℂ :=
  deriv (fun w => chartAt ℂ x (C.p i w)) (C.coord i x)

/-- The coefficient of a field in the coordinate of the chart `i`. -/
def localField (C : NormalizationCharts D) (i : NI D) (f : (F.obj b).val.curve.N → ℂ) (z : ℂ) :
    ℂ :=
  f (C.p i z) / factor C i (C.p i z)

variable (C : NormalizationCharts D)

/-- The points of the disc whose image lies in an open set form an open set. -/
theorem isOpen_preimage_p (i : NI D) {S : Set (F.obj b).val.curve.N} (hS : IsOpen S) :
    IsOpen (ball (0 : ℂ) (radius D i) ∩ C.p i ⁻¹' S) :=
  (C.p_smooth i).continuousOn.isOpen_inter_preimage isOpen_ball hS

/-- The parametrization read in a preferred chart is holomorphic. -/
theorem differentiableOn_read (i : NI D) (x : (F.obj b).val.curve.N) :
    DifferentiableOn ℂ (fun w => chartAt ℂ x (C.p i w))
      (ball (0 : ℂ) (radius D i) ∩ C.p i ⁻¹' (chartAt ℂ x).source) := by
  have h : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w => chartAt ℂ x (C.p i w))
      (ball (0 : ℂ) (radius D i) ∩ C.p i ⁻¹' (chartAt ℂ x).source) :=
    (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (x := x)).comp ((C.p_smooth i).mono inter_subset_left)
      fun w hw => hw.2
  exact (contMDiffOn_iff_contDiffOn.1 h).differentiableOn le_top

theorem analyticAt_read (i : NI D) (x : (F.obj b).val.curve.N) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) (radius D i)) (hx : C.p i z ∈ (chartAt ℂ x).source) :
    AnalyticAt ℂ (fun w => chartAt ℂ x (C.p i w)) z :=
  (differentiableOn_read C i x).analyticAt
    ((isOpen_preimage_p C i (chartAt ℂ x).open_source).mem_nhds ⟨hz, hx⟩)

/-- The coordinate of a chart read in a preferred chart is holomorphic. -/
theorem analyticAt_coord (i : NI D) (x : (F.obj b).val.curve.N) {u : ℂ}
    (hu : u ∈ (chartAt ℂ x).target) (hU : (chartAt ℂ x).symm u ∈ C.U i) :
    AnalyticAt ℂ (fun w => C.coord i ((chartAt ℂ x).symm w)) u := by
  have h : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w => C.coord i ((chartAt ℂ x).symm w))
      ((chartAt ℂ x).target ∩ (chartAt ℂ x).symm ⁻¹' C.U i) :=
    (C.coord_smooth i).comp ((contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (x := x)).mono
      inter_subset_left) fun w hw => hw.2
  exact ((contMDiffOn_iff_contDiffOn.1 h).differentiableOn le_top).analyticAt
    (((chartAt ℂ x).isOpen_inter_preimage_symm (C.isOpen i)).mem_nhds ⟨hu, hU⟩)

/-- The factor, computed through any preferred chart. -/
theorem factor_eq (i : NI D) (x : (F.obj b).val.curve.N) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) (radius D i)) (hx : C.p i z ∈ (chartAt ℂ x).source) :
    factor C i (C.p i z) =
      chartFactor (F.obj b).val.curve.N x (chartAt ℂ x (C.p i z)) *
        deriv (fun w => chartAt ℂ x (C.p i w)) z := by
  set e := chartAt ℂ x with he
  set e' := chartAt ℂ (C.p i z) with he'
  have hleft : e.symm (e (C.p i z)) = C.p i z := e.left_inv hx
  have hut : e (C.p i z) ∈ e.target := e.map_source hx
  -- the transition function of the two preferred charts
  have htr : DifferentiableAt ℂ (fun w => e' (e.symm w)) (e (C.p i z)) := by
    have h : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w => e' (e.symm w))
        (e.target ∩ e.symm ⁻¹' e'.source) :=
      (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (x := C.p i z)).comp
        ((contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (x := x)).mono inter_subset_left)
        fun w hw => hw.2
    refine ((contMDiffOn_iff_contDiffOn.1 h).differentiableOn le_top).differentiableAt
      ((e.isOpen_inter_preimage_symm e'.open_source).mem_nhds ⟨hut, ?_⟩)
    rw [mem_preimage, hleft]
    exact mem_chart_source ℂ (C.p i z)
  have hg : DifferentiableAt ℂ (fun w => e (C.p i w)) z :=
    (analyticAt_read C i x hz hx).differentiableAt
  have hev : (fun w => e' (C.p i w)) =ᶠ[𝓝 z]
      ((fun w => e' (e.symm w)) ∘ fun w => e (C.p i w)) := by
    filter_upwards [(isOpen_preimage_p C i e.open_source).mem_nhds ⟨hz, hx⟩] with w hw
    show e' (C.p i w) = e' (e.symm (e (C.p i w)))
    rw [e.left_inv hw.2]
  have hcf : chartFactor (F.obj b).val.curve.N x (e (C.p i z)) =
      deriv (fun w => e' (e.symm w)) (e (C.p i z)) := by
    unfold chartFactor
    rw [← he, hleft]
  unfold factor
  rw [C.coord_p i z hz, ← he', hev.deriv_eq, hcf]
  exact deriv_comp z htr hg

/-- **The factor does not vanish.** -/
theorem factor_ne_zero (i : NI D) (x : (F.obj b).val.curve.N) (hx : x ∈ C.U i) :
    factor C i x ≠ 0 := by
  set e := chartAt ℂ x with he
  have hz : C.coord i x ∈ ball (0 : ℂ) (radius D i) := C.coord_mem i x hx
  have hpz : C.p i (C.coord i x) = x := C.p_coord i x hx
  have hxs : C.p i (C.coord i x) ∈ e.source := by
    rw [hpz]
    exact mem_chart_source ℂ x
  have hg : DifferentiableAt ℂ (fun w => e (C.p i w)) (C.coord i x) :=
    (analyticAt_read C i x hz hxs).differentiableAt
  have hh : DifferentiableAt ℂ (fun w => C.coord i (e.symm w)) (e (C.p i (C.coord i x))) := by
    refine (analyticAt_coord C i x (e.map_source hxs) ?_).differentiableAt
    rw [← he, e.left_inv hxs, hpz]
    exact hx
  have hev : ((fun w => C.coord i (e.symm w)) ∘ fun w => e (C.p i w))
      =ᶠ[𝓝 (C.coord i x)] id := by
    filter_upwards [(isOpen_preimage_p C i e.open_source).mem_nhds ⟨hz, hxs⟩] with w hw
    show C.coord i (e.symm (e (C.p i w))) = w
    rw [e.left_inv hw.2, C.coord_p i w hw.1]
  have h1 := deriv_comp (C.coord i x) hh hg
  rw [hev.deriv_eq, deriv_id] at h1
  intro h0
  unfold factor at h0
  rw [← he] at h0
  rw [h0, mul_zero] at h1
  exact one_ne_zero h1

/-- **Holomorphy of a field is holomorphy of its coefficient in the chart.** -/
theorem holField_iff (i : NI D) (S : Set (F.obj b).val.curve.N) (hS : IsOpen S) (hSU : S ⊆ C.U i)
    (f : (F.obj b).val.curve.N → ℂ) :
    HolField S f ↔ DifferentiableOn ℂ (localField C i f)
      (ball (0 : ℂ) (radius D i) ∩ C.p i ⁻¹' S) := by
  have hW := isOpen_preimage_p C i hS
  constructor
  · intro h z₀ hz₀
    refine DifferentiableAt.differentiableWithinAt ?_
    set x := C.p i z₀ with hx
    set e := chartAt ℂ x with he
    set γ : ℂ → ℂ := fun w => e (C.p i w) with hγ
    have hxs : C.p i z₀ ∈ e.source := by
      rw [← hx]
      exact mem_chart_source ℂ x
    obtain ⟨X, hX, hev⟩ := h x hz₀.2
    have hγa : AnalyticAt ℂ γ z₀ := analyticAt_read C i x hz₀.1 hxs
    have hγ0 : γ z₀ = e x := rfl
    have hne : deriv γ z₀ ≠ 0 := by
      intro h0
      refine factor_ne_zero C i x (hSU hz₀.2) ?_
      have h1 := factor_eq C i x hz₀.1 hxs
      rw [← hx] at h1
      rw [h1, ← he, ← hγ, h0, mul_zero]
    have hXγ : DifferentiableAt ℂ (fun w => X (γ w) / deriv γ w) z₀ := by
      have h1 : DifferentiableAt ℂ X (γ z₀) := by
        rw [hγ0]
        exact hX.differentiableAt
      exact (h1.comp z₀ hγa.differentiableAt).div (analyticAt_deriv' hγa).differentiableAt hne
    refine hXγ.congr_of_eventuallyEq ?_
    have h2 : ∀ᶠ w in 𝓝 z₀, f (e.symm (γ w)) =
        X (γ w) * chartFactor (F.obj b).val.curve.N x (γ w) := by
      have hc : ContinuousAt γ z₀ := hγa.continuousAt
      exact hc.eventually (by rw [hγ0]; exact hev)
    filter_upwards [h2, hW.mem_nhds hz₀,
      (isOpen_preimage_p C i e.open_source).mem_nhds ⟨hz₀.1, hxs⟩] with w h2w hwW hws
    have hfac : factor C i (C.p i w) =
        chartFactor (F.obj b).val.curve.N x (γ w) * deriv γ w := factor_eq C i x hwW.1 hws.2
    have hnz := factor_ne_zero C i _ (hSU hwW.2)
    rw [hfac] at hnz
    have hf : f (C.p i w) = X (γ w) * chartFactor (F.obj b).val.curve.N x (γ w) := by
      rw [← h2w]
      exact congrArg f (e.left_inv hws.2).symm
    unfold localField
    rw [hfac, hf, mul_comm (X (γ w)), mul_div_mul_left _ _ (left_ne_zero_of_mul hnz)]
  · intro h x hxS
    set e := chartAt ℂ x with he
    have hxU : x ∈ C.U i := hSU hxS
    set z₀ := C.coord i x with hz₀
    have hz0b : z₀ ∈ ball (0 : ℂ) (radius D i) := C.coord_mem i x hxU
    have hpz : C.p i z₀ = x := C.p_coord i x hxU
    have hz0W : z₀ ∈ ball (0 : ℂ) (radius D i) ∩ C.p i ⁻¹' S := ⟨hz0b, by
      rw [mem_preimage, hpz]
      exact hxS⟩
    set η : ℂ → ℂ := fun u => C.coord i (e.symm u) with hη
    set γ : ℂ → ℂ := fun w => e (C.p i w) with hγ
    have hex : e x ∈ e.target := e.map_source (mem_chart_source ℂ x)
    have hsx : e.symm (e x) = x := e.left_inv (mem_chart_source ℂ x)
    have hηa : AnalyticAt ℂ η (e x) := by
      refine analyticAt_coord C i x hex ?_
      rw [← he, hsx]
      exact hxU
    have hη0 : η (e x) = z₀ := by
      show C.coord i (e.symm (e x)) = z₀
      rw [hsx]
    have hxs : C.p i z₀ ∈ e.source := by
      rw [hpz]
      exact mem_chart_source ℂ x
    have hγa : AnalyticAt ℂ γ z₀ := analyticAt_read C i x hz0b hxs
    have hla : AnalyticAt ℂ (localField C i f) z₀ := h.analyticAt (hW.mem_nhds hz0W)
    refine ⟨fun u => localField C i f (η u) * deriv γ (η u), ?_, ?_⟩
    · have h1 : AnalyticAt ℂ (fun w => localField C i f w * deriv γ w) (η (e x)) := by
        rw [hη0]
        exact hla.mul (analyticAt_deriv' hγa)
      exact h1.comp hηa
    · have h1 : ∀ᶠ u in 𝓝 (e x), u ∈ e.target ∩ e.symm ⁻¹' S :=
        (e.isOpen_inter_preimage_symm hS).mem_nhds ⟨hex, by rw [mem_preimage, hsx]; exact hxS⟩
      filter_upwards [h1] with u hu
      have huU : e.symm u ∈ C.U i := hSU hu.2
      have hpη : C.p i (η u) = e.symm u := C.p_coord i _ huU
      have hηb : η u ∈ ball (0 : ℂ) (radius D i) := C.coord_mem i _ huU
      have hus : C.p i (η u) ∈ e.source := by
        rw [hpη]
        exact e.map_target hu.1
      have hγη : e (C.p i (η u)) = u := by
        rw [hpη]
        exact e.right_inv hu.1
      have hfac : factor C i (C.p i (η u)) =
          chartFactor (F.obj b).val.curve.N x u * deriv γ (η u) := by
        have h2 := factor_eq C i x hηb hus
        rw [← he, hγη] at h2
        exact h2
      have hnz := factor_ne_zero C i _ huU
      rw [← hpη, hfac] at hnz
      show f (e.symm u) = localField C i f (η u) * deriv γ (η u) *
        chartFactor (F.obj b).val.curve.N x u
      unfold localField
      rw [hfac, hpη]
      rw [mul_assoc, mul_comm (deriv γ (η u)), div_mul_cancel₀ _ hnz]

/-- The transition identity for two charts which agree through a map `H` on an open set. -/
theorem factor_transition (i j : NI D) (H : ℂ → ℂ) (O : Set ℂ) (hO : IsOpen O)
    (hOi : O ⊆ ball (0 : ℂ) (radius D i))
    (hH : ∀ w ∈ O, H w ∈ ball (0 : ℂ) (radius D j) ∧ C.p i w = C.p j (H w))
    (z : ℂ) (hz : z ∈ O) :
    factor C i (C.p i z) = deriv H z * factor C j (C.p i z) := by
  set x := C.p i z with hx
  set e := chartAt ℂ x with he
  have hzi : z ∈ ball (0 : ℂ) (radius D i) := hOi hz
  have hxj : C.p j (H z) = x := (hH z hz).2.symm
  have hxs : x ∈ e.source := mem_chart_source ℂ x
  have hxU : x ∈ C.U j := by
    rw [← hxj]
    exact C.p_mem j _ (hH z hz).1
  have hHev : ∀ w ∈ O, H w = C.coord j (C.p i w) := fun w hw => by
    rw [(hH w hw).2, C.coord_p j _ (hH w hw).1]
  have hHd : DifferentiableAt ℂ H z := by
    have h1 : AnalyticAt ℂ (fun u => C.coord j (e.symm u)) (e x) := by
      refine analyticAt_coord C j x (e.map_source hxs) ?_
      rw [← he, e.left_inv hxs]
      exact hxU
    have h2 : AnalyticAt ℂ (fun w => e (C.p i w)) z := analyticAt_read C i x hzi (by
      rw [← hx]
      exact hxs)
    have h3 : DifferentiableAt ℂ ((fun u => C.coord j (e.symm u)) ∘ fun w => e (C.p i w)) z := by
      refine DifferentiableAt.comp z ?_ h2.differentiableAt
      exact h1.differentiableAt
    refine h3.congr_of_eventuallyEq ?_
    have h4 : ∀ᶠ w in 𝓝 z, w ∈ O ∩ (ball (0 : ℂ) (radius D i) ∩ C.p i ⁻¹' e.source) :=
      (hO.inter (isOpen_preimage_p C i e.open_source)).mem_nhds ⟨hz, hzi, by
        rw [mem_preimage, ← hx]
        exact hxs⟩
    filter_upwards [h4] with w hw
    show H w = C.coord j (e.symm (e (C.p i w)))
    rw [e.left_inv hw.2.2]
    exact hHev w hw.1
  have hcj : C.coord j x = H z := by
    rw [hHev z hz]
  have hγj : DifferentiableAt ℂ (fun w => e (C.p j w)) (H z) := by
    refine (analyticAt_read C j x (hH z hz).1 ?_).differentiableAt
    rw [hxj]
    exact hxs
  have hev : (fun w => e (C.p i w)) =ᶠ[𝓝 z] ((fun w => e (C.p j w)) ∘ H) := by
    filter_upwards [hO.mem_nhds hz] with w hw
    exact congrArg e (hH w hw).2
  have hci : C.coord i x = z := C.coord_p i z hzi
  unfold factor
  rw [← he, hci, hcj, hev.deriv_eq, mul_comm]
  exact deriv_comp z hγj hHd

/-- **The transport of fields and of the transition functions.** -/
theorem normalization_transport {D : WorkingCover F b} (C : NormalizationCharts D) :
    (∀ i x, x ∈ C.U i → factor C i x ≠ 0) ∧
    (∀ i (S : Set (F.obj b).val.curve.N), IsOpen S → S ⊆ C.U i →
      ∀ f : (F.obj b).val.curve.N → ℂ,
        HolField S f ↔ DifferentiableOn ℂ (localField C i f)
          (ball (0 : ℂ) (radius D i) ∩ C.p i ⁻¹' S)) ∧
    (∀ i j z, z ∈ D.Ov i j →
      factor C (pi D i) (C.p (pi D i) z) =
        deriv (D.G i j) z * factor C (pi D j) (C.p (pi D i) z)) ∧
    (∀ i j z, z ∈ D.Ax i j →
      factor C (pi D i) (C.p (pi D i) z) =
        deriv (D.Xb i j) z * factor C (xi D j) (C.p (pi D i) z)) ∧
    (∀ i j z, z ∈ D.Ay i j →
      factor C (pi D i) (C.p (pi D i) z) =
        deriv (D.Yb i j) z * factor C (yi D j) (C.p (pi D i) z)) := by
  refine ⟨fun i x hx => factor_ne_zero C i x hx,
    fun i S hS hSU f => holField_iff C i S hS hSU f, ?_, ?_, ?_⟩
  · intro i j z hz
    -- the transition function takes values in the disc
    have hG : ∀ w ∈ D.Ov i j, D.G i j w ∈ ball (0 : ℂ) D.r := by
      rintro w ⟨-, w', hw', he⟩
      have h1 : w' ∈ ball (0 : ℂ) 1 := ball_subset_ball D.r_hi.le hw'
      have h2 := ((D.hW j).2.2.2.2.1 w' h1 b D.hbV).2.2
      show D.φ j (D.ψ i w b) ∈ ball (0 : ℂ) D.r
      rw [← he, h2]
      exact hw'
    have hH : ∀ w ∈ D.Ov i j, D.G i j w ∈ ball (0 : ℂ) (radius D (pi D j)) ∧
        C.p (pi D i) w = C.p (pi D j) (D.G i j w) :=
      fun w hw => ⟨hG w hw, C.overlap i j w hw⟩
    have hOv : D.Ov i j = ball (0 : ℂ) (radius D (pi D i)) ∩ C.p (pi D i) ⁻¹' C.U (pi D j) := by
      ext w
      constructor
      · intro hw
        refine ⟨hw.1, ?_⟩
        rw [mem_preimage, (hH w hw).2]
        exact C.p_mem _ _ (hH w hw).1
      · rintro ⟨hw, hU⟩
        have h := C.overlap_mem i j _ (C.p_mem (pi D i) w hw) hU
        rwa [C.coord_p (pi D i) w hw] at h
    exact factor_transition C (pi D i) (pi D j) (D.G i j) (D.Ov i j)
      (by rw [hOv]; exact isOpen_preimage_p C _ (C.isOpen _)) (fun w hw => hw.1) hH z hz
  · intro i j z hz
    have hH : ∀ w ∈ D.Ax i j, D.Xb i j w ∈ ball (0 : ℂ) (radius D (xi D j)) ∧
        C.p (pi D i) w = C.p (xi D j) (D.Xb i j w) := by
      intro w hw
      refine ⟨?_, C.overlap_x i j w hw⟩
      rw [mem_ball_zero_iff]
      exact (D.work_bound hw.2.1).1
    have hOx : D.Ax i j = ball (0 : ℂ) (radius D (pi D i)) ∩ C.p (pi D i) ⁻¹' C.U (xi D j) := by
      ext w
      constructor
      · intro hw
        refine ⟨hw.1, ?_⟩
        rw [mem_preimage, (hH w hw).2]
        exact C.p_mem _ _ (hH w hw).1
      · rintro ⟨hw, hU⟩
        have h := C.overlap_x_mem i j _ (C.p_mem (pi D i) w hw) hU
        rwa [C.coord_p (pi D i) w hw] at h
    exact factor_transition C (pi D i) (xi D j) (D.Xb i j) (D.Ax i j)
      (by rw [hOx]; exact isOpen_preimage_p C _ (C.isOpen _)) (fun w hw => hw.1) hH z hz
  · intro i j z hz
    have hH : ∀ w ∈ D.Ay i j, D.Yb i j w ∈ ball (0 : ℂ) (radius D (yi D j)) ∧
        C.p (pi D i) w = C.p (yi D j) (D.Yb i j w) := by
      intro w hw
      refine ⟨?_, C.overlap_y i j w hw⟩
      rw [mem_ball_zero_iff]
      exact (D.work_bound hw.2.1).2
    have hOy : D.Ay i j = ball (0 : ℂ) (radius D (pi D i)) ∩ C.p (pi D i) ⁻¹' C.U (yi D j) := by
      ext w
      constructor
      · intro hw
        refine ⟨hw.1, ?_⟩
        rw [mem_preimage, (hH w hw).2]
        exact C.p_mem _ _ (hH w hw).1
      · rintro ⟨hw, hU⟩
        have h := C.overlap_y_mem i j _ (C.p_mem (pi D i) w hw) hU
        rwa [C.coord_p (pi D i) w hw] at h
    exact factor_transition C (pi D i) (yi D j) (D.Yb i j) (D.Ay i j)
      (by rw [hOy]; exact isOpen_preimage_p C _ (C.isOpen _)) (fun w hw => hw.1) hH z hz

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin
end

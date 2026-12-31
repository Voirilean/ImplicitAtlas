import ImplicitAtlas.Specs.Full.GW.AtlasPlumbing

/-! Local facts used by the pregluing: inverses of smooth maps with bijective
derivative, smoothness inside one tangent fibre, punctured discs and the two
branch coordinates of a plumbing annulus. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Basic

set_option maxHeartbeats 1000000

/-! ## Local inverses, fibres of tangent bundles, punctured discs -/

/-- A smooth map with bijective derivative has a smooth two-sided local inverse. -/
theorem local_inverse {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {M N : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
    {f : M → N} {U : Set M} (hU : IsOpen U) {x : M} (hx : x ∈ U)
    (hf : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f U)
    (hd : Function.Bijective (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x)) :
    ∃ g : N → M, ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ g (f x) ∧ g (f x) = x ∧
      (∀ᶠ y in 𝓝 (f x), f (g y) = y) ∧ ∀ᶠ z in 𝓝 x, g (f z) = z := by
  have hfx : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f x := hf.contMDiffAt (hU.mem_nhds hx)
  set φ := extChartAt 𝓘(ℝ,E) x with hφ
  set ψ := extChartAt 𝓘(ℝ,F) (f x) with hψ
  set h : E → F := ψ ∘ f ∘ φ.symm with hh
  have hfa : φ.symm (φ x) = x := extChartAt_to_inv (I := 𝓘(ℝ,E)) x
  have hha : h (φ x) = ψ (f x) := by simp only [hh, Function.comp_apply, hfa]
  have hsm : ContDiffAt ℝ ∞ h (φ x) := by
    have := (contMDiffAt_iff.mp hfx).2
    rw [ModelWithCorners.Boundaryless.range_eq_univ, contDiffWithinAt_univ] at this
    exact this
  have hder : HasFDerivAt h (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x : E →L[ℝ] F) (φ x) := by
    have := ((hfx.mdifferentiableAt (by exact_mod_cast le_top)).hasMFDerivAt).2
    rw [ModelWithCorners.Boundaryless.range_eq_univ, hasFDerivWithinAt_univ] at this
    exact this
  let L : E →ₗ[ℝ] F := (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x : E →L[ℝ] F).toLinearMap
  have hL : Function.Bijective L := hd
  let e : E ≃L[ℝ] F := (LinearEquiv.ofBijective L hL).toContinuousLinearEquiv
  have hder' : HasFDerivAt h (e : E →L[ℝ] F) (φ x) := by
    have : (e : E →L[ℝ] F) = (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x : E →L[ℝ] F) := by
      apply ContinuousLinearMap.ext
      intro v
      rfl
    rw [this]
    exact hder
  have hn : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  set H := hsm.toPartialHomeomorph h hder' hn with hH
  have hHc : (H : E → F) = h := hsm.toPartialHomeomorph_coe hder' hn
  have haS : φ x ∈ H.source := hsm.mem_toPartialHomeomorph_source hder' hn
  have hinv : H.symm (ψ (f x)) = φ x := by
    rw [← hha, ← hHc]
    exact H.left_inv haS
  refine ⟨φ.symm ∘ H.symm ∘ ψ, ?_, ?_, ?_, ?_⟩
  all_goals have hgx : (φ.symm ∘ H.symm ∘ ψ) (f x) = x := by
                simp only [Function.comp_apply, hinv, hfa]
  · have h1 : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ ψ (f x) := contMDiffAt_extChartAt
    have h2 : ContDiffAt ℝ ∞ H.symm (ψ (f x)) := by
      have := hsm.to_localInverse hder' hn
      rw [hha] at this
      exact this
    have h3 : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ φ.symm (φ x) :=
      (contMDiffOn_extChartAt_symm x).contMDiffAt
        ((isOpen_extChartAt_target (I := 𝓘(ℝ,E)) x).mem_nhds (mem_extChartAt_target x))
    have h23 : ContMDiffAt 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ (φ.symm ∘ H.symm) (ψ (f x)) :=
      ContMDiffAt.comp _ (by rw [hinv]; exact h3) h2.contMDiffAt
    exact ContMDiffAt.comp (g := φ.symm ∘ H.symm) (f x) h23 h1
  · exact hgx
  · have hcont : ContinuousAt (φ.symm ∘ H.symm ∘ ψ) (f x) := by
      have h1 : ContinuousAt ψ (f x) := continuousAt_extChartAt (f x)
      have h2 : ContinuousAt H.symm (ψ (f x)) := by
        have := hsm.to_localInverse hder' hn
        rw [hha] at this
        exact this.continuousAt
      have h3 : ContinuousAt φ.symm (φ x) := continuousAt_extChartAt_symm x
      exact ContinuousAt.comp (g := φ.symm) (by rw [Function.comp_apply, hinv]; exact h3)
        (h2.comp h1)
    have hT : ψ (f x) ∈ H.target := by
      rw [← hha, ← hHc]
      exact H.map_source haS
    have hc : ContinuousAt (fun y => f (φ.symm (H.symm (ψ y)))) (f x) := by
      refine ContinuousAt.comp (g := f) ?_ hcont
      have e : φ.symm (H.symm (ψ (f x))) = x := hgx
      change ContinuousAt f (φ.symm (H.symm (ψ (f x))))
      rw [e]
      exact hfx.continuousAt
    have h4 : ∀ᶠ y in 𝓝 (f x), f (φ.symm (H.symm (ψ y))) ∈ ψ.source := by
      apply hc
      have e : f (φ.symm (H.symm (ψ (f x)))) = f x := congrArg f hgx
      change ψ.source ∈ 𝓝 (f (φ.symm (H.symm (ψ (f x)))))
      rw [e]
      exact extChartAt_source_mem_nhds (I := 𝓘(ℝ,F)) (f x)
    have h5 : ∀ᶠ y in 𝓝 (f x), ψ y ∈ H.target :=
      (continuousAt_extChartAt (I := 𝓘(ℝ,F)) (f x)) (H.open_target.mem_nhds hT)
    filter_upwards [h4, h5, extChartAt_source_mem_nhds (I := 𝓘(ℝ,F)) (f x)] with y hy hyT hyS
    have h6 : h (H.symm (ψ y)) = ψ y := by
      rw [← hHc]
      exact H.right_inv hyT
    exact ψ.injOn hy hyS h6
  · have h1 : ∀ᶠ z in 𝓝 x, f z ∈ ψ.source :=
      hfx.continuousAt (extChartAt_source_mem_nhds (I := 𝓘(ℝ,F)) (f x))
    have h2 : ∀ᶠ z in 𝓝 x, φ z ∈ H.source :=
      (continuousAt_extChartAt (I := 𝓘(ℝ,E)) x) (H.open_source.mem_nhds haS)
    filter_upwards [h1, h2, extChartAt_source_mem_nhds (I := 𝓘(ℝ,E)) x] with z hz1 hz2 hz3
    have h3 : h (φ z) = ψ (f z) := by
      simp only [hh, Function.comp_apply, φ.left_inv hz3]
    change φ.symm (H.symm (ψ (f z))) = z
    rw [← h3, ← hHc, H.left_inv hz2, φ.left_inv hz3]

section Fibre
variable {E V X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [TopologicalSpace X] [ChartedSpace V X] [IsManifold 𝓘(ℝ,V) ∞ X]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]

theorem triv_fibre (x : X) (v : V) :
    (trivializationAt V (TangentSpace 𝓘(ℝ,V)) x (⟨x, v⟩ : TangentBundle 𝓘(ℝ,V) X)).2 = v := by
  rw [TangentBundle.trivializationAt_apply]
  have h := (tangentBundleCore 𝓘(ℝ,V) X).coordChange_self (achart V x) x (mem_chart_source V x) v
  exact h

theorem fibre_iff (x : X) (f : M → V) (z : M) :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,V).tangent ∞ (fun y => (⟨x, f y⟩ : TangentBundle 𝓘(ℝ,V) X)) z ↔
      ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ f z := by
  change ContMDiffAt 𝓘(ℝ,E) (𝓘(ℝ,V).prod 𝓘(ℝ,V)) ∞
    (fun y => (⟨x, f y⟩ : TangentBundle 𝓘(ℝ,V) X)) z ↔ _
  rw [Bundle.contMDiffAt_totalSpace]
  simp only [triv_fibre]
  exact ⟨fun h => h.2, fun h => ⟨contMDiffAt_const, h⟩⟩
end Fibre

theorem punctured_connected (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.ball c r \ {c}) := by
  have h : (fun t : ℝ × ℝ => c + t.1 * Complex.exp (t.2 * Complex.I)) '' (Ioo 0 r ×ˢ univ) =
      Metric.ball c r \ {c} := by
    ext z
    constructor
    · rintro ⟨⟨ρ, θ⟩, ⟨⟨h0, h1⟩, _⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
          Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg h0.le]
        exact h1
      · rw [mem_singleton_iff, add_right_eq_self, mul_eq_zero, not_or]
        exact ⟨by exact_mod_cast h0.ne', Complex.exp_ne_zero _⟩
    · rintro ⟨hz, hne⟩
      have hne' : z - c ≠ 0 := sub_ne_zero.mpr hne
      refine ⟨(‖z - c‖, Complex.arg (z - c)), ⟨⟨norm_pos_iff.mpr hne', ?_⟩, mem_univ _⟩, ?_⟩
      · rwa [← dist_eq_norm]
      · change c + (‖z - c‖ : ℂ) * Complex.exp (Complex.arg (z - c) * Complex.I) = z
        rw [show (‖z - c‖ : ℂ) = (Complex.abs (z - c) : ℂ) from rfl,
          Complex.abs_mul_exp_arg_mul_I, add_sub_cancel]
  rw [← h]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

/-! ## The plane coordinate of a branch -/

theorem disc_eq (y : PlaneCoord) : disc y =
    Complex.exp ((-(y 1) : ℝ) + (-(2 * Real.pi * y 0) : ℝ) * Complex.I) := by
  apply Complex.ext
  · rw [Complex.exp_re]
    simp [disc, endToDisc, Real.cos_neg]
  · rw [Complex.exp_im]
    simp [disc, endToDisc, Real.sin_neg]

theorem norm_disc (y : PlaneCoord) : ‖disc y‖ = Real.exp (-(y 1)) := by
  rw [disc_eq, Complex.norm_eq_abs, Complex.abs_exp]
  congr 1
  simp

theorem disc_ne (y : PlaneCoord) : disc y ≠ 0 := by
  rw [disc_eq]
  exact Complex.exp_ne_zero _

theorem disc_surj {w : ℂ} (hw : w ≠ 0) :
    ∃ y : PlaneCoord, disc y = w ∧ y 1 = -Real.log ‖w‖ := by
  refine ⟨plane (-Real.log ‖w‖) (-Complex.arg w / (2 * Real.pi)), ?_, rfl⟩
  rw [disc_eq]
  have h1 : (plane (-Real.log ‖w‖) (-Complex.arg w / (2 * Real.pi))) 1 = -Real.log ‖w‖ := rfl
  have h0 : (plane (-Real.log ‖w‖) (-Complex.arg w / (2 * Real.pi))) 0 =
      -Complex.arg w / (2 * Real.pi) := rfl
  rw [h1, h0]
  have h2 : (-(2 * Real.pi * (-Complex.arg w / (2 * Real.pi))) : ℝ) = Complex.arg w := by
    field_simp
  rw [h2, neg_neg, Complex.exp_add, ← Complex.ofReal_exp,
    Real.exp_log (norm_pos_iff.mpr hw), show (‖w‖ : ℂ) = (Complex.abs w : ℂ) from rfl,
    Complex.abs_mul_exp_arg_mul_I]

theorem disc_seam {a : ℂ} (ha : a ≠ 0) (y : PlaneCoord) : disc (seam a y) = a / disc y := by
  have h1 : (seam a y) 1 = 6 * length a - y 1 := rfl
  have h0 : (seam a y) 0 = twist a - y 0 := rfl
  have hn : (0:ℝ) < ‖a‖ := norm_pos_iff.mpr ha
  have hae : a = Complex.exp ((Real.log ‖a‖ : ℝ) + (Complex.arg a : ℝ) * Complex.I) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hn,
      show (‖a‖ : ℂ) = (Complex.abs a : ℂ) from rfl, Complex.abs_mul_exp_arg_mul_I]
  rw [eq_div_iff (disc_ne y), disc_eq, disc_eq, h1, h0, ← Complex.exp_add]
  conv_rhs => rw [hae]
  congr 1
  have h2 : 2 * Real.pi * (twist a - y 0) = -Complex.arg a - 2 * Real.pi * y 0 := by
    unfold twist
    field_simp
  have h3 : 6 * length a = -Real.log ‖a‖ := by unfold length; ring
  rw [h2, h3]
  push_cast
  ring

/-! ## The construction -/

def inc (b : Bool) (t : ℂ) : ℂ × ℂ := if b then (t, 0) else (0, t)
def cmp (b : Bool) (w : ℂ × ℂ) : ℂ := if b then w.1 else w.2
theorem cmp_inc (b : Bool) (t : ℂ) : cmp b (inc b t) = t := by cases b <;> rfl
theorem cmp_not_inc (b : Bool) (t : ℂ) : cmp (!b) (inc b t) = 0 := by cases b <;> rfl
theorem inc_cmp {b : Bool} {w : ℂ × ℂ} (h : cmp (!b) w = 0) : inc b (cmp b w) = w := by
  cases b <;> simp [cmp, inc] at h ⊢ <;> exact Prod.ext (by simp [h]) (by simp [h])
theorem inc_zero (b : Bool) : inc b 0 = 0 := by cases b <;> rfl
theorem inc_mem {b : Bool} {t : ℂ} (ht : ‖t‖ < 2) : inc b t ∈ ann 0 2 := by
  cases b <;> refine ⟨by simp [inc], ?_, ?_⟩ <;> simp [inc] <;> exact ht
theorem box_zero (b : Bool) (y : PlaneCoord) : box 0 b y = inc b (disc y) := by
  cases b <;> simp [box, inc]

theorem contDiff_cmp (b : Bool) : ContDiff ℝ ∞ (cmp b) := by
  cases b
  · exact contDiff_snd
  · exact contDiff_fst

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Plumbing.Preglue.Basic

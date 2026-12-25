import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.DM.ForgetStabilize.Basic
import ImplicitAtlas.Impl.Full.DM.Deformation.RiemannRoch.Basic

/-!
# No injective entire curves on the normalization of a stable marked curve

Deligne–Mumford 1969, §1, Theorem (1.11).  An injective holomorphic map `h` of the plane into the
normalization of a stable marked curve which avoids the node preimages and meets the marked points
at most once does not exist.  Riemann–Roch gives a function with a single pole at `h 0`; it shows
that `h` has a limit `p` at infinity and that `h(ℂ) ∪ {p}` is a whole component.  The dilations of
the plane then give infinitely many automorphisms of the marked curve.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Equicontinuity.Exclusion

/-! ### Plane topology -/

theorem isPreconnected_radial (c : ℂ) {S : Set ℝ} (hS : IsPreconnected S) (h0 : ∀ s ∈ S, 0 ≤ s) :
    IsPreconnected {x : ℂ | ‖x - c‖ ∈ S} := by
  have h : {x : ℂ | ‖x - c‖ ∈ S} =
      (fun q : ℝ × ℝ => c + (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (S ×ˢ univ) := by
    ext x
    constructor
    · intro hx
      refine ⟨(‖x - c‖, Complex.arg (x - c)), ⟨hx, trivial⟩, ?_⟩
      show c + (‖x - c‖ : ℂ) * Complex.exp (Complex.arg (x - c) * Complex.I) = x
      rw [Complex.norm_eq_abs, Complex.abs_mul_exp_arg_mul_I, add_sub_cancel]
    · rintro ⟨⟨ρ, θ⟩, ⟨hρ, -⟩, rfl⟩
      show ‖c + (ρ : ℂ) * Complex.exp (θ * Complex.I) - c‖ ∈ S
      rwa [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (h0 ρ hρ)]
  rw [h]
  refine (hS.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  fun_prop

/-! ### Riemann surfaces -/

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]

/-- Small punctured discs are preconnected. -/
theorem exists_punctured (p : M) {W : Set M} (hW : W ∈ 𝓝 p) :
    ∃ B : Set M, B ∈ 𝓝 p ∧ B ⊆ W ∧ IsPreconnected (B \ {p}) := by
  set χ := chartAt ℂ p with hχ
  have hleft : χ.symm (χ p) = p := χ.left_inv (mem_chart_source ℂ p)
  have h0 : χ.target ∩ χ.symm ⁻¹' W ∈ 𝓝 (χ p) := by
    refine inter_mem (χ.open_target.mem_nhds (mem_chart_target ℂ p)) ?_
    exact (χ.continuousAt_symm (mem_chart_target ℂ p)).preimage_mem_nhds (by rwa [hleft])
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 h0
  refine ⟨χ.symm '' ball (χ p) r, ?_, ?_, ?_⟩
  · have h1 : χ.source ∩ χ ⁻¹' ball (χ p) r ∈ 𝓝 p :=
      inter_mem (χ.open_source.mem_nhds (mem_chart_source ℂ p))
        ((χ.continuousAt (mem_chart_source ℂ p)).preimage_mem_nhds (ball_mem_nhds _ hr))
    exact mem_of_superset h1 fun x hx => ⟨χ x, hx.2, χ.left_inv hx.1⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact (hrW hw).2
  · have e : χ.symm '' ball (χ p) r \ {p} = χ.symm '' {w | ‖w - χ p‖ ∈ Ioo 0 r} := by
      ext x
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, hne⟩
        refine ⟨w, ⟨norm_pos_iff.2 (sub_ne_zero.2 fun e => hne ?_), by rwa [← dist_eq_norm]⟩, rfl⟩
        rw [mem_singleton_iff, e, hleft]
      · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
        have hw : w ∈ ball (χ p) r := by rwa [mem_ball, dist_eq_norm]
        refine ⟨⟨w, hw, rfl⟩, fun e => ?_⟩
        have h3 := congrArg χ (mem_singleton_iff.1 e)
        rw [χ.right_inv (hrW hw).1] at h3
        rw [h3, sub_self, norm_zero] at h1
        exact lt_irrefl _ h1
    rw [e]
    refine (isPreconnected_radial _ isPreconnected_Ioo fun s hs => hs.1.le).image _
      (χ.continuousOn_symm.mono fun w hw => ?_)
    exact (hrW (show w ∈ ball (χ p) r by rw [mem_ball, dist_eq_norm]; exact hw.2)).1

theorem isPreconnected_compl_point [T2Space M] [ConnectedSpace M] (q : M) :
    IsPreconnected ({q}ᶜ : Set M) := by
  obtain ⟨B, hB, -, hBc⟩ := exists_punctured q univ_mem
  rw [isPreconnected_iff_subset_of_disjoint]
  intro u v hu hv huv hd
  have key : ∀ u v : Set M, IsOpen u → IsOpen v → {q}ᶜ ⊆ u ∪ v → {q}ᶜ ∩ (u ∩ v) = ∅ →
      B \ {q} ⊆ u → {q}ᶜ ⊆ u := by
    intro u v hu hv huv hd hBu
    have h1 : (univ : Set M) ⊆ u ∩ {q}ᶜ ∪ interior B := by
      refine isPreconnected_univ.subset_left_of_subset_union (v := v ∩ {q}ᶜ)
        ((hu.inter isOpen_compl_singleton).union isOpen_interior)
        (hv.inter isOpen_compl_singleton) ?_ ?_
        ⟨q, mem_univ _, Or.inr (mem_interior_iff_mem_nhds.2 hB)⟩
      · refine Set.disjoint_left.2 fun x hx hxv => ?_
        have hxq : x ∈ ({q}ᶜ : Set M) := hxv.2
        have hxu : x ∈ u := by
          rcases hx with hx | hx
          · exact hx.1
          · exact hBu ⟨interior_subset hx, hxq⟩
        have h2 : x ∈ ({q}ᶜ : Set M) ∩ (u ∩ v) := ⟨hxq, hxu, hxv.1⟩
        rw [hd] at h2
        exact h2
      · intro x _
        by_cases hx : x = q
        · exact Or.inl (Or.inr (hx ▸ mem_interior_iff_mem_nhds.2 hB))
        · rcases huv hx with h | h
          · exact Or.inl (Or.inl ⟨h, hx⟩)
          · exact Or.inr ⟨h, hx⟩
    intro x hx
    rcases h1 (mem_univ x) with h | h
    · exact h.1
    · exact hBu ⟨interior_subset h, hx⟩
  have hsub : B \ {q} ⊆ ({q}ᶜ : Set M) := fun x hx => hx.2
  have hd' : (B \ {q}) ∩ (u ∩ v) = ∅ :=
    subset_eq_empty (inter_subset_inter_left _ hsub) hd
  rcases isPreconnected_iff_subset_of_disjoint.1 hBc u v hu hv (hsub.trans huv) hd' with h | h
  · exact Or.inl (key u v hu hv huv hd h)
  · exact Or.inr (key v u hv hu (by rwa [union_comm]) (by rwa [inter_comm u v] at hd) h)

/-- `f` is holomorphic at `x`, read in the preferred chart. -/
def HolAt (f : M → ℂ) (x : M) : Prop :=
  AnalyticAt ℂ (fun w => f ((chartAt ℂ x).symm w)) (chartAt ℂ x x)

theorem HolAt.continuousAt {f : M → ℂ} {x : M} (h : HolAt f x) : ContinuousAt f x := by
  set χ := chartAt ℂ x with hχ
  have h1 : ContinuousAt (fun y => f (χ.symm (χ y))) x :=
    ContinuousAt.comp (g := fun w => f (χ.symm w)) (AnalyticAt.continuousAt h)
      (χ.continuousAt (mem_chart_source ℂ x))
  refine h1.congr ?_
  filter_upwards [χ.open_source.mem_nhds (mem_chart_source ℂ x)] with y hy
  rw [χ.left_inv hy]

theorem HolAt.eventually_eq_or_ne {f : M → ℂ} {x : M} (h : HolAt f x) (c : ℂ) :
    (∀ᶠ y in 𝓝 x, f y = c) ∨ ∀ᶠ y in 𝓝[≠] x, f y ≠ c := by
  set χ := chartAt ℂ x with hχ
  have hk : AnalyticAt ℂ (fun w => f (χ.symm w) - c) (χ x) := AnalyticAt.sub h analyticAt_const
  have hsrc := χ.open_source.mem_nhds (mem_chart_source ℂ x)
  rcases hk.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · left
    filter_upwards [hsrc, (χ.continuousAt (mem_chart_source ℂ x)).eventually h0] with y hy h1
    rw [χ.left_inv hy, sub_eq_zero] at h1
    exact h1
  · right
    have ht : Tendsto χ (𝓝[≠] x) (𝓝[≠] (χ x)) := by
      refine tendsto_nhdsWithin_iff.2
        ⟨(χ.continuousAt (mem_chart_source ℂ x)).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [nhdsWithin_le_nhds hsrc, self_mem_nhdsWithin] with y hy hne
      exact fun e => hne (χ.injOn hy (mem_chart_source ℂ x) e)
    filter_upwards [nhdsWithin_le_nhds hsrc, ht.eventually h0] with y hy h1
    intro e
    exact h1 (by rw [χ.left_inv hy, e, sub_self])

/-- A Riemann surface has no isolated points. -/
theorem neBot_punctured (z : M) : (𝓝[≠] z).NeBot := by
  set χ := chartAt ℂ z with hχ
  have h : Tendsto χ.symm (𝓝[≠] (χ z)) (𝓝[≠] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 := (χ.continuousAt_symm (mem_chart_target ℂ z)).tendsto
      rw [χ.left_inv (mem_chart_source ℂ z)] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds (χ.open_target.mem_nhds (mem_chart_target ℂ z)),
        self_mem_nhdsWithin] with w hw hne
      intro e
      apply hne
      have e' := congrArg χ (show χ.symm w = z from e)
      rwa [χ.right_inv hw] at e'
  exact h.neBot

/-- The identity theorem. -/
theorem eq_of_eventually_eq [T1Space M] {U : Set M} (hUc : IsPreconnected U) (f : M → ℂ)
    (hf : ∀ y ∈ U, HolAt f y) (c : ℂ) {x : M} (hx : x ∈ U) (h : ∀ᶠ y in 𝓝 x, f y = c) :
    ∀ y ∈ U, f y = c := by
  set Z : Set M := {y | ∀ᶠ z in 𝓝 y, f z = c} with hZ
  have hZo : IsOpen Z := isOpen_setOf_eventually_nhds
  set V : Set M := {y | ∀ᶠ z in 𝓝 y, z ∉ Z} with hV
  have hVo : IsOpen V := isOpen_setOf_eventually_nhds
  have hsub : U ⊆ Z := by
    refine hUc.subset_left_of_subset_union hZo hVo ?_ ?_ ⟨x, hx, h⟩
    · exact Set.disjoint_left.2 fun y hy hyV => (Filter.Eventually.self_of_nhds hyV) hy
    · intro y hy
      rcases (hf y hy).eventually_eq_or_ne c with h0 | h0
      · exact Or.inl h0
      · right
        have h0' := h0
        rw [eventually_nhdsWithin_iff] at h0
        filter_upwards [h0] with z hz hzZ
        have h4 : ∀ᶠ w in 𝓝 z, f w = c := hzZ
        by_cases e : z = y
        · have := neBot_punctured y
          rw [e] at h4
          have h1 : ∀ᶠ w in 𝓝[≠] y, f w = c := nhdsWithin_le_nhds h4
          obtain ⟨w, h2, h3⟩ := (h0'.and h1).exists
          exact h2 h3
        · exact hz e h4.self_of_nhds
  intro y hy
  have h5 : ∀ᶠ w in 𝓝 y, f w = c := hsub hy
  exact h5.self_of_nhds

theorem analyticAt_chart_comp [IsManifold 𝓘(ℂ, ℂ) ω M] {h : ℂ → M}
    (hh : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h) (z : ℂ) :
    AnalyticAt ℂ (fun w => chartAt ℂ (h z) (h w)) z := by
  have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ (h z)) (h z) :=
    (contMDiffOn_chart (x := h z)).contMDiffAt
      ((chartAt ℂ (h z)).open_source.mem_nhds (mem_chart_source ℂ _))
  exact (contMDiffAt_iff_contDiffAt.1 (h1.comp z (hh z))).analyticAt

theorem eventually_mem_source {h : ℂ → M} (hh : Continuous h) (z : ℂ) :
    ∀ᶠ w in 𝓝 z, h w ∈ (chartAt ℂ (h z)).source :=
  hh.continuousAt.preimage_mem_nhds
    ((chartAt ℂ (h z)).open_source.mem_nhds (mem_chart_source ℂ _))

theorem isOpenMap_of_injective [IsManifold 𝓘(ℂ, ℂ) ω M] {h : ℂ → M}
    (hh : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h) (hinj : Function.Injective h) : IsOpenMap h := by
  refine isOpenMap_iff_nhds_le.2 fun z => ?_
  set χ := chartAt ℂ (h z) with hχ
  have hsrc : ∀ᶠ w in 𝓝 z, h w ∈ χ.source := eventually_mem_source hh.continuous z
  rcases (analyticAt_chart_comp hh z).eventually_constant_or_nhds_le_map_nhds with hc | hm
  · exfalso
    have h1 : ∀ᶠ w in 𝓝[≠] z, False := by
      filter_upwards [nhdsWithin_le_nhds hc, nhdsWithin_le_nhds hsrc, self_mem_nhdsWithin]
        with w h1 h2 h3
      exact h3 (hinj (χ.injOn h2 (mem_chart_source ℂ _) h1))
    exact h1.exists.elim fun _ h => h
  · calc 𝓝 (h z) = map χ.symm (𝓝 (χ (h z))) :=
          (χ.symm_map_nhds_eq (mem_chart_source ℂ _)).symm
      _ ≤ map χ.symm (map (fun w => χ (h w)) (𝓝 z)) := map_mono hm
      _ = map (fun w => χ.symm (χ (h w))) (𝓝 z) := map_map
      _ = map h (𝓝 z) := map_congr (hsrc.mono fun w hw => χ.left_inv hw)

theorem differentiableAt_comp [IsManifold 𝓘(ℂ, ℂ) ω M] {h : ℂ → M}
    (hh : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h) {φ : M → ℂ} {z : ℂ} (hφ : HolAt φ (h z)) :
    DifferentiableAt ℂ (fun w => φ (h w)) z := by
  have h1 := (analyticAt_chart_comp hh z).differentiableAt
  have h2 : DifferentiableAt ℂ (fun y => φ ((chartAt ℂ (h z)).symm y))
      (chartAt ℂ (h z) (h z)) := AnalyticAt.differentiableAt hφ
  refine (h2.comp z h1).congr_of_eventuallyEq ?_
  filter_upwards [eventually_mem_source hh.continuous z] with w hw
  simp only [Function.comp_apply]
  rw [(chartAt ℂ (h z)).left_inv hw]

/-- The inverse of an injective holomorphic map of the plane is holomorphic. -/
theorem holAt_inverse [IsManifold 𝓘(ℂ, ℂ) ω M] {h : ℂ → M}
    (hh : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h) (hinj : Function.Injective h) (g : M → ℂ)
    (hg : ∀ w, g (h w) = w) (z : ℂ) : HolAt g (h z) := by
  set χ := chartAt ℂ (h z) with hχ
  have hopen := isOpenMap_of_injective hh hinj
  set k : ℂ → ℂ := fun w => χ (h w) with hk
  set G : ℂ → ℂ := fun y => g (χ.symm y) with hG
  have hka : AnalyticAt ℂ k z := analyticAt_chart_comp hh z
  have hgc : ∀ w, ContinuousAt g (h w) := by
    intro w
    rw [ContinuousAt, hg, _root_.tendsto_nhds]
    intro O hO hwO
    refine mem_of_superset ((hopen O hO).mem_nhds (mem_image_of_mem h hwO)) ?_
    rintro _ ⟨v, hv, rfl⟩
    show g (h v) ∈ O
    rwa [hg]
  have hleft : χ.symm (χ (h z)) = h z := χ.left_inv (mem_chart_source ℂ _)
  have hGz : G (χ (h z)) = z := by
    show g (χ.symm (χ (h z))) = z
    rw [hleft, hg]
  -- near the image point, `G` is a two-sided inverse of `k`
  have hnear : ∀ᶠ y in 𝓝 (χ (h z)), ContinuousAt G y ∧ k (G y) = y := by
    have h1 : ∀ᶠ y in 𝓝 (χ (h z)), y ∈ χ.target ∧ χ.symm y ∈ range h := by
      refine (χ.open_target.eventually_mem (mem_chart_target ℂ _)).and
        ((χ.continuousAt_symm (mem_chart_target ℂ _)).preimage_mem_nhds
          (hopen.isOpen_range.mem_nhds ?_))
      rw [hleft]
      exact mem_range_self z
    filter_upwards [h1] with y hy
    obtain ⟨hyt, w, hw⟩ := hy
    refine ⟨ContinuousAt.comp (g := g) (f := χ.symm) (hw ▸ hgc w) (χ.continuousAt_symm hyt), ?_⟩
    show χ (h (g (χ.symm y))) = y
    rw [← hw, hg, hw, χ.right_inv hyt]
  have hGc : ContinuousAt G (χ (h z)) := hnear.self_of_nhds.1
  -- the critical points of `k` are isolated
  have hkd : AnalyticAt ℂ (deriv k) z := by
    obtain ⟨r, hr, hrP⟩ := Metric.eventually_nhds_iff_ball.1 hka.eventually_analyticAt
    have h1 : AnalyticOnNhd ℂ k (ball z r) := fun v hv => hrP v hv
    exact h1.deriv z (mem_ball_self hr)
  have hd : ∀ᶠ w in 𝓝[≠] z, deriv k w ≠ 0 := by
    rcases hkd.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
    · exfalso
      have h1 : ∀ᶠ w in 𝓝 z, deriv k w = 0 ∧ DifferentiableAt ℂ k w ∧ h w ∈ χ.source :=
        h0.and ((hka.eventually_analyticAt.mono fun w hw => hw.differentiableAt).and
          (eventually_mem_source hh.continuous z))
      obtain ⟨r, hr, hrP⟩ := Metric.eventually_nhds_iff_ball.1 h1
      have h2 : ∀ᶠ w in 𝓝[≠] z, False := by
        filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds z hr), self_mem_nhdsWithin]
          with w hw hne
        have e : k w = k z :=
          (convex_ball z r).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
            (fun v hv => (hrP v hv).2.1.differentiableWithinAt) (fun v hv => by
              rw [fderivWithin_of_isOpen isOpen_ball hv]
              ext
              rw [fderiv_deriv, (hrP v hv).1, ContinuousLinearMap.zero_apply])
            hw (mem_ball_self hr)
        exact hne (hinj (χ.injOn (hrP w hw).2.2 (mem_chart_source ℂ _) e))
      exact h2.exists.elim fun _ h => h
    · exact h0
  have hGd : ∀ᶠ y in 𝓝[≠] (χ (h z)), DifferentiableAt ℂ G y := by
    have h1 : ∀ᶠ w in 𝓝 z, w ≠ z → deriv k w ≠ 0 ∧ DifferentiableAt ℂ k w := by
      rw [eventually_nhdsWithin_iff] at hd
      filter_upwards [hd, hka.eventually_analyticAt] with w h1 h2 hne
      exact ⟨h1 hne, h2.differentiableAt⟩
    have h2 : Tendsto G (𝓝 (χ (h z))) (𝓝 z) := by
      have h3 := hGc.tendsto
      rwa [hGz] at h3
    rw [eventually_nhdsWithin_iff]
    filter_upwards [h2.eventually h1, hnear.eventually_nhds] with y hy hy' hne
    have hkG : k (G y) = y := hy'.self_of_nhds.2
    have hGz' : G y ≠ z := by
      intro e
      apply hne
      rw [mem_singleton_iff, ← hkG, e]
    obtain ⟨hd0, hdk⟩ := hy hGz'
    exact (HasDerivAt.of_local_left_inverse hy'.self_of_nhds.1 hdk.hasDerivAt hd0
      (hy'.mono fun v hv => hv.2)).differentiableAt
  exact Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hGd hGc

theorem contMDiffAt_of_holAt {f : M → ℂ} {x : M} (h : HolAt f x) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f x := by
  rw [contMDiffAt_iff]
  refine ⟨h.continuousAt, ?_⟩
  have h1 : ContDiffAt ℂ ω (fun w => f ((chartAt ℂ x).symm w)) (chartAt ℂ x x) :=
    AnalyticAt.contDiffAt h
  simpa [extChartAt, Function.comp_def, contDiffWithinAt_univ] using h1

/-- Removable singularities for maps of Riemann surfaces. -/
theorem contMDiffAt_of_punctured [IsManifold 𝓘(ℂ, ℂ) ω M] [T2Space M] (f : M → M) (P : M)
    (hc : ContinuousAt f P) (h : ∀ᶠ x in 𝓝[≠] P, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f x) :
    ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f P := by
  set χ := chartAt ℂ P with hχ
  set χ' := chartAt ℂ (f P) with hχ'
  set K : ℂ → ℂ := fun w => χ' (f (χ.symm w)) with hK
  have hsymm1 : ContinuousAt χ.symm (χ P) := χ.continuousAt_symm (mem_chart_target ℂ P)
  have hleft : χ.symm (χ P) = P := χ.left_inv (mem_chart_source ℂ P)
  have hfc : ContinuousAt (fun w => f (χ.symm w)) (χ P) :=
    ContinuousAt.comp (g := f) (by rw [hleft]; exact hc) hsymm1
  have hKc : ContinuousAt K (χ P) := by
    refine ContinuousAt.comp (g := χ') ?_ hfc
    rw [hleft]
    exact χ'.continuousAt (mem_chart_source ℂ _)
  have hsymm : Tendsto χ.symm (𝓝[≠] (χ P)) (𝓝[≠] P) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 := hsymm1.tendsto
      rw [hleft] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds (χ.open_target.mem_nhds (mem_chart_target ℂ P)),
        self_mem_nhdsWithin] with w hw hne
      intro e
      apply hne
      have e' := congrArg χ (show χ.symm w = P from e)
      rwa [χ.right_inv hw] at e'
  have hKd : ∀ᶠ w in 𝓝[≠] (χ P), DifferentiableAt ℂ K w := by
    have hsrc : ∀ᶠ w in 𝓝 (χ P), w ∈ χ.target ∧ f (χ.symm w) ∈ χ'.source := by
      refine (χ.open_target.eventually_mem (mem_chart_target ℂ P)).and
        (hfc.preimage_mem_nhds (χ'.open_source.mem_nhds ?_))
      rw [hleft]
      exact mem_chart_source ℂ _
    filter_upwards [nhdsWithin_le_nhds hsrc, hsymm.eventually h] with w hw hwf
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω χ.symm w :=
      (contMDiffOn_chart_symm (x := P)).contMDiffAt (χ.open_target.mem_nhds hw.1)
    have h3 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω χ' (f (χ.symm w)) :=
      (contMDiffOn_chart (x := f P)).contMDiffAt (χ'.open_source.mem_nhds hw.2)
    have h4 := h3.comp w (hwf.comp w h1)
    exact (contMDiffAt_iff_contDiffAt.1 h4).differentiableAt le_top
  have hKa := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hKd hKc
  rw [contMDiffAt_iff]
  refine ⟨hc, ?_⟩
  have h' : ContDiffAt ℂ ω K (χ P) := hKa.contDiffAt
  simpa [extChartAt, Function.comp_def, contDiffWithinAt_univ, hK, hχ, hχ'] using h'

/-! ### Riemann–Roch -/

theorem exists_function [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] (q : M) :
    ∃ φ : M → ℂ, (∀ x, x ≠ q → HolAt φ x) ∧ ∀ c, ∃ x, x ≠ q ∧ φ x ≠ c := by
  classical
  set G := Module.finrank ℂ (diffSpace M 1 (0 : M → ℤ)) with hG
  set D : M →₀ ℤ := Finsupp.single q ((G : ℤ) + 1) with hD
  obtain ⟨-, -, -, heq⟩ :=
    ImplicitAtlas.Full.DM.Impl.Deformation.riemannRoch M D
  have hsum : D.sum (fun _ m => m) = (G : ℤ) + 1 := by rw [hD, Finsupp.sum_single_index rfl]
  rw [hsum] at heq
  have h2 : 2 ≤ Module.finrank ℂ (diffSpace M 0 D) := by omega
  by_contra hcon
  push_neg at hcon
  have hDq : D q = (G : ℤ) + 1 := by rw [hD, Finsupp.single_eq_same]
  have hD0 : ∀ x, x ≠ q → D x = 0 := fun x hx => by
    rw [hD, Finsupp.single_eq_of_ne (Ne.symm hx)]
  set e : M → ℂ := fun x => if x = q then 0 else 1 with he
  have hsub : diffSpace M 0 D ≤ Submodule.span ℂ {e} := by
    intro φ hφ
    have hhol : ∀ x, x ≠ q → HolAt φ x := by
      intro x hx
      obtain ⟨k, hk, hke⟩ := hφ x
      refine hk.congr ?_
      filter_upwards [hke] with z hz
      rw [pow_zero, mul_one, hD0 x hx, neg_zero, zpow_zero, one_mul] at hz
      exact hz.symm
    have hq0 : φ q = 0 := by
      obtain ⟨k, -, hke⟩ := hφ q
      have h1 := hke.self_of_nhds
      rw [pow_zero, mul_one, (chartAt ℂ q).left_inv (mem_chart_source ℂ q), sub_self, hDq,
        zero_zpow _ (by omega), zero_mul] at h1
      exact h1
    obtain ⟨c, hc⟩ := hcon φ hhol
    rw [Submodule.mem_span_singleton]
    refine ⟨c, funext fun x => ?_⟩
    by_cases hx : x = q
    · simp [he, hx, hq0]
    · simp [he, hx, hc x hx]
  have h3 := Submodule.finrank_mono hsub
  have h4 := finrank_span_le_card (R := ℂ) ({e} : Set (M → ℂ))
  rw [Set.toFinset_singleton, Finset.card_singleton] at h4
  omega

/-! ### The point at infinity -/

theorem exists_clusterPt_frequently {X ι : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) {l : Filter ι} {u : ι → X} (h : ∃ᶠ i in l, u i ∈ K) :
    ∃ x ∈ K, MapClusterPt x l u := by
  have h' : (Filter.map u l ⊓ 𝓟 K).NeBot := frequently_mem_iff_neBot.1 (frequently_map.2 h)
  obtain ⟨x, hx, hc⟩ := hK.exists_clusterPt (f := Filter.map u l ⊓ 𝓟 K) inf_le_right
  exact ⟨x, hx, hc.mono inf_le_left⟩

theorem exists_point_at_infinity [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [IsManifold 𝓘(ℂ, ℂ) ω M] {h : ℂ → M} (hh : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h)
    (hinj : Function.Injective h) :
    ∃ p, p ∉ range h ∧ Tendsto h (cocompact ℂ) (𝓝 p) ∧ insert p (range h) = univ := by
  obtain ⟨φ, hφ, hnc⟩ := exists_function (h 0)
  have hopen := isOpenMap_of_injective hh hinj
  set V := h '' ball 0 1 with hV
  have hVo : IsOpen V := hopen _ isOpen_ball
  have hqV : h 0 ∈ V := ⟨0, mem_ball_self one_pos, rfl⟩
  have hK : ∀ x ∈ Vᶜ, x ≠ h 0 := fun x hx e => hx (e ▸ hqV)
  have hfar : ∀ z : ℂ, 1 ≤ ‖z‖ → h z ∈ Vᶜ := by
    rintro z hz ⟨w, hw, e⟩
    rw [hinj e, mem_ball_zero_iff] at hw
    exact not_lt.2 hz hw
  have hbig : ∀ R : ℝ, ∀ᶠ z in cocompact ℂ, R < ‖z‖ := fun R =>
    tendsto_norm_cocompact_atTop.eventually_gt_atTop R
  have hcont : ContinuousOn φ Vᶜ := fun x hx =>
    (hφ x (hK x hx)).continuousAt.continuousWithinAt
  -- the composite with `h` has a limit at infinity
  obtain ⟨c, hc⟩ : ∃ c, Tendsto (fun z => φ (h z)) (cocompact ℂ) (𝓝 c) := by
    set ψ : ℂ → ℂ := fun w => φ (h w⁻¹) with hψ
    have hd : ∀ᶠ w in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ ψ w := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hw0 : w⁻¹ ≠ 0 := inv_ne_zero hw
      have h1 : DifferentiableAt ℂ (fun z => φ (h z)) w⁻¹ :=
        differentiableAt_comp hh (hφ _ fun e => hw0 (hinj e))
      exact h1.comp w (differentiableAt_inv hw)
    have hbd : IsBoundedUnder (· ≤ ·) (𝓝[≠] (0 : ℂ)) fun w => ‖ψ w - ψ 0‖ := by
      obtain ⟨C, hC⟩ := hVo.isClosed_compl.isCompact.exists_bound_of_continuousOn hcont
      refine ⟨C + ‖ψ 0‖, eventually_map.2 ?_⟩
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos), self_mem_nhdsWithin]
        with w hw hne
      have h2 : 1 ≤ ‖w⁻¹‖ := by
        rw [norm_inv]
        exact one_le_inv_iff₀.2 ⟨norm_pos_iff.2 hne, (mem_ball_zero_iff.1 hw).le⟩
      exact le_trans (norm_sub_le _ _) (add_le_add (hC _ (hfar _ h2)) le_rfl)
    have h1 := Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under hd hbd
    have hinv : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · rw [tendsto_zero_iff_norm_tendsto_zero]
        exact (tendsto_norm_cocompact_atTop (E := ℂ)).inv_tendsto_atTop.congr
          fun z => (norm_inv z).symm
      · filter_upwards [hbig 0] with z hz
        exact inv_ne_zero (norm_pos_iff.1 hz)
    refine ⟨_, (h1.comp hinv).congr fun z => ?_⟩
    simp only [Function.comp_apply, hψ, inv_inv]
  set T := Vᶜ ∩ φ ⁻¹' {c} with hT
  have hTc : IsCompact T :=
    (hcont.preimage_isClosed_of_isClosed hVo.isClosed_compl isClosed_singleton).isCompact
  have hiso : ∀ x ∈ T, ∃ U ∈ 𝓝 x, ∀ y ∈ U, φ y = c → y = x := by
    intro x hx
    have hxq := hK x hx.1
    rcases (hφ x hxq).eventually_eq_or_ne c with h0 | h0
    · exfalso
      obtain ⟨y, hy, hne⟩ := hnc c
      exact hne (eq_of_eventually_eq (isPreconnected_compl_point _) φ (fun y hy => hφ y hy) c
        (show x ∈ ({h 0}ᶜ : Set M) from hxq) h0 y hy)
    · rw [eventually_nhdsWithin_iff] at h0
      refine ⟨_, h0, fun y hy e => ?_⟩
      by_contra hne
      exact hy hne e
  have hTf : T.Finite := by
    choose! U hU hUx using hiso
    obtain ⟨t, ht, hcover⟩ := hTc.elim_nhds_subcover U hU
    refine t.finite_toSet.subset fun y hy => ?_
    obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hcover hy)
    have h1 := hUx x (ht x hx) y hyx hy.2
    exact h1 ▸ hx
  have hcl : ∀ y, MapClusterPt y (cocompact ℂ) h → y ∈ T ∧ y ∉ range h := by
    intro y hy
    obtain ⟨u, hu, huy⟩ := (mapClusterPt_iff_ultrafilter).1 hy
    have huV : ∀ᶠ z in (u : Filter ℂ), h z ∈ Vᶜ := hu ((hbig 1).mono fun z hz => hfar z hz.le)
    have hyV : y ∈ Vᶜ := hVo.isClosed_compl.mem_of_tendsto huy huV
    refine ⟨⟨hyV, ?_⟩, ?_⟩
    · have h1 := ((hφ y (hK y hyV)).continuousAt.tendsto).comp huy
      exact tendsto_nhds_unique h1 (hc.mono_left hu)
    · rintro ⟨z₁, rfl⟩
      have h1 : h '' ball z₁ 1 ∈ 𝓝 (h z₁) :=
        (hopen _ isOpen_ball).mem_nhds ⟨z₁, mem_ball_self one_pos, rfl⟩
      have h2 : ∀ᶠ z in (u : Filter ℂ), ‖z₁‖ + 1 < ‖z‖ := hu (hbig (‖z₁‖ + 1))
      obtain ⟨z, ⟨w, hw, e⟩, hz⟩ := ((huy.eventually h1).and h2).exists
      rw [hinj e, mem_ball, dist_eq_norm] at hw
      have h3 := norm_le_norm_add_norm_sub' z z₁
      linarith
  obtain ⟨W, hW, hWd⟩ := hTf.t2_separation
  set O := ⋃ y ∈ T, W y with hO
  have hOo : IsOpen O := isOpen_biUnion fun y _ => (hW y).2
  have hev : ∀ᶠ z in cocompact ℂ, h z ∈ O := by
    by_contra h'
    have h'' : ∃ᶠ z in cocompact ℂ, h z ∈ Oᶜ := not_eventually.1 h'
    obtain ⟨y, hyO, hy⟩ := exists_clusterPt_frequently hOo.isClosed_compl.isCompact h''
    exact hyO (mem_biUnion (hcl y hy).1 (hW y).1)
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ z : ℂ, R < ‖z‖ → h z ∈ O := by
    obtain ⟨t, ht, hts⟩ := mem_cocompact.1 hev
    obtain ⟨r, hr⟩ := ht.isBounded.subset_closedBall 0
    refine ⟨max r 0, le_max_right _ _, fun z hz => hts fun hzt => ?_⟩
    have h1 := mem_closedBall_zero_iff.1 (hr hzt)
    exact absurd (lt_of_le_of_lt (h1.trans (le_max_left _ _)) hz) (lt_irrefl _)
  have hext : IsPreconnected (h '' {z : ℂ | ‖z - 0‖ ∈ Ioi R}) :=
    (isPreconnected_radial 0 isPreconnected_Ioi fun s hs => hR0.trans (le_of_lt hs)).image _
      hh.continuous.continuousOn
  simp only [sub_zero, mem_Ioi] at hext
  set z₂ : ℂ := ((R + 1 : ℝ) : ℂ) with hz₂d
  have hz₂ : R < ‖z₂‖ := by
    rw [hz₂d, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  obtain ⟨y₁, hy₁T, hy₁⟩ := mem_iUnion₂.1 (hR z₂ hz₂)
  have hsub : h '' {z | R < ‖z‖} ⊆ W y₁ := by
    refine hext.subset_left_of_subset_union (hW y₁).2
      (isOpen_biUnion (s := T \ {y₁}) (f := W) fun y _ => (hW y).2) ?_ ?_
      ⟨_, ⟨z₂, hz₂, rfl⟩, hy₁⟩
    · refine disjoint_iUnion₂_right.2 fun y hy => ?_
      exact hWd hy₁T hy.1 (fun e => hy.2 (mem_singleton_iff.2 e.symm))
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨y, hyT, hy⟩ := mem_iUnion₂.1 (hR z hz)
      by_cases hyy : y = y₁
      · exact Or.inl (hyy ▸ hy)
      · exact Or.inr (mem_biUnion (show y ∈ T \ {y₁} from ⟨hyT, hyy⟩) hy)
  have htend : Tendsto h (cocompact ℂ) (𝓝 y₁) := by
    refine isCompact_univ.tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall fun _ => mem_univ _) fun y _ hy => ?_
    by_contra hne
    have hyT := (hcl y hy).1
    have hmem : y ∈ closure (W y₁) := by
      obtain ⟨u, hu, huy⟩ := (mapClusterPt_iff_ultrafilter).1 hy
      have h1 : ∀ᶠ z in (u : Filter ℂ), h z ∈ W y₁ :=
        hu ((hbig R).mono fun z hz => hsub ⟨z, hz, rfl⟩)
      exact mem_closure_of_tendsto huy h1
    have hdis : Disjoint (W y) (closure (W y₁)) := (hWd hyT hy₁T hne).closure_right (hW y).2
    exact Set.disjoint_left.1 hdis (hW y).1 hmem
  have hy₁r : y₁ ∉ range h := (hcl y₁ htend.mapClusterPt).2
  have hclosed : IsClosed (insert y₁ (range h)) :=
    (htend.isCompact_insert_range_of_cocompact hh.continuous).isClosed
  have hopen' : IsOpen (insert y₁ (range h)) := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    rcases hx with hx | hx
    · rw [hx]
      obtain ⟨B, hB, -, hBc⟩ := exists_punctured y₁ univ_mem
      have hmeet : (range h ∩ (B \ {y₁})).Nonempty := by
        obtain ⟨z, hz⟩ := (htend.eventually hB).exists
        exact ⟨h z, mem_range_self z, hz, fun e => hy₁r ⟨z, e⟩⟩
      have hsubB : B \ {y₁} ⊆ range h := by
        refine hBc.subset_left_of_subset_union hopen.isOpen_range hclosed.isOpen_compl
          (disjoint_compl_right.mono_left (subset_insert _ _)) ?_ (by rwa [inter_comm])
        intro v hv
        by_cases h' : v ∈ range h
        · exact Or.inl h'
        · exact Or.inr (fun h'' => h''.elim (fun e => hv.2 e) h')
      refine mem_of_superset hB fun v hv => ?_
      by_cases hvy : v = y₁
      · exact Or.inl hvy
      · exact Or.inr (hsubB ⟨hv, hvy⟩)
    · exact mem_of_superset (hopen.isOpen_range.mem_nhds hx) (subset_insert _ _)
  exact ⟨y₁, hy₁r, htend, IsClopen.eq_univ ⟨hclosed, hopen'⟩ ⟨y₁, mem_insert _ _⟩⟩

/-! ### Stability -/

theorem no_injective_entire_curve :
    ∀ (g n : ℕ) (A : StableMarked g n) (h : ℂ → A.val.curve.N),
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h → Function.Injective h →
      (∀ z, h z ∉ A.val.curve.branchPoints) →
      {z : ℂ | ∃ i, A.val.curve.ν (h z) = A.val.mark i}.Subsingleton → False := by
  intro g n A h hh hinj hbr hmk
  classical
  haveI : LocallyConnectedSpace A.val.curve.N := ChartedSpace.locallyConnectedSpace ℂ _
  let X : TopologicalSpace.Opens A.val.curve.N :=
    ⟨connectedComponent (h 0), isOpen_connectedComponent⟩
  have hX : ∀ z, h z ∈ X := fun z =>
    (isPreconnected_range hh.continuous).subset_connectedComponent (mem_range_self 0)
      (mem_range_self z)
  haveI : CompactSpace X := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  haveI : ConnectedSpace X := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  let h' : ℂ → X := fun z => ⟨h z, hX z⟩
  have hh' : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h' := by
    intro z
    rw [contMDiffAt_iff]
    exact ⟨(hh.continuous.subtype_mk _).continuousAt, (contMDiffAt_iff.1 (hh z)).2⟩
  obtain ⟨p, hp, hlim, huniv⟩ :=
    exists_point_at_infinity hh' (fun a b e => hinj (congrArg Subtype.val e))
  set P : A.val.curve.N := p.val with hPd
  have hP : P ∉ range h := fun ⟨z, hz⟩ => hp ⟨z, Subtype.ext hz⟩
  have hlimN : Tendsto h (cocompact ℂ) (𝓝 P) :=
    (continuous_subtype_val.tendsto p).comp hlim
  have hXeq : ∀ x ∈ X, x ∈ range h ∨ x = P := by
    intro x hx
    have h1 : (⟨x, hx⟩ : X) ∈ insert p (range h') := by
      rw [huniv]
      exact mem_univ _
    rcases h1 with h1 | ⟨z, hz⟩
    · exact Or.inr (congrArg Subtype.val h1)
    · exact Or.inl ⟨z, congrArg Subtype.val hz⟩
  have hopen := isOpenMap_of_injective hh hinj
  set g₀ : A.val.curve.N → ℂ := Function.invFun h with hg₀
  have hg : ∀ z, g₀ (h z) = z := Function.leftInverse_invFun hinj
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : ℂ, ∀ z, (∃ i, A.val.curve.ν (h z) = A.val.mark i) → z = z₀ := by
    by_cases hex : ∃ z i, A.val.curve.ν (h z) = A.val.mark i
    · obtain ⟨z₀, hz₀⟩ := hex
      exact ⟨z₀, fun z hz => hmk hz hz₀⟩
    · exact ⟨0, fun z hz => absurd ⟨z, hz⟩ hex⟩
  -- the dilations about `z₀`, extended by the identity
  set Φ : ℂ → A.val.curve.N → A.val.curve.N := fun t x =>
    if x ∈ range h then h (z₀ + t * (g₀ x - z₀)) else x with hΦ
  have Φh : ∀ t z, Φ t (h z) = h (z₀ + t * (z - z₀)) := fun t z => by
    simp only [hΦ, if_pos (mem_range_self (f := h) z), hg]
  have Φout : ∀ t x, x ∉ range h → Φ t x = x := fun t x hx => if_neg hx
  have Φcomp : ∀ s t x, Φ s (Φ t x) = Φ (s * t) x := by
    intro s t x
    by_cases hx : x ∈ range h
    · obtain ⟨z, rfl⟩ := hx
      rw [Φh, Φh, Φh]
      congr 1
      ring
    · rw [Φout t x hx, Φout s x hx, Φout _ x hx]
  have Φone : ∀ x, Φ 1 x = x := by
    intro x
    by_cases hx : x ∈ range h
    · obtain ⟨z, rfl⟩ := hx
      rw [Φh]
      congr 1
      ring
    · exact Φout 1 x hx
  have hpunct : ∀ᶠ x in 𝓝[≠] P, x ∈ range h := by
    filter_upwards [nhdsWithin_le_nhds (X.isOpen.mem_nhds p.2), self_mem_nhdsWithin] with x hx hne
    rcases hXeq x hx with h1 | h1
    · exact h1
    · exact absurd h1 hne
  have hginf : Tendsto g₀ (𝓝[≠] P) (cocompact ℂ) := by
    intro s hs
    obtain ⟨K, hK, hKs⟩ := mem_cocompact.1 hs
    have h1 : (h '' K)ᶜ ∈ 𝓝 P :=
      (hK.image hh.continuous).isClosed.isOpen_compl.mem_nhds (fun ⟨z, _, e⟩ => hP ⟨z, e⟩)
    refine mem_map.2 ?_
    filter_upwards [nhdsWithin_le_nhds h1, hpunct] with x hx hxr
    refine hKs fun hgx => hx ⟨g₀ x, hgx, ?_⟩
    obtain ⟨z, rfl⟩ := hxr
    rw [hg]
  have hAsm : ∀ t : ℂ, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z : ℂ => z₀ + t * (z - z₀)) :=
    fun t => (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))).contMDiff
  have Φrange : ∀ t x, x ∈ range h → ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Φ t) x := by
    rintro t _ ⟨z, rfl⟩
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g₀ (h z) :=
      contMDiffAt_of_holAt (holAt_inverse hh hinj g₀ hg z)
    have h2 := (hh _).comp (h z) ((hAsm t _).comp (h z) h1)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hopen.isOpen_range.mem_nhds (mem_range_self z)] with y hy
    exact if_pos hy
  have Φsm : ∀ t : ℂ, t ≠ 0 → ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Φ t) := by
    intro t ht x
    by_cases hx : x ∈ range h
    · exact Φrange t x hx
    by_cases hxP : x = P
    swap
    · have hxX : x ∉ X := fun hxX => (hXeq x hxX).elim hx hxP
      refine (contMDiffAt_id (x := x)).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_connectedComponent.isOpen_compl.mem_nhds hxX] with y hy
      refine Φout t y ?_
      rintro ⟨z, rfl⟩
      exact hy (hX z)
    rw [hxP]
    have hAinf : Tendsto (fun z : ℂ => z₀ + t * (z - z₀)) (cocompact ℂ) (cocompact ℂ) := by
      set e : ℂ ≃ₜ ℂ := (Homeomorph.addRight (-z₀)).trans
        ((Homeomorph.mulLeft₀ t ht).trans (Homeomorph.addLeft z₀)) with he
      have h1 : Tendsto e (cocompact ℂ) (cocompact ℂ) := e.map_cocompact.le
      refine h1.congr fun z => ?_
      show z₀ + t * (z + -z₀) = _
      rw [sub_eq_add_neg]
    have hc : ContinuousAt (Φ t) P := by
      rw [← continuousWithinAt_compl_self]
      show Tendsto (Φ t) (𝓝[≠] P) (𝓝 (Φ t P))
      rw [Φout t P hP]
      refine (hlimN.comp (hAinf.comp hginf)).congr' ?_
      filter_upwards [hpunct] with y hy
      exact (if_pos hy).symm
    exact contMDiffAt_of_punctured (Φ t) P hc (hpunct.mono fun y hy => Φrange t y hy)
  -- descend to the curve
  set ν := A.val.curve.ν with hν
  set σ : A.val.curve.C → A.val.curve.N := Function.surjInv A.val.curve.ν_surjective with hσd
  have hσ : ∀ c, ν (σ c) = c := Function.surjInv_eq A.val.curve.ν_surjective
  have wd : ∀ t a b, ν a = ν b → ν (Φ t a) = ν (Φ t b) := by
    intro t a b hab
    by_cases e : a = b
    · rw [e]
    have ha : a ∉ range h := by
      rintro ⟨z, rfl⟩
      exact hbr z ⟨b, e, hab⟩
    have hb : b ∉ range h := by
      rintro ⟨z, rfl⟩
      exact hbr z ⟨a, Ne.symm e, hab.symm⟩
    rw [Φout t a ha, Φout t b hb, hab]
  let hom : (t : ℂ) → t ≠ 0 → Equiv.Perm A.val.curve.C := fun t ht =>
    { toFun := fun c => ν (Φ t (σ c))
      invFun := fun c => ν (Φ t⁻¹ (σ c))
      left_inv := fun c => by
        show ν (Φ t⁻¹ (σ (ν (Φ t (σ c))))) = c
        rw [wd t⁻¹ _ (Φ t (σ c)) (hσ _), Φcomp, inv_mul_cancel₀ ht, Φone, hσ]
      right_inv := fun c => by
        show ν (Φ t (σ (ν (Φ t⁻¹ (σ c))))) = c
        rw [wd t _ (Φ t⁻¹ (σ c)) (hσ _), Φcomp, mul_inv_cancel₀ ht, Φone, hσ] }
  have hom_ν : ∀ t ht a, hom t ht (ν a) = ν (Φ t a) := fun t _ a => wd t _ a (hσ _)
  have hom_mark : ∀ t ht i, hom t ht (A.val.mark i) = A.val.mark i := by
    intro t ht i
    obtain ⟨a, ha⟩ := A.val.curve.ν_surjective (A.val.mark i)
    have hfix : Φ t a = a := by
      by_cases hr : a ∈ range h
      · obtain ⟨z, rfl⟩ := hr
        have h1 := hz₀ z ⟨i, ha⟩
        rw [Φh, h1]
        congr 1
        ring
      · exact Φout t a hr
    have ha' : ν a = A.val.mark i := ha
    rw [← ha', hom_ν t ht, hfix]
  let lift : (t : ℂ) → t ≠ 0 →
      (A.val.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ A.val.curve.N) := fun t ht =>
    { toFun := Φ t
      invFun := Φ t⁻¹
      left_inv := fun x => by rw [Φcomp, inv_mul_cancel₀ ht, Φone]
      right_inv := fun x => by rw [Φcomp, mul_inv_cancel₀ ht, Φone]
      contMDiff_toFun := Φsm t ht
      contMDiff_invFun := Φsm t⁻¹ (inv_ne_zero ht) }
  let iso : (t : ℂ) → t ≠ 0 → MarkedCurve.Iso A.val A.val := fun t ht =>
    { lift := lift t ht
      hom := hom t ht
      hom_ν := fun a => hom_ν t ht a
      hom_mark := hom_mark t ht }
  let f : (({0} : Set ℂ)ᶜ : Set ℂ) → automorphismGroup (markedRelation g n) A.val := fun t =>
    ⟨hom t.val t.2, ⟨iso t.val t.2, rfl⟩, hom_mark t.val t.2⟩
  have hf : Function.Injective f := by
    intro t s e
    have h1 : hom t.val t.2 (ν (h (z₀ + 1))) = hom s.val s.2 (ν (h (z₀ + 1))) :=
      congrArg (fun w : automorphismGroup (markedRelation g n) A.val =>
        (w.val : A.val.curve.C → A.val.curve.C) (ν (h (z₀ + 1)))) e
    rw [hom_ν t.val t.2, hom_ν s.val s.2, Φh, Φh, add_sub_cancel_left, mul_one, mul_one] at h1
    have h2 : h (z₀ + t.val) = h (z₀ + s.val) := by
      by_contra hne
      exact hbr _ ⟨_, hne, h1⟩
    exact Subtype.ext (add_left_cancel (hinj h2))
  haveI : Finite (automorphismGroup (markedRelation g n) A.val) := A.property
  haveI : Infinite (({0} : Set ℂ)ᶜ : Set ℂ) := (Set.finite_singleton (0 : ℂ)).infinite_compl.to_subtype
  haveI := Finite.of_injective f hf
  exact not_finite (({0} : Set ℂ)ᶜ : Set ℂ)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Equicontinuity.Exclusion

end

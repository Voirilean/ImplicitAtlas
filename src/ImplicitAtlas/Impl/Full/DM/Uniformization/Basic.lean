import ImplicitAtlas.Impl.Full.DM.RiemannDipole.Basic
import ImplicitAtlas.Impl.Full.DM.RiemannPeriods.Basic
import ImplicitAtlas.Impl.Full.DM.RiemannDegreeOne.Basic

/-!
# Uniformization in genus zero

A compact Riemann surface with `rank H₁ ≤ 1` is biholomorphic to the Riemann sphere: two dipole
harmonic functions, a real combination of them without periods, and the degree-one criterion.
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter
open ImplicitAtlas.Full

noncomputable section
namespace ImplicitAtlas.Full.DM.Impl.Uniformization

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]

/-- Two holomorphic functions with the same real part differ by a locally constant function. -/
theorem sub_locally_const {F G : M → ℂ} {W : Set M} (hW : IsOpen W)
    (hF : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω F W) (hG : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω G W)
    (h : ∀ y ∈ W, (F y).re = (G y).re) {x : M} (hx : x ∈ W) :
    ∀ᶠ y in 𝓝 x, F y - G y = F x - G x := by
  set e := chartAt ℂ x with he
  set s : Set ℂ := e.target ∩ e.symm ⁻¹' W with hs
  have so : IsOpen s := e.isOpen_inter_preimage_symm hW
  have diff : ∀ K : M → ℂ, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω K W →
      DifferentiableOn ℂ (fun z => K (e.symm z)) s := by
    intro K hK
    have h1 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z => K (e.symm z)) s :=
      hK.comp (contMDiffOn_chart_symm.mono inter_subset_left) inter_subset_right
    exact (contMDiffOn_iff_contDiffOn.1 h1).differentiableOn (by simp)
  set d : ℂ → ℂ := fun z => F (e.symm z) - G (e.symm z) with hd
  have dd : DifferentiableOn ℂ d s := (diff F hF).sub (diff G hG)
  have xs : e x ∈ s := ⟨mem_chart_target ℂ x, by
    show e.symm (e x) ∈ W
    rw [e.left_inv (mem_chart_source ℂ x)]; exact hx⟩
  obtain ⟨r, rpos, hr⟩ := Metric.isOpen_iff.1 so (e x) xs
  have zero : ∀ z ∈ ball (e x) r, fderiv ℂ d z = 0 := by
    intro z hz
    have hz' := (dd.differentiableAt (so.mem_nhds (hr hz))).hasDerivAt
    have g := RiemannDipole.grad_re_holomorphic hz'
    have e0 : (fun w => (d w).re) =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
      filter_upwards [so.mem_nhds (hr hz)] with w hw
      show (F (e.symm w) - G (e.symm w)).re = 0
      rw [Complex.sub_re, h _ hw.2, sub_self]
    rw [RiemannDipole.grad_zero_of_eventually e0] at g
    have d0 : deriv d z = 0 := by
      have := congrArg (starRingEnd ℂ) g
      simpa using this.symm
    rw [d0] at hz'
    have hf := hz'.hasFDerivAt
    rw [hf.fderiv]
    ext
    simp
  have const : ∀ z ∈ ball (e x) r, d z = d (e x) := by
    intro z hz
    refine (convex_ball (e x) r).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) (dd.mono hr)
      (fun w hw => ?_) hz (mem_ball_self rpos)
    rw [fderivWithin_of_isOpen isOpen_ball hw]
    exact zero w hw
  filter_upwards [(e.isOpen_inter_preimage isOpen_ball).mem_nhds
    (show x ∈ e.source ∩ e ⁻¹' ball (e x) r from
      ⟨mem_chart_source ℂ x, mem_ball_self rpos⟩)] with y hy
  have := const (e y) hy.2
  simpa only [hd, e.left_inv hy.1, e.left_inv (mem_chart_source ℂ x)] using this

/-- **Uniformization in genus zero.** -/
theorem genusZeroUniformization (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (hM : Module.finrank ℚ (VFC.HQ 1 M) / 2 = 0) :
    Nonempty (M ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere) := by
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  set a : ℂ := chartAt ℂ p p with ha
  set cc : Fin 2 → ℂ := ![1, Complex.I] with hcc
  choose u hu hp using fun k : Fin 2 => RiemannDipole.dipoleExistence M p (cc k)
  -- a common cover with holomorphic local primitives
  have loc : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ (x ≠ p → p ∉ U) ∧
      ∃ G : Fin 2 → M → ℂ,
        (∀ k, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (G k) (U ∩ {p}ᶜ)) ∧
        (∀ k, ∀ y ∈ U, y ≠ p → (G k y).re = u k y) ∧
        (x = p → U ⊆ (chartAt ℂ p).source ∧ ∃ H : Fin 2 → M → ℂ,
          (∀ k, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (H k) U) ∧
          ∀ k, ∀ y, G k y = cc k / (chartAt ℂ p y - a) + H k y) := by
    intro x
    by_cases hx : x = p
    · choose W Wo pW Wsub H hH hHu using hp
      refine ⟨⋂ k, W k, isOpen_iInter_of_finite Wo, hx ▸ mem_iInter.2 pW, fun h => absurd hx h,
        fun k y => cc k / (chartAt ℂ p y - a) + H k y, fun k => ?_, fun k y hy yp => ?_,
        fun _ => ⟨(iInter_subset W 0).trans (Wsub 0), H,
          fun k => (hH k).mono (iInter_subset W k), fun _ _ => rfl⟩⟩
      · have h1 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z => cc k / (z - a)) {a}ᶜ :=
          contMDiffOn_iff_contDiffOn.2 (contDiffOn_const.div
            (contDiffOn_id.sub contDiffOn_const) fun z hz => sub_ne_zero.2 hz)
        have sub : (⋂ j, W j) ∩ {p}ᶜ ⊆ (chartAt ℂ p).source := fun y hy =>
          Wsub k (iInter_subset W k hy.1)
        refine (h1.comp (contMDiffOn_chart.mono sub) fun y hy h => ?_).add
          ((hH k).mono (inter_subset_left.trans (iInter_subset W k)))
        exact hy.2 ((chartAt ℂ p).injOn (sub hy) (mem_chart_source ℂ p) h)
      · rw [hHu k y (mem_iInter.1 hy k) yp, Complex.add_re]
    · choose V Vo xV pV F hF hFu using fun k => hu k x hx
      refine ⟨⋂ k, V k, isOpen_iInter_of_finite Vo, mem_iInter.2 xV,
        fun _ h => pV 0 (mem_iInter.1 h 0), F,
        fun k => (hF k).mono (inter_subset_left.trans (iInter_subset V k)),
        fun k y hy _ => (hFu k y (mem_iInter.1 hy k)).symm, fun h => absurd h hx⟩
  choose U Uo xU pU G hG hGre hGp using loc
  have Uo' : ∀ i, IsOpen (U i ∩ {p}ᶜ) := fun i => (Uo i).inter isOpen_compl_singleton
  have ne_of : ∀ i j : M, i ≠ j → ∀ y ∈ U i ∩ U j, y ≠ p := by
    intro i j hij y hy h
    subst h
    have hi : i = y := by
      by_contra hi
      exact pU i hi hy.1
    have hj : j = y := by
      by_contra hj
      exact pU j hj hy.2
    exact hij (hi.trans hj.symm)
  -- the period cocycles
  obtain ⟨b, hb, d, hd, hbd⟩ := RiemannPeriods.periodDependence M hM M U Uo
    (fun x => ⟨x, xU x⟩) (fun k i j y => (G i k y).im - (G j k y).im)
    (fun k i j x hx => by
      by_cases hij : i = j
      · subst hij
        exact Eventually.of_forall fun y => by simp only [sub_self]
      have xp := ne_of i j hij x hx
      have := sub_locally_const (F := G i k) (G := G j k)
        ((Uo' i).inter (Uo' j)) ((hG i k).mono inter_subset_left)
        ((hG j k).mono inter_subset_right)
        (fun y hy => by rw [hGre i k y hy.1.1 hy.1.2, hGre j k y hy.2.1 hy.2.2])
        (x := x) ⟨⟨hx.1, xp⟩, ⟨hx.2, xp⟩⟩
      filter_upwards [this] with y hy
      simpa only [Complex.sub_im] using congrArg Complex.im hy)
    (fun k i j l x _ => by ring)
  set f : M → M → ℂ := fun i y =>
    (b 0 : ℂ) * G i 0 y + (b 1 : ℂ) * G i 1 y + Complex.I * (d i y : ℂ) with hf
  have agree : ∀ i j : M, ∀ y ∈ U i ∩ U j, y ≠ p → f i y = f j y := by
    intro i j y hy yp
    have re : ∀ k, (G i k y).re = (G j k y).re := fun k => by
      rw [hGre i k y hy.1 yp, hGre j k y hy.2 yp]
    have im := hbd i j y hy
    rw [Fin.sum_univ_two] at im
    apply Complex.ext
    · simp [hf, re]
    · simp [hf]
      linarith
  set cs : ℂ := (b 0 : ℂ) + (b 1 : ℂ) * Complex.I with hcs
  have cs0 : cs ≠ 0 := by
    intro h
    apply hb
    have h0 : b 0 = 0 := by simpa [hcs] using congrArg Complex.re h
    have h1 : b 1 = 0 := by simpa [hcs] using congrArg Complex.im h
    funext k
    fin_cases k
    · exact h0
    · exact h1
  set g : M → ℂ := fun y => cs⁻¹ * f y y with hg
  refine RiemannDegreeOne.sphereOfSimplePole M p g ?_ ?_
  · intro y yp
    apply ContMDiffAt.contMDiffWithinAt
    have nb : U y ∩ {p}ᶜ ∈ 𝓝 y := (Uo' y).mem_nhds ⟨xU y, yp⟩
    have ev : g =ᶠ[𝓝 y] fun z =>
        cs⁻¹ * ((b 0 : ℂ) * G y 0 z + (b 1 : ℂ) * G y 1 z + Complex.I * (d y y : ℂ)) := by
      filter_upwards [nb, hd y y (xU y)] with z hz hdz
      show cs⁻¹ * f z z = _
      rw [agree z y z ⟨xU z, hz.1⟩ hz.2]
      simp only [hf, hdz]
    refine ContMDiffAt.congr_of_eventuallyEq ?_ ev
    exact contMDiffAt_const.mul (((contMDiffAt_const.mul ((hG y 0).contMDiffAt nb)).add
      (contMDiffAt_const.mul ((hG y 1).contMDiffAt nb))).add contMDiffAt_const)
  · obtain ⟨Usub, H, hH, hGH⟩ := hGp p rfl
    obtain ⟨W, hW, Wo, pW⟩ := eventually_nhds_iff.1 (hd p p (xU p))
    refine ⟨U p ∩ W, (Uo p).inter Wo, ⟨xU p, pW⟩, inter_subset_left.trans Usub,
      fun y => cs⁻¹ * ((b 0 : ℂ) * H 0 y + (b 1 : ℂ) * H 1 y + Complex.I * (d p p : ℂ)),
      ?_, fun y hy yp => ?_⟩
    · exact contMDiffOn_const.mul (((contMDiffOn_const.mul ((hH 0).mono inter_subset_left)).add
        (contMDiffOn_const.mul ((hH 1).mono inter_subset_left))).add contMDiffOn_const)
    · show cs⁻¹ * f y y = (chartAt ℂ p y - a)⁻¹ + _
      rw [agree y p y ⟨xU y, hy.1⟩ yp]
      have e : f p y = cs * (chartAt ℂ p y - a)⁻¹ +
          ((b 0 : ℂ) * H 0 y + (b 1 : ℂ) * H 1 y + Complex.I * (d p p : ℂ)) := by
        simp only [hf, hGH, hW y hy.2, hcs, hcc, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, div_eq_mul_inv]
        ring
      rw [e, mul_add, ← mul_assoc, inv_mul_cancel₀ cs0, one_mul]

end ImplicitAtlas.Full.DM.Impl.Uniformization
end

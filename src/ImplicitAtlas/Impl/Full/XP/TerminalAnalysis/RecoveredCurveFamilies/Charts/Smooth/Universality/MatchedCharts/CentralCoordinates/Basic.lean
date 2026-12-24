import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize

/-!
# Biholomorphic coordinate change on the matched central fibres

Pardon, Appendix B.1.3; Kodaira–Spencer completeness, the central marked curve.

Two product charts near corresponding points of isomorphic node-free central fibres are compared.
On each side the chart identifies an open subset of the normalization with the disc: the fibre
coordinate `f = φ ∘ α` and `γ z = α⁻¹ (ψ z b)`.  The map `γ` is a continuous right inverse of the
holomorphic `f`, hence holomorphic by the removable singularity theorem.  The coordinate change is
`z ↦ f' (e.lift (γ z))`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

/-- A continuous right inverse of an analytic function of one variable is analytic. -/
theorem analyticAt_of_rightInverse {F G : ℂ → ℂ} {z₀ : ℂ} (hF : AnalyticAt ℂ F (G z₀))
    (hG : ∀ᶠ z in 𝓝 z₀, ContinuousAt G z) (hFG : ∀ᶠ z in 𝓝 z₀, F (G z) = z) :
    AnalyticAt ℂ G z₀ := by
  have hG0 : ContinuousAt G z₀ := hG.self_of_nhds
  have hFan : ∀ᶠ w in 𝓝 (G z₀), AnalyticAt ℂ F w := hF.eventually_analyticAt
  have hFd : AnalyticAt ℂ (deriv F) (G z₀) :=
    (((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).analyticAt _).comp hF.fderiv).congr
      (Filter.Eventually.of_forall fun _ => fderiv_deriv)
  rcases hFd.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · exfalso
    have hc : ∀ᶠ w in 𝓝 (G z₀), F w = F (G z₀) := by
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (h0.and hFan)
      refine Metric.eventually_nhds_iff_ball.mpr ⟨ε, hε, fun w hw => ?_⟩
      refine (convex_ball (G z₀) ε).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
        (fun y hy => (hball y hy).2.differentiableAt.differentiableWithinAt)
        (fun y hy => ?_) hw (Metric.mem_ball_self hε)
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hy]
      refine ContinuousLinearMap.ext_ring ?_
      rw [fderiv_deriv, (hball y hy).1]
      rfl
    have h2 : ∀ᶠ z in 𝓝 z₀, z = z₀ := by
      filter_upwards [hG0.eventually hc, hFG] with z h1 h2
      rw [← h2, h1, hFG.self_of_nhds]
    have h3 : ∀ᶠ z in 𝓝[≠] z₀, False := by
      filter_upwards [h2.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z h hne
      exact hne h
    exact h3.exists.elim fun _ h => h
  · refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ hG0
    have h1 : ∀ᶠ z in 𝓝[≠] z₀, deriv F (G z) ≠ 0 ∧ AnalyticAt ℂ F (G z) := by
      have hne : ∀ᶠ z in 𝓝[≠] z₀, G z ∈ ({G z₀}ᶜ : Set ℂ) := by
        filter_upwards [hFG.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z h hz
        intro hc
        rw [mem_singleton_iff] at hc
        exact hz (by rw [mem_singleton_iff, ← h, hc, hFG.self_of_nhds])
      have ht : Tendsto G (𝓝[≠] z₀) (𝓝[≠] (G z₀)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hG0.tendsto.mono_left nhdsWithin_le_nhds, hne⟩
      exact (ht.eventually h0).and (ht.eventually (hFan.filter_mono nhdsWithin_le_nhds))
    have h2 : ∀ᶠ z in 𝓝[≠] z₀, ContinuousAt G z ∧ ∀ᶠ y in 𝓝 z, F (G y) = y :=
      (hG.and hFG.eventually_nhds).filter_mono nhdsWithin_le_nhds
    filter_upwards [h1, h2] with z hz hz'
    exact (hz.2.differentiableAt.hasDerivAt.of_local_left_inverse hz'.1 hz.1
      hz'.2).differentiableAt

variable {g n : ℕ}

/-- On a fibre whose normalization map is injective, a product chart identifies an open subset of
the normalization biholomorphically with the disc. -/
theorem exists_fibre_coordinate (F : CurveFamilyData g n) (b : F.B)
    (hν : Function.Injective (F.obj b).val.curve.ν) (r : ℝ) (V : Set F.B) (W : Set F.T)
    (φ : F.T → ℂ) (ψ : ℂ → F.B → F.T) (hr : 0 < r) (hbV : b ∈ V) (hW : IsOpen W)
    (hφ : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω φ W)
    (hψ : ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
        (fun p : ℂ × F.B => ψ p.1 p.2) (Metric.ball (0 : ℂ) r ×ˢ V))
    (h1 : ∀ z ∈ Metric.ball (0 : ℂ) r, ∀ t ∈ V,
        ψ z t ∈ W ∧ F.F.proj (ψ z t) = t ∧ φ (ψ z t) = z)
    (h2 : ∀ y ∈ W, φ y ∈ Metric.ball (0 : ℂ) r ∧ ψ (φ y) (F.F.proj y) = y) :
    ∃ (A : Set (F.obj b).val.curve.N) (f : (F.obj b).val.curve.N → ℂ)
      (γ : ℂ → (F.obj b).val.curve.N), IsOpen A ∧
      ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f A ∧
      ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω γ (Metric.ball (0 : ℂ) r) ∧
      (∀ u ∈ A, f u ∈ Metric.ball (0 : ℂ) r ∧ γ (f u) = u ∧
        (F.realise b ((F.obj b).val.curve.ν u)).val = ψ (f u) b) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, γ z ∈ A ∧ f (γ z) = z ∧
        (F.realise b ((F.obj b).val.curve.ν (γ z))).val = ψ z b) := by
  classical
  letI := F.geom.total_hausdorff
  let ν := (F.obj b).val.curve.ν
  let α : (F.obj b).val.curve.N → F.T := fun u => (F.realise b (ν u)).val
  have hα : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω α := by
    have h := (F.holNorm b).comp (F.norm b).contMDiff
    intro u
    exact (h u).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v => congrArg Subtype.val (F.descent b v))
  have hαinj : Function.Injective α := fun u v h =>
    hν ((F.realise b).injective (Subtype.ext h))
  let A : Set (F.obj b).val.curve.N := α ⁻¹' W
  have hA : IsOpen A := hW.preimage hα.continuous
  let f : (F.obj b).val.curve.N → ℂ := φ ∘ α
  have hfm : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f A := hφ.comp hα.contMDiffOn fun u hu => hu
  have hq := (F.obj b).val.curve.isQuotientMap
  have hνo : IsOpenMap ν := by
    intro U hU
    rw [← hq.isOpen_preimage, preimage_image_eq U hν]
    exact hU
  let E : (F.obj b).val.curve.N ≃ₜ (F.obj b).val.curve.C :=
    Homeomorph.homeomorphOfContinuousOpen
      (Equiv.ofBijective ν ⟨hν, (F.obj b).val.curve.ν_surjective⟩) hq.continuous hνo
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr
  let γ : ℂ → (F.obj b).val.curve.N := fun z =>
    if hz : z ∈ Metric.ball (0 : ℂ) r then
      E.symm ((F.realise b).symm ⟨ψ z b, (h1 z hz b hbV).2.1⟩)
    else E.symm ((F.realise b).symm ⟨ψ 0 b, (h1 0 h0 b hbV).2.1⟩)
  have hψc : ContinuousOn (fun z => ψ z b) (Metric.ball (0 : ℂ) r) :=
    hψ.continuousOn.comp (continuous_id.prod_mk continuous_const).continuousOn
      fun z hz => ⟨hz, hbV⟩
  have hγc : ContinuousOn γ (Metric.ball (0 : ℂ) r) := by
    rw [continuousOn_iff_continuous_restrict]
    have hfib : Continuous fun z : Metric.ball (0 : ℂ) r =>
        (⟨ψ z.1 b, (h1 z.1 z.2 b hbV).2.1⟩ : F.F.fibre b) :=
      (continuousOn_iff_continuous_restrict.mp hψc).subtype_mk _
    refine (E.symm.continuous.comp ((F.realise b).symm.continuous.comp hfib)).congr fun z => ?_
    simp only [Set.restrict_apply, γ, dif_pos z.2]
    rfl
  have hαγ : ∀ z ∈ Metric.ball (0 : ℂ) r, α (γ z) = ψ z b := by
    intro z hz
    have h : ν (γ z) = (F.realise b).symm ⟨ψ z b, (h1 z hz b hbV).2.1⟩ := by
      simp only [γ, dif_pos hz]
      exact E.apply_symm_apply _
    show (F.realise b (ν (γ z))).val = ψ z b
    rw [h, Homeomorph.apply_symm_apply]
  have hBγ : ∀ z ∈ Metric.ball (0 : ℂ) r, γ z ∈ A ∧ f (γ z) = z ∧ α (γ z) = ψ z b := by
    intro z hz
    refine ⟨?_, ?_, hαγ z hz⟩
    · show α (γ z) ∈ W
      rw [hαγ z hz]
      exact (h1 z hz b hbV).1
    · show φ (α (γ z)) = z
      rw [hαγ z hz]
      exact (h1 z hz b hbV).2.2
  have hAf : ∀ u ∈ A, f u ∈ Metric.ball (0 : ℂ) r ∧ γ (f u) = u ∧ α u = ψ (f u) b := by
    intro u hu
    have h := h2 (α u) hu
    have hp : F.F.proj (α u) = b := (F.realise b (ν u)).2
    have hψ' : ψ (f u) b = α u := by
      have h' := h.2
      rwa [hp] at h'
    exact ⟨h.1, hαinj ((hαγ (f u) h.1).trans hψ'), hψ'.symm⟩
  have hγ : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω γ (Metric.ball (0 : ℂ) r) := by
    intro z₀ hz₀
    refine ContMDiffAt.contMDiffWithinAt ?_
    let e₀ := chartAt ℂ (γ z₀)
    have hγz : ContinuousAt γ z₀ := hγc.continuousAt (Metric.isOpen_ball.mem_nhds hz₀)
    have hsrc : ∀ᶠ z in 𝓝 z₀, z ∈ Metric.ball (0 : ℂ) r ∧ γ z ∈ e₀.source :=
      Filter.Eventually.and (Metric.isOpen_ball.mem_nhds hz₀)
        (hγz.preimage_mem_nhds (e₀.open_source.mem_nhds (mem_chart_source ℂ (γ z₀))))
    have h3 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (f ∘ e₀.symm) (e₀ (γ z₀)) := by
      have hs : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e₀.symm (e₀ (γ z₀)) :=
        contMDiffOn_chart_symm.contMDiffAt
          (e₀.open_target.mem_nhds (mem_chart_target ℂ (γ z₀)))
      refine ContMDiffAt.comp _ ?_ hs
      rw [e₀.left_inv (mem_chart_source ℂ (γ z₀))]
      exact hfm.contMDiffAt (hA.mem_nhds (hBγ z₀ hz₀).1)
    have hFan : AnalyticAt ℂ (f ∘ e₀.symm) (e₀ (γ z₀)) := by
      have h4 : ∀ᶠ w in 𝓝 (e₀ (γ z₀)), ContDiffAt ℂ 1 (f ∘ e₀.symm) w :=
        (h3.contDiffAt.of_le le_top).eventually (by decide)
      refine DifferentiableOn.analyticAt
        (s := {w | DifferentiableAt ℂ (f ∘ e₀.symm) w})
        (fun w hw => hw.differentiableWithinAt) ?_
      exact h4.mono fun w hw => hw.differentiableAt le_rfl
    have hGan : AnalyticAt ℂ (e₀ ∘ γ) z₀ := by
      refine analyticAt_of_rightInverse (F := f ∘ e₀.symm) hFan ?_ ?_
      · filter_upwards [hsrc] with z hz
        exact (e₀.continuousAt hz.2).comp
          (hγc.continuousAt (Metric.isOpen_ball.mem_nhds hz.1))
      · filter_upwards [hsrc] with z hz
        show f (e₀.symm (e₀ (γ z))) = z
        rw [e₀.left_inv hz.2]
        exact (hBγ z hz.1).2.1
    have h5 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (e₀.symm ∘ (e₀ ∘ γ)) z₀ := by
      have hs : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e₀.symm ((e₀ ∘ γ) z₀) :=
        contMDiffOn_chart_symm.contMDiffAt
          (e₀.open_target.mem_nhds (mem_chart_target ℂ (γ z₀)))
      exact hs.comp z₀ hGan.contDiffAt.contMDiffAt
    refine h5.congr_of_eventuallyEq ?_
    filter_upwards [hsrc] with z hz
    exact (e₀.left_inv hz.2).symm
  exact ⟨A, f, γ, hA, hfm, hγ, hAf, hBγ⟩

/-- The coordinate change between matched product charts on isomorphic node-free central
fibres is a biholomorphism of open sets of the two discs. -/
theorem centralCoordinateChange :
  ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    (F.obj b).val.curve.nodes = ∅ →
    ∀ (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
    ∀ (x : (F.obj b).val.curve.C)
      (r r' : ℝ) (V : Set F.B) (V' : Set Q.B) (W : Set F.T) (W' : Set Q.T)
      (φ : F.T → ℂ) (φ' : Q.T → ℂ)
      (ψ : ℂ → F.B → F.T) (ψ' : ℂ → Q.B → Q.T),
      0 < r → 0 < r' →
      (IsOpen V ∧ b ∈ V ∧ IsOpen W ∧ W ⊆ F.F.proj ⁻¹' V ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω φ W ∧
      ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
        (fun p : ℂ × F.B => ψ p.1 p.2) (Metric.ball (0 : ℂ) r ×ˢ V) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, ∀ t ∈ V,
        ψ z t ∈ W ∧ F.F.proj (ψ z t) = t ∧ φ (ψ z t) = z) ∧
      (∀ y ∈ W, φ y ∈ Metric.ball (0 : ℂ) r ∧ ψ (φ y) (F.F.proj y) = y)) →
      (IsOpen V' ∧ c ∈ V' ∧ IsOpen W' ∧ W' ⊆ Q.F.proj ⁻¹' V' ∧
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω φ' W' ∧
      ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
        (fun p : ℂ × Q.B => ψ' p.1 p.2) (Metric.ball (0 : ℂ) r' ×ˢ V') ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r', ∀ t ∈ V',
        ψ' z t ∈ W' ∧ Q.F.proj (ψ' z t) = t ∧ φ' (ψ' z t) = z) ∧
      (∀ y ∈ W', φ' y ∈ Metric.ball (0 : ℂ) r' ∧ ψ' (φ' y) (Q.F.proj y) = y)) →
      ψ 0 b = (F.realise b x).val →
      ψ' 0 c = (Q.realise c (e.hom x)).val →
      ∃ h : PartialHomeomorph ℂ ℂ, 0 ∈ h.source ∧ h 0 = 0 ∧
        h.source ⊆ Metric.ball (0 : ℂ) r ∧ h.target ⊆ Metric.ball (0 : ℂ) r' ∧
        ContDiffOn ℂ ω h h.source ∧ ContDiffOn ℂ ω h.symm h.target ∧
        ∀ z ∈ h.source, ∀ y : (F.obj b).val.curve.C,
          (F.realise b y).val = ψ z b →
          (Q.realise c (e.hom y)).val = ψ' (h z) c := by
  intro g n _ F b hb Q c e x r r' V V' W W' φ φ' ψ ψ' hr hr' hF hQ hx hx'
  obtain ⟨-, hbV, hW, -, hφ, hψ, h1, h2⟩ := hF
  obtain ⟨-, hbV', hW', -, hφ', hψ', h1', h2'⟩ := hQ
  have hν : Function.Injective (F.obj b).val.curve.ν := by
    intro a a' h
    by_contra hne
    have hn : (F.obj b).val.curve.ν a ∈ (F.obj b).val.curve.nodes :=
      ⟨a, a', hne, rfl, h.symm⟩
    rw [hb] at hn
    exact hn
  have hν' : Function.Injective (Q.obj c).val.curve.ν := by
    intro a a' h
    have k := e.hom_ν (e.lift.symm a)
    have k' := e.hom_ν (e.lift.symm a')
    rw [Diffeomorph.apply_symm_apply] at k k'
    exact e.lift.symm.injective (hν (e.hom.injective (k.trans (h.trans k'.symm))))
  obtain ⟨A, f, γ, hA, hf, hγ, hAf, hBγ⟩ :=
    exists_fibre_coordinate F b hν r V W φ ψ hr hbV hW hφ hψ h1 h2
  obtain ⟨A', f', γ', hA', hf', hγ', hAf', hBγ'⟩ :=
    exists_fibre_coordinate Q c hν' r' V' W' φ' ψ' hr' hbV' hW' hφ' hψ' h1' h2'
  let S : Set ℂ := Metric.ball 0 r ∩ (fun z => e.lift (γ z)) ⁻¹' A'
  let T : Set ℂ := Metric.ball 0 r' ∩ (fun w => e.lift.symm (γ' w)) ⁻¹' A
  have hS : IsOpen S :=
    (e.lift.continuous.comp_continuousOn hγ.continuousOn).isOpen_inter_preimage
      Metric.isOpen_ball hA'
  have hT : IsOpen T :=
    (e.lift.symm.continuous.comp_continuousOn hγ'.continuousOn).isOpen_inter_preimage
      Metric.isOpen_ball hA
  have hh : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z => f' (e.lift (γ z))) S :=
    hf'.comp ((e.lift.contMDiff.comp_contMDiffOn hγ).mono inter_subset_left) fun z hz => hz.2
  have hk : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w => f (e.lift.symm (γ' w))) T :=
    hf.comp ((e.lift.symm.contMDiff.comp_contMDiffOn hγ').mono inter_subset_left)
      fun w hw => hw.2
  have hfwd : ∀ z ∈ S, f' (e.lift (γ z)) ∈ T ∧
      f (e.lift.symm (γ' (f' (e.lift (γ z))))) = z := by
    intro z hz
    have k := hAf' _ hz.2
    have k2 : e.lift.symm (γ' (f' (e.lift (γ z)))) = γ z := by
      rw [k.2.1, Diffeomorph.symm_apply_apply]
    refine ⟨⟨k.1, ?_⟩, ?_⟩
    · show e.lift.symm (γ' (f' (e.lift (γ z)))) ∈ A
      rw [k2]
      exact (hBγ z hz.1).1
    · rw [k2]
      exact (hBγ z hz.1).2.1
  have hbwd : ∀ w ∈ T, f (e.lift.symm (γ' w)) ∈ S ∧
      f' (e.lift (γ (f (e.lift.symm (γ' w))))) = w := by
    intro w hw
    have k := hAf _ hw.2
    have k2 : e.lift (γ (f (e.lift.symm (γ' w)))) = γ' w := by
      rw [k.2.1, Diffeomorph.apply_symm_apply]
    refine ⟨⟨k.1, ?_⟩, ?_⟩
    · show e.lift (γ (f (e.lift.symm (γ' w)))) ∈ A'
      rw [k2]
      exact (hBγ' w hw.1).1
    · rw [k2]
      exact (hBγ' w hw.1).2.1
  let h : PartialHomeomorph ℂ ℂ :=
    { toFun := fun z => f' (e.lift (γ z))
      invFun := fun w => f (e.lift.symm (γ' w))
      source := S
      target := T
      map_source' := fun z hz => (hfwd z hz).1
      map_target' := fun w hw => (hbwd w hw).1
      left_inv' := fun z hz => (hfwd z hz).2
      right_inv' := fun w hw => (hbwd w hw).2
      open_source := hS
      open_target := hT
      continuousOn_toFun := hh.continuousOn
      continuousOn_invFun := hk.continuousOn }
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr
  have h0' : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r' := Metric.mem_ball_self hr'
  have hu : (F.obj b).val.curve.ν (γ 0) = x :=
    (F.realise b).injective (Subtype.ext ((hBγ 0 h0).2.2.trans hx))
  have hu' : γ' 0 = e.lift (γ 0) := by
    refine hν' ((Q.realise c).injective (Subtype.ext ?_))
    rw [(hBγ' 0 h0').2.2, hx', ← e.hom_ν, hu]
  have hS0 : (0 : ℂ) ∈ S := by
    refine ⟨h0, ?_⟩
    show e.lift (γ 0) ∈ A'
    rw [← hu']
    exact (hBγ' 0 h0').1
  refine ⟨h, hS0, ?_, inter_subset_left, inter_subset_left, hh.contDiffOn, hk.contDiffOn,
    fun z hz y hy => ?_⟩
  · show f' (e.lift (γ 0)) = 0
    rw [← hu']
    exact (hBγ' 0 h0').2.1
  · have hy' : y = (F.obj b).val.curve.ν (γ z) :=
      (F.realise b).injective (Subtype.ext (hy.trans (hBγ z hz.1).2.2.symm))
    rw [hy', e.hom_ν]
    exact (hAf' _ hz.2).2.2

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality

end

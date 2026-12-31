import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget
import ImplicitAtlas.Impl.Full.DM.StableComponents.Basic
import ImplicitAtlas.Impl.Full.DM.AutomorphismFlow.Flow
import ImplicitAtlas.Impl.Full.DM.Deformation.Differentials.Basic
import ImplicitAtlas.Impl.Full.DM.Deformation.RiemannRoch.Basic
import ImplicitAtlas.Impl.Full.DM.RiemannDegreeOne.Basic
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereGenus.Basic

/-!
# Stable range from Deligne–Mumford stability

Every stable marked nodal curve `A : MarkedCurve g m` (in the sense of
`DM.IsStable (markedRelation g m) A`, i.e., finite automorphism group) satisfies
`DM.stableRange g m` (`2 * g + m > 2`).
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.StableComponents
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch
open ImplicitAtlas.Full.DM.Impl.AutomorphismFlow
open ImplicitAtlas.Full.DM.Impl.RiemannDegreeOne
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereGenus

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Stab

private lemma exists_nowhereZero_holDiff_genusOne (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (hg : Module.finrank ℚ (VFC.HQ 1 M) / 2 = 1) :
    ∃ q : M → ℂ, q ∈ diffSpace M 1 0 ∧ ∀ x : M, q x ≠ 0 := by
  classical
  obtain ⟨_, hrank⟩ := holDiff_finrank M
  have hdimΩ : Module.finrank ℂ (diffSpace M 1 0) = 1 := by omega
  haveI : Nontrivial (diffSpace M 1 0) := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨⟨q, hq⟩, hqne⟩ := exists_ne (0 : diffSpace M 1 0)
  have hq0 : q ≠ 0 := fun h => hqne (Subtype.ext h)
  refine ⟨q, hq, fun p hqp => ?_⟩
  have hq_van : q ∈ diffSpace M 1 (fun x => -(Finsupp.single p (1 : ℤ) x)) := by
    intro x
    by_cases hxp : x = p
    · subst hxp
      obtain ⟨h, hh, hev⟩ := hq x
      have hx0 : h (chartAt ℂ x x) = 0 := by
        have hself := hev.self_of_nhds
        rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x), chartFactor_center x, hqp] at hself
        simpa using hself.symm
      obtain ⟨h₁, hh₁, hfac⟩ := analyticAt_factor hh hx0
      refine ⟨h₁, hh₁, ?_⟩
      filter_upwards [hev] with z hz
      simp only [Pi.zero_apply, neg_zero, zpow_zero, one_mul] at hz
      simp only [Finsupp.single_eq_same, neg_neg, zpow_one]
      exact hz.trans (hfac z)
    · obtain ⟨h, hh, hev⟩ := hq x
      refine ⟨h, hh, ?_⟩
      filter_upwards [hev] with z hz
      simp only [Pi.zero_apply, neg_zero, zpow_zero, one_mul] at hz
      simp only [Finsupp.single_eq_of_ne (Ne.symm hxp), neg_zero, zpow_zero, one_mul]
      exact hz
  obtain ⟨_, _, _, hRR⟩ := riemannRoch M (Finsupp.single p (1 : ℤ))
  have hdimΩp_pos :
      1 ≤ Module.finrank ℂ (diffSpace M 1 (fun x => -(Finsupp.single p (1 : ℤ) x))) := by
    haveI : Nontrivial (diffSpace M 1 (fun x => -(Finsupp.single p (1 : ℤ) x))) :=
      ⟨⟨⟨q, hq_van⟩, 0, fun h => hq0 (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  have hsum : (Finsupp.single p (1 : ℤ)).sum (fun _ m => m) = 1 :=
    Finsupp.sum_single_index rfl
  rw [hsum, hdimΩ] at hRR
  have hdimL : 2 ≤ Module.finrank ℂ (diffSpace M 0 (Finsupp.single p (1 : ℤ))) := by omega
  obtain ⟨hfin0, hdim0, _⟩ := riemannRoch_base M
  have hstep := diffSpace_step M 0 (0 : M → ℤ) (Finsupp.single p (1 : ℤ)) p
    (by simp) (fun x hx => by simp [Finsupp.single_eq_of_ne (Ne.symm hx)])
  have hjump : ∃ f ∈ diffSpace M 0 (Finsupp.single p (1 : ℤ)),
      ¬ ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
        ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p),
          f ((chartAt ℂ p).symm z) * chartFactor M p z ^ 0 =
            (z - chartAt ℂ p p) ^ (-(0 : M → ℤ) p) * h z := by
    by_contra hno
    have heq := (hstep.2 hfin0).2 hno
    omega
  obtain ⟨f, hf, hf_not_hol⟩ := hjump
  obtain ⟨h, hh, hfev⟩ := hf p
  have hz0_ne : h (chartAt ℂ p p) ≠ 0 := by
    intro hh0
    obtain ⟨h₁, hh₁, hfac⟩ := analyticAt_factor hh hh0
    apply hf_not_hol
    refine ⟨h₁, hh₁, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hfev, eventually_symm_ne p] with z hz ⟨_, hsub⟩
    simp only [Finsupp.single_eq_same, pow_zero, mul_one, zpow_neg_one] at hz
    simp only [Pi.zero_apply, neg_zero, zpow_zero, one_mul, pow_zero, mul_one]
    rw [hz, hfac z, inv_mul_cancel_left₀ hsub]
  let c : ℂ := (h (chartAt ℂ p p))⁻¹
  let f₁ : M → ℂ := fun x => c * f x
  have hf₁_hol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω f₁ {p}ᶜ := by
    intro x hx
    have hxp : x ≠ p := hx
    obtain ⟨g, hg, hgev⟩ := hf x
    have hgev' : ∀ᶠ z in 𝓝 (chartAt ℂ x x), f₁ ((chartAt ℂ x).symm z) = c * g z := by
      filter_upwards [hgev] with z hz
      simp only [Finsupp.single_eq_of_ne (Ne.symm hxp), neg_zero, zpow_zero, one_mul,
        pow_zero, mul_one] at hz
      exact congrArg (c * ·) hz
    have han : AnalyticAt ℂ (localRep f₁ x) (chartAt ℂ x x) := by
      have hloc : localRep f₁ x = fun z => f₁ ((chartAt ℂ x).symm z) := rfl
      rw [hloc]
      exact (analyticAt_const.mul hg).congr (hgev'.mono fun _ h => h.symm)
    have hcont : ContinuousAt f₁ x := by
      have h1 : ContinuousAt (fun y => f₁ ((chartAt ℂ x).symm (chartAt ℂ x y))) x :=
        ((analyticAt_const.mul hg).continuousAt.congr (hgev'.mono fun _ h => h.symm)).comp
          ((chartAt ℂ x).continuousAt (mem_chart_source ℂ x))
      refine h1.congr ?_
      filter_upwards [(chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with y hy
      rw [(chartAt ℂ x).left_inv hy]
    exact (contMDiffAt_of_rep hcont han).contMDiffWithinAt
  have hpole : ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ V ⊆ (chartAt ℂ p).source ∧
      ∃ H : M → ℂ, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω H V ∧ ∀ y ∈ V, y ≠ p →
        f₁ y = (chartAt ℂ p y - chartAt ℂ p p)⁻¹ + H y := by
    let g₁ : ℂ → ℂ := fun z => c * dslope h (chartAt ℂ p p) z
    obtain ⟨r, hr, hball⟩ := hh.exists_ball_analyticOnNhd
    have hg₁_diff : DifferentiableOn ℂ g₁ (Metric.ball (chartAt ℂ p p) r) :=
      (differentiableOn_const c).mul
        ((Complex.differentiableOn_dslope (Metric.ball_mem_nhds _ hr)).mpr hball.differentiableOn)
    obtain ⟨r', hr', hr'sub⟩ := Metric.eventually_nhds_iff_ball.mp
      (hfev.and ((chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p)))
    let ρ : ℝ := min r r'
    have hρ : 0 < ρ := lt_min hr hr'
    let V : Set M := (chartAt ℂ p).source ∩ chartAt ℂ p ⁻¹' Metric.ball (chartAt ℂ p p) ρ
    have hVo : IsOpen V := (chartAt ℂ p).isOpen_inter_preimage Metric.isOpen_ball
    have hpV : p ∈ V := ⟨mem_chart_source ℂ p, Metric.mem_ball_self hρ⟩
    refine ⟨V, hVo, hpV, Set.inter_subset_left, fun y => g₁ (chartAt ℂ p y), ?_, ?_⟩
    · intro y hy
      have hyb : chartAt ℂ p y ∈ Metric.ball (chartAt ℂ p p) r :=
        Metric.ball_subset_ball (min_le_left _ _) hy.2
      have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g₁ (chartAt ℂ p y) :=
        ((hg₁_diff.analyticAt (Metric.isOpen_ball.mem_nhds hyb)).contDiffAt (n := ω)).contMDiffAt
      have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ p) y :=
        (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (n := ω) (x := p)).contMDiffAt
          ((chartAt ℂ p).open_source.mem_nhds hy.1)
      exact (h1.comp y h2).contMDiffWithinAt
    · intro y hy hyp
      have hyb' : chartAt ℂ p y ∈ Metric.ball (chartAt ℂ p p) r' :=
        Metric.ball_subset_ball (min_le_right _ _) hy.2
      have hfy := (hr'sub (chartAt ℂ p y) hyb').1
      simp only [Finsupp.single_eq_same, pow_zero, mul_one, zpow_neg_one,
        (chartAt ℂ p).left_inv hy.1] at hfy
      have hsub : chartAt ℂ p y - chartAt ℂ p p ≠ 0 := sub_ne_zero.mpr fun heq =>
        hyp ((chartAt ℂ p).injOn hy.1 (mem_chart_source ℂ p) heq)
      have hsl := sub_smul_dslope h (chartAt ℂ p p) (chartAt ℂ p y)
      rw [smul_eq_mul] at hsl
      have hhval : h (chartAt ℂ p y) =
          h (chartAt ℂ p p) + (chartAt ℂ p y - chartAt ℂ p p) * dslope h (chartAt ℂ p p) (chartAt ℂ p y) := by
        linear_combination -hsl
      show c * f y = (chartAt ℂ p y - chartAt ℂ p p)⁻¹ + c * dslope h (chartAt ℂ p p) (chartAt ℂ p y)
      rw [hfy, hhval, mul_add, mul_add]
      have h1 : c * ((chartAt ℂ p y - chartAt ℂ p p)⁻¹ * h (chartAt ℂ p p)) =
          (chartAt ℂ p y - chartAt ℂ p p)⁻¹ := by
        dsimp only [c]
        field_simp [hz0_ne]
      have h2 : c * ((chartAt ℂ p y - chartAt ℂ p p)⁻¹ *
          ((chartAt ℂ p y - chartAt ℂ p p) * dslope h (chartAt ℂ p p) (chartAt ℂ p y))) =
          c * dslope h (chartAt ℂ p p) (chartAt ℂ p y) := by
        rw [inv_mul_cancel_left₀ hsub]
      rw [h1, h2]
  obtain ⟨e⟩ := sphereOfSimplePole M p f₁ hf₁_hol hpole
  have h0 := finrank_H1_of_homeoToRiemannSphere e.toHomeomorph
  omega

private lemma exists_flow_genusOne (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (hg : Module.finrank ℚ (VFC.HQ 1 M) / 2 = 1) :
    ∃ Φ : ℂ → M → M,
      Continuous (fun p : ℂ × M => Φ p.1 p.2) ∧
      (∀ t, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Φ t)) ∧
      (∀ x, Φ 0 x = x) ∧ (∀ a b x, Φ (a + b) x = Φ a (Φ b x)) ∧
      ∃ t x, Φ t x ≠ x := by
  classical
  obtain ⟨q, hq, hqne⟩ := exists_nowhereZero_holDiff_genusOne M hg
  obtain ⟨A⟩ := exists_holoAtlas M
  let ωj : A.J → ℂ → ℂ := fun j w =>
    q (A.ψ j w) * deriv (fun u => chartAt ℂ (A.ψ j w) (A.ψ j u)) w
  have hω_diff : ∀ j, ∀ w ∈ ball (0 : ℂ) 4,
      AnalyticAt ℂ (ωj j) w ∧ ωj j w ≠ 0 := by
    intro j w hw
    set x := A.ψ j w with hx
    obtain ⟨h, hh, hhev⟩ := hq x
    let φ : ℂ → ℂ := fun u => chartAt ℂ x (A.ψ j u)
    have hψ_at : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (A.ψ j) w :=
      (A.ψ_smooth j).contMDiffAt (isOpen_ball.mem_nhds hw)
    have hφ_at : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω φ w :=
      ((contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (n := ω) (x := x)).contMDiffAt
        ((chartAt ℂ x).open_source.mem_nhds (hx ▸ mem_chart_source ℂ x))).comp w hψ_at
    have hφ_an : AnalyticAt ℂ φ w := by
      have hcd : ContDiffAt ℂ ω φ w := contMDiffAt_iff_contDiffAt.mp hφ_at
      have h1 := (hcd.of_le (le_top : (1 : WithTop ℕ∞) ≤ ω)).eventually (by decide)
      exact Complex.analyticAt_iff_eventually_differentiableAt.2
        (h1.mono fun y hy => hy.differentiableAt le_rfl)
    have hφ_inv_at : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z => A.κ j ((chartAt ℂ x).symm z)) (φ w) := by
      have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ x).symm (φ w) :=
        (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω) (x := x)).contMDiffAt
          ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))
      have hsymm_eq : (chartAt ℂ x).symm (φ w) = x := (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
      have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (A.κ j) ((chartAt ℂ x).symm (φ w)) := by
        rw [hsymm_eq]
        exact (A.κ_smooth j).contMDiffAt ((A.openImage j _ isOpen_ball Subset.rfl).mem_nhds ⟨w, hw, rfl⟩)
      exact h2.comp (φ w) h1
    have hφ_inv_diff : DifferentiableAt ℂ (fun z => A.κ j ((chartAt ℂ x).symm z)) (φ w) :=
      (contMDiffAt_iff_contDiffAt.mp hφ_inv_at).differentiableAt le_top
    have hleft : (fun u => A.κ j ((chartAt ℂ x).symm (φ u))) =ᶠ[𝓝 w] id := by
      filter_upwards [isOpen_ball.mem_nhds hw,
        hψ_at.continuousAt.preimage_mem_nhds ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x))]
        with u hu1 hu2
      change A.κ j ((chartAt ℂ x).symm (chartAt ℂ x (A.ψ j u))) = u
      rw [(chartAt ℂ x).left_inv hu2, A.κψ j u hu1]
    have hderiv_mul : deriv (fun z => A.κ j ((chartAt ℂ x).symm z)) (φ w) * deriv φ w = 1 := by
      have hd := (hφ_inv_diff.hasDerivAt.comp w hφ_an.differentiableAt.hasDerivAt).congr_of_eventuallyEq
        hleft.symm
      exact hd.unique (hasDerivAt_id w)
    have hφ'_ne : deriv φ w ≠ 0 := right_ne_zero_of_mul (hderiv_mul.trans_ne one_ne_zero)
    have heq : ωj j =ᶠ[𝓝 w] fun u => h (φ u) * deriv φ u := by
      have hcontφ : ContinuousAt φ w := hφ_an.continuousAt
      have hsrc : ∀ᶠ u in 𝓝 w, A.ψ j u ∈ (chartAt ℂ x).source :=
        hψ_at.continuousAt.preimage_mem_nhds ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x))
      filter_upwards [hcontφ.eventually hhev, hsrc, isOpen_ball.mem_nhds hw,
        hφ_an.eventually_analyticAt] with u hu1 hu2 hu3 hu4
      have hleft_u : (chartAt ℂ x).symm (φ u) = A.ψ j u := (chartAt ℂ x).left_inv hu2
      have hcf_mul : chartFactor M x (φ u) * deriv φ u =
          deriv (fun v => chartAt ℂ (A.ψ j u) (A.ψ j v)) u := by
        unfold chartFactor
        rw [hleft_u]
        have hcomp : (fun v => chartAt ℂ (A.ψ j u) ((chartAt ℂ x).symm (φ v))) =ᶠ[𝓝 u]
            fun v => chartAt ℂ (A.ψ j u) (A.ψ j v) := by
          filter_upwards [((A.ψ_smooth j).contMDiffAt (isOpen_ball.mem_nhds hu3)).continuousAt.preimage_mem_nhds
            ((chartAt ℂ x).open_source.mem_nhds hu2)] with v hv
          rw [(chartAt ℂ x).left_inv hv]
        have hd1 : DifferentiableAt ℂ (fun z => chartAt ℂ (A.ψ j u) ((chartAt ℂ x).symm z)) (φ u) := by
          have hm1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ x).symm (φ u) :=
            (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω) (x := x)).contMDiffAt
              ((chartAt ℂ x).open_target.mem_nhds ((chartAt ℂ x).map_source hu2))
          have hm2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ (A.ψ j u)) ((chartAt ℂ x).symm (φ u)) := by
            rw [hleft_u]
            exact (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (n := ω) (x := A.ψ j u)).contMDiffAt
              ((chartAt ℂ (A.ψ j u)).open_source.mem_nhds (mem_chart_source ℂ (A.ψ j u)))
          exact (contMDiffAt_iff_contDiffAt.mp (hm2.comp (φ u) hm1)).differentiableAt le_top
        rw [← hcomp.deriv_eq]
        exact (hd1.hasDerivAt.comp u hu4.differentiableAt.hasDerivAt).deriv.symm
      simp only [Pi.zero_apply, neg_zero, zpow_zero, one_mul, pow_one, hleft_u] at hu1
      change q (A.ψ j u) * deriv (fun v => chartAt ℂ (A.ψ j u) (A.ψ j v)) u = h (φ u) * deriv φ u
      rw [← hcf_mul, ← mul_assoc, hu1]
    have hh' : AnalyticAt ℂ h (φ w) := hh
    obtain ⟨rφ, hrφ, hφ_ball⟩ := hφ_an.exists_ball_analyticOnNhd
    have hφ'_an : AnalyticAt ℂ (deriv φ) w :=
      (((hφ_ball.differentiableOn.contDiffOn (n := 2) isOpen_ball).deriv_of_isOpen (m := 1)
        isOpen_ball (by norm_num)).differentiableOn le_rfl).analyticAt
        (isOpen_ball.mem_nhds (mem_ball_self hrφ))
    refine ⟨((hh'.comp hφ_an).mul hφ'_an).congr (heq.mono fun _ e => e.symm), ?_⟩
    exact mul_ne_zero (hqne x) hφ'_ne
  let V : A.J → ℂ → ℂ := fun j w => (ωj j w)⁻¹
  have hV_diff : ∀ j, DifferentiableOn ℂ (V j) (ball (0 : ℂ) (7 / 4)) := fun j w hw =>
    have hw4 : w ∈ ball (0 : ℂ) 4 := ball_subset_ball (by norm_num) hw
    ((hω_diff j w hw4).1.differentiableAt.inv (hω_diff j w hw4).2).differentiableWithinAt
  have hV_cont : ∀ j, ContinuousOn (V j) (closedBall (0 : ℂ) (7 / 4)) := fun j w hw =>
    have hw4 : w ∈ ball (0 : ℂ) 4 := closedBall_subset_ball (by norm_num) hw
    ((hω_diff j w hw4).1.continuousAt.inv₀ (hω_diff j w hw4).2).continuousWithinAt
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  obtain ⟨j₀, w₀, hw₀, _⟩ := A.cover x₀
  haveI : Nonempty A.J := ⟨j₀⟩
  have hC_ex : ∃ C : ℝ, ∀ j, ∀ w ∈ ball (0 : ℂ) (7 / 4), ‖V j w‖ ≤ C := by
    have hbdd : ∀ j : A.J, ∃ Cj : ℝ, ∀ w ∈ closedBall (0 : ℂ) (7 / 4), ‖V j w‖ ≤ Cj := fun j => by
      obtain ⟨Cj, hCj⟩ := (isCompact_closedBall (0 : ℂ) (7 / 4)).exists_bound_of_continuousOn (hV_cont j)
      exact ⟨Cj, hCj⟩
    choose Cj hCj using hbdd
    refine ⟨Finset.univ.sup' Finset.univ_nonempty Cj, fun j w hw => ?_⟩
    exact (hCj j w (ball_subset_closedBall hw)).trans (Finset.le_sup' Cj (Finset.mem_univ j))
  obtain ⟨C, hC⟩ := hC_ex
  have hne : ∃ j, ∃ w ∈ closedBall (0 : ℂ) 1, V j w ≠ 0 :=
    ⟨j₀, w₀, ball_subset_closedBall hw₀, inv_ne_zero (hω_diff j₀ w₀ (ball_subset_ball (by norm_num) hw₀)).2⟩
  have hcompat : ∀ i j (z w : ℂ), z ∈ ball (0 : ℂ) (7 / 4) → w ∈ ball (0 : ℂ) (7 / 4) →
      A.ψ i z = A.ψ j w → V j w = deriv (fun u => A.κ j (A.ψ i u)) z * V i z := by
    intro i j z w hz hw hψeq
    have hz4 : z ∈ ball (0 : ℂ) 4 := ball_subset_ball (by norm_num) hz
    have hw4 : w ∈ ball (0 : ℂ) 4 := ball_subset_ball (by norm_num) hw
    set x := A.ψ i z
    have hT_diff : DifferentiableAt ℂ (fun u => A.κ j (A.ψ i u)) z :=
      A.holo id contMDiff_id i j z hz4 ⟨w, hw4, hψeq.symm⟩
    have hφj_diff : DifferentiableAt ℂ (fun v => chartAt ℂ x (A.ψ j v)) w := by
      have hm1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (A.ψ j) w :=
        (A.ψ_smooth j).contMDiffAt (isOpen_ball.mem_nhds hw4)
      have hm2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ x) (A.ψ j w) := by
        rw [← hψeq]
        exact (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (n := ω) (x := x)).contMDiffAt
          ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x))
      exact (contMDiffAt_iff_contDiffAt.mp (hm2.comp w hm1)).differentiableAt le_top
    have hTw : A.κ j (A.ψ i z) = w := by change A.κ j x = w; rw [hψeq, A.κψ j w hw4]
    have hcomp : (fun u => chartAt ℂ x (A.ψ j (A.κ j (A.ψ i u)))) =ᶠ[𝓝 z]
        fun u => chartAt ℂ x (A.ψ i u) := by
      have hopen : IsOpen (A.ψ j '' ball (0 : ℂ) 4) := A.openImage j _ isOpen_ball Subset.rfl
      have hψi_cont : ContinuousAt (A.ψ i) z := (A.ψ_smooth i).continuousOn.continuousAt (isOpen_ball.mem_nhds hz4)
      filter_upwards [hψi_cont.preimage_mem_nhds (hopen.mem_nhds ⟨w, hw4, hψeq.symm⟩)] with u hu
      rw [(A.toDiscAtlas.eq_ψ_κ hu).2]
    have hchain : deriv (fun u => chartAt ℂ x (A.ψ i u)) z =
        deriv (fun v => chartAt ℂ x (A.ψ j v)) w * deriv (fun u => A.κ j (A.ψ i u)) z := by
      rw [← hcomp.deriv_eq]
      have h1 := hφj_diff.hasDerivAt
      rw [← hTw] at h1
      simpa only [hTw] using (h1.comp z hT_diff.hasDerivAt).deriv
    have hωi : ωj i z = ωj j w * deriv (fun u => A.κ j (A.ψ i u)) z := by
      dsimp only [ωj]
      rw [← hψeq, hchain, mul_assoc]
    have hωi_ne : ωj i z ≠ 0 := (hω_diff i z hz4).2
    have hωj_ne : ωj j w ≠ 0 := (hω_diff j w hw4).2
    have hT_ne : deriv (fun u => A.κ j (A.ψ i u)) z ≠ 0 := right_ne_zero_of_mul (hωi ▸ hωi_ne)
    show (ωj j w)⁻¹ = deriv (fun u => A.κ j (A.ψ i u)) z * (ωj i z)⁻¹
    rw [hωi]
    field_simp [hωj_ne, hT_ne]
  let F : AtlasField A.toDiscAtlas (∅ : Finset M) :=
    { V := V, C := C, diff := hV_diff, bound := hC, ne := hne,
      fixed := fun _ _ _ h => absurd h (Finset.not_mem_empty _),
      compat := hcompat }
  obtain ⟨Φ, hΦcont, hΦsm, _, hΦ0, hΦadd, _, t, x, htx⟩ := flow_of_field A F
  exact ⟨Φ, hΦcont, hΦsm, hΦ0, hΦadd, t, x, htx⟩

private lemma ncard_biUnion_finset {α β : Type*} [DecidableEq β] (t : Finset β) (f : β → Set α)
    (hdisj : Set.PairwiseDisjoint (t : Set β) f) (hfin : ∀ b ∈ t, (f b).Finite) :
    (⋃ b ∈ t, f b).ncard = ∑ b ∈ t, (f b).ncard := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hs_fin : (⋃ b ∈ s, f b).Finite :=
      s.finite_toSet.biUnion fun b hb => hfin b (Finset.mem_insert_of_mem hb)
    have hdisj_a : Disjoint (f a) (⋃ b ∈ s, f b) := by
      rw [Set.disjoint_iUnion₂_right]
      intro b hb
      exact hdisj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb))
    rw [Set.ncard_union_eq hdisj_a (hfin a (Finset.mem_insert_self a s)) hs_fin]
    congr 1
    exact ih (hdisj.subset (by intro x hx; exact Finset.mem_insert_of_mem hx))
      (fun b hb => hfin b (Finset.mem_insert_of_mem hb))

/-- Every stable marked nodal curve lies in the stable range `2g + m > 2`. -/
theorem stableRange_of_isStable {g m : ℕ} (A : MarkedCurve g m)
    (hst : IsStable (markedRelation g m) A) :
    stableRange g m := by
  classical
  have hno := noUnstableRational_of_isStable g m A hst
  haveI : LocallyConnectedSpace A.curve.N := locallyConnected A
  haveI : Finite (ConnectedComponents A.curve.N) := finite_connectedComponents A.curve.N
  letI : Fintype (ConnectedComponents A.curve.N) := Fintype.ofFinite _
  have hbr_fin : A.curve.branchPoints.Finite := A.curve.branchPoints_finite
  have hmk_fin : (A.curve.ν ⁻¹' Set.range A.mark).Finite :=
    ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget.Dense.markPreimage_finite A
  have hdisj : Disjoint A.curve.branchPoints (A.curve.ν ⁻¹' Set.range A.mark) := by
    rw [Set.disjoint_left]
    rintro a ⟨b, hne, hab⟩ ⟨i, hi⟩
    exact A.legal.2 i ⟨a, b, hne, hi.symm, hab.symm.trans hi.symm⟩
  have hbr_card : A.curve.branchPoints.ncard = 2 * A.curve.numNodes := by
    have hpre : A.curve.branchPoints = A.curve.ν ⁻¹' A.curve.nodes := by
      ext a
      constructor
      · rintro ⟨b, hne, hab⟩; exact ⟨a, b, hne, rfl, hab.symm⟩
      · rintro ⟨x, y, hxy, hx, hy⟩
        by_cases hax : a = x
        · exact ⟨y, hax ▸ hxy, hy.symm⟩
        · exact ⟨x, hax, hx.symm⟩
    rw [hpre]
    have hsum := ncard_biUnion_finset (t := A.curve.nodes_finite.toFinset)
      (f := fun c => A.curve.ν ⁻¹' {c})
      (fun c _ d _ hcd => Set.disjoint_left.2 fun a ha hb => hcd (ha.symm.trans hb))
      (fun c _ => A.curve.fibre_finite c)
    have hun : (⋃ c ∈ A.curve.nodes_finite.toFinset, A.curve.ν ⁻¹' {c}) = A.curve.ν ⁻¹' A.curve.nodes := by
      ext a
      simp only [Set.mem_iUnion, Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, h, heq⟩ => heq ▸ h, fun h => ⟨A.curve.ν a, h, rfl⟩⟩
    rw [hun] at hsum
    rw [hsum]
    have h2 : ∀ c ∈ A.curve.nodes_finite.toFinset, (A.curve.ν ⁻¹' {c}).ncard = 2 := fun c hc =>
      A.curve.fibre_ncard_of_mem_nodes (A.curve.nodes_finite.mem_toFinset.mp hc)
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
    unfold NodalCurve.numNodes
    rw [Set.ncard_eq_toFinset_card A.curve.nodes A.curve.nodes_finite]
  have hmk_card : (A.curve.ν ⁻¹' Set.range A.mark).ncard = m := by
    have hsum := ncard_biUnion_finset (t := (Finset.univ : Finset (Fin m)))
      (f := fun i => A.curve.ν ⁻¹' {A.mark i})
      (fun i _ j _ hij => Set.disjoint_left.2 fun a ha hb =>
        hij (A.legal.1 (ha.symm.trans hb)))
      (fun i _ => A.curve.fibre_finite (A.mark i))
    have hun : (⋃ i ∈ (Finset.univ : Finset (Fin m)), A.curve.ν ⁻¹' {A.mark i}) =
        A.curve.ν ⁻¹' Set.range A.mark := by
      ext a; simp [eq_comm]
    rw [hun] at hsum
    rw [hsum]
    have h1 : ∀ i ∈ (Finset.univ : Finset (Fin m)), (A.curve.ν ⁻¹' {A.mark i}).ncard = 1 :=
      fun i _ => A.mark_fibre_ncard i
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have hsp_sum : ∑ K : ConnectedComponents A.curve.N, (specialOn A K).ncard =
      2 * A.curve.numNodes + m := by
    have hsum := ncard_biUnion_finset (t := (Finset.univ : Finset (ConnectedComponents A.curve.N)))
      (f := fun K => specialOn A K)
      (fun K _ L _ hKL => Set.disjoint_left.2 fun a ha hb => hKL (ha.1.symm.trans hb.1))
      (fun K _ => (hbr_fin.union hmk_fin).subset fun a ha => ha.2)
    have hun : (⋃ K ∈ (Finset.univ : Finset (ConnectedComponents A.curve.N)), specialOn A K) =
        A.curve.branchPoints ∪ (A.curve.ν ⁻¹' Set.range A.mark) := by
      ext a
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, specialOn, Set.mem_setOf_eq,
        Set.mem_union, Set.mem_preimage]
      exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨ConnectedComponents.mk a, rfl, h⟩⟩
    rw [hun] at hsum
    rw [← hsum, Set.ncard_union_eq hdisj hbr_fin hmk_fin, hbr_card, hmk_card]
  have hgen := A.genus_eq
  unfold NodalCurve.arithmeticGenus NodalCurve.numComponents at hgen
  rw [finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card] at hgen
  have hge2 : ∀ K : ConnectedComponents A.curve.N,
      2 ≤ 2 * A.curve.componentGenus K + (specialOn A K).ncard := by
    intro K
    by_cases hgK : A.curve.componentGenus K = 0
    · have hfin : (specialOn A K).Finite := (hbr_fin.union hmk_fin).subset fun a ha => ha.2
      have h3 : ¬ (specialOn A K).ncard ≤ 2 := fun hle => hno K ⟨hgK, hfin, hle⟩
      omega
    · omega
  by_contra hnsr
  unfold stableRange at hnsr
  have hle2g : 2 * g + m ≤ 2 := by omega
  have hsum_eq : ∑ K : ConnectedComponents A.curve.N,
      (2 * A.curve.componentGenus K + (specialOn A K).ncard) =
      2 * Fintype.card (ConnectedComponents A.curve.N) + (2 * g + m) - 2 := by
    have h1 : (∑ K : ConnectedComponents A.curve.N, (A.curve.componentGenus K : ℤ)) =
        ((∑ K : ConnectedComponents A.curve.N, A.curve.componentGenus K : ℕ) : ℤ) := by
      push_cast; rfl
    rw [h1] at hgen
    have h2 : ∑ K : ConnectedComponents A.curve.N,
        (2 * A.curve.componentGenus K + (specialOn A K).ncard) =
        2 * (∑ K, A.curve.componentGenus K) + (2 * A.curve.numNodes + m) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsp_sum]
    omega
  have hsum_le : ∑ K : ConnectedComponents A.curve.N,
      (2 * A.curve.componentGenus K + (specialOn A K).ncard) ≤
      ∑ _K : ConnectedComponents A.curve.N, 2 := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    omega
  have hall_eq : ∀ K : ConnectedComponents A.curve.N,
      2 * A.curve.componentGenus K + (specialOn A K).ncard = 2 := by
    have := Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
      (f := fun _ : ConnectedComponents A.curve.N => 2)
      (g := fun K => 2 * A.curve.componentGenus K + (specialOn A K).ncard)
      (fun K _ => hge2 K)
    have hge_sum : ∑ _K : ConnectedComponents A.curve.N, 2 ≤
        ∑ K : ConnectedComponents A.curve.N, (2 * A.curve.componentGenus K + (specialOn A K).ncard) :=
      Finset.sum_le_sum fun K _ => hge2 K
    have heq := le_antisymm hge_sum hsum_le
    intro K
    exact (this.mp heq K (Finset.mem_univ K)).symm
  have hall_g1 : ∀ K : ConnectedComponents A.curve.N,
      A.curve.componentGenus K = 1 ∧ (specialOn A K).ncard = 0 := by
    intro K
    have hK := hall_eq K
    have hfin : (specialOn A K).Finite := (hbr_fin.union hmk_fin).subset fun a ha => ha.2
    by_cases hgK : A.curve.componentGenus K = 0
    · exact absurd ⟨hgK, hfin, by omega⟩ (hno K)
    · omega
  have hsp0 : 2 * A.curve.numNodes + m = 0 := by
    rw [← hsp_sum]
    exact Finset.sum_eq_zero fun K _ => (hall_g1 K).2
  have hnodes0 : A.curve.numNodes = 0 := by omega
  have hm0 : m = 0 := by omega
  have hν_inj : Function.Injective A.curve.ν := by
    intro a b hab
    by_contra hne
    have hmem : A.curve.ν a ∈ A.curve.nodes := ⟨a, b, hne, rfl, hab.symm⟩
    have hpos : 0 < A.curve.numNodes := (Set.ncard_pos A.curve.nodes_finite).mpr ⟨_, hmem⟩
    omega
  let hν_homeo : A.curve.N ≃ₜ A.curve.C :=
    (Equiv.ofBijective A.curve.ν ⟨hν_inj, A.curve.ν_surjective⟩).toHomeomorphOfIsInducing
      (by
        rw [Topology.isInducing_iff]
        have hq := A.curve.isQuotientMap
        refine le_antisymm ?_ ?_
        · exact hq.continuous.le_induced
        · intro U hU
          exact ⟨A.curve.ν '' U,
            (A.curve.isClosedMap_ν _ hU.isClosed_compl).isOpen_compl |> fun ho => by
              have : (A.curve.ν '' Uᶜ)ᶜ = A.curve.ν '' U := by
                ext c
                obtain ⟨x, rfl⟩ := A.curve.ν_surjective c
                simp [hν_inj.eq_iff]
              rwa [this] at ho,
            Set.preimage_image_eq U hν_inj⟩)
  haveI : ConnectedSpace A.curve.C := A.curve.connected
  haveI : ConnectedSpace A.curve.N :=
    hν_homeo.symm.surjective.connectedSpace hν_homeo.symm.continuous
  obtain ⟨x0⟩ := (inferInstance : Nonempty A.curve.N)
  have hK0 : A.curve.componentGenus (ConnectedComponents.mk x0) = 1 :=
    (hall_g1 (ConnectedComponents.mk x0)).1
  have hsub_univ : (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x0} : Set A.curve.N) = Set.univ := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact ConnectedComponents.coe_eq_coe'.mpr
      (isPreconnected_univ.subset_connectedComponent (Set.mem_univ x0) (Set.mem_univ y))
  have hN_g1 : Module.finrank ℚ (VFC.HQ 1 A.curve.N) / 2 = 1 := by
    unfold NodalCurve.componentGenus at hK0
    let eU : ↥(ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x0} : Set A.curve.N) ≃ₜ A.curve.N :=
      (Homeomorph.setCongr hsub_univ).trans (Homeomorph.Set.univ A.curve.N)
    have hfr := ((VFC.rationalH 1).mapIso
      (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of A.curve.N) eU)).toLinearEquiv.finrank_eq
    change Module.finrank ℚ (VFC.HQ 1 _) = Module.finrank ℚ (VFC.HQ 1 A.curve.N) at hfr
    rw [hfr] at hK0
    exact hK0
  obtain ⟨Φ, hΦcont, hΦsm, hΦ0, hΦadd, t, x, htx⟩ := exists_flow_genusOne A.curve.N hN_g1
  let σ : ℂ → automorphismGroup (markedRelation g m) A := fun s =>
    let φ : A.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ A.curve.N :=
      { toFun := Φ s
        invFun := Φ (-s)
        left_inv := fun y => by rw [← hΦadd, neg_add_cancel, hΦ0]
        right_inv := fun y => by rw [← hΦadd, add_neg_cancel, hΦ0]
        contMDiff_toFun := hΦsm s
        contMDiff_invFun := hΦsm (-s) }
    let ψ : MarkedCurve.Iso A A :=
      { lift := φ
        hom := hν_homeo.symm.toEquiv.trans (φ.toEquiv.trans hν_homeo.toEquiv)
        hom_ν := fun z => by
          show A.curve.ν (φ (hν_homeo.symm (A.curve.ν z))) = A.curve.ν (φ z)
          have : hν_homeo.symm (A.curve.ν z) = z := hν_homeo.symm_apply_apply z
          rw [this]
        hom_mark := fun i => Fin.elim0 (hm0 ▸ i) }
    ⟨ψ.hom, Set.mem_range.2 ⟨ψ, rfl⟩, ψ.hom_mark⟩
  have hσ_eval : ∀ s : ℂ, hν_homeo.symm ((σ s).val (A.curve.ν x)) = Φ s x := fun s => by
    have hx' : hν_homeo.symm (A.curve.ν x) = x := hν_homeo.symm_apply_apply x
    have h1 : (σ s).val (A.curve.ν x) = A.curve.ν (Φ s x) := by
      show A.curve.ν (Φ s (hν_homeo.symm (A.curve.ν x))) = A.curve.ν (Φ s x)
      rw [hx']
    rw [h1]
    exact hν_homeo.symm_apply_apply (Φ s x)
  let R : Set A.curve.N := Set.range (fun s : ℂ => Φ s x)
  have hR_fin : R.Finite := by
    haveI : Finite (automorphismGroup (markedRelation g m) A) := hst
    refine (Set.finite_range fun τ : automorphismGroup (markedRelation g m) A =>
      hν_homeo.symm (τ.val (A.curve.ν x))).subset ?_
    rintro y ⟨s, rfl⟩
    exact ⟨σ s, hσ_eval s⟩
  have hR_conn : IsConnected R :=
    isConnected_range (hΦcont.comp (continuous_id.prod_mk continuous_const))
  have hxR : x ∈ R := ⟨0, hΦ0 x⟩
  have hR_sub : R ⊆ ({x} : Set A.curve.N) ∪ (R \ {x}) := fun y hy => by
    by_cases h : y = x
    · exact Or.inl h
    · exact Or.inr ⟨hy, h⟩
  have hdisj_R : R ∩ ({x} ∩ (R \ {x})) = ∅ := by
    ext y; simp
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hR_conn.isPreconnected
      ({x} : Set A.curve.N) (R \ {x}) isClosed_singleton (hR_fin.diff.isClosed)
      hR_sub hdisj_R with hsub | hsub
  · exact htx (Set.mem_singleton_iff.mp (hsub ⟨t, rfl⟩))
  · exact (hsub hxR).2 rfl

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Stab

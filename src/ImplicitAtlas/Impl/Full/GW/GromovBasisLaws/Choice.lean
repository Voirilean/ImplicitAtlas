import ImplicitAtlas.Specs.Full.GW.GromovWitten
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceForget
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceAddMark
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.ChoiceConstant
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Reduction
import ImplicitAtlas.Impl.Full.DM.StableComponents.Basic
import ImplicitAtlas.Impl.Full.DM.AutomorphismFlow.Flow
import ImplicitAtlas.Impl.Full.DM.Deformation.Differentials.Basic
import ImplicitAtlas.Impl.Full.DM.Deformation.RiemannRoch.Basic
import ImplicitAtlas.Impl.Full.DM.RiemannDegreeOne.Basic
import ImplicitAtlas.Impl.Full.DM.UniversalProjection.Surjectivity.SphereGenus.Basic

/-!
# Gromov basis, part 2: independence of representative and auxiliary markings (`XT3_GWGB_CHOICE`)

Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
pseudo-holomorphic curves* (arXiv:1309.2370v6), Definition 9.1.3, p. 95:
different representatives of the same stable map class and different choices of rigidifying
auxiliary markings yield mutually cofinal Gromov neighborhood bases (`ChoiceIndependent`).
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.DM.Impl.UniversalProjection
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SmoothPoint
open ImplicitAtlas.Full.DM.Impl.StableComponents
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction

namespace ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Choice

/-! ### Section 1: Every rigidified curve lies in the stable range -/

section StableRange

open ImplicitAtlas.Full.DM.Impl.Deformation
open ImplicitAtlas.Full.DM.Impl.Deformation.RiemannRoch
open ImplicitAtlas.Full.DM.Impl.AutomorphismFlow
open ImplicitAtlas.Full.DM.Impl.RiemannDegreeOne
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereGenus

/-- A compact connected Riemann surface of genus 1 (`finrank ℚ H₁ / 2 = 1`) carries a
nowhere-vanishing holomorphic 1-form. -/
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
  -- If `q p = 0`, then `q ∈ diffSpace M 1 (-Finsupp.single p 1)`.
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
  -- Riemann–Roch for `D = [p]` gives `dim L(p) ≥ 2`.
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
  -- Extract the simple pole of `f` at `p`.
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
  -- Normalize the residue to `1` and apply `sphereOfSimplePole`.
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

/-- A compact connected Riemann surface of genus 1 has a nontrivial holomorphic automorphism. -/
private lemma exists_nontrivial_aut_genusOne (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ, ℂ) ω M]
    (hg : Module.finrank ℚ (VFC.HQ 1 M) / 2 = 1) :
    ∃ φ : M ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ M, ∃ x : M, φ x ≠ x := by
  classical
  obtain ⟨q, hq, hqne⟩ := exists_nowhereZero_holDiff_genusOne M hg
  obtain ⟨A⟩ := exists_holoAtlas M
  -- Pull back the holomorphic 1-form `q` to each disc `A.ψ j` of radius `4`.
  let ωj : A.J → ℂ → ℂ := fun j w =>
    q (A.ψ j w) * deriv (fun u => chartAt ℂ (A.ψ j w) (A.ψ j u)) w
  have hω_diff : ∀ j, ∀ w ∈ ball (0:ℂ) 4,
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
      have h1 := hd.unique (hasDerivAt_id w)
      exact h1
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
  -- Reciprocal `V j w = (ωj j w)⁻¹` is a nowhere-vanishing holomorphic vector field.
  let V : A.J → ℂ → ℂ := fun j w => (ωj j w)⁻¹
  have hV_diff : ∀ j, DifferentiableOn ℂ (V j) (ball (0:ℂ) (7/4)) := fun j w hw =>
    have hw4 : w ∈ ball (0:ℂ) 4 := ball_subset_ball (by norm_num) hw
    ((hω_diff j w hw4).1.differentiableAt.inv (hω_diff j w hw4).2).differentiableWithinAt
  have hV_cont : ∀ j, ContinuousOn (V j) (closedBall (0:ℂ) (7/4)) := fun j w hw =>
    have hw4 : w ∈ ball (0:ℂ) 4 := closedBall_subset_ball (by norm_num) hw
    ((hω_diff j w hw4).1.continuousAt.inv₀ (hω_diff j w hw4).2).continuousWithinAt
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  obtain ⟨j₀, w₀, hw₀, _⟩ := A.cover x₀
  haveI : Nonempty A.J := ⟨j₀⟩
  have hC_ex : ∃ C : ℝ, ∀ j, ∀ w ∈ ball (0:ℂ) (7/4), ‖V j w‖ ≤ C := by
    have hbdd : ∀ j : A.J, ∃ Cj : ℝ, ∀ w ∈ closedBall (0:ℂ) (7/4), ‖V j w‖ ≤ Cj := fun j => by
      obtain ⟨Cj, hCj⟩ := (isCompact_closedBall (0:ℂ) (7/4)).exists_bound_of_continuousOn (hV_cont j)
      exact ⟨Cj, hCj⟩
    choose Cj hCj using hbdd
    refine ⟨Finset.univ.sup' Finset.univ_nonempty Cj, fun j w hw => ?_⟩
    exact (hCj j w (ball_subset_closedBall hw)).trans (Finset.le_sup' Cj (Finset.mem_univ j))
  obtain ⟨C, hC⟩ := hC_ex
  have hne : ∃ j, ∃ w ∈ closedBall (0:ℂ) 1, V j w ≠ 0 :=
    ⟨j₀, w₀, ball_subset_closedBall hw₀, inv_ne_zero (hω_diff j₀ w₀ (ball_subset_ball (by norm_num) hw₀)).2⟩
  have hcompat : ∀ i j (z w : ℂ), z ∈ ball (0:ℂ) (7/4) → w ∈ ball (0:ℂ) (7/4) →
      A.ψ i z = A.ψ j w → V j w = deriv (fun u => A.κ j (A.ψ i u)) z * V i z := by
    intro i j z w hz hw hψeq
    have hz4 : z ∈ ball (0:ℂ) 4 := ball_subset_ball (by norm_num) hz
    have hw4 : w ∈ ball (0:ℂ) 4 := ball_subset_ball (by norm_num) hw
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
      have hopen : IsOpen (A.ψ j '' ball (0:ℂ) 4) := A.openImage j _ isOpen_ball Subset.rfl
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
  obtain ⟨Φ, _, hΦsm, _, hΦ0, hΦadd, _, t, x, htx⟩ := flow_of_field A F
  refine ⟨{ toFun := Φ t
            invFun := Φ (-t)
            left_inv := fun y => by rw [← hΦadd, neg_add_cancel, hΦ0]
            right_inv := fun y => by rw [← hΦadd, add_neg_cancel, hΦ0]
            contMDiff_toFun := hΦsm t
            contMDiff_invFun := hΦsm (-t) }, x, htx⟩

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

/-- A marked nodal curve with trivial automorphism group lies in the stable range `2g + m > 2`. -/
private theorem stableRange_of_rigid {g m : ℕ} (A : MarkedCurve g m)
    (hr : Subsingleton (automorphismGroup (markedRelation g m) A)) :
    stableRange g m := by
  classical
  have hst : IsStable (markedRelation g m) A := @Finite.of_subsingleton _ hr
  have hno := noUnstableRational_of_isStable g m A hst
  haveI : LocallyConnectedSpace A.curve.N := locallyConnected A
  haveI : Finite (ConnectedComponents A.curve.N) := finite_connectedComponents A.curve.N
  letI : Fintype (ConnectedComponents A.curve.N) := Fintype.ofFinite _
  -- Count `∑ K, (specialOn A K).ncard = 2 * numNodes + m`.
  have hbr_fin : A.curve.branchPoints.Finite := A.curve.branchPoints_finite
  have hmk_fin : (A.curve.ν ⁻¹' Set.range A.mark).Finite :=
    ChoiceForget.Dense.markPreimage_finite A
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
  -- Arithmetic genus identity: `∑ (2 * g_K + s_K) = 2 * V + (2 * g + m - 2)`.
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
  -- Every component must satisfy `2 * g_K + s_K = 2`, so `g_K = 1` and `s_K = 0`.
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
  -- Hence `numNodes = 0`, `m = 0`, `ν` is a homeomorphism, `N` is connected of genus 1.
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
  obtain ⟨φ, x, hφx⟩ := exists_nontrivial_aut_genusOne A.curve.N hN_g1
  -- Descend `φ` to a nontrivial automorphism of `A` (`m = 0` so no marks to preserve).
  let ψ : MarkedCurve.Iso A A :=
    { lift := φ
      hom := hν_homeo.symm.toEquiv.trans (φ.toEquiv.trans hν_homeo.toEquiv)
      hom_ν := fun z => by
        show A.curve.ν (φ (hν_homeo.symm (A.curve.ν z))) = A.curve.ν (φ z)
        have : hν_homeo.symm (A.curve.ν z) = z := hν_homeo.symm_apply_apply z
        rw [this]
      hom_mark := fun i => Fin.elim0 (hm0 ▸ i) }
  let σ : automorphismGroup (markedRelation g m) A :=
    ⟨ψ.hom, Set.mem_range.2 ⟨ψ, rfl⟩, ψ.hom_mark⟩
  have hσ1 : σ = 1 := hr.elim σ 1
  have hfx := congrArg (fun f : automorphismGroup (markedRelation g m) A => f.val (A.curve.ν x)) hσ1
  change A.curve.ν (φ (hν_homeo.symm (A.curve.ν x))) = A.curve.ν x at hfx
  have hx' : hν_homeo.symm (A.curve.ν x) = x := hν_homeo.symm_apply_apply x
  rw [hx'] at hfx
  exact hφx (hν_inj hfx)

end StableRange

/-! ### Section 2: Existence of one-step stabilizations -/

section StabilizationExistence

/-- Transport `ContractsOne` along an isomorphism of the source curve. -/
private lemma contractsOne_comp_iso {g n : ℕ} {A A' B : MarkedCurve g n}
    (e : MarkedCurve.Iso A' A) {p : A.curve.C → B.curve.C} (hp : ContractsOne A B p) :
    ContractsOne A' B (p ∘ e.hom) := by
  obtain ⟨hquot, hmarks, K, hK, hfib, f, j, hf, hj, hfj, hjf⟩ := hp
  let K' : ConnectedComponents A'.curve.N :=
    Quotient.liftOn K (fun y => ConnectedComponents.mk (e.lift.symm y))
      (fun y₁ y₂ h => ConnectedComponents.coe_eq_coe'.mpr
        (e.lift.symm.continuous.mapsTo_connectedComponent y₂ (h ▸ mem_connectedComponent)))
  have hE' : ∀ x : A'.curve.N, ConnectedComponents.mk x = K' ↔
      ConnectedComponents.mk (e.lift x) = K := by
    intro x
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe K
    change ConnectedComponents.mk x = ConnectedComponents.mk (e.lift.symm y) ↔
      ConnectedComponents.mk (e.lift x) = ConnectedComponents.mk y
    rw [ConnectedComponents.coe_eq_coe', ConnectedComponents.coe_eq_coe']
    constructor
    · intro h
      have := e.lift.continuous.mapsTo_connectedComponent (e.lift.symm y) h
      rwa [Diffeomorph.apply_symm_apply] at this
    · intro h
      have := e.lift.symm.continuous.mapsTo_connectedComponent y h
      rwa [Diffeomorph.symm_apply_apply] at this
  have hK' : unstableRational A' K' := by
    let φ : ↥(ConnectedComponents.mk ⁻¹' {K'} : Set A'.curve.N) ≃ₜ
        ↥(ConnectedComponents.mk ⁻¹' {K} : Set A.curve.N) :=
      { toFun := fun x => ⟨e.lift x.1, (hE' x.1).mp x.2⟩
        invFun := fun y => ⟨e.lift.symm y.1, (hE' _).mpr (by
          have hy : ConnectedComponents.mk y.1 = K := y.2
          rw [Diffeomorph.apply_symm_apply]; exact hy)⟩
        left_inv := fun x => Subtype.ext (e.lift.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (e.lift.apply_symm_apply y.1)
        continuous_toFun := (e.lift.continuous.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (e.lift.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
    have hgen : A'.curve.componentGenus K' = A.curve.componentGenus K := by
      unfold NodalCurve.componentGenus
      congr 1
      exact ((VFC.rationalH 1).mapIso
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) φ)).toLinearEquiv.finrank_eq
    have hsp : specialOn A' K' = e.lift.symm '' specialOn A K := by
      ext x
      constructor
      · rintro ⟨hx, hspec⟩
        refine ⟨e.lift x, ⟨(hE' x).mp hx, ?_⟩, e.lift.symm_apply_apply x⟩
        rcases hspec with ⟨y, hne, hy⟩ | ⟨i, hi⟩
        · exact Or.inl ⟨e.lift y, fun h => hne (e.lift.toEquiv.injective h), by
            rw [← e.hom_ν, ← e.hom_ν, hy]⟩
        · exact Or.inr ⟨i, by rw [← e.hom_ν, ← e.hom_mark, hi]⟩
      · rintro ⟨y, ⟨hy, hspec⟩, rfl⟩
        refine ⟨(hE' _).mpr (by rw [Diffeomorph.apply_symm_apply]; exact hy), ?_⟩
        rcases hspec with ⟨z, hne, hz⟩ | ⟨i, hi⟩
        · refine Or.inl ⟨e.lift.symm z, fun h => hne (e.lift.symm.toEquiv.injective h), ?_⟩
          apply e.hom.injective
          rw [e.hom_ν, e.hom_ν, Diffeomorph.apply_symm_apply, Diffeomorph.apply_symm_apply, hz]
        · refine Or.inr ⟨i, ?_⟩
          apply e.hom.injective
          rw [e.hom_ν, Diffeomorph.apply_symm_apply, e.hom_mark, hi]
    refine ⟨hgen.trans hK.1, ?_, ?_⟩
    · rw [hsp]; exact hK.2.1.image _
    · rw [hsp]; exact (Set.ncard_image_le hK.2.1).trans hK.2.2
  refine ⟨hquot.comp e.toHomeomorph.isQuotientMap, fun i => by simp [e.hom_mark, hmarks],
    K', hK', ?_, f ∘ e.lift, e.lift.symm ∘ j, ?_, e.lift.symm.contMDiff.comp hj, ?_, ?_⟩
  · intro x y
    change p (e.hom x) = p (e.hom y) ↔ _
    rw [hfib (e.hom x) (e.hom y), e.hom.apply_eq_iff_eq]
    have himg : ∀ z : A'.curve.C, e.hom z ∈ A.curve.ν '' {w | ConnectedComponents.mk w = K} ↔
        z ∈ A'.curve.ν '' {w | ConnectedComponents.mk w = K'} := fun z => by
      constructor
      · rintro ⟨w, hw, hwz⟩
        refine ⟨e.lift.symm w, (hE' _).mpr (by rw [Diffeomorph.apply_symm_apply]; exact hw),
          e.hom.injective ?_⟩
        rw [e.hom_ν, Diffeomorph.apply_symm_apply, hwz]
      · rintro ⟨w, hw, rfl⟩
        exact ⟨e.lift w, (hE' w).mp hw, (e.hom_ν w).symm⟩
    rw [himg x, himg y]
  · refine hf.comp e.lift.contMDiff.contMDiffOn fun x hx => ?_
    exact fun h => hx ((hE' x).mpr h)
  · intro y
    refine ⟨fun h => (hfj y).1 (by rw [← Diffeomorph.apply_symm_apply e.lift (j y)]; exact (hE' _).mp h), ?_⟩
    change f (e.lift (e.lift.symm (j y))) = y
    rw [Diffeomorph.apply_symm_apply, (hfj y).2]
  · intro x hx
    have hx' : e.lift x ∉ {w | ConnectedComponents.mk w = K} := fun h => hx ((hE' x).mpr h)
    obtain ⟨h1, h2⟩ := hjf (e.lift x) hx'
    refine ⟨?_, ?_⟩
    · change e.lift.symm (j (f (e.lift x))) = x
      rw [h1, Diffeomorph.symm_apply_apply]
    · change B.curve.ν (f (e.lift x)) = p (e.hom (A'.curve.ν x))
      rw [e.hom_ν, h2]

/-- Precompose a contraction with an isomorphism of the source curve. -/
private lemma contraction_comp_iso {g n : ℕ} {A A' B : MarkedCurve g n}
    (e : MarkedCurve.Iso A' A) {p : A.curve.C → B.curve.C} (hp : Contraction A B p) :
    Contraction A' B (p ∘ e.hom) := by
  cases hp with
  | iso e' => exact Contraction.iso (e.trans e')
  | step h1 h2 =>
    change Contraction A' B (_ ∘ (_ ∘ e.hom))
    exact Contraction.step (contractsOne_comp_iso e h1) h2

/-- Every stable `(g, k+1)`-curve in the stable range admits a one-step stabilization,
derived directly from `lastSectionComparison` and `pointedImageSurjective`. -/
private lemma exists_stabilization {D : CurveMetrics} {g k : ℕ} (hk : stableRange g k)
    (hlsc : lastSectionComparison D g k) (B : StableMarked g (k+1)) :
    Nonempty (Stabilization (n := k) (r := 1) B.val) := by
  letI := D.curves g (k+1)
  letI := D.points g k
  obtain ⟨e, he⟩ := hlsc
  obtain ⟨z, hz⟩ := Quotient.exists_rep (e (DMcoarsePoint (markedRelation g (k+1)) B))
  obtain ⟨A, sA, hA⟩ := pointedImageSurjective g k hk z
  have heq : e (DMcoarsePoint (markedRelation g (k+1)) A) =
      e (DMcoarsePoint (markedRelation g (k+1)) B) :=
    (he A sA).1.trans (hA.trans hz)
  have hAB : DMcoarsePoint (markedRelation g (k+1)) A = DMcoarsePoint (markedRelation g (k+1)) B :=
    e.injective heq
  obtain ⟨φ⟩ := markedIso_iff_nonemptyIso.mp
    ((DMcoarsePoint_eq (markedRelation g (k+1)) A B).mp hAB)
  exact ⟨{ range_ok := hk
           target := sA.target
           contract := sA.contract ∘ (dropMarkIso φ.symm).hom
           contracts := contraction_comp_iso (dropMarkIso φ.symm) sA.contracts }⟩

end StabilizationExistence

/-! ### Section 3: Compactness, uniform continuity, and constant-component exclusion -/

section MetricHelpers

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X]

/-- Product compactness in the graph metric `D.product g k`. -/
private lemma compactSpace_product (M : ClosedSymplectic E X) (D : GraphMetrics X)
    {g k : ℕ} (hP : @CompactSpace (PointedClasses g k) (D.curves.points g k).toUniformSpace.toTopologicalSpace) :
    @CompactSpace (X × PointedClasses g k) (D.product g k).toUniformSpace.toTopologicalSpace := by
  letI : CompactSpace X := M.compact
  letI : MetricSpace (PointedClasses g k) := D.curves.points g k
  haveI : CompactSpace (X × PointedClasses g k) := inferInstance
  have htop : graphMetricTopology (D.product g k) =
      (inferInstance : TopologicalSpace (X × PointedClasses g k)) := D.compatible g k
  change @CompactSpace _ (graphMetricTopology (D.product g k))
  rw [htop]
  infer_instance

/-- Continuous maps between compact graph-metric products are uniformly continuous. -/
private lemma exists_delta_of_continuous_prod (M : ClosedSymplectic E X) (D : GraphMetrics X)
    {g k₁ k₂ : ℕ}
    (hP₁ : @CompactSpace (PointedClasses g k₁) (D.curves.points g k₁).toUniformSpace.toTopologicalSpace)
    (F : PointedClasses g k₁ → PointedClasses g k₂)
    (hF : letI := D.curves.points g k₁; letI := D.curves.points g k₂; Continuous F)
    {η : ℝ} (hη : 0 < η) :
    letI := D.product g k₁
    letI := D.product g k₂
    ∃ δ : ℝ, 0 < δ ∧ ∀ p q : X × PointedClasses g k₁,
      dist p q < δ → dist (Prod.map id F p) (Prod.map id F q) < η := by
  have hcont_prod :
      @Continuous (X × PointedClasses g k₁) (X × PointedClasses g k₂)
        (D.product g k₁).toUniformSpace.toTopologicalSpace
        (D.product g k₂).toUniformSpace.toTopologicalSpace
        (Prod.map id F) := by
    letI : MetricSpace (PointedClasses g k₁) := D.curves.points g k₁
    letI : MetricSpace (PointedClasses g k₂) := D.curves.points g k₂
    have h1 : graphMetricTopology (D.product g k₁) =
        (inferInstance : TopologicalSpace (X × PointedClasses g k₁)) := D.compatible g k₁
    have h2 : graphMetricTopology (D.product g k₂) =
        (inferInstance : TopologicalSpace (X × PointedClasses g k₂)) := D.compatible g k₂
    change @Continuous _ _ (graphMetricTopology (D.product g k₁))
      (graphMetricTopology (D.product g k₂)) (Prod.map id F)
    rw [h1, h2]
    exact continuous_id.prodMap hF
  letI : MetricSpace (X × PointedClasses g k₁) := D.product g k₁
  letI : MetricSpace (X × PointedClasses g k₂) := D.product g k₂
  haveI : CompactSpace (X × PointedClasses g k₁) := compactSpace_product M D hP₁
  have huc : UniformContinuous (Prod.map id F) :=
    CompactSpace.uniformContinuous_of_continuous hcont_prod
  exact Metric.uniformContinuous_iff.mp huc η hη

/-- Uniform continuity pushes `graphClose` forward to images. -/
private lemma graphClose_image_of_uniform {Y Z : Type*} [MetricSpace Y] [MetricSpace Z]
    {f : Y → Z} {δ η : ℝ} (hf : ∀ p q : Y, dist p q < δ → dist (f p) (f q) < η)
    {A B : Set Y} (hAB : graphClose A B δ) :
    graphClose (f '' A) (f '' B) η := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hlt⟩ := hAB.1 p hp
    exact ⟨f q, ⟨q, hq, rfl⟩, hf p q hlt⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨p, hp, hlt⟩ := hAB.2 q hq
    exact ⟨f p, ⟨p, hp, rfl⟩, hf q p hlt⟩

/-- Using `ChoiceConstant.proved` on a finite open cover of compact `X` and injectivity of
`intoUniversal` at a rigid centre, two points with the SAME universal-curve projection that are
both sufficiently close to the centre's graph must have their `X`-coordinates in a single small
open set `U i` forbidding unstable rational components. -/
private lemma exists_eta_forbidding_unstable
    (M : ClosedSymplectic E X) (D : GraphMetrics X) (hcf : ContinuousFibres D.curves)
    (J : TameJ M) {β : H₂ X} {g n : ℕ}
    (a : StableMap J β g n) (ρ : DM.Rigidification a.domain)
    {ε : ℝ} (hε : 0 < ε) :
    letI := D.product g (n + ρ.ℓ)
    ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧
      ∀ (c : StableMap J β g n) (K : ConnectedComponents c.domain.curve.N),
        DM.unstableRational c.domain K →
        ∀ (q₀ : PointedClasses g (n + ρ.ℓ)),
          ¬ (∀ z : c.domain.curve.N, ConnectedComponents.mk z = K →
              ∃ v : a.domain.curve.C,
                dist (c.u (c.domain.curve.ν z), q₀)
                  (a.u v, intoUniversal (rigidCentre a ρ).curve v) < η) := by
  classical
  letI : CompactSpace X := M.compact
  -- Cover compact `X` by finitely many open sets from `ChoiceConstant.proved`.
  choose U hUopen hxU hUno using fun x : X => ChoiceConstant.proved M J x
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUopen
    (fun x _ => Set.mem_iUnion.2 ⟨x, hxU x⟩)
  have hfst : @Continuous (X × PointedClasses g (n + ρ.ℓ)) X
      (D.product g (n + ρ.ℓ)).toUniformSpace.toTopologicalSpace _ Prod.fst := by
    letI : MetricSpace (PointedClasses g (n + ρ.ℓ)) := D.curves.points g (n + ρ.ℓ)
    change @Continuous _ _ (graphMetricTopology (D.product g (n + ρ.ℓ))) _ Prod.fst
    rw [D.compatible g (n + ρ.ℓ)]
    exact continuous_fst
  have hsnd : @Continuous (X × PointedClasses g (n + ρ.ℓ)) (PointedClasses g (n + ρ.ℓ))
      (D.product g (n + ρ.ℓ)).toUniformSpace.toTopologicalSpace
      (D.curves.points g (n + ρ.ℓ)).toUniformSpace.toTopologicalSpace Prod.snd := by
    letI : MetricSpace (PointedClasses g (n + ρ.ℓ)) := D.curves.points g (n + ρ.ℓ)
    change @Continuous _ _ (graphMetricTopology (D.product g (n + ρ.ℓ))) _ Prod.snd
    rw [D.compatible g (n + ρ.ℓ)]
    exact continuous_snd
  -- Key separation lemma: small `η > 0` forces any family with common `q` near `(rigidCentre a ρ).image`
  -- into a single `U i` (`i ∈ t`).
  have hsep : letI := D.product g (n + ρ.ℓ)
      ∃ η : ℝ, 0 < η ∧
        ∀ (q : PointedClasses g (n + ρ.ℓ)) (u₁ : X) (v₁ : a.domain.curve.C),
          dist (u₁, q) (a.u v₁, intoUniversal (rigidCentre a ρ).curve v₁) < η →
          ∃ i ∈ t, ∀ (u₂ : X) (v₂ : a.domain.curve.C),
            dist (u₂, q) (a.u v₂, intoUniversal (rigidCentre a ρ).curve v₂) < η →
            u₂ ∈ U i := by
    letI : MetricSpace (X × PointedClasses g (n + ρ.ℓ)) := D.product g (n + ρ.ℓ)
    have hcomp : IsCompact (rigidCentre a ρ).image := (rigidCentre a ρ).image_compact D hcf
    by_contra hno
    push_neg at hno
    have hseq : ∀ k : ℕ, ∃ (q : PointedClasses g (n + ρ.ℓ)) (u₁ : X) (v₁ : a.domain.curve.C),
        dist (u₁, q) (a.u v₁, intoUniversal (rigidCentre a ρ).curve v₁) < 1 / ((k : ℝ) + 1) ∧
        ∀ i ∈ t, ∃ (u₂ : X) (v₂ : a.domain.curve.C),
          dist (u₂, q) (a.u v₂, intoUniversal (rigidCentre a ρ).curve v₂) < 1 / ((k : ℝ) + 1) ∧
          u₂ ∉ U i :=
      fun k => hno (1 / ((k : ℝ) + 1)) (by positivity)
    choose q u₁ v₁ hd₁ hbad using hseq
    -- Extract a subsequence along which `(a.u (v₁ k), ι (v₁ k))` converges in the compact graph.
    obtain ⟨p₀, hp₀_mem, φ, hφ_mono, hφ_lim⟩ :=
      hcomp.tendsto_subseq (fun k => (⟨v₁ k, rfl⟩ : (a.u (v₁ k), intoUniversal (rigidCentre a ρ).curve (v₁ k)) ∈ (rigidCentre a ρ).image))
    obtain ⟨v₀, rfl⟩ := hp₀_mem
    obtain ⟨i₀, hi₀t, hi₀U⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ (a.u v₀)))
    choose u₂ v₂ hd₂ hnotU using fun j => hbad (φ j) i₀ hi₀t
    -- Extract a further subsequence along which `(a.u (v₂ j), ι (v₂ j))` converges.
    obtain ⟨p₁, hp₁_mem, ψ, hψ_mono, hψ_lim⟩ :=
      hcomp.tendsto_subseq (fun j => (⟨v₂ j, rfl⟩ : (a.u (v₂ j), intoUniversal (rigidCentre a ρ).curve (v₂ j)) ∈ (rigidCentre a ρ).image))
    obtain ⟨w₀, rfl⟩ := hp₁_mem
    have hinv_zero : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hφψ_top : Tendsto (fun j => φ (ψ j)) atTop atTop :=
      hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop
    have hlim₁ : Tendsto (fun j => (u₁ (φ (ψ j)), q (φ (ψ j)))) atTop
        (𝓝 (a.u v₀, intoUniversal (rigidCentre a ρ).curve v₀)) := by
      rw [Metric.tendsto_nhds]
      intro r hr
      have h1 := (Metric.tendsto_nhds.mp (hφ_lim.comp hψ_mono.tendsto_atTop)) (r / 2) (half_pos hr)
      have h2 := (hinv_zero.comp hφψ_top).eventually (Iio_mem_nhds (half_pos hr))
      filter_upwards [h1, h2] with j hj1 hj2
      calc dist (u₁ (φ (ψ j)), q (φ (ψ j))) (a.u v₀, intoUniversal (rigidCentre a ρ).curve v₀)
          ≤ dist (u₁ (φ (ψ j)), q (φ (ψ j))) (a.u (v₁ (φ (ψ j))), intoUniversal (rigidCentre a ρ).curve (v₁ (φ (ψ j)))) +
            dist (a.u (v₁ (φ (ψ j))), intoUniversal (rigidCentre a ρ).curve (v₁ (φ (ψ j))))
              (a.u v₀, intoUniversal (rigidCentre a ρ).curve v₀) := dist_triangle _ _ _
        _ < 1 / ((φ (ψ j) : ℝ) + 1) + r / 2 := add_lt_add (hd₁ (φ (ψ j))) hj1
        _ < r / 2 + r / 2 := add_lt_add_right hj2 _
        _ = r := add_halves r
    have hlim₂ : Tendsto (fun j => (u₂ (ψ j), q (φ (ψ j)))) atTop
        (𝓝 (a.u w₀, intoUniversal (rigidCentre a ρ).curve w₀)) := by
      rw [Metric.tendsto_nhds]
      intro r hr
      have h1 := (Metric.tendsto_nhds.mp hψ_lim) (r / 2) (half_pos hr)
      have h2 := (hinv_zero.comp hφψ_top).eventually (Iio_mem_nhds (half_pos hr))
      filter_upwards [h1, h2] with j hj1 hj2
      calc dist (u₂ (ψ j), q (φ (ψ j))) (a.u w₀, intoUniversal (rigidCentre a ρ).curve w₀)
          ≤ dist (u₂ (ψ j), q (φ (ψ j))) (a.u (v₂ (ψ j)), intoUniversal (rigidCentre a ρ).curve (v₂ (ψ j))) +
            dist (a.u (v₂ (ψ j)), intoUniversal (rigidCentre a ρ).curve (v₂ (ψ j)))
              (a.u w₀, intoUniversal (rigidCentre a ρ).curve w₀) := dist_triangle _ _ _
        _ < 1 / ((φ (ψ j) : ℝ) + 1) + r / 2 := add_lt_add (hd₂ (ψ j)) hj1
        _ < r / 2 + r / 2 := add_lt_add_right hj2 _
        _ = r := add_halves r
    have hvw : v₀ = w₀ := by
      letI : MetricSpace (PointedClasses g (n + ρ.ℓ)) := D.curves.points g (n + ρ.ℓ)
      have hq₁ : Tendsto (fun j => q (φ (ψ j))) atTop (𝓝 (intoUniversal (rigidCentre a ρ).curve v₀)) :=
        (@Continuous.tendsto _ _ (D.product g (n + ρ.ℓ)).toUniformSpace.toTopologicalSpace _ _ hsnd _).comp hlim₁
      have hq₂ : Tendsto (fun j => q (φ (ψ j))) atTop (𝓝 (intoUniversal (rigidCentre a ρ).curve w₀)) :=
        (@Continuous.tendsto _ _ (D.product g (n + ρ.ℓ)).toUniformSpace.toTopologicalSpace _ _ hsnd _).comp hlim₂
      exact rigidCentre_injective ρ (tendsto_nhds_unique hq₁ hq₂)
    have hu₂_lim : Tendsto (fun j => u₂ (ψ j)) atTop (𝓝 (a.u v₀)) := by
      rw [hvw]
      exact (hfst.tendsto _).comp hlim₂
    have hev_mem : ∀ᶠ j in atTop, u₂ (ψ j) ∈ U i₀ :=
      hu₂_lim.eventually ((hUopen i₀).mem_nhds hi₀U)
    obtain ⟨j, hj⟩ := hev_mem.exists
    exact hnotU (ψ j) hj
  letI : MetricSpace (X × PointedClasses g (n + ρ.ℓ)) := D.product g (n + ρ.ℓ)
  obtain ⟨η₀, hη₀, hη₀_prop⟩ := hsep
  refine ⟨min η₀ ε, lt_min hη₀ hε, min_le_right _ _, ?_⟩
  intro c K hK q₀ hall
  obtain ⟨z₀, hz₀⟩ := ConnectedComponents.surjective_coe K
  obtain ⟨v₁, hv₁⟩ := hall z₀ hz₀
  obtain ⟨i, hit, hi⟩ := hη₀_prop q₀ (c.u (c.domain.curve.ν z₀)) v₁
    (lt_of_lt_of_le hv₁ (min_le_left _ _))
  obtain ⟨z, hzK, hznot⟩ := hUno i β g n c K hK
  obtain ⟨v₂, hv₂⟩ := hall z hzK
  exact hznot (hi (c.u (c.domain.curve.ν z)) v₂ (lt_of_lt_of_le hv₂ (min_le_left _ _)))

end MetricHelpers

/-! ### Section 4: Atomic move 1 — permuting auxiliary marks -/

section PermuteMarks

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} {J : TameJ M} {β : H₂ X} {g n : ℕ}

/-- Permute the extra marks of a rigidification by `π : Equiv.Perm (Fin ρ.ℓ)`. -/
private def permRig {a : StableMap J β g n} (ρ : DM.Rigidification a.domain)
    (π : Equiv.Perm (Fin ρ.ℓ)) : DM.Rigidification a.domain where
  ℓ := ρ.ℓ
  y := ρ.y ∘ π.symm
  hy := by
    have heq : Sum.elim a.domain.mark (ρ.y ∘ π.symm) ∘ finSumFinEquiv.symm =
        (addMarks a.domain ρ.ℓ ρ.y ρ.hy).mark ∘ auxIndex n π := by
      funext i
      obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := ρ.ℓ)).surjective i
      simp only [Function.comp_apply, auxIndex_apply]
      cases z <;> simp [addMarks]
    rw [heq]
    exact (reindex (addMarks a.domain ρ.ℓ ρ.y ρ.hy) π).legal
  rigid := by
    have hy_perm : legalMarks a.domain.curve.ν
        (Sum.elim a.domain.mark (ρ.y ∘ π.symm) ∘ finSumFinEquiv.symm) := by
      have heq : Sum.elim a.domain.mark (ρ.y ∘ π.symm) ∘ finSumFinEquiv.symm =
          (addMarks a.domain ρ.ℓ ρ.y ρ.hy).mark ∘ auxIndex n π := by
        funext i
        obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := ρ.ℓ)).surjective i
        simp only [Function.comp_apply, auxIndex_apply]
        cases z <;> simp [addMarks]
      rw [heq]
      exact (reindex (addMarks a.domain ρ.ℓ ρ.y ρ.hy) π).legal
    haveI : Subsingleton (automorphismGroup (markedRelation g (n + ρ.ℓ))
        (addMarks a.domain ρ.ℓ ρ.y ρ.hy)) := ρ.rigid
    refine ⟨fun σ₁ σ₂ => ?_⟩
    have hre : ∀ σ : automorphismGroup (markedRelation g (n + ρ.ℓ))
        (addMarks a.domain ρ.ℓ (ρ.y ∘ π.symm) hy_perm),
        ∃ τ : automorphismGroup (markedRelation g (n + ρ.ℓ))
          (addMarks a.domain ρ.ℓ ρ.y ρ.hy), τ.val = σ.val := fun σ => by
      obtain ⟨φ, hφ⟩ := iso_mem_iff.mp σ.property.1
      have hm : ∀ i, σ.val ((addMarks a.domain ρ.ℓ ρ.y ρ.hy).mark i) =
          (addMarks a.domain ρ.ℓ ρ.y ρ.hy).mark i := by
        intro i
        obtain ⟨j, rfl⟩ := (auxIndex n π).surjective i
        have h : σ.val ((addMarks a.domain ρ.ℓ (ρ.y ∘ π.symm) hy_perm).mark j) =
            (addMarks a.domain ρ.ℓ (ρ.y ∘ π.symm) hy_perm).mark j := σ.property.2 j
        have h' : (addMarks a.domain ρ.ℓ (ρ.y ∘ π.symm) hy_perm).mark j =
            (addMarks a.domain ρ.ℓ ρ.y ρ.hy).mark (auxIndex n π j) := by
          obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := ρ.ℓ)).surjective j
          simp only [auxIndex_apply]
          cases z <;> simp [addMarks]
        rwa [h'] at h
      refine ⟨⟨σ.val, ⟨⟨⟨φ.lift, σ.val, fun z => by
        rw [← hφ]; exact φ.hom_ν z, hm⟩, rfl⟩, hm⟩⟩, rfl⟩
    obtain ⟨τ₁, hτ₁⟩ := hre σ₁
    obtain ⟨τ₂, hτ₂⟩ := hre σ₂
    exact Subtype.ext (hτ₁.symm.trans ((congrArg Subtype.val (Subsingleton.elim τ₁ τ₂)).trans hτ₂))

/-- Permuting the extra marks of `ExtraMarks` by `π`. -/
private def permExtraMarks {c : StableMap J β g n} {ℓ : ℕ} (L : ExtraMarks c ℓ)
    (π : Equiv.Perm (Fin ℓ)) : ExtraMarks c ℓ where
  y := L.y ∘ π.symm
  legal := by
    have heq : Sum.elim c.domain.mark (L.y ∘ π.symm) ∘ finSumFinEquiv.symm =
        (addMarks c.domain ℓ L.y L.legal).mark ∘ auxIndex n π := by
      funext i
      obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := ℓ)).surjective i
      simp only [Function.comp_apply, auxIndex_apply]
      cases z <;> simp [addMarks]
    rw [heq]
    exact (reindex (addMarks c.domain ℓ L.y L.legal) π).legal
  stable := by
    have hy_perm : legalMarks c.domain.curve.ν
        (Sum.elim c.domain.mark (L.y ∘ π.symm) ∘ finSumFinEquiv.symm) := by
      have heq : Sum.elim c.domain.mark (L.y ∘ π.symm) ∘ finSumFinEquiv.symm =
          (addMarks c.domain ℓ L.y L.legal).mark ∘ auxIndex n π := by
        funext i
        obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := ℓ)).surjective i
        simp only [Function.comp_apply, auxIndex_apply]
        cases z <;> simp [addMarks]
      rw [heq]
      exact (reindex (addMarks c.domain ℓ L.y L.legal) π).legal
    have heq : addMarks c.domain ℓ (L.y ∘ π.symm) hy_perm =
        reindex (addMarks c.domain ℓ L.y L.legal) π := by
      refine ChoiceForget.Remark.markedCurve_ext rfl (heq_of_eq (funext fun i => ?_))
      obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := ℓ)).surjective i
      change Sum.elim c.domain.mark (L.y ∘ π.symm) (finSumFinEquiv.symm (finSumFinEquiv z)) =
        (addMarks c.domain ℓ L.y L.legal).mark (auxIndex n π (finSumFinEquiv z))
      simp only [auxIndex_apply]
      cases z <;> simp [addMarks]
    rw [heq]
    exact stable_reindex _ π L.stable

private lemma intoUniversal_of_eq_mark {g k : ℕ} {Γ : NodalCurve}
    {m₁ m₂ : Fin k → Γ.C} {l₁ l₂ g₁ g₂ s₁ s₂}
    (hmark : ∀ i, m₁ i = m₂ i) (w : Γ.C) :
    intoUniversal (⟨⟨Γ, m₁, l₁, g₁⟩, s₁⟩ : StableMarked g k) w =
      intoUniversal (⟨⟨Γ, m₂, l₂, g₂⟩, s₂⟩ : StableMarked g k) w := by
  have hm : m₁ = m₂ := funext hmark
  subst hm
  rfl

/-- Permuting auxiliary marks preserves the forgotten neighborhood base. -/
private lemma forgottenBall_perm (M : ClosedSymplectic E X) (D : GraphMetrics X)
    (hDM : D.DMCompatible)
    (hReord : ∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ))
    {J : TameJ M} {β : H₂ X} {g n : ℕ}
    (a : StableMap J β g n) (ρ : DM.Rigidification a.domain)
    (π : Equiv.Perm (Fin ρ.ℓ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ forgottenBall D a (permRig ρ π) δ ⊆ forgottenBall D a ρ ε := by
  have hsr : stableRange g (n + ρ.ℓ) := stableRange_of_rigid _ ρ.rigid
  obtain ⟨⟨A, hA⟩, hcf⟩ := hDM
  have hDM' : ((∃ A : DM.CurveCharts, ∀ g k (h : DM.stableRange g k),
      DM.atlasComparison D.curves (A g k h) ∧ DM.lastSectionComparison D.curves g k) ∧
      ContinuousFibres D.curves) :=
    ⟨⟨A, fun g k h => ⟨(hA g k h).2.1, (hA g k h).2.2.1⟩⟩, hcf⟩
  obtain ⟨P, hPcont, hPeval⟩ := (ChoiceForget.proved D.curves hDM' hReord).2 g n ρ.ℓ hsr π⁻¹
  have hcompP : @CompactSpace (PointedClasses g (n + ρ.ℓ))
      (D.curves.points g (n + ρ.ℓ)).toUniformSpace.toTopologicalSpace :=
    (hA g (n + ρ.ℓ) hsr).2.1.2.2.1
  obtain ⟨δ, hδ, huc⟩ := exists_delta_of_continuous_prod M D hcompP P hPcont hε
  refine ⟨δ, hδ, ?_⟩
  rintro x ⟨c, rfl, L, hclose⟩
  refine ⟨c, rfl, permExtraMarks L π⁻¹, ?_⟩
  letI : MetricSpace (X × PointedClasses g (n + ρ.ℓ)) := D.product g (n + ρ.ℓ)
  have hL_pt : ∀ w : c.domain.curve.C,
      P (intoUniversal L.curve w) = intoUniversal (permExtraMarks L π⁻¹).curve w := fun w => by
    rw [hPeval L.curve w]
    refine intoUniversal_of_eq_mark (fun i => ?_) w
    obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := ρ.ℓ)).surjective i
    change (addMarks c.domain ρ.ℓ L.y L.legal).mark (auxIndex n π⁻¹ (finSumFinEquiv z)) =
      Sum.elim c.domain.mark (L.y ∘ (π⁻¹).symm) (finSumFinEquiv.symm (finSumFinEquiv z))
    simp only [auxIndex_apply]
    cases z <;> simp [addMarks]
  have hL_img : (permExtraMarks L π⁻¹).image = (Prod.map id P) '' L.image := by
    ext p
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨(c.u w, intoUniversal L.curve w), ⟨w, rfl⟩, Prod.ext rfl (hL_pt w)⟩
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨w, Prod.ext rfl (hL_pt w).symm⟩
  have ha_pt : ∀ w : a.domain.curve.C,
      P (intoUniversal (rigidCentre a (permRig ρ π)).curve w) =
        intoUniversal (rigidCentre a ρ).curve w := fun w => by
    rw [hPeval (rigidCentre a (permRig ρ π)).curve w]
    refine intoUniversal_of_eq_mark (fun i => ?_) w
    obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := ρ.ℓ)).surjective i
    change (addMarks a.domain ρ.ℓ (ρ.y ∘ π.symm) (permRig ρ π).hy).mark
        (auxIndex n π⁻¹ (finSumFinEquiv z)) =
      (addMarks a.domain ρ.ℓ ρ.y ρ.hy).mark (finSumFinEquiv z)
    simp only [auxIndex_apply]
    cases z <;> simp [addMarks, Equiv.Perm.inv_def]
  have ha_img : (rigidCentre a ρ).image = (Prod.map id P) '' (rigidCentre a (permRig ρ π)).image := by
    ext p
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨(a.u w, intoUniversal (rigidCentre a (permRig ρ π)).curve w), ⟨w, rfl⟩,
        Prod.ext rfl (ha_pt w)⟩
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨w, Prod.ext rfl (ha_pt w).symm⟩
  have hclose' : @graphClose _ (D.product g (n + ρ.ℓ)) L.image
      (rigidCentre a (permRig ρ π)).image δ := hclose
  change @graphClose _ (D.product g (n + ρ.ℓ))
    (permExtraMarks L π⁻¹).image (rigidCentre a ρ).image ε
  rw [hL_img, ha_img]
  exact graphClose_image_of_uniform huc hclose'

end PermuteMarks

/-! ### Section 5: Atomic move 2 — adding one smooth unmarked point -/

section AddOneMark

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} {J : TameJ M} {β : H₂ X} {g n : ℕ}

/-- Key index identity: appending one mark to `addMarks Γ ℓ y` via `Fin.snoc` equals `addMark`. -/
private lemma addMarks_snoc_eq_addMark {Γ : MarkedCurve g n} {ℓ : ℕ}
    {y : Fin ℓ → Γ.curve.C}
    {hy : legalMarks Γ.curve.ν (Sum.elim Γ.mark y ∘ finSumFinEquiv.symm)}
    (hs : IsStable (markedRelation g (n + ℓ)) (addMarks Γ ℓ y hy))
    (y₀ : Γ.curve.C) (hy₀ : y₀ ∉ Γ.curve.nodes)
    (hy₀m : y₀ ∉ Set.range (addMarks Γ ℓ y hy).mark)
    (hy' : legalMarks Γ.curve.ν (Sum.elim Γ.mark (Fin.snoc (α := fun _ => Γ.curve.C) y y₀) ∘ finSumFinEquiv.symm)) :
    addMarks Γ (ℓ + 1) (Fin.snoc (α := fun _ => Γ.curve.C) y y₀) hy' =
      addMark ⟨addMarks Γ ℓ y hy, hs⟩ y₀ hy₀ hy₀m := by
  refine ChoiceForget.Remark.markedCurve_ext rfl (heq_of_eq (funext fun i => ?_))
  induction i using Fin.lastCases with
  | last =>
    change Sum.elim Γ.mark (Fin.snoc (α := fun _ => Γ.curve.C) y y₀)
        (finSumFinEquiv.symm (Fin.last (n + ℓ))) =
      Fin.snoc (α := fun _ => Γ.curve.C) (addMarks Γ ℓ y hy).mark y₀ (Fin.last (n + ℓ))
    rw [Fin.snoc_last]
    have hlast : Fin.last (n + ℓ) = Fin.natAdd n (Fin.last ℓ) := by
      ext; simp [Fin.last, Fin.natAdd]
    rw [hlast, finSumFinEquiv_symm_apply_natAdd]
    simp [Fin.snoc_last]
  | cast j =>
    change Sum.elim Γ.mark (Fin.snoc (α := fun _ => Γ.curve.C) y y₀)
        (finSumFinEquiv.symm j.castSucc) =
      Fin.snoc (α := fun _ => Γ.curve.C) (addMarks Γ ℓ y hy).mark y₀ j.castSucc
    rw [Fin.snoc_castSucc]
    obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := ℓ)).surjective j
    cases z with
    | inl a =>
      have hcast : (finSumFinEquiv (Sum.inl a : Fin n ⊕ Fin ℓ)).castSucc =
          Fin.castAdd (ℓ + 1) a := by ext; simp
      rw [hcast, finSumFinEquiv_symm_apply_castAdd]
      simp [addMarks]
    | inr b =>
      have hcast : (finSumFinEquiv (Sum.inr b : Fin n ⊕ Fin ℓ)).castSucc =
          Fin.natAdd n b.castSucc := by ext; simp
      rw [hcast, finSumFinEquiv_symm_apply_natAdd]
      simp [addMarks, Fin.snoc_castSucc]

/-- Legality of `Fin.snoc y y₀` when `y₀` is smooth and unmarked on `addMarks Γ ℓ y hy`. -/
private lemma legalMarks_snoc {Γ : MarkedCurve g n} {ℓ : ℕ}
    {y : Fin ℓ → Γ.curve.C}
    {hy : legalMarks Γ.curve.ν (Sum.elim Γ.mark y ∘ finSumFinEquiv.symm)}
    (hs : IsStable (markedRelation g (n + ℓ)) (addMarks Γ ℓ y hy))
    (y₀ : Γ.curve.C) (hy₀ : y₀ ∉ Γ.curve.nodes)
    (hy₀m : y₀ ∉ Set.range (addMarks Γ ℓ y hy).mark) :
    legalMarks Γ.curve.ν
      (Sum.elim Γ.mark (Fin.snoc (α := fun _ => Γ.curve.C) y y₀) ∘ finSumFinEquiv.symm) := by
  have heq : Sum.elim Γ.mark (Fin.snoc (α := fun _ => Γ.curve.C) y y₀) ∘ finSumFinEquiv.symm =
      (addMark ⟨addMarks Γ ℓ y hy, hs⟩ y₀ hy₀ hy₀m).mark := by
    funext i
    induction i using Fin.lastCases with
    | last =>
      change Sum.elim Γ.mark (Fin.snoc (α := fun _ => Γ.curve.C) y y₀)
          (finSumFinEquiv.symm (Fin.last (n + ℓ))) =
        Fin.snoc (α := fun _ => Γ.curve.C) (addMarks Γ ℓ y hy).mark y₀ (Fin.last (n + ℓ))
      rw [Fin.snoc_last]
      have hlast : Fin.last (n + ℓ) = Fin.natAdd n (Fin.last ℓ) := by
        ext; simp [Fin.last, Fin.natAdd]
      rw [hlast, finSumFinEquiv_symm_apply_natAdd]
      simp [Fin.snoc_last]
    | cast j =>
      change Sum.elim Γ.mark (Fin.snoc (α := fun _ => Γ.curve.C) y y₀)
          (finSumFinEquiv.symm j.castSucc) =
        Fin.snoc (α := fun _ => Γ.curve.C) (addMarks Γ ℓ y hy).mark y₀ j.castSucc
      rw [Fin.snoc_castSucc]
      obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := ℓ)).surjective j
      cases z with
      | inl a =>
        have hcast : (finSumFinEquiv (Sum.inl a : Fin n ⊕ Fin ℓ)).castSucc =
            Fin.castAdd (ℓ + 1) a := by ext; simp
        rw [hcast, finSumFinEquiv_symm_apply_castAdd]
        simp [addMarks]
      | inr b =>
        have hcast : (finSumFinEquiv (Sum.inr b : Fin n ⊕ Fin ℓ)).castSucc =
            Fin.natAdd n b.castSucc := by ext; simp
        rw [hcast, finSumFinEquiv_symm_apply_natAdd]
        simp [addMarks, Fin.snoc_castSucc]
  rw [heq]
  exact (addMark ⟨addMarks Γ ℓ y hy, hs⟩ y₀ hy₀ hy₀m).legal

/-- Append one smooth unmarked point `y₀` to a rigidification `ρ`. -/
private def addOneRig {a : StableMap J β g n} (ρ : DM.Rigidification a.domain)
    (y₀ : a.domain.curve.C) (hy₀ : y₀ ∉ a.domain.curve.nodes)
    (hy₀m : y₀ ∉ Set.range (rigidCentre a ρ).curve.val.mark) :
    DM.Rigidification a.domain where
  ℓ := ρ.ℓ + 1
  y := Fin.snoc (α := fun _ => a.domain.curve.C) ρ.y y₀
  hy := legalMarks_snoc ρ.stable y₀ hy₀ hy₀m
  rigid := by
    haveI : Subsingleton (automorphismGroup (markedRelation g (n + ρ.ℓ))
        (addMarks a.domain ρ.ℓ ρ.y ρ.hy)) := ρ.rigid
    refine ⟨fun σ₁ σ₂ => ?_⟩
    have hproj : ∀ σ : automorphismGroup (markedRelation g (n + (ρ.ℓ + 1)))
        (addMarks a.domain (ρ.ℓ + 1) (Fin.snoc (α := fun _ => a.domain.curve.C) ρ.y y₀)
          (legalMarks_snoc ρ.stable y₀ hy₀ hy₀m)),
        ∃ τ : automorphismGroup (markedRelation g (n + ρ.ℓ)) (addMarks a.domain ρ.ℓ ρ.y ρ.hy),
          τ.val = σ.val := fun σ => by
      obtain ⟨φ, hφ⟩ := iso_mem_iff.mp σ.property.1
      have hmark_eq : addMarks a.domain (ρ.ℓ + 1)
          (Fin.snoc (α := fun _ => a.domain.curve.C) ρ.y y₀)
          (legalMarks_snoc ρ.stable y₀ hy₀ hy₀m) =
          addMark ⟨addMarks a.domain ρ.ℓ ρ.y ρ.hy, ρ.stable⟩ y₀ hy₀ hy₀m :=
        addMarks_snoc_eq_addMark ρ.stable y₀ hy₀ hy₀m _
      have hm : ∀ i : Fin (n + ρ.ℓ), σ.val ((addMarks a.domain ρ.ℓ ρ.y ρ.hy).mark i) =
          (addMarks a.domain ρ.ℓ ρ.y ρ.hy).mark i := fun i => by
        have h : σ.val ((addMarks a.domain (ρ.ℓ + 1)
            (Fin.snoc (α := fun _ => a.domain.curve.C) ρ.y y₀)
            (legalMarks_snoc ρ.stable y₀ hy₀ hy₀m)).mark i.castSucc) =
            (addMarks a.domain (ρ.ℓ + 1)
            (Fin.snoc (α := fun _ => a.domain.curve.C) ρ.y y₀)
            (legalMarks_snoc ρ.stable y₀ hy₀ hy₀m)).mark i.castSucc := σ.property.2 i.castSucc
        have hi : (addMarks a.domain (ρ.ℓ + 1)
            (Fin.snoc (α := fun _ => a.domain.curve.C) ρ.y y₀)
            (legalMarks_snoc ρ.stable y₀ hy₀ hy₀m)).mark i.castSucc =
            (addMarks a.domain ρ.ℓ ρ.y ρ.hy).mark i := by
          obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := ρ.ℓ)).surjective i
          cases z with
          | inl a' =>
            have hcast : (finSumFinEquiv (Sum.inl a' : Fin n ⊕ Fin ρ.ℓ)).castSucc =
                Fin.castAdd (ρ.ℓ + 1) a' := by ext; simp
            change Sum.elim a.domain.mark (Fin.snoc (α := fun _ => a.domain.curve.C) ρ.y y₀)
              (finSumFinEquiv.symm _) = _
            rw [hcast, finSumFinEquiv_symm_apply_castAdd]
            simp [addMarks]
          | inr b' =>
            have hcast : (finSumFinEquiv (Sum.inr b' : Fin n ⊕ Fin ρ.ℓ)).castSucc =
                Fin.natAdd n b'.castSucc := by ext; simp
            change Sum.elim a.domain.mark (Fin.snoc (α := fun _ => a.domain.curve.C) ρ.y y₀)
              (finSumFinEquiv.symm _) = _
            rw [hcast, finSumFinEquiv_symm_apply_natAdd]
            simp [addMarks, Fin.snoc_castSucc]
        rwa [hi] at h
      refine ⟨⟨σ.val, ⟨⟨⟨φ.lift, σ.val, fun z => by
        rw [← hφ]; exact φ.hom_ν z, hm⟩, rfl⟩, hm⟩⟩, rfl⟩
    obtain ⟨τ₁, hτ₁⟩ := hproj σ₁
    obtain ⟨τ₂, hτ₂⟩ := hproj σ₂
    exact Subtype.ext (hτ₁.symm.trans ((congrArg Subtype.val (Subsingleton.elim τ₁ τ₂)).trans hτ₂))

/-- Append one smooth unmarked point `z` to `ExtraMarks c ℓ`. -/
private def addOneExtra {c : StableMap J β g n} {ℓ : ℕ} (L : ExtraMarks c ℓ)
    (z : c.domain.curve.C) (hz : z ∉ c.domain.curve.nodes)
    (hzm : z ∉ Set.range L.curve.val.mark) :
    ExtraMarks c (ℓ + 1) where
  y := Fin.snoc (α := fun _ => c.domain.curve.C) L.y z
  legal := legalMarks_snoc L.stable z hz hzm
  stable := by
    rw [addMarks_snoc_eq_addMark L.stable z hz hzm]
    exact stable_addMark L.curve z hz hzm

private lemma dropAux_mark_eq {c : StableMap J β g n} {ℓ : ℕ} (L : ExtraMarks c (ℓ + 1)) :
    Sum.elim c.domain.mark (fun j : Fin ℓ => L.y j.castSucc) ∘ finSumFinEquiv.symm =
      (dropAux (n := n + ℓ) (r := 1) L.curve.val).mark := by
  funext i
  obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := ℓ)).surjective i
  cases z with
  | inl a =>
    have h : Fin.castAdd 1 (finSumFinEquiv (Sum.inl a : Fin n ⊕ Fin ℓ)) =
        finSumFinEquiv (Sum.inl a : Fin n ⊕ Fin (ℓ + 1)) := by ext; simp
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, dropAux,
      ExtraMarks.curve, addMarks, h]
  | inr b =>
    have h : Fin.castAdd 1 (finSumFinEquiv (Sum.inr b : Fin n ⊕ Fin ℓ)) =
        finSumFinEquiv (Sum.inr b.castSucc : Fin n ⊕ Fin (ℓ + 1)) := by ext; simp
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, dropAux,
      ExtraMarks.curve, addMarks, h]

/-- Drop the last extra mark of `L1 : ExtraMarks c (ℓ + 1)` when `dropAux L1.curve.val` is stable. -/
private def dropLastExtra {c : StableMap J β g n} {ℓ : ℕ} (L : ExtraMarks c (ℓ + 1))
    (hs : IsStable (markedRelation g (n + ℓ)) (dropAux (n := n + ℓ) (r := 1) L.curve.val)) :
    ExtraMarks c ℓ where
  y := fun j => L.y j.castSucc
  legal := by
    rw [dropAux_mark_eq L]
    exact (dropAux (n := n + ℓ) (r := 1) L.curve.val).legal
  stable := by
    have hleg : legalMarks c.domain.curve.ν
        (Sum.elim c.domain.mark (fun j : Fin ℓ => L.y j.castSucc) ∘ finSumFinEquiv.symm) := by
      rw [dropAux_mark_eq L]
      exact (dropAux (n := n + ℓ) (r := 1) L.curve.val).legal
    have heq : addMarks c.domain ℓ (fun j => L.y j.castSucc) hleg =
        dropAux (n := n + ℓ) (r := 1) L.curve.val :=
      ChoiceForget.Remark.markedCurve_ext rfl (heq_of_eq (dropAux_mark_eq L))
    rw [heq]
    exact hs

private lemma dropLastExtra_curve_val {c : StableMap J β g n} {ℓ : ℕ} (L : ExtraMarks c (ℓ + 1))
    (hs : IsStable (markedRelation g (n + ℓ)) (dropAux (n := n + ℓ) (r := 1) L.curve.val)) :
    (dropLastExtra L hs).curve.val = dropAux (n := n + ℓ) (r := 1) L.curve.val :=
  ChoiceForget.Remark.markedCurve_ext rfl (heq_of_eq (dropAux_mark_eq L))

/-- Forward direction: `forgottenBall D a (addOneRig ρ y₀) δ ⊆ forgottenBall D a ρ ε`. -/
private lemma forgottenBall_add_forward (M : ClosedSymplectic E X) (D : GraphMetrics X)
    (hDM : D.DMCompatible)
    (hReord : ∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ))
    {J : TameJ M} {β : H₂ X} {g n : ℕ}
    (a : StableMap J β g n) (ρ : DM.Rigidification a.domain)
    (y₀ : a.domain.curve.C) (hy₀ : y₀ ∉ a.domain.curve.nodes)
    (hy₀m : y₀ ∉ Set.range (rigidCentre a ρ).curve.val.mark)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      forgottenBall D a (addOneRig ρ y₀ hy₀ hy₀m) δ ⊆ forgottenBall D a ρ ε := by
  let ρ' := addOneRig ρ y₀ hy₀ hy₀m
  have hsr : stableRange g (n + ρ.ℓ) := stableRange_of_rigid _ ρ.rigid
  have hsr1 : stableRange g (n + ρ.ℓ + 1) := by unfold stableRange at hsr ⊢; omega
  obtain ⟨⟨A, hA⟩, hcf⟩ := hDM
  have hDM' : ((∃ A : DM.CurveCharts, ∀ g k (h : DM.stableRange g k),
      DM.atlasComparison D.curves (A g k h) ∧ DM.lastSectionComparison D.curves g k) ∧
      ContinuousFibres D.curves) :=
    ⟨⟨A, fun g k h => ⟨(hA g k h).2.1, (hA g k h).2.2.1⟩⟩, hcf⟩
  obtain ⟨G, hGcont, hGeval⟩ := (ChoiceForget.proved D.curves hDM' hReord).1 g (n + ρ.ℓ) hsr
  obtain ⟨η, hηpos, hηle, hηforbid⟩ := exists_eta_forbidding_unstable M D hcf J a ρ hε
  have hcompP1 : @CompactSpace (PointedClasses g (n + ρ.ℓ + 1))
      (D.curves.points g (n + ρ.ℓ + 1)).toUniformSpace.toTopologicalSpace :=
    (hA g (n + ρ.ℓ + 1) hsr1).2.1.2.2.1
  obtain ⟨δ, hδ, huc⟩ := exists_delta_of_continuous_prod M D hcompP1 G hGcont hηpos
  -- Compute `(Prod.map id G) '' (rigidCentre a ρ').image = (rigidCentre a ρ).image`.
  have hG_centre : ∀ w : a.domain.curve.C,
      G (intoUniversal (rigidCentre a ρ').curve w) = intoUniversal (rigidCentre a ρ).curve w := by
    intro w
    let e_iso : MarkedCurve.Iso (dropAux (n := n + ρ.ℓ) (r := 1) (rigidCentre a ρ').curve.val)
        (rigidCentre a ρ).curve.val :=
      { lift := Diffeomorph.refl 𝓘(ℂ, ℂ) a.domain.curve.N ω
        hom := Equiv.refl a.domain.curve.C
        hom_ν := fun _ => rfl
        hom_mark := fun i => by
          have h := congrFun (dropAux_mark_eq (rigidCentre a ρ')) i
          change (dropAux (n := n + ρ.ℓ) (r := 1) (rigidCentre a ρ').curve.val).mark i = _
          rw [← h]
          obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := ρ.ℓ)).surjective i
          cases z <;> simp [rigidCentre, ExtraMarks.curve, addMarks, ρ', addOneRig, Fin.snoc_castSucc] }
    let s₀ : Stabilization (n := n + ρ.ℓ) (r := 1) (rigidCentre a ρ').curve.val :=
      { range_ok := hsr
        target := (rigidCentre a ρ).curve
        contract := id
        contracts := Contraction.iso e_iso }
    exact hGeval (rigidCentre a ρ').curve s₀ w
  have ha_img : (Prod.map id G) '' (rigidCentre a ρ').image = (rigidCentre a ρ).image := by
    ext p
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨w, Prod.ext rfl (hG_centre w).symm⟩
    · rintro ⟨w, rfl⟩
      exact ⟨(a.u w, intoUniversal (rigidCentre a ρ').curve w), ⟨w, rfl⟩,
        Prod.ext rfl (hG_centre w)⟩
  refine ⟨δ, hδ, ?_⟩
  rintro x ⟨c, rfl, L', hclose'⟩
  letI : MetricSpace (X × PointedClasses g (n + ρ.ℓ)) := D.product g (n + ρ.ℓ)
  letI : MetricSpace (X × PointedClasses g (n + ρ.ℓ + 1)) := D.product g (n + ρ.ℓ + 1)
  have himg_close : graphClose ((Prod.map id G) '' L'.image) (rigidCentre a ρ).image η := by
    rw [← ha_img]
    exact graphClose_image_of_uniform huc hclose'
  -- Obtain a one-step stabilization `s` of `L'.curve`.
  obtain ⟨s⟩ := exists_stabilization hsr (hA g (n + ρ.ℓ) hsr).2.2.1 L'.curve
  -- Show `dropAux L'.curve.val` MUST be stable; otherwise `s` collapses an unstable rational
  -- component of `c.domain`, contradicting `hηforbid`.
  have hst_drop : IsStable (markedRelation g (n + ρ.ℓ))
      (dropAux (n := n + ρ.ℓ) (r := 1) L'.curve.val) := by
    by_contra hns
    have hE := (singleForgetReduction g (n + ρ.ℓ) hsr L'.curve s).2 hns
    -- The collapsed component `K := ConnectedComponents.mk (lastLift L'.curve)` is unstable in `dropAux`.
    have hK_drop : unstableRational (dropAux (n := n + ρ.ℓ) (r := 1) L'.curve.val)
        (ConnectedComponents.mk (lastLift L'.curve)) := by
      -- Since `s.contracts` is not an iso, its first step collapses `K`.
      have hsc_step : ∃ B₁ p₁, ContractsOne (dropAux (n := n + ρ.ℓ) (r := 1) L'.curve.val) B₁ p₁ := by
        generalize hp_eq : s.contract = p
        have hc : Contraction (dropAux (n := n + ρ.ℓ) (r := 1) L'.curve.val) s.target.val p :=
          hp_eq ▸ s.contracts
        cases hc with
        | iso e =>
          exact absurd (IsStable.congr _ (markedIso_symm (markedIso_iff_nonemptyIso.mpr ⟨e⟩))
            s.target.property) hns
        | step hp _ => exact ⟨_, _, hp⟩
      obtain ⟨_, _, hp⟩ := hsc_step
      obtain ⟨-, -, K, hK, -⟩ := hp
      have hlast_eq : ConnectedComponents.mk (lastLift L'.curve) = K := by
        by_contra hne
        have hsub : specialOn L'.curve.val K ⊆
            specialOn (dropAux (n := n + ρ.ℓ) (r := 1) L'.curve.val) K := by
          intro w hw
          rcases ImplicitAtlas.Full.DM.Impl.ForgetReduction.special_dropAux
              L'.curve.val K (lastLift L'.curve) (lastLift_ν L'.curve) w hw with h | h
          · exact absurd (h ▸ hw.1) hne
          · exact h
        exact noUnstableRational_of_isStable g (n + ρ.ℓ + 1) L'.curve.val L'.curve.property K
          ⟨hK.1, hK.2.1.subset hsub, (Set.ncard_le_ncard hsub hK.2.1).trans hK.2.2⟩
      rwa [hlast_eq]
    -- Hence `K` is also unstable in `c.domain` (fewer marks!).
    have hK_dom : unstableRational c.domain (ConnectedComponents.mk (lastLift L'.curve)) := by
      have hsub : specialOn c.domain (ConnectedComponents.mk (lastLift L'.curve)) ⊆
          specialOn (dropAux (n := n + ρ.ℓ) (r := 1) L'.curve.val)
            (ConnectedComponents.mk (lastLift L'.curve)) := by
        rintro w ⟨hwK, hbr | ⟨i, hi⟩⟩
        · exact ⟨hwK, Or.inl hbr⟩
        · refine ⟨hwK, Or.inr ⟨Fin.castAdd ρ.ℓ i, ?_⟩⟩
          change L'.curve.val.mark (Fin.castAdd 1 (Fin.castAdd ρ.ℓ i)) = c.domain.curve.ν w
          have h : Fin.castAdd 1 (Fin.castAdd ρ.ℓ i) =
              finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin (ρ.ℓ + 1)) := by ext; simp
          rw [h]
          change Sum.elim c.domain.mark L'.y
            (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin (ρ.ℓ + 1)))) = c.domain.curve.ν w
          simpa using hi
      exact ⟨hK_drop.1, hK_drop.2.1.subset hsub,
        (Set.ncard_le_ncard hsub hK_drop.2.1).trans hK_drop.2.2⟩
    -- Every `z ∈ K` maps to the SAME `q₀ := G (intoUniversal L'.curve (c.domain.curve.ν (lastLift L'.curve)))`.
    let q₀ : PointedClasses g (n + ρ.ℓ) :=
      G (intoUniversal L'.curve (c.domain.curve.ν (lastLift L'.curve)))
    refine hηforbid c (ConnectedComponents.mk (lastLift L'.curve)) hK_dom q₀ fun z hzK => ?_
    have hz_br : z ∈ lastBranch L'.curve := ConnectedComponents.coe_eq_coe'.mp hzK
    have hsc_eq : s.contract (c.domain.curve.ν z) =
        s.contract (c.domain.curve.ν (lastLift L'.curve)) :=
      (hE.1 _ _).2 (Or.inr ⟨⟨z, hz_br, rfl⟩, ⟨lastLift L'.curve, mem_connectedComponent, rfl⟩⟩)
    have hG_eq : G (intoUniversal L'.curve (c.domain.curve.ν z)) = q₀ := by
      rw [hGeval L'.curve s, hsc_eq, ← hGeval L'.curve s]
    have hmem : (c.u (c.domain.curve.ν z), q₀) ∈ (Prod.map id G) '' L'.image :=
      ⟨(c.u (c.domain.curve.ν z), intoUniversal L'.curve (c.domain.curve.ν z)),
        ⟨c.domain.curve.ν z, rfl⟩, Prod.ext rfl hG_eq⟩
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ := himg_close.1 _ hmem
    exact ⟨v, hv⟩
  -- Since `dropAux L'.curve.val` is stable, `dropLastExtra L' hst_drop` has image `(Prod.map id G) '' L'.image`.
  let L : ExtraMarks c ρ.ℓ := dropLastExtra L' hst_drop
  obtain ⟨e_iso, he_iso⟩ := (singleForgetReduction g (n + ρ.ℓ) hsr L'.curve s).1 hst_drop
  have hL_img : L.image = (Prod.map id G) '' L'.image := by
    have heq_u : ∀ w : c.domain.curve.C,
        intoUniversal L.curve w = G (intoUniversal L'.curve w) := fun w => by
      rw [hGeval L'.curve s w, ← he_iso w]
      let hiso : MarkedCurve.Iso L.curve.val s.target.val :=
        { lift := e_iso.lift
          hom := e_iso.hom
          hom_ν := e_iso.hom_ν
          hom_mark := fun i => by
            have h := congrFun (dropAux_mark_eq L') i
            change e_iso.hom ((Sum.elim c.domain.mark (fun j : Fin ρ.ℓ => L'.y j.castSucc) ∘ finSumFinEquiv.symm) i) = _
            rw [h]
            exact e_iso.hom_mark i }
      exact Quotient.sound (s := DM.UniversalCurve.setoid (markedRelation g (n + ρ.ℓ)))
        (a := ⟨L.curve, w⟩) (b := ⟨s.target, hiso.hom w⟩)
        ⟨hiso.hom, ⟨hiso, rfl⟩, hiso.hom_mark, rfl⟩
    ext p
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨(c.u w, intoUniversal L'.curve w), ⟨w, rfl⟩, Prod.ext rfl (heq_u w).symm⟩
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨w, Prod.ext rfl (heq_u w)⟩
  refine ⟨c, rfl, L, ?_⟩
  show graphClose L.image (rigidCentre a ρ).image ε
  rw [hL_img]
  exact ⟨fun p hp => let ⟨q, hq, hlt⟩ := himg_close.1 p hp; ⟨q, hq, lt_of_lt_of_le hlt hηle⟩,
         fun q hq => let ⟨p, hp, hlt⟩ := himg_close.2 q hq; ⟨p, hp, lt_of_lt_of_le hlt hηle⟩⟩

/-- Backward direction: `forgottenBall D a ρ δ ⊆ forgottenBall D a (addOneRig ρ y₀) ε`. -/
private lemma forgottenBall_add_backward (M : ClosedSymplectic E X) (D : GraphMetrics X)
    (hDM : D.DMCompatible)
    (hReord : ∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ))
    {J : TameJ M} {β : H₂ X} {g n : ℕ}
    (a : StableMap J β g n) (ρ : DM.Rigidification a.domain)
    (y₀ : a.domain.curve.C) (hy₀ : y₀ ∉ a.domain.curve.nodes)
    (hy₀m : y₀ ∉ Set.range (rigidCentre a ρ).curve.val.mark)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      forgottenBall D a ρ δ ⊆ forgottenBall D a (addOneRig ρ y₀ hy₀ hy₀m) ε := by
  classical
  let ρ' := addOneRig ρ y₀ hy₀ hy₀m
  have hsr : stableRange g (n + ρ.ℓ) := stableRange_of_rigid _ ρ.rigid
  obtain ⟨⟨A, hA⟩, hcf⟩ := hDM
  have hDM' : ((∃ A : DM.CurveCharts, ∀ g k (h : DM.stableRange g k),
      DM.atlasComparison D.curves (A g k h) ∧ DM.lastSectionComparison D.curves g k) ∧
      ContinuousFibres D.curves) :=
    ⟨⟨A, fun g k h => ⟨(hA g k h).2.1, (hA g k h).2.2.1⟩⟩, hcf⟩
  have hadd := ChoiceAddMark.proved D.curves hDM' hReord g (n + ρ.ℓ) hsr
    (rigidCentre a ρ).curve ρ.rigid y₀
  have hprod_tendsto : ∀ {k : ℕ} {u : ℕ → X} {q : ℕ → PointedClasses g k}
      {u₀ : X} {q₀ : PointedClasses g k},
      Tendsto u atTop (𝓝 u₀) →
      (letI := D.curves.points g k; Tendsto q atTop (𝓝 q₀)) →
      (letI := D.product g k; Tendsto (fun j => (u j, q j)) atTop (𝓝 (u₀, q₀))) := by
    intro k u q u₀ q₀ hu hq
    letI : MetricSpace (PointedClasses g k) := D.curves.points g k
    have htop := D.compatible g k
    have h1 : Tendsto (fun j => (u j, q j)) atTop (𝓝 (u₀, q₀)) :=
      Filter.Tendsto.prod_mk_nhds hu hq
    change @Tendsto _ _ _ _ (@nhds _ (graphMetricTopology (D.product g k)) (u₀, q₀))
    rwa [htop]
  have hfst_cont : ∀ k, @Continuous (X × PointedClasses g k) X
      (D.product g k).toUniformSpace.toTopologicalSpace _ Prod.fst := fun k => by
    letI : MetricSpace (PointedClasses g k) := D.curves.points g k
    change @Continuous _ _ (graphMetricTopology (D.product g k)) _ Prod.fst
    rw [D.compatible g k]
    exact continuous_fst
  have hsnd_cont : ∀ k, @Continuous (X × PointedClasses g k) (PointedClasses g k)
      (D.product g k).toUniformSpace.toTopologicalSpace
      (D.curves.points g k).toUniformSpace.toTopologicalSpace Prod.snd := fun k => by
    letI : MetricSpace (PointedClasses g k) := D.curves.points g k
    change @Continuous _ _ (graphMetricTopology (D.product g k)) _ Prod.snd
    rw [D.compatible g k]
    exact continuous_snd
  by_contra hno
  push_neg at hno
  have hseq : ∀ k : ℕ, ∃ (c : StableMap J β g n) (L : ExtraMarks c ρ.ℓ),
      ExtraMarks.close D L (rigidCentre a ρ) (1 / ((k : ℝ) + 1)) ∧
      c.classOf ∉ forgottenBall D a ρ' ε := by
    intro k
    obtain ⟨x, hx1, hx2⟩ := Set.not_subset.mp (hno (1 / ((k : ℝ) + 1)) (by positivity))
    obtain ⟨c, rfl, L, hL⟩ := hx1
    exact ⟨c, L, hL, hx2⟩
  choose c L hclose hnotmem using hseq
  -- Pick `z k` converging to `y₀` along `(c k, L k)`.
  have hz_ex : ∀ k : ℕ, ∃ z : (c k).domain.curve.C,
      letI := D.product g (n + ρ.ℓ)
      dist (a.u y₀, intoUniversal (rigidCentre a ρ).curve y₀)
        ((c k).u z, intoUniversal (L k).curve z) < 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := (hclose k).2 _ ⟨y₀, rfl⟩
    exact ⟨z, hz⟩
  choose z hz_dist using hz_ex
  have hinv0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hz_lim : letI := D.curves.points g (n + ρ.ℓ)
      Tendsto (fun k => intoUniversal (L k).curve (z k)) atTop
        (𝓝 (intoUniversal (rigidCentre a ρ).curve y₀)) := by
    have hprod : letI := D.product g (n + ρ.ℓ)
        Tendsto (fun k => ((c k).u (z k), intoUniversal (L k).curve (z k))) atTop
          (𝓝 (a.u y₀, intoUniversal (rigidCentre a ρ).curve y₀)) := by
      letI : MetricSpace (X × PointedClasses g (n + ρ.ℓ)) := D.product g (n + ρ.ℓ)
      rw [Metric.tendsto_nhds]
      intro r hr
      filter_upwards [hinv0.eventually (Iio_mem_nhds hr)] with k hk
      rw [dist_comm]
      exact (hz_dist k).trans hk
    letI : MetricSpace (PointedClasses g (n + ρ.ℓ)) := D.curves.points g (n + ρ.ℓ)
    exact (@Continuous.tendsto _ _ (D.product g (n + ρ.ℓ)).toUniformSpace.toTopologicalSpace _ _
      (hsnd_cont (n + ρ.ℓ)) _).comp hprod
  -- By `ChoiceAddMark.proved.1`, eventually `z k` is smooth and unmarked on `(L k).curve`.
  have hz_ev := (hadd y₀ hy₀ hy₀m (fun k => (L k).curve) z z hz_lim hz_lim).1
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hz_ev
  -- Shift indices by `K₀` so `z'` is everywhere smooth and unmarked.
  let c' : ℕ → StableMap J β g n := fun k => c (k + K₀)
  let L' : ∀ k, ExtraMarks (c' k) ρ.ℓ := fun k => L (k + K₀)
  let z' : ∀ k, (c' k).domain.curve.C := fun k => z (k + K₀)
  have hz'_ok : ∀ k, z' k ∉ (L' k).curve.val.curve.nodes ∧ z' k ∉ Set.range (L' k).curve.val.mark :=
    fun k => hK₀ (k + K₀) (Nat.le_add_left K₀ k)
  let L1 : ∀ k, ExtraMarks (c' k) (ρ.ℓ + 1) :=
    fun k => addOneExtra (L' k) (z' k) (hz'_ok k).1 (hz'_ok k).2
  have hsnoc_mark : ∀ {Γ : MarkedCurve g n} {ℓ : ℕ} {y : Fin ℓ → Γ.curve.C}
      {hy : legalMarks Γ.curve.ν (Sum.elim Γ.mark y ∘ finSumFinEquiv.symm)}
      (hs : IsStable (markedRelation g (n + ℓ)) (addMarks Γ ℓ y hy))
      (y₁ : Γ.curve.C) (hy₁ : y₁ ∉ Γ.curve.nodes)
      (hy₁m : y₁ ∉ Set.range (addMarks Γ ℓ y hy).mark) (i : Fin (n + (ℓ + 1))),
      (Sum.elim Γ.mark (Fin.snoc (α := fun _ => Γ.curve.C) y y₁) ∘ finSumFinEquiv.symm) i =
        (addMark ⟨addMarks Γ ℓ y hy, hs⟩ y₁ hy₁ hy₁m).mark i := by
    intro Γ ℓ y hy hs y₁ hy₁ hy₁m i
    induction i using Fin.lastCases with
    | last =>
      change Sum.elim Γ.mark (Fin.snoc (α := fun _ => Γ.curve.C) y y₁)
          (finSumFinEquiv.symm (Fin.last (n + ℓ))) =
        Fin.snoc (α := fun _ => Γ.curve.C) (addMarks Γ ℓ y hy).mark y₁ (Fin.last (n + ℓ))
      rw [Fin.snoc_last]
      have hlast : Fin.last (n + ℓ) = Fin.natAdd n (Fin.last ℓ) := by
        ext; simp [Fin.last, Fin.natAdd]
      rw [hlast, finSumFinEquiv_symm_apply_natAdd]
      simp [Fin.snoc_last]
    | cast j =>
      change Sum.elim Γ.mark (Fin.snoc (α := fun _ => Γ.curve.C) y y₁)
          (finSumFinEquiv.symm j.castSucc) =
        Fin.snoc (α := fun _ => Γ.curve.C) (addMarks Γ ℓ y hy).mark y₁ j.castSucc
      rw [Fin.snoc_castSucc]
      obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := ℓ)).surjective j
      cases z with
      | inl a' =>
        have hcast : (finSumFinEquiv (Sum.inl a' : Fin n ⊕ Fin ℓ)).castSucc =
            Fin.castAdd (ℓ + 1) a' := by ext; simp
        rw [hcast, finSumFinEquiv_symm_apply_castAdd]
        simp [addMarks]
      | inr b' =>
        have hcast : (finSumFinEquiv (Sum.inr b' : Fin n ⊕ Fin ℓ)).castSucc =
            Fin.natAdd n b'.castSucc := by ext; simp
        rw [hcast, finSumFinEquiv_symm_apply_natAdd]
        simp [addMarks, Fin.snoc_castSucc]
  have hL1_pt : ∀ k (w : (c' k).domain.curve.C),
      intoUniversal (L1 k).curve w =
        intoUniversal ⟨addMark (L' k).curve (z' k) (hz'_ok k).1 (hz'_ok k).2,
          stable_addMark (L' k).curve (z' k) (hz'_ok k).1 (hz'_ok k).2⟩ w := fun k w =>
    intoUniversal_of_eq_mark (fun i => hsnoc_mark (L' k).stable (z' k) (hz'_ok k).1 (hz'_ok k).2 i) w
  have hρ'_pt : ∀ (v : a.domain.curve.C),
      intoUniversal (rigidCentre a ρ').curve v =
        intoUniversal ⟨addMark (rigidCentre a ρ).curve y₀ hy₀ hy₀m,
          stable_addMark (rigidCentre a ρ).curve y₀ hy₀ hy₀m⟩ v := fun v =>
    intoUniversal_of_eq_mark (fun i => hsnoc_mark ρ.stable y₀ hy₀ hy₀m i) v
  -- For every `k`, `¬ ExtraMarks.close D (L1 k) (rigidCentre a ρ') ε`.
  have hnotclose : ∀ k, ¬ ExtraMarks.close D (L1 k) (rigidCentre a ρ') ε :=
    fun k h => hnotmem (k + K₀) ⟨c' k, rfl, L1 k, h⟩
  -- Split into Left failure vs Right failure; one occurs infinitely often.
  letI : MetricSpace (X × PointedClasses g (n + (ρ.ℓ + 1))) := D.product g (n + (ρ.ℓ + 1))
  letI : MetricSpace (X × PointedClasses g (n + ρ'.ℓ)) := D.product g (n + ρ'.ℓ)
  have hfail : ∀ k,
      (∃ w : (c' k).domain.curve.C, ∀ v : a.domain.curve.C,
        ε ≤ dist ((c' k).u w, intoUniversal (L1 k).curve w)
          (a.u v, intoUniversal (rigidCentre a ρ').curve v)) ∨
      (∃ v : a.domain.curve.C, ∀ w : (c' k).domain.curve.C,
        ε ≤ dist (a.u v, intoUniversal (rigidCentre a ρ').curve v)
          ((c' k).u w, intoUniversal (L1 k).curve w)) := by
    intro k
    have h := hnotclose k
    unfold ExtraMarks.close graphClose at h
    push_neg at h
    by_cases h1 : ∃ p ∈ (L1 k).image, ∀ q ∈ (rigidCentre a ρ').image, ε ≤ dist p q
    · obtain ⟨_, ⟨w, rfl⟩, hw⟩ := h1
      exact Or.inl ⟨w, fun v => hw _ ⟨v, rfl⟩⟩
    · push_neg at h1
      obtain ⟨_, ⟨v, rfl⟩, hv⟩ := h h1
      exact Or.inr ⟨v, fun w => hv _ ⟨w, rfl⟩⟩
  have hz'_lim : letI := D.curves.points g (n + ρ.ℓ)
      Tendsto (fun k => intoUniversal (L' k).curve (z' k)) atTop
        (𝓝 (intoUniversal (rigidCentre a ρ).curve y₀)) :=
    hz_lim.comp (tendsto_add_atTop_nat K₀)
  have hclose' : ∀ k, ExtraMarks.close D (L' k) (rigidCentre a ρ) (1 / ((k : ℝ) + 1)) := fun k => by
    have hle : (1 : ℝ) / (((k + K₀ : ℕ) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
      gcongr; exact_mod_cast Nat.le_add_right k K₀
    exact ⟨fun p hp => let ⟨q, hq, hlt⟩ := (hclose (k + K₀)).1 p hp; ⟨q, hq, lt_of_lt_of_le hlt hle⟩,
           fun q hq => let ⟨p, hp, hlt⟩ := (hclose (k + K₀)).2 q hq; ⟨p, hp, lt_of_lt_of_le hlt hle⟩⟩
  -- Case split on whether Left failure happens frequently.
  by_cases hfreq : ∃ᶠ k in atTop,
      ∃ w : (c' k).domain.curve.C, ∀ v : a.domain.curve.C,
        ε ≤ dist ((c' k).u w, intoUniversal (L1 k).curve w)
          (a.u v, intoUniversal (rigidCentre a ρ').curve v)
  · -- Left failure on a strictly increasing subsequence `φ`.
    obtain ⟨φ, hφ_mono, hφ_fail⟩ := Filter.extraction_of_frequently_atTop hfreq
    choose w hw_fail using hφ_fail
    have hv_ex : ∀ j, ∃ v : a.domain.curve.C,
        letI := D.product g (n + ρ.ℓ)
        dist ((c' (φ j)).u (w j), intoUniversal (L' (φ j)).curve (w j))
          (a.u v, intoUniversal (rigidCentre a ρ).curve v) < 1 / ((φ j : ℝ) + 1) := by
      intro j
      obtain ⟨_, ⟨v, rfl⟩, hv⟩ := (hclose' (φ j)).1 _ ⟨w j, rfl⟩
      exact ⟨v, hv⟩
    choose v hv_dist using hv_ex
    have hsub_ex : ∃ (v₀ : a.domain.curve.C) (ψ : ℕ → ℕ), StrictMono ψ ∧
        (letI := D.product g (n + ρ.ℓ)
         Tendsto (fun j => (a.u (v (ψ j)), intoUniversal (rigidCentre a ρ).curve (v (ψ j))))
           atTop (𝓝 (a.u v₀, intoUniversal (rigidCentre a ρ).curve v₀))) := by
      letI : MetricSpace (X × PointedClasses g (n + ρ.ℓ)) := D.product g (n + ρ.ℓ)
      have hcompρ : IsCompact (rigidCentre a ρ).image := (rigidCentre a ρ).image_compact D hcf
      obtain ⟨p₀, hp₀, ψ, hψ_mono, hψ_lim⟩ :=
        hcompρ.tendsto_subseq (fun j => (⟨v j, rfl⟩ :
          (a.u (v j), intoUniversal (rigidCentre a ρ).curve (v j)) ∈ (rigidCentre a ρ).image))
      obtain ⟨v₀, rfl⟩ := hp₀
      exact ⟨v₀, ψ, hψ_mono, hψ_lim⟩
    obtain ⟨v₀, ψ, hψ_mono, hψ_lim⟩ := hsub_ex
    have hφψ_top : Tendsto (fun j => φ (ψ j)) atTop atTop :=
      hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop
    have hw_prod_lim : letI := D.product g (n + ρ.ℓ)
        Tendsto (fun j => ((c' (φ (ψ j))).u (w (ψ j)), intoUniversal (L' (φ (ψ j))).curve (w (ψ j))))
          atTop (𝓝 (a.u v₀, intoUniversal (rigidCentre a ρ).curve v₀)) := by
      letI : MetricSpace (X × PointedClasses g (n + ρ.ℓ)) := D.product g (n + ρ.ℓ)
      rw [Metric.tendsto_nhds]
      intro r hr
      have h1 := (Metric.tendsto_nhds.mp hψ_lim) (r / 2) (half_pos hr)
      have h2 := (hinv0.comp hφψ_top).eventually (Iio_mem_nhds (half_pos hr))
      filter_upwards [h1, h2] with j hj1 hj2
      calc dist ((c' (φ (ψ j))).u (w (ψ j)), intoUniversal (L' (φ (ψ j))).curve (w (ψ j)))
              (a.u v₀, intoUniversal (rigidCentre a ρ).curve v₀)
          ≤ dist ((c' (φ (ψ j))).u (w (ψ j)), intoUniversal (L' (φ (ψ j))).curve (w (ψ j)))
              (a.u (v (ψ j)), intoUniversal (rigidCentre a ρ).curve (v (ψ j))) +
            dist (a.u (v (ψ j)), intoUniversal (rigidCentre a ρ).curve (v (ψ j)))
              (a.u v₀, intoUniversal (rigidCentre a ρ).curve v₀) := dist_triangle _ _ _
        _ < 1 / ((φ (ψ j) : ℝ) + 1) + r / 2 := add_lt_add (hv_dist (ψ j)) hj1
        _ < r / 2 + r / 2 := add_lt_add_right hj2 _
        _ = r := add_halves r
    have hw_u : Tendsto (fun j => (c' (φ (ψ j))).u (w (ψ j))) atTop (𝓝 (a.u v₀)) :=
      (@Continuous.tendsto _ _ (D.product g (n + ρ.ℓ)).toUniformSpace.toTopologicalSpace _ _
        (hfst_cont (n + ρ.ℓ)) _).comp hw_prod_lim
    have hw_q : letI := D.curves.points g (n + ρ.ℓ)
        Tendsto (fun j => intoUniversal (L' (φ (ψ j))).curve (w (ψ j))) atTop
          (𝓝 (intoUniversal (rigidCentre a ρ).curve v₀)) :=
      (@Continuous.tendsto _ _ (D.product g (n + ρ.ℓ)).toUniformSpace.toTopologicalSpace
        (D.curves.points g (n + ρ.ℓ)).toUniformSpace.toTopologicalSpace _
        (hsnd_cont (n + ρ.ℓ)) _).comp hw_prod_lim
    have hz_sub : letI := D.curves.points g (n + ρ.ℓ)
        Tendsto (fun j => intoUniversal (L' (φ (ψ j))).curve (z' (φ (ψ j)))) atTop
          (𝓝 (intoUniversal (rigidCentre a ρ).curve y₀)) :=
      hz'_lim.comp hφψ_top
    have hw_q1 : letI := D.curves.points g (n + (ρ.ℓ + 1))
        Tendsto (fun j => intoUniversal (L1 (φ (ψ j))).curve (w (ψ j))) atTop
          (𝓝 (intoUniversal (rigidCentre a ρ').curve v₀)) := by
      have h := (hadd v₀ hy₀ hy₀m (fun j => (L' (φ (ψ j))).curve)
        (fun j => z' (φ (ψ j))) (fun j => w (ψ j)) hz_sub hw_q).2 (fun j => hz'_ok (φ (ψ j)))
      simpa only [hL1_pt, hρ'_pt] using h
    have hw_prod1 : Tendsto (fun j => ((c' (φ (ψ j))).u (w (ψ j)),
        intoUniversal (L1 (φ (ψ j))).curve (w (ψ j)))) atTop
        (𝓝 (a.u v₀, intoUniversal (rigidCentre a ρ').curve v₀)) :=
      hprod_tendsto hw_u hw_q1
    obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp hw_prod1 ε hε).exists
    exact not_lt_of_ge (hw_fail (ψ j) v₀) hj
  · -- Right failure happens eventually (hence on a subsequence).
    rw [Filter.not_frequently] at hfreq
    have hfreqR : ∃ᶠ k in atTop,
        ∃ v : a.domain.curve.C, ∀ w : (c' k).domain.curve.C,
          ε ≤ dist (a.u v, intoUniversal (rigidCentre a ρ').curve v)
            ((c' k).u w, intoUniversal (L1 k).curve w) := by
      refine (hfreq.mono fun k hk => ?_).frequently
      exact (hfail k).resolve_left hk
    obtain ⟨φ, hφ_mono, hφ_fail⟩ := Filter.extraction_of_frequently_atTop hfreqR
    choose v hv_fail using hφ_fail
    have hcompρ' : IsCompact (rigidCentre a ρ').image := (rigidCentre a ρ').image_compact D hcf
    obtain ⟨p₀, hp₀, ψ, hψ_mono, hψ_lim⟩ :=
      hcompρ'.tendsto_subseq (fun j => (⟨v j, rfl⟩ : (a.u (v j), intoUniversal (rigidCentre a ρ').curve (v j)) ∈ (rigidCentre a ρ').image))
    obtain ⟨v₀, rfl⟩ := hp₀
    have hφψ_top : Tendsto (fun j => φ (ψ j)) atTop atTop :=
      hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop
    have hw_ex : ∀ j, ∃ w : (c' (φ (ψ j))).domain.curve.C,
        letI := D.product g (n + ρ.ℓ)
        dist (a.u v₀, intoUniversal (rigidCentre a ρ).curve v₀)
          ((c' (φ (ψ j))).u w, intoUniversal (L' (φ (ψ j))).curve w) <
          1 / ((φ (ψ j) : ℝ) + 1) := by
      intro j
      obtain ⟨_, ⟨w, rfl⟩, hw⟩ := (hclose' (φ (ψ j))).2 _ ⟨v₀, rfl⟩
      exact ⟨w, hw⟩
    choose w hw_dist using hw_ex
    have hw_prod_lim : letI := D.product g (n + ρ.ℓ)
        Tendsto (fun j => ((c' (φ (ψ j))).u (w j), intoUniversal (L' (φ (ψ j))).curve (w j)))
          atTop (𝓝 (a.u v₀, intoUniversal (rigidCentre a ρ).curve v₀)) := by
      letI : MetricSpace (X × PointedClasses g (n + ρ.ℓ)) := D.product g (n + ρ.ℓ)
      rw [Metric.tendsto_nhds]
      intro r hr
      filter_upwards [(hinv0.comp hφψ_top).eventually (Iio_mem_nhds hr)] with j hj
      rw [dist_comm]
      exact (hw_dist j).trans hj
    have hw_u : Tendsto (fun j => (c' (φ (ψ j))).u (w j)) atTop (𝓝 (a.u v₀)) :=
      (@Continuous.tendsto _ _ (D.product g (n + ρ.ℓ)).toUniformSpace.toTopologicalSpace _ _
        (hfst_cont (n + ρ.ℓ)) _).comp hw_prod_lim
    have hw_q : letI := D.curves.points g (n + ρ.ℓ)
        Tendsto (fun j => intoUniversal (L' (φ (ψ j))).curve (w j)) atTop
          (𝓝 (intoUniversal (rigidCentre a ρ).curve v₀)) :=
      (@Continuous.tendsto _ _ (D.product g (n + ρ.ℓ)).toUniformSpace.toTopologicalSpace
        (D.curves.points g (n + ρ.ℓ)).toUniformSpace.toTopologicalSpace _
        (hsnd_cont (n + ρ.ℓ)) _).comp hw_prod_lim
    have hz_sub : letI := D.curves.points g (n + ρ.ℓ)
        Tendsto (fun j => intoUniversal (L' (φ (ψ j))).curve (z' (φ (ψ j)))) atTop
          (𝓝 (intoUniversal (rigidCentre a ρ).curve y₀)) :=
      hz'_lim.comp hφψ_top
    have hw_q1 : letI := D.curves.points g (n + (ρ.ℓ + 1))
        Tendsto (fun j => intoUniversal (L1 (φ (ψ j))).curve (w j)) atTop
          (𝓝 (intoUniversal (rigidCentre a ρ').curve v₀)) := by
      have h := (hadd v₀ hy₀ hy₀m (fun j => (L' (φ (ψ j))).curve)
        (fun j => z' (φ (ψ j))) w hz_sub hw_q).2 (fun j => hz'_ok (φ (ψ j)))
      simpa only [hL1_pt, hρ'_pt] using h
    have hw_prod1 : Tendsto (fun j => ((c' (φ (ψ j))).u (w j),
        intoUniversal (L1 (φ (ψ j))).curve (w j))) atTop
        (𝓝 (a.u v₀, intoUniversal (rigidCentre a ρ').curve v₀)) :=
      hprod_tendsto hw_u hw_q1
    have h1 := Metric.tendsto_nhds.mp hψ_lim (ε / 2) (half_pos hε)
    have h2 := Metric.tendsto_nhds.mp hw_prod1 (ε / 2) (half_pos hε)
    obtain ⟨j, hj1, hj2⟩ := (h1.and h2).exists
    have hlt : dist (a.u (v (ψ j)), intoUniversal (rigidCentre a ρ').curve (v (ψ j)))
        ((c' (φ (ψ j))).u (w j), intoUniversal (L1 (φ (ψ j))).curve (w j)) < ε := by
      calc dist (a.u (v (ψ j)), intoUniversal (rigidCentre a ρ').curve (v (ψ j)))
              ((c' (φ (ψ j))).u (w j), intoUniversal (L1 (φ (ψ j))).curve (w j))
          ≤ dist (a.u (v (ψ j)), intoUniversal (rigidCentre a ρ').curve (v (ψ j)))
              (a.u v₀, intoUniversal (rigidCentre a ρ').curve v₀) +
            dist (a.u v₀, intoUniversal (rigidCentre a ρ').curve v₀)
              ((c' (φ (ψ j))).u (w j), intoUniversal (L1 (φ (ψ j))).curve (w j)) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by rw [dist_comm (a.u v₀, _)]; exact add_lt_add hj1 hj2
        _ = ε := add_halves ε
    exact not_lt_of_ge (hv_fail (ψ j) (w j)) hlt

end AddOneMark

/-! ### Section 6: Assembly — arbitrary rigidifications and representatives -/

section Assembly

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  [ChartedSpace E X] {M : ClosedSymplectic E X} {J : TameJ M} {β : H₂ X} {g n : ℕ}

/-- Transport a rigidification along a `MarkedCurve.Iso`. -/
private def transportRig {A B : MarkedCurve g n} (e : MarkedCurve.Iso A B)
    (ρ : DM.Rigidification A) : DM.Rigidification B where
  ℓ := ρ.ℓ
  y := e.hom ∘ ρ.y
  hy := by
    have heq : Sum.elim B.mark (e.hom ∘ ρ.y) ∘ finSumFinEquiv.symm =
        e.hom ∘ (Sum.elim A.mark ρ.y ∘ finSumFinEquiv.symm) := by
      funext i
      obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := ρ.ℓ)).surjective i
      cases z <;> simp [e.hom_mark]
    rw [heq]
    exact legalMarks_map e.lift.toEquiv e.hom e.hom_ν ρ.hy
  rigid := by
    have hy' : legalMarks B.curve.ν (Sum.elim B.mark (e.hom ∘ ρ.y) ∘ finSumFinEquiv.symm) := by
      have heq : Sum.elim B.mark (e.hom ∘ ρ.y) ∘ finSumFinEquiv.symm =
          e.hom ∘ (Sum.elim A.mark ρ.y ∘ finSumFinEquiv.symm) := by
        funext i
        obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := ρ.ℓ)).surjective i
        cases z <;> simp [e.hom_mark]
      rw [heq]
      exact legalMarks_map e.lift.toEquiv e.hom e.hom_ν ρ.hy
    haveI : Subsingleton (automorphismGroup (markedRelation g (n + ρ.ℓ))
        (addMarks A ρ.ℓ ρ.y ρ.hy)) := ρ.rigid
    let e' : MarkedCurve.Iso (addMarks A ρ.ℓ ρ.y ρ.hy)
        (addMarks B ρ.ℓ (e.hom ∘ ρ.y) hy') :=
      { lift := e.lift
        hom := e.hom
        hom_ν := e.hom_ν
        hom_mark := fun i => by
          obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := ρ.ℓ)).surjective i
          cases z <;> simp [addMarks, e.hom_mark] }
    refine ⟨fun σ₁ σ₂ => ?_⟩
    have hconj : ∀ σ : automorphismGroup (markedRelation g (n + ρ.ℓ))
        (addMarks B ρ.ℓ (e.hom ∘ ρ.y) hy'),
        ∃ τ : automorphismGroup (markedRelation g (n + ρ.ℓ)) (addMarks A ρ.ℓ ρ.y ρ.hy),
          e'.hom.trans (σ.val.trans e'.hom.symm) = τ.val := fun σ => by
      obtain ⟨φ, hφ⟩ := iso_mem_iff.mp σ.property.1
      let ψ : MarkedCurve.Iso (addMarks A ρ.ℓ ρ.y ρ.hy) (addMarks A ρ.ℓ ρ.y ρ.hy) :=
        e'.trans (φ.trans e'.symm)
      refine ⟨⟨ψ.hom, ⟨⟨ψ, rfl⟩, ψ.hom_mark⟩⟩, ?_⟩
      ext z; simp [ψ, MarkedCurve.Iso.trans, MarkedCurve.Iso.symm, hφ]; rfl
    obtain ⟨τ₁, hτ₁⟩ := hconj σ₁
    obtain ⟨τ₂, hτ₂⟩ := hconj σ₂
    have heq := hτ₁.trans ((congrArg Subtype.val (Subsingleton.elim τ₁ τ₂)).trans hτ₂.symm)
    refine Subtype.ext ?_
    ext y
    have h1 := congrArg (fun f : Equiv.Perm A.curve.C => f (e'.hom.symm y)) heq
    change e'.hom.symm (σ₁.val (e'.hom (e'.hom.symm y))) =
      e'.hom.symm (σ₂.val (e'.hom (e'.hom.symm y))) at h1
    rw [Equiv.apply_symm_apply] at h1
    exact e'.hom.symm.injective h1

/-- Adding a finite list of smooth unmarked points to a rigidification preserves mutual cofinality. -/
private lemma add_list_cofinal (M : ClosedSymplectic E X) (D : GraphMetrics X)
    (hDM : D.DMCompatible)
    (hReord : ∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ))
    {J : TameJ M} {β : H₂ X} {g n : ℕ}
    (a : StableMap J β g n) (l : List a.domain.curve.C) :
    ∀ (ρ : DM.Rigidification a.domain),
      (∀ x ∈ l, x ∉ a.domain.curve.nodes ∧ x ∉ Set.range a.domain.mark) →
      ∃ ρ' : DM.Rigidification a.domain,
        Set.range ρ'.y = Set.range ρ.y ∪ {x | x ∈ l} ∧
        (∀ ε > 0, ∃ δ > 0, forgottenBall D a ρ' δ ⊆ forgottenBall D a ρ ε) ∧
        (∀ ε > 0, ∃ δ > 0, forgottenBall D a ρ δ ⊆ forgottenBall D a ρ' ε) := by
  induction l with
  | nil =>
    intro ρ _
    exact ⟨ρ, by simp, fun ε hε => ⟨ε, hε, Subset.rfl⟩, fun ε hε => ⟨ε, hε, Subset.rfl⟩⟩
  | cons x xs ih =>
    intro ρ hl
    have hx := hl x (List.mem_cons_self _ _)
    have hxs : ∀ y ∈ xs, y ∉ a.domain.curve.nodes ∧ y ∉ Set.range a.domain.mark :=
      fun y hy => hl y (List.mem_cons_of_mem _ hy)
    by_cases hmem : x ∈ Set.range ρ.y
    · obtain ⟨ρ', hrange, hfwd, hbwd⟩ := ih ρ hxs
      refine ⟨ρ', ?_, hfwd, hbwd⟩
      rw [hrange]
      ext z
      simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_cons]
      constructor
      · rintro (hz | hz)
        · exact Or.inl hz
        · exact Or.inr (Or.inr hz)
      · rintro (hz | rfl | hz)
        · exact Or.inl hz
        · exact Or.inl hmem
        · exact Or.inr hz
    · have hxm : x ∉ Set.range (rigidCentre a ρ).curve.val.mark := by
        rintro ⟨i, hi⟩
        obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := ρ.ℓ)).surjective i
        cases z with
        | inl i' => exact hx.2 ⟨i', by simpa [rigidCentre, ExtraMarks.curve, addMarks] using hi⟩
        | inr j' => exact hmem ⟨j', by simpa [rigidCentre, ExtraMarks.curve, addMarks] using hi⟩
      let ρ₁ := addOneRig ρ x hx.1 hxm
      have hrange₁ : Set.range ρ₁.y = Set.range ρ.y ∪ {x} := by
        ext z
        simp only [ρ₁, addOneRig, Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
        constructor
        · rintro ⟨i, rfl⟩
          induction i using Fin.lastCases with
          | last => exact Or.inr (Fin.snoc_last _ _)
          | cast j => exact Or.inl ⟨j, by simp [Fin.snoc_castSucc]⟩
        · rintro (⟨j, rfl⟩ | rfl)
          · exact ⟨j.castSucc, Fin.snoc_castSucc _ _ _⟩
          · exact ⟨Fin.last ρ.ℓ, Fin.snoc_last _ _⟩
      obtain ⟨ρ', hrange', hfwd', hbwd'⟩ := ih ρ₁ hxs
      refine ⟨ρ', ?_, ?_, ?_⟩
      · rw [hrange', hrange₁]
        ext z
        simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq, List.mem_cons]
        tauto
      · intro ε hε
        obtain ⟨η, hη, h1⟩ := forgottenBall_add_forward M D hDM hReord a ρ x hx.1 hxm hε
        obtain ⟨δ, hδ, h2⟩ := hfwd' η hη
        exact ⟨δ, hδ, h2.trans h1⟩
      · intro ε hε
        obtain ⟨η, hη, h1⟩ := hbwd' ε hε
        obtain ⟨δ, hδ, h2⟩ := forgottenBall_add_backward M D hDM hReord a ρ x hx.1 hxm hη
        exact ⟨δ, hδ, h2.trans h1⟩

/-- Two rigidifications with the same set of extra marks have the same length and differ by a
permutation of `Fin ℓ`. -/
private lemma forgottenBall_of_same_range (M : ClosedSymplectic E X) (D : GraphMetrics X)
    (hDM : D.DMCompatible)
    (hReord : ∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ))
    {J : TameJ M} {β : H₂ X} {g n : ℕ}
    (a : StableMap J β g n) (ρ σ : DM.Rigidification a.domain)
    (hrange : Set.range ρ.y = Set.range σ.y) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ forgottenBall D a σ δ ⊆ forgottenBall D a ρ ε := by
  have hρ_inj : Function.Injective ρ.y := fun i j hij => by
    have h := ρ.hy.1 (a₁ := finSumFinEquiv (Sum.inr i)) (a₂ := finSumFinEquiv (Sum.inr j))
      (by simpa using hij)
    exact Sum.inr.inj (finSumFinEquiv.injective h)
  have hσ_inj : Function.Injective σ.y := fun i j hij => by
    have h := σ.hy.1 (a₁ := finSumFinEquiv (Sum.inr i)) (a₂ := finSumFinEquiv (Sum.inr j))
      (by simpa using hij)
    exact Sum.inr.inj (finSumFinEquiv.injective h)
  let e_range : Fin ρ.ℓ ≃ Fin σ.ℓ :=
    (Equiv.ofInjective ρ.y hρ_inj).trans
      ((Equiv.setCongr hrange).trans (Equiv.ofInjective σ.y hσ_inj).symm)
  have hlen : ρ.ℓ = σ.ℓ := Fintype.card_fin ρ.ℓ ▸ Fintype.card_fin σ.ℓ ▸ Fintype.card_congr e_range
  -- Cast `σ` to have length `ρ.ℓ` so it equals `permRig ρ π`.
  cases ρ with
  | mk ℓ₁ y₁ hy₁ rig₁ =>
    cases σ with
    | mk ℓ₂ y₂ hy₂ rig₂ =>
      dsimp only at hlen hrange hρ_inj hσ_inj e_range
      subst hlen
      let π : Equiv.Perm (Fin ℓ₁) := e_range
      have hy₂_eq : y₂ = y₁ ∘ π.symm := by
        funext j
        change y₂ j = y₁ (e_range.symm j)
        have h := Equiv.apply_symm_apply (Equiv.ofInjective y₂ hσ_inj)
          ⟨y₁ (e_range.symm j), hrange ▸ Set.mem_range_self _⟩
        have heq : (Equiv.ofInjective y₂ hσ_inj).symm
            ⟨y₁ (e_range.symm j), hrange ▸ Set.mem_range_self _⟩ = j := by
          change e_range (e_range.symm j) = j
          exact e_range.apply_symm_apply j
        rw [heq] at h
        exact congrArg Subtype.val h
      have hrig_ext : ∀ {y y' : Fin ℓ₁ → a.domain.curve.C} {h1 h2 r1 r2},
          y = y' → (⟨ℓ₁, y, h1, r1⟩ : DM.Rigidification a.domain) = ⟨ℓ₁, y', h2, r2⟩ := by
        rintro y _ h1 h2 r1 r2 rfl; rfl
      have hσ_eq : (⟨ℓ₁, y₂, hy₂, rig₂⟩ : DM.Rigidification a.domain) =
          permRig ⟨ℓ₁, y₁, hy₁, rig₁⟩ π := hrig_ext hy₂_eq
      rw [hσ_eq]
      exact forgottenBall_perm M D hDM hReord a ⟨ℓ₁, y₁, hy₁, rig₁⟩ π hε

/-- **Main theorem (`XT3_GWGB_CHOICE`)**: the Gromov neighborhood base is independent of the
choice of representative and rigidifying auxiliary markings. -/
theorem proved :
    ∀ {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X]
    (M : ClosedSymplectic E X) (D : GraphMetrics X), D.DMCompatible →
    (∀ (g n r : ℕ) (σ : Equiv.Perm (Fin r)),
      letI := D.curves.curves g (n+r)
      Continuous (DM.reorderClass (g := g) (n := n) σ)) →
    ∀ (J : TameJ M) (β : H₂ X) (g n : ℕ),
      ChoiceIndependent D J β g n := by
  intro E X _ _ _ _ M D hDM hReord J β g n a b hab ρ σ ε hε
  -- Step 1: Reduce `b` to `a` using `StableMap.classOf_eq` and `ExtraMarks.image_eq`.
  obtain ⟨e, he⟩ := (StableMap.classOf_eq a b).mp hab
  let ρb : DM.Rigidification b.domain := transportRig e ρ
  have hball_eq : forgottenBall D b ρb ε = forgottenBall D a ρ ε := by
    have himg : (rigidCentre a ρ).image = (rigidCentre b ρb).image := by
      refine ExtraMarks.image_eq (rigidCentre a ρ) (rigidCentre b ρb)
        { lift := e.lift
          hom := e.hom
          hom_ν := e.hom_ν
          hom_mark := fun i => by
            obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := ρ.ℓ)).surjective i
            cases z <;> simp [rigidCentre, ExtraMarks.curve, addMarks, ρb, transportRig, e.hom_mark] }
        he
    ext x
    simp only [forgottenBall, ExtraMarks.close, Set.mem_setOf_eq, himg]
    rfl
  rw [← hball_eq]
  -- Step 2: Compare `σ` and `ρb` on the SAME stable map `b` by adding each other's extra marks.
  have hρb_ok : ∀ x ∈ List.ofFn ρb.y, x ∉ b.domain.curve.nodes ∧ x ∉ Set.range b.domain.mark := by
    intro x hx
    obtain ⟨j, rfl⟩ := (List.mem_ofFn ρb.y x).mp hx
    refine ⟨fun hnode => ?_, fun ⟨i, hi⟩ => ?_⟩
    · obtain ⟨u, v, hne, hu, hv⟩ := hnode
      exact ρb.hy.2 (finSumFinEquiv (Sum.inr j)) ⟨u, v, hne, by simpa using hu, by simpa using hv⟩
    · have := ρb.hy.1 (a₁ := finSumFinEquiv (Sum.inl i)) (a₂ := finSumFinEquiv (Sum.inr j))
        (by simpa using hi)
      exact Sum.inl_ne_inr (finSumFinEquiv.injective this)
  have hσ_ok : ∀ x ∈ List.ofFn σ.y, x ∉ b.domain.curve.nodes ∧ x ∉ Set.range b.domain.mark := by
    intro x hx
    obtain ⟨j, rfl⟩ := (List.mem_ofFn σ.y x).mp hx
    refine ⟨fun hnode => ?_, fun ⟨i, hi⟩ => ?_⟩
    · obtain ⟨u, v, hne, hu, hv⟩ := hnode
      exact σ.hy.2 (finSumFinEquiv (Sum.inr j)) ⟨u, v, hne, by simpa using hu, by simpa using hv⟩
    · have := σ.hy.1 (a₁ := finSumFinEquiv (Sum.inl i)) (a₂ := finSumFinEquiv (Sum.inr j))
        (by simpa using hi)
      exact Sum.inl_ne_inr (finSumFinEquiv.injective this)
  obtain ⟨ρ', hρ'_range, hρ'_fwd, _⟩ := add_list_cofinal M D hDM hReord b (List.ofFn σ.y) ρb hσ_ok
  obtain ⟨σ', hσ'_range, _, hσ'_bwd⟩ := add_list_cofinal M D hDM hReord b (List.ofFn ρb.y) σ hρb_ok
  have hsame : Set.range ρ'.y = Set.range σ'.y := by
    rw [hρ'_range, hσ'_range]
    ext z
    simp only [Set.mem_union, Set.mem_setOf_eq, List.mem_ofFn, Set.mem_range]
    tauto
  obtain ⟨η₁, hη₁, hsub₁⟩ := hρ'_fwd ε hε
  obtain ⟨η₂, hη₂, hsub₂⟩ := forgottenBall_of_same_range M D hDM hReord b ρ' σ' hsame hη₁
  obtain ⟨δ, hδ, hsub₃⟩ := hσ'_bwd η₂ hη₂
  exact ⟨δ, hδ, hsub₃.trans (hsub₂.trans hsub₁)⟩

end Assembly

end ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Choice
end

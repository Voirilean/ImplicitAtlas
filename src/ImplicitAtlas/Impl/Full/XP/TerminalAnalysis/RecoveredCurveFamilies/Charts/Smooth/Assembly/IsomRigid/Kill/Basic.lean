import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Impl.Full.DM.AutomorphismFlow.Flow
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness.Regular

/-!
# No vertical holomorphic fields on a stable smooth fibre

A holomorphic vertical field along a node-free fibre that vanishes at the marks is a holomorphic
vector field on the normalization.  If it were nonzero, its flow would give a continuous family of
automorphisms of the marked curve, contradicting finiteness of the automorphism group.
-/

noncomputable section
open Set Metric Filter
open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomRigid.Kill.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.TerminalAnalysis ImplicitAtlas.Full.DM.Impl.AutomorphismFlow
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness

/-- The real derivative of a complex differentiable map is its complex derivative. -/
theorem mfderiv_real_apply {E E' M M' : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace M'] [ChartedSpace E' M'] {f : M → M'} {x : M}
    (h : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E') f x) (v : E) :
    (show E' from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x v) = mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') f x v := by
  have h1 := h.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E') f x
      ((show E →L[ℂ] E' from mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E') f x).restrictScalars ℝ) := by
    refine ⟨h1.1, ?_⟩
    have h3 := h1.2
    simp only [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h3 ⊢
    exact h3.restrictScalars ℝ
  rw [h2.mfderiv]
  rfl

set_option maxHeartbeats 1000000 in
theorem vertical_field_zero :
    ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
      (F.obj b).val.curve.nodes = ∅ →
      ∀ ξ : (F.geom.norm b).surface.carrier → TotalModel g n,
      ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, TotalModel g n)).tangent ω
        (fun z => (⟨((F.geom.norm b).ν z).val, ξ z⟩ :
          TangentBundle 𝓘(ℂ, TotalModel g n) F.T)) →
      (∀ z, (show BaseModel g n from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj
        ((F.geom.norm b).ν z).val (ξ z)) = 0) →
      (∀ i z, ((F.geom.norm b).ν z).val = F.F.mark i b → ξ z = 0) →
      ∀ z, ξ z = 0 := by
  intro g n _ F b hnodes
  set S := (F.geom.norm b).surface.carrier with hSdef
  intro ξ hξ hvert hmarks z0
  by_contra hz0
  set μ : S → F.T := fun z => ((F.geom.norm b).ν z).val with hμdef
  have hμ : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω μ := F.holNorm b
  have hμd : ∀ z, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) μ z :=
    fun z => (hμ z).mdifferentiableAt le_top
  have hinjν : Function.Injective (F.geom.norm b).ν := normalization_injective F b hnodes
  have hμinj : Function.Injective μ := fun z w h => hinjν (Subtype.ext h)
  have hfib : ∀ z, F.F.proj (μ z) = b := fun z => ((F.geom.norm b).ν z).2
  have hpd : ∀ y : F.T, MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y :=
    fun y => (F.hol y).mdifferentiableAt le_top
  set Dμ : S → (ℂ →L[ℂ] TotalModel g n) := fun z =>
    mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) μ z with hDμ
  set Dp : F.T → (TotalModel g n →L[ℂ] BaseModel g n) := fun y =>
    mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj y with hDp
  have hDμinj : ∀ z, Function.Injective (Dμ z) := by
    intro z v w h
    apply (F.geom.norm b).immersion z
    exact (mfderiv_real_apply (hμd z) v).trans (h.trans (mfderiv_real_apply (hμd z) w).symm)
  have hsurj : ∀ z, Function.Surjective (Dp (μ z)) := by
    intro z
    have hs : μ z ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) := by
      by_contra h
      obtain ⟨p, q, hne, hpq⟩ := (F.geom.norm b).two_lifts ((F.geom.norm b).ν z) h
      exact hne (hinjν (((hpq p).2 (Or.inl rfl)).trans ((hpq q).2 (Or.inr rfl)).symm))
    intro u
    obtain ⟨v, hv⟩ := hs u
    exact ⟨v, (mfderiv_real_apply (hpd (μ z)) v).symm.trans hv⟩
  have hDpDμ : ∀ z v, Dp (μ z) (Dμ z v) = 0 := by
    intro z v
    have hc : F.F.proj ∘ μ = fun _ => b := funext hfib
    have h := mfderiv_comp z (hpd (μ z)) (hμd z)
    rw [hc, mfderiv_const] at h
    exact (DFunLike.congr_fun h v).symm
  have hη : ∀ z, ∃ v : ℂ, Dμ z v = ξ z := by
    intro z
    have hker : Module.finrank ℂ (LinearMap.ker (Dp (μ z)).toLinearMap) = 1 := by
      have h := LinearMap.finrank_range_add_finrank_ker (Dp (μ z)).toLinearMap
      have hrange : LinearMap.range (Dp (μ z)).toLinearMap = ⊤ :=
        LinearMap.range_eq_top.2 (show Function.Surjective (Dp (μ z)).toLinearMap from hsurj z)
      rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
      omega
    have hk : Dμ z 1 ∈ LinearMap.ker (Dp (μ z)).toLinearMap := hDpDμ z 1
    have hk0 : (⟨Dμ z 1, hk⟩ : LinearMap.ker (Dp (μ z)).toLinearMap) ≠ 0 := by
      intro h
      have h' : Dμ z 1 = Dμ z 0 := (congrArg Subtype.val h).trans (map_zero (Dμ z)).symm
      exact one_ne_zero (hDμinj z h')
    have hξk : ξ z ∈ LinearMap.ker (Dp (μ z)).toLinearMap := by
      rw [LinearMap.mem_ker]
      exact hvert z
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hk0).1 hker ⟨ξ z, hξk⟩
    refine ⟨c, ?_⟩
    have hc' : c • Dμ z 1 = ξ z := congrArg Subtype.val hc
    rw [← hc', ← map_smul, smul_eq_mul, mul_one]
  choose η hη using hη
  obtain ⟨A⟩ := exists_holoAtlas S
  have hopen : ∀ j, IsOpen (A.ψ j '' ball (0:ℂ) 4) := fun j =>
    A.openImage j _ isOpen_ball subset_rfl
  have hκd : ∀ j, ∀ w ∈ ball (0:ℂ) 4, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.κ j) (A.ψ j w) :=
    fun j w hw => ((A.κ_smooth j).contMDiffAt
      ((hopen j).mem_nhds (mem_image_of_mem _ hw))).mdifferentiableAt le_top
  have hψd : ∀ j, ∀ w ∈ ball (0:ℂ) 4, MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.ψ j) w :=
    fun j w hw => ((A.ψ_smooth j).contMDiffAt (isOpen_ball.mem_nhds hw)).mdifferentiableAt le_top
  set V : A.J → ℂ → ℂ := fun j w =>
    mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.κ j) (A.ψ j w) (η (A.ψ j w)) with hVdef
  have hψκ : ∀ j, ∀ w ∈ ball (0:ℂ) 4,
      mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.ψ j) w (V j w) = η (A.ψ j w) := by
    intro j w hw
    have hκw : A.κ j (A.ψ j w) = w := A.κψ j w hw
    have hψ' : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.ψ j) (A.κ j (A.ψ j w)) := by
      rw [hκw]
      exact hψd j w hw
    have hid : A.ψ j ∘ A.κ j =ᶠ[𝓝 (A.ψ j w)] id := by
      filter_upwards [(hopen j).mem_nhds (mem_image_of_mem _ hw)] with y hy
      obtain ⟨u, hu, rfl⟩ := hy
      simp only [Function.comp_apply, id_eq]
      rw [A.κψ j u hu]
    have h := mfderiv_comp (A.ψ j w) hψ' (hκd j w hw)
    rw [hid.mfderiv_eq, mfderiv_id, hκw] at h
    exact (DFunLike.congr_fun h (η (A.ψ j w))).symm
  have hκψ' : ∀ j, ∀ w ∈ ball (0:ℂ) 4, ∀ v : ℂ,
      mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.κ j) (A.ψ j w)
        (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.ψ j) w v) = v := by
    intro j w hw v
    have hid : A.κ j ∘ A.ψ j =ᶠ[𝓝 w] id := by
      filter_upwards [isOpen_ball.mem_nhds hw] with u hu
      exact A.κψ j u hu
    have h := mfderiv_comp w (hκd j w hw) (hψd j w hw)
    rw [hid.mfderiv_eq, mfderiv_id] at h
    exact (DFunLike.congr_fun h v).symm
  have hVdiff : ∀ j, ∀ w0 ∈ ball (0:ℂ) 4, DifferentiableAt ℂ (V j) w0 := by
    intro j w0 hw0
    set y0 := μ (A.ψ j w0) with hy0
    set e := trivializationAt (TotalModel g n) (TangentSpace 𝓘(ℂ, TotalModel g n)) y0 with he
    set φ := chartAt (TotalModel g n) y0 with hφ
    set X : ℂ → TotalModel g n := fun w =>
      (e ⟨μ (A.ψ j w), ξ (A.ψ j w)⟩).2 with hXdef
    set Γ : ℂ → TotalModel g n := fun w => φ (μ (A.ψ j w)) with hΓdef
    have hψw0 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (A.ψ j) w0 :=
      (A.ψ_smooth j).contMDiffAt (isOpen_ball.mem_nhds hw0)
    have hX : DifferentiableAt ℂ X w0 := by
      have h1 := ((Bundle.contMDiffAt_totalSpace _ _).1 (hξ (A.ψ j w0))).2
      have h2 := h1.comp w0 hψw0
      exact (contMDiffAt_iff_contDiffAt.1 h2).differentiableAt le_top
    have hΓ : ContDiffAt ℂ ω Γ w0 := by
      have h1 : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω φ y0 :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y0)
          (mem_chart_source _ y0)
      exact contMDiffAt_iff_contDiffAt.1 (h1.comp w0 ((hμ _).comp w0 hψw0))
    have hΓ' : DifferentiableAt ℂ (deriv Γ) w0 := by
      have h : DifferentiableAt ℂ (fderiv ℂ Γ) w0 :=
        (hΓ.fderiv_right (m := 1) le_top).differentiableAt le_rfl
      exact h.clm_apply (differentiableAt_const (1:ℂ))
    have hcont : ContinuousAt (fun w => μ (A.ψ j w)) w0 :=
      (hμ.continuous.continuousAt).comp hψw0.continuousAt
    have hev : ∀ᶠ w in 𝓝 w0, w ∈ ball (0:ℂ) 4 ∧ μ (A.ψ j w) ∈ φ.source :=
      (isOpen_ball.eventually_mem hw0).and
        (hcont.preimage_mem_nhds (φ.open_source.mem_nhds (mem_chart_source _ y0)))
    have hkey : ∀ w, w ∈ ball (0:ℂ) 4 → μ (A.ψ j w) ∈ φ.source →
        X w = V j w • deriv Γ w ∧
          deriv Γ w = mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) φ (μ (A.ψ j w))
            (Dμ (A.ψ j w) (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.ψ j) w (1:ℂ))) := by
      intro w hw hsrc
      have hφd : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) φ
          (μ (A.ψ j w)) :=
        (contMDiffAt_of_mem_maximalAtlas (n := ω) (I := 𝓘(ℂ, TotalModel g n))
          (IsManifold.chart_mem_maximalAtlas y0) hsrc).mdifferentiableAt le_top
      have hμψ : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) (μ ∘ A.ψ j) w :=
        (hμd _).comp w (hψd j w hw)
      have hchain : ∀ v : ℂ, fderiv ℂ Γ w v =
          mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) φ (μ (A.ψ j w))
            (Dμ (A.ψ j w) (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.ψ j) w v)) := by
        intro v
        have h1 := mfderiv_comp w hφd hμψ
        have h2 := mfderiv_comp w (hμd (A.ψ j w)) (hψd j w hw)
        rw [h2] at h1
        rw [← mfderiv_eq_fderiv]
        exact DFunLike.congr_fun h1 v
      have hfd : ∀ v : ℂ, fderiv ℂ Γ w v = v • deriv Γ w := by
        intro v
        rw [← fderiv_deriv, ← map_smul, smul_eq_mul, mul_one]
      have hderiv : deriv Γ w =
          mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) φ (μ (A.ψ j w))
            (Dμ (A.ψ j w) (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.ψ j) w (1:ℂ))) := by
        rw [← hchain 1, fderiv_deriv]
      refine ⟨?_, hderiv⟩
      have hXe : X w = mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) φ (μ (A.ψ j w))
          (ξ (A.ψ j w)) := by
        rw [hφd.mfderiv]
        rfl
      rw [hXe, ← hfd, hchain, hψκ j w hw, hη]
    have hne : deriv Γ w0 ≠ 0 := by
      have hsrc : μ (A.ψ j w0) ∈ φ.source := mem_chart_source _ y0
      intro h
      rw [(hkey w0 hw0 hsrc).2] at h
      have hφinj : Function.Injective
          (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) φ (μ (A.ψ j w0))) := by
        have hφd : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) φ
            (μ (A.ψ j w0)) :=
          (contMDiffAt_of_mem_maximalAtlas (n := ω) (I := 𝓘(ℂ, TotalModel g n))
            (IsManifold.chart_mem_maximalAtlas y0) hsrc).mdifferentiableAt le_top
        have hφs : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω φ.symm φ.target :=
          contMDiffOn_chart_symm
        have hφsd : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) φ.symm
            (φ (μ (A.ψ j w0))) :=
          (hφs.contMDiffAt (φ.open_target.mem_nhds (φ.map_source hsrc))).mdifferentiableAt le_top
        have hid : φ.symm ∘ φ =ᶠ[𝓝 (μ (A.ψ j w0))] id := φ.eventually_left_inverse hsrc
        have h1 := mfderiv_comp (μ (A.ψ j w0)) hφsd hφd
        rw [hid.mfderiv_eq, mfderiv_id] at h1
        refine Function.LeftInverse.injective (g := mfderiv 𝓘(ℂ, TotalModel g n)
          𝓘(ℂ, TotalModel g n) φ.symm (φ (μ (A.ψ j w0)))) fun v => ?_
        exact (DFunLike.congr_fun h1 v).symm
      have h4 := hφinj (h.trans (map_zero _).symm)
      have h5 := hDμinj _ (h4.trans (map_zero (Dμ (A.ψ j w0))).symm)
      have h6 := hκψ' j w0 hw0 1
      rw [show mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.ψ j) w0 (1:ℂ) = 0 from h5, map_zero] at h6
      exact zero_ne_one (α := ℂ) h6
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hne
    have hk' : ∀ᶠ w in 𝓝 w0, deriv Γ w k ≠ 0 :=
      ((continuous_apply k).continuousAt.comp hΓ'.continuousAt).eventually_ne hk
    have hVeq : V j =ᶠ[𝓝 w0] fun w => X w k / deriv Γ w k := by
      filter_upwards [hev, hk'] with w hw hwk
      rw [(hkey w hw.1 hw.2).1, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self hwk, mul_one]
    exact (((differentiableAt_pi.1 hX) k).div ((differentiableAt_pi.1 hΓ') k) hk).congr_of_eventuallyEq
      hVeq
  have h74 : closedBall (0:ℂ) (7/4) ⊆ ball (0:ℂ) 4 := closedBall_subset_ball (by norm_num)
  have hbd : ∀ j, ∃ C, ∀ w ∈ closedBall (0:ℂ) (7/4), ‖V j w‖ ≤ C := fun j =>
    (isCompact_closedBall _ _).exists_bound_of_continuousOn
      fun w hw => (hVdiff j w (h74 hw)).continuousAt.continuousWithinAt
  choose C hC using hbd
  have hmarkfin : {z : S | ∃ i, μ z = F.F.mark i b}.Finite := by
    have : {z : S | ∃ i, μ z = F.F.mark i b} = ⋃ i, {z : S | μ z = F.F.mark i b} := by
      ext z
      simp
    rw [this]
    refine finite_iUnion fun i => Set.Subsingleton.finite ?_
    intro z hz w hw
    exact hμinj (hz.trans hw.symm)
  set Sm : Finset S := hmarkfin.toFinset with hSm
  have hVzero : ∀ j, ∀ w ∈ ball (0:ℂ) 4, ξ (A.ψ j w) = 0 → V j w = 0 := by
    intro j w _ h
    have h' : η (A.ψ j w) = 0 :=
      hDμinj _ (((hη _).trans h).trans (map_zero (Dμ (A.ψ j w))).symm)
    show mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.κ j) (A.ψ j w) (η (A.ψ j w)) = 0
    rw [h']
    exact map_zero _
  have h744 : ball (0:ℂ) (7/4) ⊆ ball (0:ℂ) 4 := ball_subset_ball (by norm_num)
  have hfield : Nonempty (AtlasField A.toDiscAtlas Sm) := by
    refine ⟨{
      V := V
      C := ∑ j, |C j|
      diff := fun j w hw => (hVdiff j w (h744 hw)).differentiableWithinAt
      bound := fun j w hw => ?_
      ne := ?_
      fixed := fun j w hw hS => ?_
      compat := fun i j z w hz hw h => ?_ }⟩
    · calc ‖V j w‖ ≤ C j := hC j w (ball_subset_closedBall hw)
        _ ≤ |C j| := le_abs_self _
        _ ≤ ∑ j, |C j| :=
          Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    · obtain ⟨j, w, hw, hjw⟩ := A.cover z0
      refine ⟨j, w, ball_subset_closedBall hw, fun h => hz0 ?_⟩
      have hw4 : w ∈ ball (0:ℂ) 4 := ball_subset_ball (by norm_num) hw
      have h1 := hψκ j w hw4
      rw [h, map_zero] at h1
      rw [← hjw, ← hη, ← h1]
      exact map_zero _
    · rw [hSm, Set.Finite.mem_toFinset] at hS
      obtain ⟨i, hi⟩ := hS
      exact hVzero j w (h744 hw) (hmarks i _ hi)
    · have hz4 := h744 hz
      have hw4 := h744 hw
      have hκj : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.κ j) (A.ψ i z) := by
        rw [h]
        exact hκd j w hw4
      have hc := mfderiv_comp z hκj (hψd i z hz4)
      rw [mfderiv_eq_fderiv] at hc
      have h1 : fderiv ℂ (A.κ j ∘ A.ψ i) z (V i z) = V j w := by
        refine (DFunLike.congr_fun hc (V i z)).trans ?_
        show mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.κ j) (A.ψ i z)
          (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (A.ψ i) z (V i z)) = _
        rw [hψκ i z hz4, h]
      have h2 : fderiv ℂ (A.κ j ∘ A.ψ i) z (V i z) = V i z * deriv (A.κ j ∘ A.ψ i) z := by
        have h3 := (fderiv ℂ (A.κ j ∘ A.ψ i) z).map_smul (V i z) (1:ℂ)
        rw [smul_eq_mul, mul_one, smul_eq_mul, fderiv_deriv] at h3
        exact h3
      rw [← h1, h2, mul_comm]
      rfl
  obtain ⟨Fld⟩ := hfield
  obtain ⟨Ψ, hΨc, hΨh, _, hΨ0, hΨa, hΨS, t1, x1, hmove⟩ := flow_of_field A Fld
  set Γ := (F.obj b).val with hΓ
  have hνinj : Function.Injective Γ.curve.ν := by
    intro a a' h
    by_contra hne
    have hmem : Γ.curve.ν a ∈ Γ.curve.nodes := ⟨a, a', hne, rfl, h.symm⟩
    rw [hnodes] at hmem
    exact hmem
  set νe : Γ.curve.N ≃ Γ.curve.C := Equiv.ofBijective _ ⟨hνinj, Γ.curve.ν_surjective⟩ with hνe
  let Ψd : ℂ → S ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ S := fun t =>
    { toFun := Ψ t
      invFun := Ψ (-t)
      left_inv := fun x => by rw [← hΨa, neg_add_cancel, hΨ0]
      right_inv := fun x => by rw [← hΨa, add_neg_cancel, hΨ0]
      contMDiff_toFun := hΨh t
      contMDiff_invFun := hΨh (-t) }
  let Φ : ℂ → Γ.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ Γ.curve.N := fun t =>
    ((F.norm b).trans (Ψd t)).trans (F.norm b).symm
  have hΦapp : ∀ t a, Φ t a = (F.norm b).symm (Ψ t (F.norm b a)) := fun _ _ => rfl
  let H : ℂ → Equiv.Perm Γ.curve.C := fun t => νe.symm.trans ((Φ t).toEquiv.trans νe)
  have hHν : ∀ t a, H t (Γ.curve.ν a) = Γ.curve.ν (Φ t a) := by
    intro t a
    show νe ((Φ t).toEquiv (νe.symm (νe a))) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have hHmark : ∀ t i, H t (Γ.mark i) = Γ.mark i := by
    intro t i
    obtain ⟨a, ha⟩ := Γ.curve.ν_surjective (Γ.mark i)
    have hmem : F.norm b a ∈ Sm := by
      rw [hSm, Set.Finite.mem_toFinset]
      refine ⟨i, ?_⟩
      have h1 : F.realise b (Γ.curve.ν a) = (F.geom.norm b).ν (F.norm b a) := F.descent b a
      rw [ha] at h1
      exact (congrArg Subtype.val h1).symm.trans (F.mark b i)
    have hfix : Φ t a = a := by
      rw [hΦapp, hΨS t _ hmem]
      exact (F.norm b).symm_apply_apply a
    rw [← ha, hHν, hfix]
  have hfinG : Finite (automorphismGroup (markedRelation g n) Γ) := (F.obj b).property
  have hHmem : ∀ t, ∃ σ : automorphismGroup (markedRelation g n) Γ,
      (σ.val : Equiv.Perm Γ.curve.C) = H t := by
    intro t
    exact ⟨⟨H t, ⟨{ lift := Φ t, hom := H t, hom_ν := hHν t, hom_mark := hHmark t }, rfl⟩,
      hHmark t⟩, rfl⟩
  have hconst : ∀ t a, Φ t a = a := by
    intro t a
    have hcont : Continuous fun s => Φ s a := by
      simp only [hΦapp]
      exact (F.norm b).symm.continuous.comp
        (hΨc.comp (continuous_id.prod_mk continuous_const))
    have hrange : (range fun s => Φ s a).Finite := by
      refine (finite_range fun σ : automorphismGroup (markedRelation g n) Γ =>
        νe.symm ((σ.val : Equiv.Perm Γ.curve.C) (Γ.curve.ν a))).subset ?_
      rintro _ ⟨s, rfl⟩
      obtain ⟨σ, hσ⟩ := hHmem s
      refine ⟨σ, ?_⟩
      show νe.symm ((σ.val : Equiv.Perm Γ.curve.C) (Γ.curve.ν a)) = Φ s a
      exact (congrArg νe.symm ((DFunLike.congr_fun hσ _).trans (hHν s a))).trans
        (νe.symm_apply_apply _)
    have hsub : (range fun s => Φ s a).Subsingleton := by
      rw [← Set.not_nontrivial_iff]
      exact fun h => ((isPreconnected_range hcont).infinite_of_nontrivial h) hrange
    have h0 : Φ 0 a = a := by
      rw [hΦapp, hΨ0]
      exact (F.norm b).symm_apply_apply a
    exact (hsub (mem_range_self t) (mem_range_self 0)).trans h0
  apply hmove
  have h := hconst t1 ((F.norm b).symm x1)
  rw [hΦapp, (F.norm b).apply_symm_apply] at h
  exact (F.norm b).symm.injective h

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomRigid.Kill.Basic

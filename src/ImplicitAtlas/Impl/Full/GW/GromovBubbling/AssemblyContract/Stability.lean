import ImplicitAtlas.Impl.Full.GW.GromovBubbling.AssemblyContract.Homology
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Decay.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Rigid.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Gluing.Model.Stable

/-!
# Map stability from non-constancy on unstable rational components

We establish two stability results used in Gromov bubbling assembly:
1. `stableRange_of_const_stableMap`: if a stable map `c : StableMap J β g n` is constant on every
   component of its normalization, then `(g, n)` lies in the Deligne–Mumford stable range
   `2g + n > 2`.
2. `mapStable_of_noConst_hol`: if a `J`-holomorphic map `u : B.curve.C → X` is nonconstant on
   every unstable rational component of `B`, then `u` is map-stable (`mapStable`).
-/

noncomputable section

open scoped Manifold ContDiff ENNReal NNReal Topology
open MeasureTheory Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.AN

open private stableRange_of_isStable from ImplicitAtlas.Impl.Full.GW.GromovBubbling.NoLoss.Rigid.Basic

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.AssemblyContract

/-! ### Part 1: Stable range for component-wise constant stable maps -/

theorem stableRange_of_const_stableMap
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [ChartedSpace E X] {M : ClosedSymplectic E X} {J : TameJ M} {β : H₂ X} {g n : ℕ}
    (c : StableMap J β g n)
    (hconst : ∀ x y : c.domain.curve.N,
      ConnectedComponents.mk x = ConnectedComponents.mk y →
      c.u (c.domain.curve.ν x) = c.u (c.domain.curve.ν y)) :
    stableRange g n := by
  haveI : T2Space X := M.hausdorff
  haveI : ConnectedSpace c.domain.curve.C := c.domain.curve.connected
  obtain ⟨x₀⟩ := (inferInstance : Nonempty c.domain.curve.C)
  let S : Set c.domain.curve.C := {y | c.u y = c.u x₀}
  have hS_closed : IsClosed S := isClosed_eq c.continuous continuous_const
  have hS_open : IsOpen S := by
    rw [← c.domain.curve.isQuotientMap.isOpen_preimage]
    rw [isOpen_iff_mem_nhds]
    intro a ha
    have hcomp_open : IsOpen (connectedComponent a) := by
      rw [isOpen_iff_mem_nhds]
      intro y hy
      let he := chartAt ℂ y
      have hy_src : y ∈ he.source := mem_chart_source ℂ y
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 he.open_target (he y) (he.map_source hy_src)
      have hpre_open : IsOpen (he.source ∩ he ⁻¹' Metric.ball (he y) r) :=
        he.continuousOn_toFun.isOpen_inter_preimage he.open_source Metric.isOpen_ball
      have hpre_mem : y ∈ he.source ∩ he ⁻¹' Metric.ball (he y) r :=
        ⟨hy_src, Metric.mem_ball_self hr⟩
      have hpre_eq : he.symm '' Metric.ball (he y) r = he.source ∩ he ⁻¹' Metric.ball (he y) r := by
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩
          exact ⟨he.map_target (hball hw),
            show he (he.symm w) ∈ Metric.ball (he y) r by rwa [he.right_inv (hball hw)]⟩
        · rintro ⟨hz, hzb⟩
          exact ⟨he z, hzb, he.left_inv hz⟩
      have hconn : IsPreconnected (he.source ∩ he ⁻¹' Metric.ball (he y) r) := by
        rw [← hpre_eq]
        exact (convex_ball (he y) r).isPreconnected.image _
          (he.continuousOn_symm.mono hball)
      refine Filter.mem_of_superset (hpre_open.mem_nhds hpre_mem) ?_
      exact (hconn.subset_connectedComponent hpre_mem).trans (connectedComponent_eq hy).symm.le
    refine Filter.mem_of_superset (hcomp_open.mem_nhds mem_connectedComponent) ?_
    intro b hb
    show c.u (c.domain.curve.ν b) = c.u x₀
    rw [hconst b a (ConnectedComponents.coe_eq_coe'.mpr hb)]
    exact ha
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨x₀, rfl⟩
  have hconst_all : ∀ y z : c.domain.curve.C, c.u y = c.u z := fun y z => by
    have hy : y ∈ S := hS_univ ▸ Set.mem_univ y
    have hz : z ∈ S := hS_univ ▸ Set.mem_univ z
    exact hy.trans hz.symm
  have hdm : DM.IsStableMap (DM.markedRelation g n) c.domain c.u :=
    (mapStable_iff_DM c.domain c.u).1 c.stable
  have hst : DM.IsStable (DM.markedRelation g n) c.domain := by
    haveI : Finite (DM.mapAutomorphismSubgroup (DM.markedRelation g n) c.domain c.u) := hdm
    let e : DM.automorphismGroup (DM.markedRelation g n) c.domain ≃
        DM.mapAutomorphismSubgroup (DM.markedRelation g n) c.domain c.u :=
      { toFun := fun g => ⟨g, fun z => hconst_all _ _⟩
        invFun := fun g => g.1
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact Finite.of_equiv _ e.symm
  exact stableRange_of_isStable c.domain hst

/-! ### Part 2: Finite total energy and identity theorem -/

private theorem surfaceEnergy_lt_top
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [ChartedSpace E X] {M : ClosedSymplectic E X} (J : TameJ M)
    (S : AN.NormalizingSurface) {f : S.carrier → X}
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f) (hcr : ∀ z, Neck.CR J f z) :
    surfaceEnergy J S f Set.univ < ⊤ := by
  classical
  haveI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  haveI : FiniteDimensional ℝ E := M.symp.finite
  have hball_exists : ∀ z : S.carrier, ∃ r : ℝ, 0 < r ∧
      Metric.closedBall (chartAt ℂ z z) r ⊆ (chartAt ℂ z).target := by
    intro z
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 (chartAt ℂ z).open_target (chartAt ℂ z z)
      ((chartAt ℂ z).map_source (mem_chart_source ℂ z))
    exact ⟨ε / 2, by linarith, Metric.closedBall_subset_ball (by linarith) |>.trans hsub⟩
  choose rad hrad_pos hrad_sub using hball_exists
  let U : S.carrier → Set S.carrier := fun z =>
    (chartAt ℂ z).symm '' Metric.ball (chartAt ℂ z z) (rad z)
  have hU_open : ∀ z, IsOpen (U z) := fun z =>
    (chartAt ℂ z).isOpen_image_symm_of_subset_target Metric.isOpen_ball
      (Metric.ball_subset_closedBall.trans (hrad_sub z))
  have hU_cov : (Set.univ : Set S.carrier) ⊆ ⋃ z, U z := fun z _ =>
    Set.mem_iUnion.2 ⟨z, chartAt ℂ z z, Metric.mem_ball_self (hrad_pos z),
      (chartAt ℂ z).left_inv (mem_chart_source ℂ z)⟩
  obtain ⟨t₀, ht₀⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cov
  have hloc_fin : ∀ i : S.carrier,
      localEnergy J (f ∘ (chartAt ℂ i).symm) (Metric.ball (chartAt ℂ i i) (rad i)) < ⊤ := by
    intro i
    have hhol : HolomorphicOn J (f ∘ (chartAt ℂ i).symm) (chartAt ℂ i).target :=
      Neck.holomorphicOn_surface J S hf hcr (chartAt ℂ i).open_target
        (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω))
    have hcont : ContinuousOn (energyDensity J (f ∘ (chartAt ℂ i).symm))
        (Metric.closedBall (chartAt ℂ i i) (rad i)) :=
      (GromovLocal.Decay.continuousOn_energyDensity hhol (chartAt ℂ i).open_target).mono
        (hrad_sub i)
    obtain ⟨B, hB⟩ := (isCompact_closedBall (chartAt ℂ i i) (rad i)).exists_bound_of_continuousOn hcont
    have hle : localEnergy J (f ∘ (chartAt ℂ i).symm) (Metric.ball (chartAt ℂ i i) (rad i)) ≤
        ENNReal.ofReal (max B 0) * volume (Metric.ball (chartAt ℂ i i) (rad i)) := by
      unfold localEnergy
      calc ∫⁻ w in Metric.ball (chartAt ℂ i i) (rad i),
            ENNReal.ofReal (energyDensity J (f ∘ (chartAt ℂ i).symm) w)
          ≤ ∫⁻ _ in Metric.ball (chartAt ℂ i i) (rad i), ENNReal.ofReal (max B 0) := by
            refine setLIntegral_mono' Metric.isOpen_ball.measurableSet fun w hw => ?_
            refine ENNReal.ofReal_le_ofReal ?_
            have h1 := hB w (Metric.ball_subset_closedBall hw)
            exact (le_abs_self _).trans (h1.trans (le_max_left B 0))
        _ = ENNReal.ofReal (max B 0) * volume (Metric.ball (chartAt ℂ i i) (rad i)) := by
            rw [setLIntegral_const]
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)
  have hsum_lt : ∑ i ∈ t₀, localEnergy J (f ∘ (chartAt ℂ i).symm)
      (Metric.ball (chartAt ℂ i i) (rad i)) < ⊤ :=
    ENNReal.sum_lt_top.2 fun i _ => hloc_fin i
  refine lt_of_le_of_lt ?_ hsum_lt
  unfold surfaceEnergy
  refine iSup_le fun t => iSup_le fun V => iSup_le fun hV => iSup_le fun hdisj => ?_
  -- Split each `V z` over the finite cover `t₀`
  let W : S.carrier → S.carrier → Set ℂ := fun z i =>
    V z ∩ (chartAt ℂ z).symm ⁻¹' U i
  have hW_meas : ∀ z ∈ t, ∀ i ∈ t₀, MeasurableSet (W z i) := fun z hz i _ => by
    have hopen : IsOpen ((chartAt ℂ z).target ∩ (chartAt ℂ z).symm ⁻¹' U i) :=
      (chartAt ℂ z).continuousOn_symm.isOpen_inter_preimage (chartAt ℂ z).open_target (hU_open i)
    have heq : W z i = V z ∩ ((chartAt ℂ z).target ∩ (chartAt ℂ z).symm ⁻¹' U i) := by
      ext w
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (hV z hz).2.1 h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
    rw [heq]
    exact (hV z hz).1.inter hopen.measurableSet
  have hsplit : ∀ z ∈ t, localEnergy J (f ∘ (chartAt ℂ z).symm) (V z) ≤
      ∑ i ∈ t₀, localEnergy J (f ∘ (chartAt ℂ z).symm) (W z i) := by
    intro z hz
    have hsub : V z ⊆ ⋃ i ∈ t₀, W z i := by
      intro w hw
      have hmem := ht₀ (Set.mem_univ ((chartAt ℂ z).symm w))
      rw [Set.mem_iUnion₂] at hmem ⊢
      obtain ⟨i, hi, hui⟩ := hmem
      exact ⟨i, hi, hw, hui⟩
    unfold localEnergy
    have hbi : ∀ s : Finset S.carrier,
        ∫⁻ w in ⋃ i ∈ s, W z i, ENNReal.ofReal (energyDensity J (f ∘ (chartAt ℂ z).symm) w) ≤
        ∑ i ∈ s, ∫⁻ w in W z i, ENNReal.ofReal (energyDensity J (f ∘ (chartAt ℂ z).symm) w) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        exact (lintegral_union_le _ _ _).trans (add_le_add_left ih _)
    exact (lintegral_mono_set hsub).trans (hbi t₀)
  have h1 : ∑ z ∈ t, localEnergy J (f ∘ (chartAt ℂ z).symm) (V z) ≤
      ∑ i ∈ t₀, ∑ z ∈ t, localEnergy J (f ∘ (chartAt ℂ z).symm) (W z i) := by
    calc ∑ z ∈ t, localEnergy J (f ∘ (chartAt ℂ z).symm) (V z)
        ≤ ∑ z ∈ t, ∑ i ∈ t₀, localEnergy J (f ∘ (chartAt ℂ z).symm) (W z i) :=
          Finset.sum_le_sum hsplit
      _ = ∑ i ∈ t₀, ∑ z ∈ t, localEnergy J (f ∘ (chartAt ℂ z).symm) (W z i) :=
          Finset.sum_comm
  refine h1.trans (Finset.sum_le_sum fun i hi => ?_)
  -- For fixed `i ∈ t₀`, transport each `W z i` into `ball (chartAt ℂ i i) (rad i)` via chart change
  let φ : S.carrier → ℂ → ℂ := fun z w => chartAt ℂ i ((chartAt ℂ z).symm w)
  have htrans : ∀ z ∈ t, localEnergy J (f ∘ (chartAt ℂ z).symm) (W z i) =
      localEnergy J (f ∘ (chartAt ℂ i).symm) (φ z '' W z i) := by
    intro z hz
    let O : Set ℂ := (chartAt ℂ z).target ∩ (chartAt ℂ z).symm ⁻¹' (chartAt ℂ i).source
    have hO_open : IsOpen O :=
      (chartAt ℂ z).continuousOn_symm.isOpen_inter_preimage (chartAt ℂ z).open_target
        (chartAt ℂ i).open_source
    have hWO : W z i ⊆ O := by
      rintro w ⟨hwV, hwU⟩
      refine ⟨(hV z hz).2.1 hwV, ?_⟩
      obtain ⟨u, hu, heq⟩ := hwU
      show (chartAt ℂ z).symm w ∈ (chartAt ℂ i).source
      rw [← heq]
      exact (chartAt ℂ i).map_target (Metric.ball_subset_closedBall.trans (hrad_sub i) hu)
    have hφ_diff : DifferentiableOn ℂ (φ z) O := by
      intro w hw
      have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ z).symm w :=
        (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω)).contMDiffAt
          ((chartAt ℂ z).open_target.mem_nhds hw.1)
      have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ i) ((chartAt ℂ z).symm w) :=
        (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (n := ω)).contMDiffAt
          ((chartAt ℂ i).open_source.mem_nhds hw.2)
      exact ((contMDiffAt_iff_contDiffAt.1 (h2.comp w h1)).differentiableAt le_top).differentiableWithinAt
    have hφ_inj : Set.InjOn (φ z) O := fun a ha b hb hab =>
      (chartAt ℂ z).symm.injOn ha.1 hb.1 ((chartAt ℂ i).injOn ha.2 hb.2 hab)
    have hcomp := Neck.localEnergy_comp J (g := f ∘ (chartAt ℂ i).symm) (h := φ z)
      hO_open (hW_meas z hz i hi) hWO hφ_diff hφ_inj (by
        intro w hw
        have hwO := hWO hw
        have hmt : φ z w ∈ (chartAt ℂ i).target := (chartAt ℂ i).map_source hwO.2
        have hψ : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (chartAt ℂ i).symm (φ z w) :=
          ((contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω)).contMDiffAt
            ((chartAt ℂ i).open_target.mem_nhds hmt)).mdifferentiableAt (by decide)
        exact Neck.comp_holomorphic J hψ ((hf _).mdifferentiableAt (by decide)) (hcr _))
    rw [← hcomp]
    unfold localEnergy
    refine setLIntegral_congr_fun (hW_meas z hz i hi) (Filter.Eventually.of_forall fun w hw => ?_)
    have heq : ((f ∘ (chartAt ℂ i).symm) ∘ φ z) =ᶠ[𝓝 w] (f ∘ (chartAt ℂ z).symm) := by
      filter_upwards [hO_open.mem_nhds (hWO hw)] with y hy
      exact congrArg f ((chartAt ℂ i).left_inv hy.2)
    have hd := heq.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, E))
    have hv := heq.eq_of_nhds
    unfold energyDensity
    rw [hd, hv]
  have himg_meas : ∀ z ∈ t, MeasurableSet (φ z '' W z i) := fun z hz => by
    let O : Set ℂ := (chartAt ℂ z).target ∩ (chartAt ℂ z).symm ⁻¹' (chartAt ℂ i).source
    have hO_open : IsOpen O :=
      (chartAt ℂ z).continuousOn_symm.isOpen_inter_preimage (chartAt ℂ z).open_target
        (chartAt ℂ i).open_source
    have hWO : W z i ⊆ O := by
      rintro w ⟨hwV, hwU⟩
      refine ⟨(hV z hz).2.1 hwV, ?_⟩
      obtain ⟨u, hu, heq⟩ := hwU
      show (chartAt ℂ z).symm w ∈ (chartAt ℂ i).source
      rw [← heq]
      exact (chartAt ℂ i).map_target (Metric.ball_subset_closedBall.trans (hrad_sub i) hu)
    have hφ_cont : ContinuousOn (φ z) (W z i) :=
      ((chartAt ℂ i).continuousOn_toFun.comp
        ((chartAt ℂ z).continuousOn_symm.mono (fun w hw => hw.1))
        (fun w hw => hw.2)).mono hWO
    have hφ_inj : Set.InjOn (φ z) (W z i) := fun a ha b hb hab =>
      (chartAt ℂ z).symm.injOn (hWO ha).1 (hWO hb).1 ((chartAt ℂ i).injOn (hWO ha).2 (hWO hb).2 hab)
    exact (hW_meas z hz i hi).image_of_continuousOn_injOn hφ_cont hφ_inj
  have himg_disj : (t : Set S.carrier).PairwiseDisjoint (fun z => φ z '' W z i) := by
    intro a ha b hb hab
    show Disjoint _ _
    rw [Set.disjoint_left]
    rintro _ ⟨wa, hwa, rfl⟩ ⟨wb, hwb, hEq⟩
    have hwa_src : (chartAt ℂ a).symm wa ∈ (chartAt ℂ i).source := by
      obtain ⟨u, hu, heq⟩ := hwa.2
      show (chartAt ℂ a).symm wa ∈ (chartAt ℂ i).source
      rw [← heq]
      exact (chartAt ℂ i).map_target (Metric.ball_subset_closedBall.trans (hrad_sub i) hu)
    have hwb_src : (chartAt ℂ b).symm wb ∈ (chartAt ℂ i).source := by
      obtain ⟨u, hu, heq⟩ := hwb.2
      show (chartAt ℂ b).symm wb ∈ (chartAt ℂ i).source
      rw [← heq]
      exact (chartAt ℂ i).map_target (Metric.ball_subset_closedBall.trans (hrad_sub i) hu)
    have hpt : (chartAt ℂ a).symm wa = (chartAt ℂ b).symm wb :=
      (chartAt ℂ i).injOn hwa_src hwb_src hEq.symm
    exact Set.disjoint_left.1 (hdisj ha hb hab) ⟨wa, hwa.1, rfl⟩ ⟨wb, hwb.1, hpt.symm⟩
  have himg_sub : (⋃ z ∈ t, φ z '' W z i) ⊆ Metric.ball (chartAt ℂ i i) (rad i) := by
    rintro _ hmem
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨z, _, w, ⟨_, hwU⟩, rfl⟩ := hmem
    obtain ⟨u, hu, heq⟩ := hwU
    show chartAt ℂ i ((chartAt ℂ z).symm w) ∈ Metric.ball (chartAt ℂ i i) (rad i)
    rw [← heq, (chartAt ℂ i).right_inv (Metric.ball_subset_closedBall.trans (hrad_sub i) hu)]
    exact hu
  rw [Finset.sum_congr rfl htrans]
  unfold localEnergy
  rw [← lintegral_biUnion_finset himg_disj himg_meas]
  exact lintegral_mono_set himg_sub

/-- Identity theorem on a connected complex 1-manifold: a biholomorphism fixing a nonempty open set
is the identity everywhere. -/
private theorem identity_theorem_connected
    {K : Type} [TopologicalSpace K] [T2Space K] [ConnectedSpace K]
    [ChartedSpace ℂ K] [IsManifold 𝓘(ℂ, ℂ) ω K]
    (ψ : K ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ K) {V : Set K} (hV_open : IsOpen V) (hV_ne : V.Nonempty)
    (hfix : ∀ x ∈ V, ψ x = x) : ∀ x, ψ x = x := by
  let U : Set K := interior {x : K | ψ x = x}
  have hU_open : IsOpen U := isOpen_interior
  have hU_ne : U.Nonempty := by
    obtain ⟨v, hv⟩ := hV_ne
    exact ⟨v, interior_maximal hfix hV_open hv⟩
  have hU_closed : IsClosed U := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    have hψx : ψ x = x := by
      have hcl : IsClosed {y : K | ψ y = y} := isClosed_eq ψ.continuous continuous_id
      exact hcl.closure_subset_iff.2 interior_subset hx
    let e := chartAt ℂ x
    have hx_src : x ∈ e.source := mem_chart_source ℂ x
    have hO_open : IsOpen (e.target ∩ (ψ ∘ e.symm) ⁻¹' e.source) :=
      (ψ.continuous.comp_continuousOn e.continuousOn_symm).isOpen_inter_preimage
        e.open_target e.open_source
    have hO_mem : e x ∈ e.target ∩ (ψ ∘ e.symm) ⁻¹' e.source := by
      refine ⟨e.map_source hx_src, ?_⟩
      show ψ (e.symm (e x)) ∈ e.source
      rw [e.left_inv hx_src, hψx]
      exact hx_src
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO_open (e x) hO_mem
    let h : ℂ → ℂ := fun w => e (ψ (e.symm w)) - w
    have hh_diff : DifferentiableOn ℂ h (Metric.ball (e x) r) := by
      intro w hw
      have hwO := hball hw
      have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm w :=
        (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω)).contMDiffAt
          (e.open_target.mem_nhds hwO.1)
      have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e (ψ (e.symm w)) :=
        (contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (n := ω)).contMDiffAt
          (e.open_source.mem_nhds hwO.2)
      have h3 := (contMDiffAt_iff_contDiffAt.1 (h2.comp w ((ψ.contMDiff _).comp w h1))).differentiableAt le_top
      exact (h3.sub differentiableAt_id).differentiableWithinAt
    have hh_ana : AnalyticOnNhd ℂ h (Metric.ball (e x) r) :=
      hh_diff.analyticOnNhd Metric.isOpen_ball
    have hW_open : IsOpen (e.symm '' Metric.ball (e x) r) :=
      e.isOpen_image_symm_of_subset_target Metric.isOpen_ball (fun w hw => (hball hw).1)
    have hxW : x ∈ e.symm '' Metric.ball (e x) r :=
      ⟨e x, Metric.mem_ball_self hr, e.left_inv hx_src⟩
    obtain ⟨y, hyW, hyU⟩ := mem_closure_iff.1 hx (e.symm '' Metric.ball (e x) r) hW_open hxW
    obtain ⟨w₁, hw₁, rfl⟩ := hyW
    have hzero_near : h =ᶠ[𝓝 w₁] 0 := by
      have hpre : e.symm ⁻¹' U ∈ 𝓝 w₁ :=
        (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds (hball hw₁).1)).preimage_mem_nhds
          (hU_open.mem_nhds hyU)
      filter_upwards [hpre, Metric.isOpen_ball.mem_nhds hw₁] with w hwU hwB
      have hψw : ψ (e.symm w) = e.symm w :=
        interior_subset (s := {y : K | ψ y = y}) (show e.symm w ∈ U from hwU)
      show e (ψ (e.symm w)) - w = 0
      rw [hψw, e.right_inv (hball hwB).1, sub_self]
    have hzero_all : Set.EqOn h 0 (Metric.ball (e x) r) :=
      hh_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (e x) r).isPreconnected
        hw₁ hzero_near
    have hfixW : e.symm '' Metric.ball (e x) r ⊆ {z : K | ψ z = z} := by
      rintro _ ⟨w, hw, rfl⟩
      have hw0 : e (ψ (e.symm w)) - w = 0 := hzero_all hw
      have hw1 : e (ψ (e.symm w)) = e (e.symm w) := by
        rw [e.right_inv (hball hw).1]
        exact sub_eq_zero.1 hw0
      exact e.injOn (hball hw).2 (e.map_target (hball hw).1) hw1
    exact interior_maximal hfixW hW_open hxW
  have hU_univ : U = Set.univ := IsClopen.eq_univ ⟨hU_closed, hU_open⟩ hU_ne
  intro x
  have hxU : x ∈ U := hU_univ ▸ Set.mem_univ x
  exact interior_subset (s := {y : K | ψ y = y}) hxU

/-! ### Part 3: Finiteness of map-automorphisms on a nonconstant connected component -/

private theorem exists_mfderiv_ne_zero_of_nonconst
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] [T2Space X]
    {S : AN.NormalizingSurface} {U : Set S.carrier} (hU_clopen : IsClopen U)
    (hU_conn : IsConnected U) {f : S.carrier → X}
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f)
    (hnc : ∃ x ∈ U, ∃ y ∈ U, f x ≠ f y) :
    ∃ z₀ ∈ U, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z₀ ≠ 0 := by
  by_contra hall
  push_neg at hall
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy⟩ := hnc
  let A : Set S.carrier := {z ∈ U | f z = f x₀}
  have hA_closed : IsClosed A :=
    hU_clopen.isClosed.inter (isClosed_eq hf.continuous continuous_const)
  have hA_open : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    let e := chartAt ℂ z
    let eX := chartAt E (f z)
    have hO_open : IsOpen (e.target ∩ e.symm ⁻¹' (U ∩ f ⁻¹' eX.source)) :=
      e.continuousOn_symm.isOpen_inter_preimage e.open_target
        (hU_clopen.isOpen.inter (eX.open_source.preimage hf.continuous))
    have hO_mem : e z ∈ e.target ∩ e.symm ⁻¹' (U ∩ f ⁻¹' eX.source) := by
      refine ⟨e.map_source (mem_chart_source ℂ z), ?_⟩
      show e.symm (e z) ∈ U ∧ f (e.symm (e z)) ∈ eX.source
      rw [e.left_inv (mem_chart_source ℂ z)]
      exact ⟨hz.1, mem_chart_source E (f z)⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO_open (e z) hO_mem
    let g : ℂ → E := fun w => eX (f (e.symm w))
    have hg_const : ∀ w ∈ Metric.ball (e z) r, g w = g (e z) := by
      intro w hw
      exact (convex_ball (e z) r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := g)
        (by
          intro u hu
          have huO := hball hu
          have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e.symm u :=
            (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞)).contMDiffAt
              (e.open_target.mem_nhds huO.1)
          have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ eX (f (e.symm u)) :=
            (contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := ∞)).contMDiffAt
              (eX.open_source.mem_nhds huO.2.2)
          have h3 := (h2.comp u ((hf (e.symm u)).comp u h1)).mdifferentiableAt (by decide)
          exact (mdifferentiableAt_iff_differentiableAt.1 h3).differentiableWithinAt)
        (by
          intro u hu
          have huO := hball hu
          have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm u :=
            ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞)).contMDiffAt
              (e.open_target.mem_nhds huO.1)).mdifferentiableAt (by decide)
          have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) eX (f (e.symm u)) :=
            ((contMDiffOn_chart (I := 𝓘(ℝ, E)) (n := ∞)).contMDiffAt
              (eX.open_source.mem_nhds huO.2.2)).mdifferentiableAt (by decide)
          have h3 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (e.symm u) :=
            (hf (e.symm u)).mdifferentiableAt (by decide)
          have hcomp : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) g u =
              (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) eX (f (e.symm u))).comp
                ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (e.symm u)).comp
                  (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm u)) := by
            have hg_eq : g = eX ∘ (f ∘ e.symm) := rfl
            rw [hg_eq, mfderiv_comp u h2 (h3.comp u h1), mfderiv_comp u h3 h1]
            rfl
          rw [hall (e.symm u) huO.2.1] at hcomp
          simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero] at hcomp
          rw [fderivWithin_of_isOpen Metric.isOpen_ball hu, ← mfderiv_eq_fderiv]
          exact hcomp)
        hw (Metric.mem_ball_self hr)
    have hW_open : IsOpen (e.symm '' Metric.ball (e z) r) :=
      e.isOpen_image_symm_of_subset_target Metric.isOpen_ball (fun w hw => (hball hw).1)
    have hzW : z ∈ e.symm '' Metric.ball (e z) r :=
      ⟨e z, Metric.mem_ball_self hr, e.left_inv (mem_chart_source ℂ z)⟩
    refine Filter.mem_of_superset (hW_open.mem_nhds hzW) ?_
    rintro _ ⟨w, hw, rfl⟩
    have hwO := hball hw
    refine ⟨hwO.2.1, ?_⟩
    have hge := hg_const w hw
    have hfe : f (e.symm w) = f z :=
      eX.injOn hwO.2.2 (mem_chart_source E (f z)) (by
        show g w = eX (f z)
        rw [hge]
        show eX (f (e.symm (e z))) = eX (f z)
        rw [e.left_inv (mem_chart_source ℂ z)])
    exact hfe.trans hz.2
  have hU_sub : U ⊆ A ∪ (U \ A) := fun z hz => by
    by_cases h : z ∈ A
    · exact Or.inl h
    · exact Or.inr ⟨hz, h⟩
  have hdisj : Disjoint A (U \ A) := disjoint_sdiff_self_right
  have hUA_open : IsOpen (U \ A) := hU_clopen.isOpen.sdiff hA_closed
  have hsub := hU_conn.isPreconnected.subset_left_of_subset_union hA_open hUA_open hdisj hU_sub
    ⟨x₀, hx₀, hx₀, rfl⟩
  exact hxy (hsub hy₀).2.symm

set_option maxHeartbeats 800000 in
private theorem nonconstant_component_aut_finite
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [ChartedSpace E X] {M : ClosedSymplectic E X} (J : TameJ M)
    (S : AN.NormalizingSurface) {U : Set S.carrier} (hU_clopen : IsClopen U)
    (hU_conn : IsConnected U) {f : S.carrier → X}
    (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f) (hcr : ∀ z, Neck.CR J f z)
    (hnc : ∃ x ∈ U, ∃ y ∈ U, f x ≠ f y) :
    let O : TopologicalSpace.Opens S.carrier := ⟨U, hU_clopen.isOpen⟩
    Set.Finite {φ : O ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ O | ∀ z : O, f (φ z).1 = f z.1} := by
  classical
  haveI : T2Space X := M.hausdorff
  haveI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  haveI : FiniteDimensional ℝ E := M.symp.finite
  let O : TopologicalSpace.Opens S.carrier := ⟨U, hU_clopen.isOpen⟩
  haveI : ConnectedSpace O := Subtype.connectedSpace hU_conn
  obtain ⟨z₀, hz₀U, hdz₀⟩ := exists_mfderiv_ne_zero_of_nonconst hU_clopen hU_conn hf hnc
  let e := chartAt ℂ z₀
  let eX := chartAt E (f z₀)
  -- Check that `v := mfderiv f z₀ 1 ≠ 0` and `mfderiv f z₀` is injective
  set D : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z₀ with hD_def
  have hv_ne : D (1 : ℂ) ≠ 0 := by
    intro h0
    apply hdz₀
    ext c
    have hc : c = c.re • (1 : ℂ) + c.im • Complex.I := by simp [Complex.real_smul]
    conv_lhs => rw [hc]
    rw [map_add, _root_.map_smul, _root_.map_smul]
    have hI : D Complex.I = J.ac.endo (f z₀) (D 1) := by
      have h := hcr z₀ 1
      rwa [mul_one] at h
    rw [hI, h0, map_zero, smul_zero, smul_zero, add_zero]
    rfl
  have hω_pos : 0 < M.symp.omega (f z₀) (D 1) (J.ac.endo (f z₀) (D 1)) :=
    J.tame (f z₀) (D 1) hv_ne
  have hD_inj : Function.Injective D := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    let Aop : E →L[ℝ] E := J.ac.endo (f z₀)
    have hI : D Complex.I = Aop (D 1) := by
      have h := hcr z₀ 1; rwa [mul_one] at h
    have hDc : D c = c.re • D 1 + c.im • Aop (D 1) := by
      have h : c = c.re • (1 : ℂ) + c.im • Complex.I := by simp [Complex.real_smul]
      conv_lhs => rw [h]
      rw [map_add, _root_.map_smul, _root_.map_smul, hI]
    have hcomb := Neck.energy_combination J (f z₀) (D 1) c.re c.im
    let v1 : TangentSpace 𝓘(ℝ, E) (f z₀) := D 1
    have hDc0 : c.re • v1 + c.im • (J.ac.endo (f z₀)) v1 = 0 := hDc.symm.trans hc
    rw [hDc0, map_zero, LinearMap.zero_apply] at hcomb
    have hsq0 : c.re ^ 2 + c.im ^ 2 = 0 := (mul_eq_zero.1 hcomb.symm).resolve_right hω_pos.ne'
    have hre : c.re = 0 := by nlinarith
    have him : c.im = 0 := by nlinarith
    exact Complex.ext hre him
  -- Lower norm bound `c₀ * ‖w‖ ≤ ‖D w‖` via compactness of unit sphere in `ℂ`
  have hc₀_ex : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ w : ℂ, c₀ * ‖w‖ ≤ ‖D w‖ := by
    obtain ⟨w₁, hw₁, hmin⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn
      ⟨(1 : ℂ), by simp⟩ (D.continuous.norm.continuousOn)
    have hw₁_ne : w₁ ≠ 0 := by
      intro h0; rw [h0] at hw₁; simp at hw₁
    have hDw₁ : 0 < ‖D w₁‖ := norm_pos_iff.2 (fun h => hw₁_ne (hD_inj (h.trans (map_zero D).symm)))
    refine ⟨‖D w₁‖, hDw₁, fun w => ?_⟩
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hnorm : 0 < ‖w‖ := norm_pos_iff.2 hw0
      have hunit : (‖w‖⁻¹ • w) ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnorm.le),
          inv_mul_cancel₀ hnorm.ne']
      have hle : ‖D w₁‖ ≤ ‖D (‖w‖⁻¹ • w)‖ := hmin hunit
      rw [_root_.map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hnorm.le)] at hle
      have hmul := mul_le_mul_of_nonneg_right hle hnorm.le
      rwa [inv_mul_eq_div, div_mul_cancel₀ _ hnorm.ne'] at hmul
  obtain ⟨c₀, hc₀_pos, hc₀_bound⟩ := hc₀_ex
  -- Work in charts around `z₀` and `f z₀`
  let w₀ : ℂ := e z₀
  let g : ℂ → E := writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) z₀ f
  have hg_cd : ContDiffAt ℝ ∞ g w₀ :=
    (contMDiffAt_iff.1 (hf z₀)).2.contDiffAt (by simp [modelWithCornersSelf_coe])
  have hg_strict : HasStrictFDerivAt g D w₀ := by
    have h1 := (hg_cd.of_le (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).hasStrictFDerivAt le_rfl
    have h2 : fderiv ℝ g w₀ = D := by
      have hmf := (hf z₀).mdifferentiableAt (by decide)
      rw [hD_def, mfderiv, if_pos hmf]
      simp only [g, w₀, extChartAt_coe, modelWithCornersSelf_coe,
        Set.range_id, fderivWithin_univ, Function.comp_id, Function.id_comp]
      rfl
    rwa [h2] at h1
  -- Find `r > 0` so that `g` is injective on `ball w₀ r`, `e.symm '' ball w₀ r ⊆ U`,
  -- `f '' (e.symm '' ball w₀ r) ⊆ eX.source`, and `energyDensity > 0` on `ball w₀ r`
  have hO_open : IsOpen (e.target ∩ e.symm ⁻¹' (U ∩ f ⁻¹' eX.source)) :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target
      (hU_clopen.isOpen.inter (eX.open_source.preimage hf.continuous))
  have hO_mem : w₀ ∈ e.target ∩ e.symm ⁻¹' (U ∩ f ⁻¹' eX.source) := by
    refine ⟨e.map_source (mem_chart_source ℂ z₀), ?_⟩
    show e.symm (e z₀) ∈ U ∧ f (e.symm (e z₀)) ∈ eX.source
    rw [e.left_inv (mem_chart_source ℂ z₀)]
    exact ⟨hz₀U, mem_chart_source E (f z₀)⟩
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 hO_open w₀ hO_mem
  -- Energy density at `w₀` is `ω(D 1, J D 1) > 0`
  have hed_w₀ : energyDensity J (f ∘ e.symm) w₀ =
      M.symp.omega (f z₀) (D 1) (J.ac.endo (f z₀) (D 1)) := by
    unfold energyDensity
    have he1 : (f ∘ e.symm) w₀ = f z₀ := congrArg f (e.left_inv (mem_chart_source ℂ z₀))
    have hmf_eq : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (f ∘ e.symm) w₀ (1 : ℂ) = D 1 := by
      have h_es : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm w₀ :=
        ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞)).contMDiffAt
          (e.open_target.mem_nhds (e.map_source (mem_chart_source ℂ z₀)))).mdifferentiableAt (by decide)
      have h_f : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (e.symm w₀) :=
        (hf _).mdifferentiableAt (by decide)
      rw [mfderiv_comp w₀ h_f h_es]
      have hes_id : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e.symm w₀ = ContinuousLinearMap.id ℝ ℂ := by
        rw [mfderiv, if_pos h_es]
        have hloc : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) w₀ e.symm =ᶠ[𝓝 w₀] id := by
          filter_upwards [e.open_target.mem_nhds (e.map_source (mem_chart_source ℂ z₀))] with w hw
          show (chartAt ℂ (e.symm w₀)) (e.symm w) = w
          rw [e.left_inv (mem_chart_source ℂ z₀)]
          exact e.right_inv hw
        have hfeq : fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) w₀ e.symm) w₀ =
            fderiv ℝ (id : ℂ → ℂ) w₀ := hloc.fderiv_eq
        change fderivWithin ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) w₀ e.symm)
            (Set.range (id : ℂ → ℂ)) w₀ = ContinuousLinearMap.id ℝ ℂ
        rw [Set.range_id, fderivWithin_univ, hfeq, fderiv_id]
      have hzs : e.symm w₀ = z₀ := e.left_inv (mem_chart_source ℂ z₀)
      rw [hes_id]
      change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f (e.symm w₀) : ℂ →L[ℝ] E) (1 : ℂ) = D 1
      exact congrArg (fun z : S.carrier => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z : ℂ →L[ℝ] E) (1 : ℂ)) hzs
    rw [he1]
    exact congrArg₂ (fun u v => M.symp.omega (f z₀) u v) hmf_eq
      (congrArg (J.ac.endo (f z₀)) hmf_eq)
  have hhol_e : HolomorphicOn J (f ∘ e.symm) e.target :=
    Neck.holomorphicOn_surface J S hf hcr e.open_target
      (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω))
  have hed_cont : ContinuousAt (energyDensity J (f ∘ e.symm)) w₀ :=
    (GromovLocal.Decay.continuousOn_energyDensity hhol_e e.open_target).continuousAt
      (e.open_target.mem_nhds (e.map_source (mem_chart_source ℂ z₀)))
  have hed_pos_near : ∀ᶠ w in 𝓝 w₀, 0 < energyDensity J (f ∘ e.symm) w :=
    hed_cont.eventually (Ioi_mem_nhds (hed_w₀ ▸ hω_pos))
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.eventually_nhds_iff.1 hed_pos_near
  -- Strict derivative gives local injectivity on `ball w₀ r₃`
  have hstrict_near : ∀ᶠ p : ℂ × ℂ in 𝓝 (w₀, w₀),
      ‖g p.1 - g p.2 - D (p.1 - p.2)‖ ≤ (c₀ / 2) * ‖p.1 - p.2‖ :=
    hg_strict.isLittleO.bound (by linarith)
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hstrict_near
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := hstrict_near
  obtain ⟨r₃, hr₃, hball₃⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hP hQ)
  set r : ℝ := min r₁ (min r₂ r₃) with hr_def
  have hr_pos : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
  have hball_sub₁ : Metric.ball w₀ r ⊆ e.target ∩ e.symm ⁻¹' (U ∩ f ⁻¹' eX.source) :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁
  have hf_inj_W : Set.InjOn f (e.symm '' Metric.ball w₀ r) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
    have ha₃ : a ∈ Metric.ball w₀ r₃ :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) ha
    have hb₃ : b ∈ Metric.ball w₀ r₃ :=
      Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hb
    have hga : g a = eX (f (e.symm a)) := rfl
    have hgb : g b = eX (f (e.symm b)) := rfl
    have hgab : g a = g b := by rw [hga, hgb, hab]
    have hbound := hPQ (hball₃ ha₃).1 (hball₃ hb₃).2
    rw [hgab, sub_self, zero_sub, norm_neg] at hbound
    have hlow := hc₀_bound (a - b)
    have hnorm0 : ‖a - b‖ = 0 := by nlinarith [norm_nonneg (a - b)]
    have hab' : a = b := sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
    rw [hab']
  -- Positive local energy on `ball w₀ r`
  set η : ℝ≥0∞ := localEnergy J (f ∘ e.symm) (Metric.ball w₀ r) with hη_def
  have hη_pos : 0 < η := by
    unfold localEnergy at hη_def
    rw [hη_def]
    by_contra h0
    rw [not_lt, nonpos_iff_eq_zero] at h0
    have hcont_en : ContinuousOn (fun w => ENNReal.ofReal (energyDensity J (f ∘ e.symm) w))
        (Metric.ball w₀ r) :=
      ENNReal.continuous_ofReal.comp_continuousOn
        ((GromovLocal.Decay.continuousOn_energyDensity hhol_e e.open_target).mono
          (fun w hw => (hball_sub₁ hw).1))
    have h0' : (fun w => ENNReal.ofReal (energyDensity J (f ∘ e.symm) w)) =ᵐ[volume.restrict (Metric.ball w₀ r)] 0 :=
      (lintegral_eq_zero_iff' (hcont_en.aemeasurable Metric.isOpen_ball.measurableSet)).1 h0
    have hmeas_pos : volume (Metric.ball w₀ r) ≠ 0 :=
      (Metric.measure_ball_pos volume w₀ hr_pos).ne'
    have hpos_all : ∀ w ∈ Metric.ball w₀ r,
        0 < ENNReal.ofReal (energyDensity J (f ∘ e.symm) w) := fun w hw => by
      refine ENNReal.ofReal_pos.2 ?_
      exact hball₂ (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hw)
    have hae := (ae_restrict_iff' Metric.isOpen_ball.measurableSet).1 h0'
    have hsub : Metric.ball w₀ r ⊆ {w | ¬ (w ∈ Metric.ball w₀ r →
        ENNReal.ofReal (energyDensity J (f ∘ e.symm) w) = 0)} := fun w hw h =>
      (hpos_all w hw).ne' (h hw)
    exact hmeas_pos (measure_mono_null hsub hae)
  -- Define `W : Set O` and show `{φ '' W | φ ∈ G}` are pairwise disjoint
  let W_S : Set S.carrier := e.symm '' Metric.ball w₀ r
  have hW_S_sub : W_S ⊆ U := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hball_sub₁ hw).2.1
  let W : Set O := (Subtype.val : O → S.carrier) ⁻¹' W_S
  have hW_open : IsOpen W :=
    (e.isOpen_image_symm_of_subset_target Metric.isOpen_ball (fun w hw => (hball_sub₁ hw).1)).preimage
      continuous_subtype_val
  have hW_ne : W.Nonempty := ⟨⟨z₀, hz₀U⟩, w₀, Metric.mem_ball_self hr_pos,
    e.left_inv (mem_chart_source ℂ z₀)⟩
  let G : Set (O ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ O) := {φ | ∀ z : O, f (φ z).1 = f z.1}
  have hG_disj : G.PairwiseDisjoint (fun φ => (Subtype.val : O → S.carrier) '' (φ '' W)) := by
    intro φ₁ hφ₁ φ₂ hφ₂ hne
    show Disjoint _ _
    rw [Set.disjoint_left]
    rintro _ ⟨x₁, ⟨y₁, hy₁, rfl⟩, rfl⟩ ⟨x₂, ⟨y₂, hy₂, rfl⟩, hEq⟩
    have hx_eq : φ₁ y₁ = φ₂ y₂ := Subtype.ext hEq.symm
    let ψ : O ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ O := φ₁.trans φ₂.symm
    let V' : Set O := W ∩ ψ ⁻¹' W
    have hV'_open : IsOpen V' := hW_open.inter (hW_open.preimage ψ.continuous)
    have hV'_ne : V'.Nonempty := ⟨y₁, hy₁, by
      show φ₂.symm (φ₁ y₁) ∈ W
      rw [hx_eq, φ₂.symm_apply_apply]
      exact hy₂⟩
    have hV'_fix : ∀ x ∈ V', ψ x = x := by
      intro x ⟨hxW, hψxW⟩
      have hf_eq : f (ψ x).1 = f x.1 := by
        have h1 : f (φ₂ (ψ x)).1 = f (ψ x).1 := hφ₂ (ψ x)
        have h2 : φ₂ (ψ x) = φ₁ x := φ₂.apply_symm_apply (φ₁ x)
        rw [h2, hφ₁ x] at h1
        exact h1.symm
      exact Subtype.ext (hf_inj_W hψxW hxW hf_eq)
    have hall := identity_theorem_connected ψ hV'_open hV'_ne hV'_fix
    apply hne
    ext z
    have hz := hall z
    show (φ₁ z).1 = (φ₂ z).1
    have h2 : φ₂ (φ₂.symm (φ₁ z)) = φ₂ z := congrArg φ₂ hz
    rw [φ₂.apply_symm_apply] at h2
    exact congrArg Subtype.val h2
  -- Each `φ ∈ G` contributes at least `η` to `surfaceEnergy J S f ((Subtype.val '' (φ '' W)))`
  have hG_energy : ∀ φ ∈ G, η ≤ surfaceEnergy J S f ((Subtype.val : O → S.carrier) '' (φ '' W)) := by
    intro φ hφ
    let σ : ℂ → S.carrier := fun w =>
      if hw : w ∈ Metric.ball w₀ r then (φ ⟨e.symm w, (hball_sub₁ hw).2.1⟩).1 else z₀
    have hσ_mdiff : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω σ (Metric.ball w₀ r) := by
      intro w hw
      have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm w :=
        (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω)).contMDiffAt
          (e.open_target.mem_nhds (hball_sub₁ hw).1)
      let σO : ℂ → O := fun u =>
        if hu : u ∈ Metric.ball w₀ r then ⟨e.symm u, (hball_sub₁ hu).2.1⟩ else ⟨z₀, hz₀U⟩
      have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω σO w := by
        rw [contMDiffAt_iff]
        have h1' := contMDiffAt_iff.1 h1
        refine ⟨?_, ?_⟩
        · have hev : (fun u : ℂ => (σO u).1) =ᶠ[𝓝 w] e.symm := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hw] with u hu
            show (σO u).1 = e.symm u
            simp only [σO, dif_pos hu]
          exact Topology.IsInducing.subtypeVal.continuousAt_iff.2 (h1'.1.congr hev.symm)
        · have hσOw : σO w = ⟨e.symm w, (hball_sub₁ hw).2.1⟩ := dif_pos hw
          have hev : (extChartAt 𝓘(ℂ, ℂ) (σO w) ∘ σO ∘ (extChartAt 𝓘(ℂ, ℂ) w).symm) =ᶠ[𝓝 (extChartAt 𝓘(ℂ, ℂ) w w)]
              (extChartAt 𝓘(ℂ, ℂ) (e.symm w) ∘ e.symm ∘ (extChartAt 𝓘(ℂ, ℂ) w).symm) := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hw] with u hu
            change (chartAt ℂ (σO w)) (σO u) = (chartAt ℂ (e.symm w)) (e.symm u)
            rw [hσOw]
            have hσOu : σO u = ⟨e.symm u, (hball_sub₁ hu).2.1⟩ := dif_pos hu
            rw [hσOu]
            rfl
          refine h1'.2.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) ?_
          change (chartAt ℂ (σO w)) (σO w) = (chartAt ℂ (e.symm w)) (e.symm w)
          rw [hσOw]
          rfl
      have h3 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun u : ℂ => (φ (σO u)).1) w :=
        (contMDiff_subtype_val _).comp w ((φ.contMDiff _).comp w h2)
      have hev_σ : σ =ᶠ[𝓝 w] fun u : ℂ => (φ (σO u)).1 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hw] with u hu
        simp only [σ, σO, dif_pos hu]
      exact (h3.congr_of_eventuallyEq hev_σ).contMDiffWithinAt
    have hσ_inj : Set.InjOn σ (Metric.ball w₀ r) := by
      intro a ha b hb hab
      simp only [σ, dif_pos ha, dif_pos hb] at hab
      have h1 : (⟨e.symm a, (hball_sub₁ ha).2.1⟩ : O) = ⟨e.symm b, (hball_sub₁ hb).2.1⟩ :=
        φ.injective (Subtype.ext hab)
      exact e.symm.injOn (hball_sub₁ ha).1 (hball_sub₁ hb).1 (congrArg Subtype.val h1)
    have hσ_img : σ '' Metric.ball w₀ r = (Subtype.val : O → S.carrier) '' (φ '' W) := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        simp only [σ, dif_pos hw]
        exact ⟨φ ⟨e.symm w, (hball_sub₁ hw).2.1⟩, ⟨⟨e.symm w, (hball_sub₁ hw).2.1⟩, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨y, ⟨w, hw, hwy⟩, rfl⟩, rfl⟩
        refine ⟨w, hw, ?_⟩
        simp only [σ, dif_pos hw]
        have hy : y = ⟨e.symm w, (hball_sub₁ hw).2.1⟩ := Subtype.ext hwy.symm
        rw [hy]
    have hfeq : localEnergy J (f ∘ σ) (Metric.ball w₀ r) = η := by
      rw [hη_def]
      unfold localEnergy
      refine setLIntegral_congr_fun Metric.isOpen_ball.measurableSet (Filter.Eventually.of_forall fun w hw => ?_)
      have hev : (f ∘ σ) =ᶠ[𝓝 w] (f ∘ e.symm) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hw] with u hu
        simp only [Function.comp_apply, σ, dif_pos hu]
        exact hφ ⟨e.symm u, (hball_sub₁ hu).2.1⟩
      have hd := hev.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, E))
      have hv := hev.eq_of_nhds
      unfold energyDensity
      rw [hd, hv]
    rw [← hfeq, ← hσ_img]
    exact Neck.localEnergy_le_surfaceEnergy J S hf hcr Metric.isOpen_ball hσ_mdiff hσ_inj
  -- Finite total energy bounds the cardinality of any finite subset of `G`
  have htot : surfaceEnergy J S f Set.univ < ⊤ := surfaceEnergy_lt_top J S hf hcr
  by_contra hinf
  have hη_half : 0 < min (η / 2) 1 := lt_min (ENNReal.half_pos hη_pos.ne') zero_lt_one
  set δ : ℝ≥0∞ := min (η / 2) 1
  have hδ_lt_η : δ < η := by
    rcases eq_or_ne η ⊤ with htop | hfin
    · rw [htop]; exact lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top
    · exact lt_of_le_of_lt (min_le_left _ _) (ENNReal.half_lt_self hη_pos.ne' hfin)
  have hδ_fin : δ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  -- Pick `N : ℕ` with `surfaceEnergy < N * δ`
  obtain ⟨N, hN⟩ : ∃ N : ℕ, surfaceEnergy J S f Set.univ < (N : ℝ≥0∞) * δ := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((surfaceEnergy J S f Set.univ).toReal / δ.toReal)
    refine ⟨n + 1, ?_⟩
    have hδr : 0 < δ.toReal := ENNReal.toReal_pos hη_half.ne' hδ_fin
    have h1 : (surfaceEnergy J S f Set.univ).toReal < ((n + 1 : ℕ) : ℝ) * δ.toReal := by
      have h2 := (div_lt_iff₀ hδr).1 hn
      push_cast
      linarith
    rw [← ENNReal.ofReal_toReal htot.ne, ← ENNReal.ofReal_toReal hδ_fin,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_lt_ofReal_iff (mul_pos (Nat.cast_pos.2 (Nat.succ_pos n)) hδr) |>.2 h1
  obtain ⟨F, hFG, hFcard⟩ := (Set.Infinite.exists_subset_card_eq hinf N)
  -- For each `φ ∈ F`, extract a finite disjoint chart family inside `φ '' W` with energy `≥ δ`
  have hpiece : ∀ φ : O ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ O, φ ∈ F →
      ∃ (t : Finset S.carrier) (V : S.carrier → Set ℂ),
        (∀ z ∈ t, MeasurableSet (V z) ∧ V z ⊆ (chartAt ℂ z).target ∧
          (chartAt ℂ z).symm '' V z ⊆ (Subtype.val : O → S.carrier) '' (φ '' W)) ∧
        (t : Set S.carrier).PairwiseDisjoint (fun z => (chartAt ℂ z).symm '' V z) ∧
        δ ≤ ∑ z ∈ t, localEnergy J (f ∘ (chartAt ℂ z).symm) (V z) := by
    intro φ hφF
    have hlt : δ < surfaceEnergy J S f ((Subtype.val : O → S.carrier) '' (φ '' W)) :=
      lt_of_lt_of_le hδ_lt_η (hG_energy φ (hFG hφF))
    unfold surfaceEnergy at hlt
    rw [lt_iSup_iff] at hlt; obtain ⟨t, hlt⟩ := hlt
    rw [lt_iSup_iff] at hlt; obtain ⟨V, hlt⟩ := hlt
    rw [lt_iSup_iff] at hlt; obtain ⟨hV, hlt⟩ := hlt
    rw [lt_iSup_iff] at hlt; obtain ⟨hdisj, hlt⟩ := hlt
    exact ⟨t, V, hV, hdisj, hlt.le⟩
  -- Combine the witnesses across `φ ∈ F` into one disjoint family in `Set.univ`
  let tF : (φ : F) → Finset S.carrier := fun φ => (hpiece φ.1 φ.2).choose
  let VF : (φ : F) → S.carrier → Set ℂ := fun φ => (hpiece φ.1 φ.2).choose_spec.choose
  have hspecF : ∀ φ : F,
      (∀ z ∈ tF φ, MeasurableSet (VF φ z) ∧ VF φ z ⊆ (chartAt ℂ z).target ∧
        (chartAt ℂ z).symm '' VF φ z ⊆ (Subtype.val : O → S.carrier) '' (φ.1 '' W)) ∧
      ((tF φ : Set S.carrier).PairwiseDisjoint fun z => (chartAt ℂ z).symm '' VF φ z) ∧
      δ ≤ ∑ z ∈ tF φ, localEnergy J (f ∘ (chartAt ℂ z).symm) (VF φ z) :=
    fun φ => (hpiece φ.1 φ.2).choose_spec.choose_spec
  let T : Finset S.carrier := Finset.univ.biUnion (fun φ : F => tF φ)
  let Vtot : S.carrier → Set ℂ := fun z =>
    ⋃ φ ∈ (Finset.univ : Finset F).filter (fun φ => z ∈ tF φ), VF φ z
  have hVtot_ok : ∀ z ∈ T, MeasurableSet (Vtot z) ∧ Vtot z ⊆ (chartAt ℂ z).target ∧
      (chartAt ℂ z).symm '' Vtot z ⊆ Set.univ := by
    intro z _
    refine ⟨Finset.measurableSet_biUnion _ fun φ hφ => ((hspecF φ).1 z (Finset.mem_filter.1 hφ).2).1,
      Set.iUnion₂_subset fun φ hφ => ((hspecF φ).1 z (Finset.mem_filter.1 hφ).2).2.1,
      Set.subset_univ _⟩
  have hVtot_disj : (T : Set S.carrier).PairwiseDisjoint (fun z => (chartAt ℂ z).symm '' Vtot z) := by
    intro a _ b _ hab
    show Disjoint _ _
    rw [Set.disjoint_left]
    rintro y ⟨wa, hwa, rfl⟩ ⟨wb, hwb, hEq⟩
    rw [Set.mem_iUnion₂] at hwa hwb
    obtain ⟨φa, hφa, hwa'⟩ := hwa
    obtain ⟨φb, hφb, hwb'⟩ := hwb
    have hza : a ∈ tF φa := (Finset.mem_filter.1 hφa).2
    have hzb : b ∈ tF φb := (Finset.mem_filter.1 hφb).2
    by_cases hφeq : φa = φb
    · subst hφeq
      exact Set.disjoint_left.1 ((hspecF φa).2.1 hza hzb hab) ⟨wa, hwa', rfl⟩ ⟨wb, hwb', hEq⟩
    · have hma := ((hspecF φa).1 a hza).2.2 ⟨wa, hwa', rfl⟩
      have hmb := ((hspecF φb).1 b hzb).2.2 ⟨wb, hwb', hEq⟩
      exact Set.disjoint_left.1
        (hG_disj (hFG φa.2) (hFG φb.2) (fun h => hφeq (Subtype.ext h))) hma hmb
  have hsum_ge : (N : ℝ≥0∞) * δ ≤ ∑ z ∈ T, localEnergy J (f ∘ (chartAt ℂ z).symm) (Vtot z) := by
    have hcard_eq : (N : ℝ≥0∞) * δ = ∑ _φ : F, δ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hFcard, nsmul_eq_mul]
    rw [hcard_eq]
    calc ∑ _φ : F, δ
        ≤ ∑ φ : F, ∑ z ∈ tF φ, localEnergy J (f ∘ (chartAt ℂ z).symm) (VF φ z) :=
          Finset.sum_le_sum fun φ _ => (hspecF φ).2.2
      _ = ∑ z ∈ T, ∑ φ ∈ (Finset.univ : Finset F).filter (fun φ => z ∈ tF φ),
            localEnergy J (f ∘ (chartAt ℂ z).symm) (VF φ z) := by
          trans ∑ φ : F, ∑ z ∈ T, if z ∈ tF φ then localEnergy J (f ∘ (chartAt ℂ z).symm) (VF φ z) else 0
          · refine Finset.sum_congr rfl fun φ _ => ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext z; simp only [Finset.mem_filter, T, Finset.mem_biUnion, Finset.mem_univ, true_and]
            exact ⟨fun hz => ⟨⟨φ, hz⟩, hz⟩, fun ⟨_, hz⟩ => hz⟩
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.sum_filter]
      _ = ∑ z ∈ T, localEnergy J (f ∘ (chartAt ℂ z).symm) (Vtot z) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          unfold localEnergy Vtot
          refine (lintegral_biUnion_finset ?_ ?_ _).symm
          · intro φa hφa φb hφb hne
            show Disjoint _ _
            rw [Set.disjoint_left]
            intro w hwa hwb
            have hza : z ∈ tF φa := (Finset.mem_filter.1 hφa).2
            have hzb : z ∈ tF φb := (Finset.mem_filter.1 hφb).2
            have hma := ((hspecF φa).1 z hza).2.2 ⟨w, hwa, rfl⟩
            have hmb := ((hspecF φb).1 z hzb).2.2 ⟨w, hwb, rfl⟩
            exact Set.disjoint_left.1
              (hG_disj (hFG φa.2) (hFG φb.2) (fun h => hne (Subtype.ext h))) hma hmb
          · intro φ hφ
            exact ((hspecF φ).1 z (Finset.mem_filter.1 hφ).2).1
  have hle_tot : ∑ z ∈ T, localEnergy J (f ∘ (chartAt ℂ z).symm) (Vtot z) ≤
      surfaceEnergy J S f Set.univ := by
    unfold surfaceEnergy
    exact le_iSup_of_le T (le_iSup_of_le Vtot (le_iSup_of_le hVtot_ok (le_iSup_of_le hVtot_disj le_rfl)))
  exact not_lt_of_ge (hsum_ge.trans hle_tot) hN

/-! ### Part 4: Global map stability from non-constancy on unstable rational components -/

private theorem isClopen_comp {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
    (K : ConnectedComponents N) :
    IsClopen {x : N | ConnectedComponents.mk x = K} := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
  have hEq : {y : N | ConnectedComponents.mk y = ConnectedComponents.mk x} =
      connectedComponent x := by
    ext y; exact ConnectedComponents.coe_eq_coe'
  rw [hEq]
  refine ⟨isClosed_connectedComponent, ?_⟩
  rw [isOpen_iff_mem_nhds]
  intro y hy
  let he := chartAt ℂ y
  have hy_src : y ∈ he.source := mem_chart_source ℂ y
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 he.open_target (he y) (he.map_source hy_src)
  have hpre_open : IsOpen (he.source ∩ he ⁻¹' Metric.ball (he y) r) :=
    he.continuousOn_toFun.isOpen_inter_preimage he.open_source Metric.isOpen_ball
  have hpre_mem : y ∈ he.source ∩ he ⁻¹' Metric.ball (he y) r :=
    ⟨hy_src, Metric.mem_ball_self hr⟩
  have hpre_eq : he.symm '' Metric.ball (he y) r = he.source ∩ he ⁻¹' Metric.ball (he y) r := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨he.map_target (hball hw),
        show he (he.symm w) ∈ Metric.ball (he y) r by rwa [he.right_inv (hball hw)]⟩
    · rintro ⟨hz, hzb⟩
      exact ⟨he z, hzb, he.left_inv hz⟩
  have hconn : IsPreconnected (he.source ∩ he ⁻¹' Metric.ball (he y) r) := by
    rw [← hpre_eq]
    exact (convex_ball (he y) r).isPreconnected.image _ (he.continuousOn_symm.mono hball)
  refine Filter.mem_of_superset (hpre_open.mem_nhds hpre_mem) ?_
  exact (hconn.subset_connectedComponent hpre_mem).trans (connectedComponent_eq hy).symm.le

theorem mapStable_of_noConst_hol
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [ChartedSpace E X] {M : ClosedSymplectic E X} (J : TameJ M) {g n : ℕ}
    (B : MarkedCurve g n) {u : B.curve.C → X}
    (hu_hol : IsHolomorphicOnNormalization J B.curve.surface B.curve.ν u)
    (hnc : ∀ K : ConnectedComponents B.curve.N,
      2 * B.curve.componentGenus K + (specialOn B K).ncard ≤ 2 →
      ∃ x y : B.curve.N, ConnectedComponents.mk x = K ∧ ConnectedComponents.mk y = K ∧
        u (B.curve.ν x) ≠ u (B.curve.ν y)) :
    mapStable B.curve.analyticAut B.mark u := by
  classical
  -- Finiteness of `ConnectedComponents B.curve.N`
  haveI : Fintype (ConnectedComponents B.curve.N) := by
    have hcov : (Set.univ : Set B.curve.N) ⊆
        ⋃ K : ConnectedComponents B.curve.N, {x : B.curve.N | ConnectedComponents.mk x = K} :=
      fun x _ => Set.mem_iUnion.2 ⟨ConnectedComponents.mk x, rfl⟩
    have ht_ex := isCompact_univ.elim_finite_subcover
      (fun K : ConnectedComponents B.curve.N => {x : B.curve.N | ConnectedComponents.mk x = K})
      (fun K => (isClopen_comp K).isOpen) hcov
    refine ⟨ht_ex.choose, fun K => ?_⟩
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
    have hx := ht_ex.choose_spec (Set.mem_univ x)
    rw [Set.mem_iUnion₂] at hx
    obtain ⟨K', hK', hxK'⟩ := hx
    exact hxK' ▸ hK'
  let S_aut : Set (Equiv.Perm B.curve.C) :=
    {e | e ∈ B.curve.analyticAut ∧ (∀ i, e (B.mark i) = B.mark i) ∧ ∀ z, u (e z) = u z}
  change S_aut.Finite
  -- Choose a biholomorphic lift on `B.curve.N` for each `e ∈ S_aut`
  let lift : S_aut → B.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ B.curve.N :=
    fun e => e.2.1.choose
  have hlift_ν : ∀ (e : S_aut) (z : B.curve.N), e.1 (B.curve.ν z) = B.curve.ν (lift e z) :=
    fun e => e.2.1.choose_spec
  have hlift_inj : Function.Injective lift := by
    intro e₁ e₂ h
    apply Subtype.ext
    ext c
    obtain ⟨z, rfl⟩ := B.curve.ν_surjective c
    rw [hlift_ν e₁ z, hlift_ν e₂ z, h]
  have hlift_br : ∀ (e : S_aut) (x : B.curve.N),
      x ∈ B.curve.branchPoints → lift e x ∈ B.curve.branchPoints := by
    rintro e x ⟨y, hne, hxy⟩
    refine ⟨lift e y, fun h => hne ((lift e).injective h), ?_⟩
    rw [← hlift_ν e x, ← hlift_ν e y, hxy]
  have hlift_mk : ∀ (e : S_aut) (x : B.curve.N),
      B.curve.ν x ∈ Set.range B.mark → lift e x = x := by
    rintro e x ⟨i, hi⟩
    have h1 : B.curve.ν (lift e x) = B.mark i := by
      rw [← hlift_ν e x, ← hi, e.2.2.1 i]
    by_contra hne
    exact B.legal.2 i ⟨lift e x, x, hne, h1, hi.symm⟩
  -- Induced action on `ConnectedComponents B.curve.N` and `B.curve.branchPoints`
  let compMap : S_aut → ConnectedComponents B.curve.N → ConnectedComponents B.curve.N :=
    fun e => Quotient.map (lift e) (fun a b hab => by
      show connectedComponent (lift e a) = connectedComponent (lift e b)
      exact connectedComponent_eq
        ((lift e).continuous.mapsTo_connectedComponent a (hab.symm ▸ mem_connectedComponent)))
  let Bpts : Finset B.curve.N := B.curve.branchPoints_finite.toFinset
  let F : S_aut → (ConnectedComponents B.curve.N → ConnectedComponents B.curve.N) × (Bpts → Bpts) :=
    fun e => (compMap e, fun x => ⟨lift e x.1,
      B.curve.branchPoints_finite.mem_toFinset.2
        (hlift_br e x.1 (B.curve.branchPoints_finite.mem_toFinset.1 x.2))⟩)
  -- Each fibre of `F` is finite
  have hfibre_fin : ∀ y, (F ⁻¹' {y}).Finite := by
    intro y
    by_cases hne : (F ⁻¹' {y}).Nonempty
    · obtain ⟨e₀, he₀⟩ := hne
      -- For each `K`, define the component automorphism set `Aut_K`
      let O : ConnectedComponents B.curve.N → TopologicalSpace.Opens B.curve.N :=
        fun K => ⟨{x : B.curve.N | ConnectedComponents.mk x = K}, (isClopen_comp K).isOpen⟩
      let Aut : ∀ K : ConnectedComponents B.curve.N, Set (O K ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ O K) :=
        fun K => {φ | (∀ s : O K, s.1 ∈ specialOn B K → φ s = s) ∧
          ∀ z : O K, u (B.curve.ν (φ z).1) = u (B.curve.ν z.1)}
      have hAut_fin : ∀ K : ConnectedComponents B.curve.N, (Aut K).Finite := by
        intro K
        have hclopen : IsClopen {x : B.curve.N | ConnectedComponents.mk x = K} := isClopen_comp K
        have hconn : IsConnected {x : B.curve.N | ConnectedComponents.mk x = K} := by
          obtain ⟨x₀, rfl⟩ := ConnectedComponents.surjective_coe K
          have hEq : {y : B.curve.N | ConnectedComponents.mk y = ConnectedComponents.mk x₀} =
              connectedComponent x₀ := by ext y; exact ConnectedComponents.coe_eq_coe'
          rw [hEq]
          exact ⟨⟨x₀, mem_connectedComponent⟩, isPreconnected_connectedComponent⟩
        by_cases huns : 2 * B.curve.componentGenus K + (specialOn B K).ncard ≤ 2
        · obtain ⟨x, y, hx, hy, hxy⟩ := hnc K huns
          have hfin := nonconstant_component_aut_finite J B.curve.surface hclopen hconn
            hu_hol.1 (Neck.cr_of_normalization J B.curve.surface B.curve.ν u hu_hol)
            ⟨x, hx, y, hy, hxy⟩
          exact hfin.subset fun φ hφ => hφ.2
        · -- `2 * componentGenus K + (specialOn B K).ncard > 2`, so `Model.finite_fixing` applies
          have hsp_fin : (specialOn B K).Finite := by
            have hmk_fin : (B.curve.ν ⁻¹' Set.range B.mark).Finite := by
              have hEq : B.curve.ν ⁻¹' Set.range B.mark = ⋃ i : Fin n, B.curve.ν ⁻¹' {B.mark i} := by
                ext x; simp [eq_comm]
              rw [hEq]
              exact Set.finite_iUnion fun i => B.curve.fibre_finite _
            exact (B.curve.branchPoints_finite.union hmk_fin).subset fun x hx => hx.2
          have hgt : 2 < 2 * B.curve.componentGenus K + (specialOn B K).ncard := by omega
          haveI : CompactSpace (O K) := isCompact_iff_compactSpace.1 hclopen.isClosed.isCompact
          haveI : ConnectedSpace (O K) := Subtype.connectedSpace hconn
          let S_K_set : Set (O K) := (Subtype.val : O K → B.curve.N) ⁻¹' specialOn B K
          have hSK_fin : S_K_set.Finite := hsp_fin.preimage Subtype.val_injective.injOn
          let S_K : Finset (O K) := hSK_fin.toFinset
          have hSK_card : S_K.card = (specialOn B K).ncard := by
            have himg : (Subtype.val : O K → B.curve.N) '' S_K_set = specialOn B K := by
              ext x
              constructor
              · rintro ⟨a, ha, rfl⟩; exact ha
              · intro hx; exact ⟨⟨x, hx.1⟩, hx, rfl⟩
            rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective,
              Set.ncard_eq_toFinset_card _ hSK_fin]
          have hgen_eq : Module.finrank ℚ (VFC.HQ 1 (O K)) / 2 = B.curve.componentGenus K := rfl
          have hst : 2 < 2 * (Module.finrank ℚ (VFC.HQ 1 (O K)) / 2) + S_K.card := by
            rw [hgen_eq, hSK_card]; exact hgt
          have hfin := ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.finite_fixing
            (O K) S_K hst
          exact hfin.subset fun φ hφ s hs => hφ.1 s (hSK_fin.mem_toFinset.1 hs)
      -- Map `F ⁻¹' {y}` injectively into `∀ K, Aut K`
      have hψ_comp : ∀ e ∈ F ⁻¹' {y}, ∀ x : B.curve.N,
          ConnectedComponents.mk ((lift e₀).symm (lift e x)) = ConnectedComponents.mk x := by
        intro e he x
        have hcomp_eq : compMap e = compMap e₀ :=
          congrArg Prod.fst ((Set.mem_singleton_iff.1 he).trans (Set.mem_singleton_iff.1 he₀).symm)
        have h1 : ConnectedComponents.mk (lift e x) = ConnectedComponents.mk (lift e₀ x) :=
          congrFun hcomp_eq (ConnectedComponents.mk x)
        have h2 := (lift e₀).symm.continuous.mapsTo_connectedComponent (lift e₀ x)
          (ConnectedComponents.coe_eq_coe'.1 h1)
        rw [Diffeomorph.symm_apply_apply] at h2
        exact ConnectedComponents.coe_eq_coe'.2 h2
      have hψ_inv_comp : ∀ e ∈ F ⁻¹' {y}, ∀ x : B.curve.N,
          ConnectedComponents.mk ((lift e).symm (lift e₀ x)) = ConnectedComponents.mk x := by
        intro e he x
        have h1 := hψ_comp e he ((lift e).symm (lift e₀ x))
        rw [Diffeomorph.apply_symm_apply, Diffeomorph.symm_apply_apply] at h1
        exact h1.symm
      let toProd : ↥(F ⁻¹' {y}) → (∀ K : ConnectedComponents B.curve.N, ↥(Aut K)) := fun e K =>
        let φ : O K ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ O K :=
          { toFun := fun x => ⟨(lift e₀).symm (lift e.1 x.1), by
              show ConnectedComponents.mk ((lift e₀).symm (lift e.1 x.1)) = K
              rw [hψ_comp e.1 e.2 x.1]; exact x.2⟩
            invFun := fun x => ⟨(lift e.1).symm (lift e₀ x.1), by
              show ConnectedComponents.mk ((lift e.1).symm (lift e₀ x.1)) = K
              rw [hψ_inv_comp e.1 e.2 x.1]; exact x.2⟩
            left_inv := fun x => Subtype.ext (by simp)
            right_inv := fun x => Subtype.ext (by simp)
            contMDiff_toFun := fun x => by
              rw [contMDiffAt_iff]
              have hcomp : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
                  (fun z : O K => (lift e₀).symm (lift e.1 z.1)) x :=
                ((lift e₀).symm.contMDiff _).comp x (((lift e.1).contMDiff _).comp x
                  (contMDiff_subtype_val x))
              have h' := contMDiffAt_iff.1 hcomp
              have hcont : Continuous (fun z : O K =>
                  (⟨(lift e₀).symm (lift e.1 z.1), by
                    show ConnectedComponents.mk ((lift e₀).symm (lift e.1 z.1)) = K
                    rw [hψ_comp e.1 e.2 z.1]; exact z.2⟩ : O K)) :=
                (((lift e₀).symm.continuous.comp ((lift e.1).continuous.comp continuous_subtype_val)).subtype_mk _)
              exact ⟨hcont.continuousAt, h'.2⟩
            contMDiff_invFun := fun x => by
              rw [contMDiffAt_iff]
              have hcomp : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
                  (fun z : O K => (lift e.1).symm (lift e₀ z.1)) x :=
                ((lift e.1).symm.contMDiff _).comp x (((lift e₀).contMDiff _).comp x
                  (contMDiff_subtype_val x))
              have h' := contMDiffAt_iff.1 hcomp
              have hcont : Continuous (fun z : O K =>
                  (⟨(lift e.1).symm (lift e₀ z.1), by
                    show ConnectedComponents.mk ((lift e.1).symm (lift e₀ z.1)) = K
                    rw [hψ_inv_comp e.1 e.2 z.1]; exact z.2⟩ : O K)) :=
                (((lift e.1).symm.continuous.comp ((lift e₀).continuous.comp continuous_subtype_val)).subtype_mk _)
              exact ⟨hcont.continuousAt, h'.2⟩ }
        ⟨φ, by
          refine ⟨fun s hs => Subtype.ext ?_, fun z => ?_⟩
          · show (lift e₀).symm (lift e.1 s.1) = s.1
            rcases hs.2 with hbr | hmk
            · have hbr_eq := congrArg Prod.snd ((Set.mem_singleton_iff.1 e.2).trans
                (Set.mem_singleton_iff.1 he₀).symm)
              have hx : lift e.1 s.1 = lift e₀ s.1 :=
                congrArg Subtype.val (congrFun hbr_eq ⟨s.1, B.curve.branchPoints_finite.mem_toFinset.2 hbr⟩)
              rw [hx, Diffeomorph.symm_apply_apply]
            · rw [hlift_mk e.1 s.1 hmk]
              have h0 := hlift_mk e₀ s.1 hmk
              conv_lhs => rw [← h0]
              rw [Diffeomorph.symm_apply_apply]
          · show u (B.curve.ν ((lift e₀).symm (lift e.1 z.1))) = u (B.curve.ν z.1)
            have h0 : ∀ w : B.curve.N, u (B.curve.ν ((lift e₀).symm w)) = u (B.curve.ν w) := by
              intro w
              have := e₀.2.2.2 (B.curve.ν ((lift e₀).symm w))
              rw [hlift_ν e₀, Diffeomorph.apply_symm_apply] at this
              exact this.symm
            rw [h0, ← hlift_ν e.1 z.1, e.1.2.2.2]⟩
      have htoProd_inj : Function.Injective toProd := by
        intro e₁ e₂ heq
        apply Subtype.ext
        apply hlift_inj
        ext x
        have hK := congrFun heq (ConnectedComponents.mk x)
        have hx := congrArg (fun φ : ↥(Aut (ConnectedComponents.mk x)) =>
          (φ.1 ⟨x, rfl⟩).1) hK
        exact (lift e₀).symm.injective hx
      haveI : ∀ K, Finite ↥(Aut K) := fun K => (hAut_fin K).to_subtype
      haveI : Finite ↥(F ⁻¹' {y}) := Finite.of_injective toProd htoProd_inj
      exact Set.toFinite _
    · rw [Set.not_nonempty_iff_eq_empty.1 hne]
      exact Set.finite_empty
  have hS_eq : (Set.univ : Set S_aut) = ⋃ y, F ⁻¹' {y} := by
    ext e; simp
  have hS_univ_fin : (Set.univ : Set S_aut).Finite := by
    rw [hS_eq]
    exact Set.finite_iUnion hfibre_fin
  exact Set.finite_coe_iff.1 (Set.finite_univ_iff.1 hS_univ_fin)

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.AssemblyContract
end

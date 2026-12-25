import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Equicontinuity.Exclusion.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Core.Univalent

/-!
# Riemann surface facts

A univalent function on a component of a compact Riemann surface with finitely many points removed
identifies the component with the sphere, and a sphere with at most two special points is not
stable.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Core

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly
  (isPreconnected_annulus firstCountable_of_charted neBot_punctured)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Equicontinuity.Exclusion
  (HolAt eq_of_eventually_eq contMDiffAt_of_holAt contMDiffAt_of_punctured)

section
variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]

theorem exists_punctured_disc {z : M} {W : Set M} (hW : W ∈ 𝓝 z) :
    ∃ V : Set M, IsOpen V ∧ z ∈ V ∧ V ⊆ W ∧ IsPreconnected (V \ {z}) := by
  set χ := chartAt ℂ z with hχ
  have hzs : z ∈ χ.source := mem_chart_source ℂ z
  have h0 : χ z ∈ χ.target := mem_chart_target ℂ z
  have hS : χ.target ∩ χ.symm ⁻¹' interior W ∈ 𝓝 (χ z) := by
    refine inter_mem (χ.open_target.mem_nhds h0) ((χ.continuousAt_symm h0).preimage_mem_nhds ?_)
    rw [χ.left_inv hzs]; exact interior_mem_nhds.2 hW
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hS
  refine ⟨χ.source ∩ χ ⁻¹' ball (χ z) r, χ.isOpen_inter_preimage isOpen_ball,
    ⟨hzs, mem_ball_self hr⟩, ?_, ?_⟩
  · rintro y ⟨hy, hyb⟩
    have := (hball hyb).2
    rw [mem_preimage, χ.left_inv hy] at this
    exact interior_subset this
  · have h : (χ.source ∩ χ ⁻¹' ball (χ z) r) \ {z} =
        χ.symm '' {x | 0 < ‖x - χ z‖ ∧ ‖x - χ z‖ < r} := by
      ext y
      constructor
      · rintro ⟨⟨hy, hyb⟩, hne⟩
        refine ⟨χ y, ⟨?_, mem_ball_iff_norm.1 hyb⟩, χ.left_inv hy⟩
        rw [norm_pos_iff, sub_ne_zero]
        exact fun e => hne (χ.injOn hy hzs e)
      · rintro ⟨x, ⟨hx0, hxr⟩, rfl⟩
        have hxt := (hball (mem_ball_iff_norm.2 hxr)).1
        refine ⟨⟨χ.map_target hxt, ?_⟩, fun e => ?_⟩
        · rw [mem_preimage, χ.right_inv hxt]; exact mem_ball_iff_norm.2 hxr
        · rw [norm_pos_iff, sub_ne_zero] at hx0
          exact hx0 (by rw [← χ.right_inv hxt, mem_singleton_iff.1 e])
    rw [h]
    exact (isPreconnected_annulus _ 0 r le_rfl).image _
      (χ.continuousOn_symm.mono fun x hx => (hball (mem_ball_iff_norm.2 hx.2)).1)

/-- Induction over a connected component with finitely many points removed. -/
theorem compl_finite_induction {B : Set M} (hB : B.Finite) {z₀ : M} (h₀B : z₀ ∉ B) (P : M → Prop)
    (hopen : ∀ z ∈ connectedComponent z₀, z ∉ B → P z → ∀ᶠ y in 𝓝 z, P y)
    (hclosed : ∀ z ∈ connectedComponent z₀, z ∉ B → (∃ᶠ y in 𝓝 z, P y) → P z) (h₀ : P z₀) :
    ∀ z ∈ connectedComponent z₀, z ∉ B → P z := by
  haveI : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  set K := connectedComponent z₀ with hK
  have hKo : IsOpen K := isOpen_connectedComponent
  have hKc : IsClosed K := isClosed_connectedComponent
  have hBc : ∀ z : M, (B \ {z})ᶜ ∈ 𝓝 z := fun z =>
    (hB.subset diff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  have hdisc : ∀ z ∈ K, ∃ V : Set M, IsOpen V ∧ z ∈ V ∧ V ⊆ K ∧ (∀ y ∈ V \ {z}, y ∉ B) ∧
      IsPreconnected (V \ {z}) := by
    intro z hz
    obtain ⟨V, hVo, hzV, hVW, hVc⟩ := exists_punctured_disc (inter_mem (hKo.mem_nhds hz) (hBc z))
    exact ⟨V, hVo, hzV, hVW.trans inter_subset_left,
      fun y hy hyB => (hVW hy.1).2 ⟨hyB, hy.2⟩, hVc⟩
  have hall : ∀ V : Set M, ∀ z : M, V ⊆ K → (∀ y ∈ V \ {z}, y ∉ B) → IsPreconnected (V \ {z}) →
      (∃ y ∈ V \ {z}, P y) → ∀ y ∈ V \ {z}, P y := by
    rintro V z hVK hVB hVc ⟨y₀, hy₀, hP₀⟩ y hy
    have hsub : V \ {z} ⊆ interior {y | P y} := by
      refine hVc.subset_left_of_subset_union (v := interior {y | ¬ P y}) isOpen_interior
        isOpen_interior ?_ ?_ ?_
      · exact Set.disjoint_left.2 fun w h1 h2 =>
          (interior_subset h2 : w ∈ {y | ¬ P y}) (interior_subset h1 : w ∈ {y | P y})
      · intro w hw
        by_cases hPw : P w
        · exact Or.inl (mem_interior_iff_mem_nhds.2 (hopen w (hVK hw.1) (hVB w hw) hPw))
        · refine Or.inr (mem_interior_iff_mem_nhds.2 ?_)
          by_contra h
          exact hPw (hclosed w (hVK hw.1) (hVB w hw) h)
      · exact ⟨y₀, hy₀, mem_interior_iff_mem_nhds.2 (hopen y₀ (hVK hy₀.1) (hVB y₀ hy₀) hP₀)⟩
    exact (interior_subset (hsub hy) : y ∈ {y | P y})
  set T : Set M := {z | z ∈ K ∧ ∀ᶠ y in 𝓝[≠] z, P y} with hT
  have hne : ∀ z : M, (𝓝[≠] z).NeBot := fun z => neBot_punctured z
  have hTo : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzK, hz⟩
    obtain ⟨V, hVo, hzV, hVK, hVB, hVc⟩ := hdisc z hzK
    have hmem : V \ {z} ∈ 𝓝[≠] z := diff_mem_nhdsWithin_compl (hVo.mem_nhds hzV) _
    obtain ⟨y, hyP, hyV⟩ := (hz.and hmem).exists
    have hV := hall V z hVK hVB hVc ⟨y, hyV, hyP⟩
    refine mem_of_superset (hVo.mem_nhds hzV) fun w hw => ⟨hVK hw, ?_⟩
    by_cases e : w = z
    · rw [e]; exact hz
    · exact nhdsWithin_le_nhds
        (mem_of_superset ((hVo.sdiff isClosed_singleton).mem_nhds ⟨hw, e⟩) hV)
  have hTc : IsClosed T := by
    refine isClosed_of_closure_subset fun z hz => ?_
    have hzK : z ∈ K := hKc.closure_subset_iff.2 (show T ⊆ K from fun w hw => hw.1) hz
    obtain ⟨V, hVo, hzV, hVK, hVB, hVc⟩ := hdisc z hzK
    obtain ⟨w, hwV, hwT⟩ := mem_closure_iff.1 hz V hVo hzV
    refine ⟨hzK, ?_⟩
    have hmem : V \ {z} ∈ 𝓝[≠] z := diff_mem_nhdsWithin_compl (hVo.mem_nhds hzV) _
    by_cases e : w = z
    · rw [e] at hwT; exact hwT.2
    · have hmem' : V \ {z} ∈ 𝓝[≠] w :=
        nhdsWithin_le_nhds ((hVo.sdiff isClosed_singleton).mem_nhds ⟨hwV, e⟩)
      obtain ⟨y, hyP, hyV⟩ := (hwT.2.and hmem').exists
      exact mem_of_superset hmem (hall V z hVK hVB hVc ⟨y, hyV, hyP⟩)
  have h0T : z₀ ∈ T :=
    ⟨mem_connectedComponent, nhdsWithin_le_nhds (hopen z₀ mem_connectedComponent h₀B h₀)⟩
  intro z hzK hzB
  have hsub : K ⊆ T := isPreconnected_connectedComponent.subset_isClopen ⟨hTc, hTo⟩
    ⟨z₀, mem_connectedComponent, h0T⟩
  exact hclosed z hzK hzB (((hsub hzK).2.frequently).filter_mono nhdsWithin_le_nhds)

theorem isPreconnected_component_diff {B : Set M} (hB : B.Finite) (z : M) :
    IsPreconnected (connectedComponent z \ B) := by
  haveI : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  intro u v hu hv huv ⟨x, hx, hxu⟩ ⟨y, hy, hyv⟩
  by_contra hcon
  have hd : ∀ w ∈ connectedComponent z \ B, w ∈ u → w ∈ v → False :=
    fun w hw h1 h2 => hcon ⟨w, hw, h1, h2⟩
  have hxz : connectedComponent x = connectedComponent z := (connectedComponent_eq hx.1).symm
  have hev : ∀ w ∈ connectedComponent z \ B, ∀ s : Set M, IsOpen s → w ∈ s →
      ∀ᶠ y in 𝓝 w, y ∈ connectedComponent z \ B ∧ y ∈ s := by
    intro w hw s hs hws
    exact Filter.Eventually.and ((isOpen_connectedComponent.sdiff hB.isClosed).mem_nhds hw)
      (hs.mem_nhds hws)
  have h := compl_finite_induction hB hx.2 (fun w => w ∈ connectedComponent z \ B ∧ w ∈ u)
    (fun w _ _ h => hev w h.1 u hu h.2) (fun w hw hwB h => by
      have hwm : w ∈ connectedComponent z \ B := ⟨hxz ▸ hw, hwB⟩
      refine ⟨hwm, (huv hwm).resolve_right fun hwv => ?_⟩
      obtain ⟨t, ⟨ht1, ht2⟩, -, ht3⟩ := (h.and_eventually (hev w hwm v hv hwv)).exists
      exact hd t ht1 ht2 ht3) ⟨hx, hxu⟩ y (hxz.symm ▸ hy.1) hy.2
  exact hd y hy h.2 hyv

/-- A non-constant holomorphic function is open at the point. -/
theorem holAt_le_map {f : M → ℂ} {x : M} (h : HolAt f x) (hne : ¬ ∀ᶠ y in 𝓝 x, f y = f x) :
    𝓝 (f x) ≤ map f (𝓝 x) := by
  set χ := chartAt ℂ x with hχ
  have hxs : x ∈ χ.source := mem_chart_source ℂ x
  have h' : AnalyticAt ℂ (fun w => f (χ.symm w)) (χ x) := h
  rcases h'.eventually_constant_or_nhds_le_map_nhds with h0 | h0
  · refine absurd ?_ hne
    filter_upwards [χ.open_source.mem_nhds hxs, (χ.continuousAt hxs).eventually h0] with y hy h1
    rwa [χ.left_inv hy, χ.left_inv hxs] at h1
  · rw [χ.left_inv hxs] at h0
    refine h0.trans (le_of_eq ?_)
    rw [show (fun w => f (χ.symm w)) = f ∘ χ.symm from rfl, ← Filter.map_map,
      χ.symm_map_nhds_eq hxs]

variable [IsManifold 𝓘(ℂ, ℂ) ω M]

theorem differentiableAt_chart_symm {f : M → ℂ} (x : M) {w : ℂ} (hw : w ∈ (chartAt ℂ x).target)
    (hf : HolAt f ((chartAt ℂ x).symm w)) :
    DifferentiableAt ℂ (fun w => f ((chartAt ℂ x).symm w)) w := by
  have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (chartAt ℂ x).symm w :=
    contMDiffOn_chart_symm.contMDiffAt ((chartAt ℂ x).open_target.mem_nhds hw)
  exact (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_of_holAt hf).comp w h1)).differentiableAt
    le_top

/-- A univalent function on a punctured component is the inverse of an entire parametrisation of
the component minus one point. -/
theorem exists_inverse_entire [CompactSpace M] {B : Set M} (hB : B.Finite) {z₀ : M} (h₀B : z₀ ∉ B)
    (G : M → ℂ) (hG : ∀ z ∈ connectedComponent z₀ \ B, HolAt G z)
    (hinj : InjOn G (connectedComponent z₀ \ B)) :
    ∃ h : ℂ → M, ∃ b₀ : M, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h ∧ Function.Injective h ∧
      (∀ w, h w ∈ connectedComponent z₀) ∧ (∀ z ∈ connectedComponent z₀ \ B, h (G z) = z) ∧
      b₀ ∉ range h ∧ connectedComponent z₀ ⊆ insert b₀ (range h) ∧
      Tendsto h (cocompact ℂ) (𝓝 b₀) := by
  classical
  haveI : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace ℂ M
  haveI : FirstCountableTopology M := firstCountable_of_charted ℂ M
  set K := connectedComponent z₀ with hK
  set U := K \ B with hU
  have hKo : IsOpen K := isOpen_connectedComponent
  have hKc : IsCompact K := isClosed_connectedComponent.isCompact
  have hUo : IsOpen U := hKo.sdiff hB.isClosed
  have h0U : z₀ ∈ U := ⟨mem_connectedComponent, h₀B⟩
  have hne : ∀ z : M, (𝓝[≠] z).NeBot := fun z => neBot_punctured z
  have hBc : ∀ z : M, ∀ᶠ y in 𝓝[≠] z, y ∉ B := by
    intro z
    have h1 : (B \ {z})ᶜ ∈ 𝓝 z :=
      (hB.subset diff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with y hy hyz hyB
    exact hy ⟨hyB, hyz⟩
  have hpunct : ∀ b ∈ K, ∀ᶠ z in 𝓝[≠] b, z ∈ U := by
    intro b hb
    filter_upwards [hBc b, nhdsWithin_le_nhds (hKo.mem_nhds hb)] with z h1 h2
    exact ⟨h2, h1⟩
  have hnc : ∀ x ∈ K, ∀ (f : M → ℂ) (v : ℂ), (∀ᶠ y in 𝓝[≠] x, f y = G y) →
      ¬ ∀ᶠ y in 𝓝 x, f y = v := by
    intro x hx f v hfG h
    have h1 : ∀ᶠ y in 𝓝[≠] x, y ∈ U ∧ G y = v := by
      filter_upwards [hpunct x hx, hfG, nhdsWithin_le_nhds h] with y h1 h2 h3
      exact ⟨h1, h2 ▸ h3⟩
    obtain ⟨y₁, hy₁, hy₁x⟩ := (h1.and self_mem_nhdsWithin).exists
    have h2 : ∀ᶠ y in 𝓝[≠] x, y ≠ y₁ :=
      nhdsWithin_le_nhds (isOpen_ne.mem_nhds (Ne.symm hy₁x))
    obtain ⟨y₂, hy₂, hy₂1⟩ := (h1.and h2).exists
    exact hy₂1 (hinj hy₂.1 hy₁.1 (hy₂.2.trans hy₁.2.symm))
  have hncG : ∀ z ∈ U, ¬ ∀ᶠ y in 𝓝 z, G y = G z := fun z hz =>
    hnc z hz.1 G (G z) (Eventually.of_forall fun _ => rfl)
  -- behaviour at the punctures
  have hA : ∀ b ∈ K, b ∈ B → ∃ F : M → ℂ, HolAt F b ∧
      ∀ᶠ z in 𝓝[≠] b, z ∈ U ∧ z ≠ z₀ ∧ F z = (G z - G z₀)⁻¹ := by
    intro b hb hbB
    have hbz : z₀ ≠ b := fun e => h₀B (e ▸ hbB)
    obtain ⟨W, V, hWo, hVo, hzW, hbV, hdis⟩ := t2_separation hbz
    have himg : G '' (W ∩ U) ∈ 𝓝 (G z₀) :=
      holAt_le_map (hG z₀ h0U) (hncG z₀ h0U) (mem_map.2 (mem_of_superset
        ((hWo.inter hUo).mem_nhds ⟨hzW, h0U⟩) fun y hy => mem_image_of_mem G hy))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 himg
    have hfar : ∀ z ∈ V ∩ U, ε ≤ ‖G z - G z₀‖ := by
      intro z hz
      by_contra hlt
      push_neg at hlt
      obtain ⟨y, hy, hyz⟩ := hball (mem_ball_iff_norm.2 hlt)
      have := hinj hy.2 hz.2 hyz
      exact Set.disjoint_left.1 hdis (this ▸ hy.1) hz.1
    set χ := chartAt ℂ b with hχ
    have hbs : b ∈ χ.source := mem_chart_source ℂ b
    have hbt : χ b ∈ χ.target := mem_chart_target ℂ b
    have hS : χ.target ∩ χ.symm ⁻¹' (V ∩ K ∩ (B \ {b})ᶜ) ∈ 𝓝 (χ b) := by
      refine inter_mem (χ.open_target.mem_nhds hbt) ((χ.continuousAt_symm hbt).preimage_mem_nhds ?_)
      rw [χ.left_inv hbs]
      exact inter_mem (inter_mem (hVo.mem_nhds hbV) (hKo.mem_nhds hb))
        ((hB.subset diff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
    obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.1 hS
    set F₀ : ℂ → ℂ := fun w => (G (χ.symm w) - G z₀)⁻¹ with hF₀
    have hin : ∀ w ∈ ball (χ b) r \ {χ b}, χ.symm w ∈ V ∩ U := by
      intro w hw
      have h1 := hr' hw.1
      refine ⟨h1.2.1.1, h1.2.1.2, fun hwB => h1.2.2 ⟨hwB, fun e => hw.2 ?_⟩⟩
      rw [mem_singleton_iff] at e ⊢
      rw [← χ.right_inv h1.1, e]
    have hd : DifferentiableOn ℂ F₀ (ball (χ b) r \ {χ b}) := by
      intro w hw
      have h1 := hin w hw
      refine (DifferentiableAt.inv ?_ ?_).differentiableWithinAt
      · exact (differentiableAt_chart_symm b (hr' hw.1).1 (hG _ h1.2)).sub_const _
      · exact norm_pos_iff.1 (lt_of_lt_of_le hε (hfar _ h1))
    have hbd : BddAbove (norm ∘ F₀ '' (ball (χ b) r \ {χ b})) := by
      refine ⟨ε⁻¹, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      simp only [Function.comp_apply, hF₀, norm_inv]
      exact inv_anti₀ hε (hfar _ (hin w hw))
    have hext := Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds (χ b) hr)
      hd hbd
    set F₁ := Function.update F₀ (χ b) (limUnder (𝓝[≠] (χ b)) F₀) with hF₁
    refine ⟨fun y => F₁ (χ y), ?_, ?_⟩
    · show AnalyticAt ℂ (fun w => F₁ (χ (χ.symm w))) (χ b)
      refine (hext.analyticAt (ball_mem_nhds _ hr)).congr ?_
      filter_upwards [χ.open_target.mem_nhds hbt] with w hw
      rw [χ.right_inv hw]
    · have h1 : ∀ᶠ z in 𝓝 b, z ∈ χ.source ∧ χ z ∈ ball (χ b) r :=
        Filter.Eventually.and (χ.open_source.mem_nhds hbs)
          ((χ.continuousAt hbs).preimage_mem_nhds (ball_mem_nhds _ hr))
      filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with z hz hzb
      have hne' : χ z ≠ χ b := fun e => hzb (χ.injOn hz.1 hbs e)
      have h2 := hin (χ z) ⟨hz.2, hne'⟩
      rw [χ.left_inv hz.1] at h2
      refine ⟨h2.2, fun e => Set.disjoint_left.1 hdis (e ▸ hzW) h2.1, ?_⟩
      show F₁ (χ z) = _
      rw [hF₁, Function.update_of_ne hne', hF₀]
      dsimp only
      rw [χ.left_inv hz.1]
  have hfin : ∀ b : M, ∀ F : M → ℂ, HolAt F b →
      (∀ᶠ z in 𝓝[≠] b, z ∈ U ∧ z ≠ z₀ ∧ F z = (G z - G z₀)⁻¹) → F b ≠ 0 →
      Tendsto G (𝓝[≠] b) (𝓝 (G z₀ + (F b)⁻¹)) := by
    intro b F hF hFG hb0
    have h1 : Tendsto (fun z => G z₀ + (F z)⁻¹) (𝓝[≠] b) (𝓝 (G z₀ + (F b)⁻¹)) :=
      tendsto_const_nhds.add ((hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).inv₀ hb0)
    refine h1.congr' ?_
    filter_upwards [hFG] with z hz
    rw [hz.2.2, inv_inv, add_sub_cancel]
  have hpole : ∀ b : M, ∀ F : M → ℂ, HolAt F b →
      (∀ᶠ z in 𝓝[≠] b, z ∈ U ∧ z ≠ z₀ ∧ F z = (G z - G z₀)⁻¹) → F b = 0 →
      Tendsto G (𝓝[≠] b) (cocompact ℂ) ∧
        ∀ V ∈ 𝓝 b, ∀ᶠ c in 𝓝[≠] (0:ℂ), ∃ z ∈ V, z ∈ U ∧ G z = G z₀ + c⁻¹ := by
    intro b F hF hFG hb0
    have hFne : ∀ᶠ z in 𝓝[≠] b, F z ≠ 0 := by
      filter_upwards [hFG] with z hz
      rw [hz.2.2]
      exact inv_ne_zero (sub_ne_zero.2 fun e => hz.2.1 (hinj hz.1 h0U e))
    have hF0 : Tendsto F (𝓝[≠] b) (𝓝 0) := hb0 ▸ hF.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
    constructor
    · refine tendsto_cocompact_of_tendsto_dist_comp_atTop (0:ℂ) (tendsto_atTop.2 fun R => ?_)
      have hpos : 0 < (|R| + ‖G z₀‖ + 1)⁻¹ := by positivity
      filter_upwards [hFG, hFne, hF0 (ball_mem_nhds (0:ℂ) hpos)] with z hz h0 h1
      rw [mem_preimage, mem_ball_zero_iff] at h1
      have h2 : |R| + ‖G z₀‖ + 1 < ‖(F z)⁻¹‖ := by
        rw [norm_inv]
        exact (lt_inv_comm₀ (norm_pos_iff.2 h0) (by positivity)).1 h1
      rw [hz.2.2, inv_inv] at h2
      have h3 := norm_sub_le (G z) (G z₀)
      rw [dist_zero_right]
      have := le_abs_self R
      linarith
    · intro V hV
      have hnconst : ¬ ∀ᶠ y in 𝓝 b, F y = F b := by
        intro h
        rw [hb0] at h
        obtain ⟨y, h1, h2⟩ := (hFne.and (nhdsWithin_le_nhds h)).exists
        exact h1 h2
      have hgood : ∀ᶠ z in 𝓝 b, z ≠ b → z ∈ U ∧ z ≠ z₀ ∧ F z = (G z - G z₀)⁻¹ :=
        eventually_nhdsWithin_iff.1 hFG
      have himg : F '' (V ∩ {z | z ≠ b → z ∈ U ∧ z ≠ z₀ ∧ F z = (G z - G z₀)⁻¹}) ∈ 𝓝 (F b) :=
        holAt_le_map hF hnconst (mem_map.2 (mem_of_superset (inter_mem hV hgood)
          fun y hy => mem_image_of_mem F hy))
      rw [hb0] at himg
      filter_upwards [nhdsWithin_le_nhds himg, self_mem_nhdsWithin] with c hc hc0
      obtain ⟨z, ⟨hzV, hz⟩, rfl⟩ := hc
      have hzb : z ≠ b := fun e => hc0 (by rw [e, hb0]; rfl)
      have h1 := hz hzb
      refine ⟨z, hzV, h1.1, ?_⟩
      rw [h1.2.2, inv_inv, add_sub_cancel]
  set Gh : M → ℂ := fun z => if z ∈ B then limUnder (𝓝[≠] z) G else G z with hGh
  have hGhG : ∀ z ∉ B, Gh z = G z := fun z hz => if_neg hz
  have hGhev : ∀ b : M, ∀ᶠ y in 𝓝[≠] b, Gh y = G y := fun b =>
    (hBc b).mono fun y hy => hGhG y hy
  have hGhol : ∀ b ∈ K, (b ∈ B → ∀ F : M → ℂ, HolAt F b →
      (∀ᶠ z in 𝓝[≠] b, z ∈ U ∧ z ≠ z₀ ∧ F z = (G z - G z₀)⁻¹) → F b ≠ 0) → HolAt Gh b := by
    intro b hb hfinite
    set χ := chartAt ℂ b with hχ
    have hbs : b ∈ χ.source := mem_chart_source ℂ b
    have htr : Tendsto χ.symm (𝓝 (χ b)) (𝓝 b) := by
      have := (χ.continuousAt_symm (mem_chart_target ℂ b)).tendsto
      rwa [χ.left_inv hbs] at this
    by_cases hbB : b ∈ B
    · obtain ⟨F, hF, hFG⟩ := hA b hb hbB
      have hb0 := hfinite hbB F hF hFG
      have hval : Gh b = G z₀ + (F b)⁻¹ := by
        have h1 := hfin b F hF hFG hb0
        rw [hGh]
        dsimp only
        rw [if_pos hbB]
        exact h1.limUnder_eq
      have heq : ∀ᶠ y in 𝓝 b, Gh y = G z₀ + (F y)⁻¹ := by
        have h1 : ∀ᶠ y in 𝓝[≠] b, Gh y = G z₀ + (F y)⁻¹ := by
          filter_upwards [hFG, hGhev b] with z hz hz'
          rw [hz', hz.2.2, inv_inv, add_sub_cancel]
        rw [eventually_nhdsWithin_iff] at h1
        filter_upwards [h1] with y hy
        by_cases e : y = b
        · rw [e, hval]
        · exact hy e
      have h2 : AnalyticAt ℂ (fun w => G z₀ + (F (χ.symm w))⁻¹) (χ b) := by
        refine analyticAt_const.add (AnalyticAt.inv hF ?_)
        rw [χ.left_inv hbs]; exact hb0
      refine h2.congr ?_
      filter_upwards [htr.eventually heq] with w hw
      exact hw.symm
    · have heq : ∀ᶠ y in 𝓝 b, Gh y = G y :=
        mem_of_superset (hB.isClosed.isOpen_compl.mem_nhds hbB) fun y hy => hGhG y hy
      refine AnalyticAt.congr (hG b ⟨hb, hbB⟩) ?_
      filter_upwards [htr.eventually heq] with w hw
      exact hw.symm
  -- there is a pole
  have hex : ∃ b₀ ∈ K, b₀ ∈ B ∧ Tendsto G (𝓝[≠] b₀) (cocompact ℂ) := by
    by_contra hcon
    have hall : ∀ b ∈ K, HolAt Gh b := by
      intro b hb
      refine hGhol b hb fun hbB F hF hFG hb0 => ?_
      exact hcon ⟨b, hb, hbB, (hpole b F hF hFG hb0).1⟩
    obtain ⟨m, hm, hmax⟩ := hKc.exists_isMaxOn ⟨z₀, mem_connectedComponent⟩
      (f := fun y => ‖Gh y‖) (fun y hy => (hall y hy).continuousAt.continuousWithinAt.norm)
    have hnconst : ¬ ∀ᶠ y in 𝓝 m, Gh y = Gh m := by
      intro h
      have h1 := eq_of_eventually_eq isPreconnected_connectedComponent Gh hall (Gh m) hm h
      obtain ⟨x₁, hx₁, hx₁0⟩ := ((hpunct z₀ mem_connectedComponent).and self_mem_nhdsWithin).exists
      refine hx₁0 (hinj hx₁ h0U ?_)
      rw [← hGhG x₁ hx₁.2, ← hGhG z₀ h₀B, h1 x₁ hx₁.1, h1 z₀ mem_connectedComponent]
    have himg : Gh '' K ∈ 𝓝 (Gh m) := holAt_le_map (hall m hm) hnconst
      (mem_map.2 (mem_of_superset (hKo.mem_nhds hm) fun y hy => mem_image_of_mem Gh hy))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 himg
    obtain ⟨v, hv, hvm⟩ : ∃ v ∈ ball (Gh m) ε, ‖Gh m‖ < ‖v‖ := by
      by_cases h0 : Gh m = 0
      · refine ⟨((ε/2 : ℝ) : ℂ), ?_, ?_⟩
        · rw [h0, mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          linarith
        · rw [h0, norm_zero, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          positivity
      · have hn : 0 < ‖Gh m‖ := norm_pos_iff.2 h0
        set t : ℝ := ε / 2 / ‖Gh m‖ with ht
        have ht0 : 0 < t := by positivity
        have htn : t * ‖Gh m‖ = ε / 2 := by rw [ht]; exact div_mul_cancel₀ _ hn.ne'
        refine ⟨Gh m + (t:ℂ) * Gh m, ?_, ?_⟩
        · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg ht0.le, htn]
          linarith
        · have h1 : Gh m + (t:ℂ) * Gh m = ((1 + t : ℝ) : ℂ) * Gh m := by push_cast; ring
          rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          nlinarith
    obtain ⟨y, hy, hyv⟩ := hball hv
    have := hmax hy
    simp only [mem_setOf_eq, hyv] at this
    linarith
  obtain ⟨b₀, hb₀K, hb₀B, hb₀⟩ := hex
  have hz₀b : z₀ ≠ b₀ := fun e => h₀B (e ▸ hb₀B)
  have hholo : ∀ b ∈ K \ {b₀}, HolAt Gh b := by
    rintro b ⟨hb, hbb⟩
    refine hGhol b hb fun hbB F hF hFG hb0 => ?_
    obtain ⟨F', hF', hFG'⟩ := hA b₀ hb₀K hb₀B
    have hb0' : F' b₀ = 0 := by
      by_contra h
      have h1 := hfin b₀ F' hF' hFG' h
      have h2 : ∀ᶠ y in 𝓝[≠] b₀, G y ∈ (closedBall (G z₀ + (F' b₀)⁻¹) 1)ᶜ :=
        hb₀ (isCompact_closedBall (G z₀ + (F' b₀)⁻¹) 1).compl_mem_cocompact
      have h3 : ∀ᶠ y in 𝓝[≠] b₀, G y ∈ closedBall (G z₀ + (F' b₀)⁻¹) 1 :=
        h1 (closedBall_mem_nhds _ one_pos)
      obtain ⟨y, hy1, hy2⟩ := (h3.and h2).exists
      exact hy2 hy1
    obtain ⟨V₁, V₀, h1o, h0o, hbV, hbV0, hdis⟩ := t2_separation (show b ≠ b₀ from hbb)
    have e1 := (hpole b F hF hFG hb0).2 V₁ (h1o.mem_nhds hbV)
    have e0 := (hpole b₀ F' hF' hFG' hb0').2 V₀ (h0o.mem_nhds hbV0)
    obtain ⟨c, ⟨y₁, hy₁V, hy₁U, hy₁⟩, ⟨y₀, hy₀V, hy₀U, hy₀⟩⟩ := (e1.and e0).exists
    have := hinj hy₁U hy₀U (hy₁.trans hy₀.symm)
    exact Set.disjoint_left.1 hdis hy₁V (this ▸ hy₀V)
  set S := K \ {b₀} with hS
  have hSo : IsOpen S := hKo.sdiff isClosed_singleton
  have hnconst : ∀ x ∈ S, ¬ ∀ᶠ y in 𝓝 x, Gh y = Gh x := fun x hx =>
    hnc x hx.1 Gh (Gh x) (hGhev x)
  have himg : ∀ x ∈ S, ∀ W ∈ 𝓝 x, Gh '' (W ∩ S) ∈ 𝓝 (Gh x) := by
    intro x hx W hW
    exact holAt_le_map (hholo x hx) (hnconst x hx) (mem_map.2 (mem_of_superset
      (inter_mem hW (hSo.mem_nhds hx)) fun y hy => mem_image_of_mem Gh hy))
  have hGinj : InjOn Gh S := by
    intro x hx y hy e
    by_contra hxy
    obtain ⟨V, W, hVo, hWo, hxV, hyW, hdis⟩ := t2_separation hxy
    have h1 := himg x hx V (hVo.mem_nhds hxV)
    have h2 := himg y hy W (hWo.mem_nhds hyW)
    rw [← e] at h2
    have h3 : ∀ᶠ v in 𝓝[≠] (Gh x), v ∉ Gh '' B := by
      have h4 : (Gh '' B \ {Gh x})ᶜ ∈ 𝓝 (Gh x) :=
        ((hB.image Gh).subset diff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
      filter_upwards [nhdsWithin_le_nhds h4, self_mem_nhdsWithin] with v hv hvx hvB
      exact hv ⟨hvB, hvx⟩
    have h5 : ∀ᶠ v in 𝓝[≠] (Gh x), v ∈ Gh '' (V ∩ S) ∩ Gh '' (W ∩ S) :=
      nhdsWithin_le_nhds (inter_mem h1 h2)
    obtain ⟨v, ⟨⟨u, hu, huv⟩, ⟨u', hu', hu'v⟩⟩, hvB⟩ := (h5.and h3).exists
    have huB : u ∉ B := fun h => hvB ⟨u, h, huv⟩
    have hu'B : u' ∉ B := fun h => hvB ⟨u', h, hu'v⟩
    rw [hGhG u huB] at huv
    rw [hGhG u' hu'B] at hu'v
    have := hinj ⟨hu.2.1, huB⟩ ⟨hu'.2.1, hu'B⟩ (huv.trans hu'v.symm)
    exact Set.disjoint_left.1 hdis hu.1 (this ▸ hu'.1)
  have hsurj : Gh '' S = univ := by
    have ho : IsOpen (Gh '' S) := by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨x, hx, rfl⟩
      exact mem_of_superset (himg x hx univ univ_mem) (image_subset _ inter_subset_right)
    have hc : IsClosed (Gh '' S) := by
      refine isClosed_of_closure_subset fun w hw => ?_
      obtain ⟨v, hv, hvw⟩ := mem_closure_iff_seq_limit.1 hw
      choose x hx hxv using hv
      obtain ⟨y, hy, φ, hφ, hlim⟩ := hKc.tendsto_subseq (x := x) fun k => (hx k).1
      have hlim2 : Tendsto (fun k => Gh (x (φ k))) atTop (𝓝 w) :=
        (hvw.comp hφ.tendsto_atTop).congr fun k => (hxv (φ k)).symm
      by_cases hyb : y = b₀
      · exfalso
        have h1 : Tendsto (fun k => x (φ k)) atTop (𝓝[≠] b₀) :=
          tendsto_nhdsWithin_iff.2 ⟨hyb ▸ hlim, Eventually.of_forall fun k => (hx _).2⟩
        have h2 : Tendsto (fun k => G (x (φ k))) atTop (cocompact ℂ) := hb₀.comp h1
        have h3 : ∀ᶠ k in atTop, Gh (x (φ k)) = G (x (φ k)) := h1.eventually (hGhev b₀)
        have h4 : ∀ᶠ k in atTop, G (x (φ k)) ∈ (closedBall w 1)ᶜ :=
          h2 (isCompact_closedBall w 1).compl_mem_cocompact
        have h5 : ∀ᶠ k in atTop, Gh (x (φ k)) ∈ closedBall w 1 :=
          hlim2 (closedBall_mem_nhds w one_pos)
        obtain ⟨k, ⟨hk1, hk2⟩, hk3⟩ := ((h5.and h4).and h3).exists
        exact hk2 (hk3 ▸ hk1)
      · have hyS : y ∈ S := ⟨hy, hyb⟩
        exact ⟨y, hyS, tendsto_nhds_unique ((hholo y hyS).continuousAt.tendsto.comp hlim) hlim2⟩
    exact IsClopen.eq_univ ⟨hc, ho⟩ ⟨Gh z₀, z₀, ⟨mem_connectedComponent, hz₀b⟩, rfl⟩
  have hex : ∀ w : ℂ, ∃ x ∈ S, Gh x = w := fun w => by
    have : w ∈ Gh '' S := hsurj ▸ mem_univ w
    exact this
  choose h hhS hhG using hex
  have hleft : ∀ x ∈ S, h (Gh x) = x := fun x hx => hGinj (hhS _) hx (hhG _)
  have hcont : Continuous h := by
    rw [continuous_iff_continuousAt]
    intro w W hW
    have h1 := himg (h w) (hhS w) W hW
    rw [hhG] at h1
    refine mem_map.2 (mem_of_superset h1 ?_)
    rintro _ ⟨y, hy, rfl⟩
    show h (Gh y) ∈ W
    rw [hleft y hy.2]
    exact hy.1
  have hsm : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h := by
    intro w
    set χ := chartAt ℂ (h w) with hχ
    set N := h ⁻¹' χ.source with hN
    have hNo : IsOpen N := χ.open_source.preimage hcont
    have hwN : w ∈ N := mem_chart_source ℂ (h w)
    have hd : DifferentiableOn ℂ (fun y => χ (h y)) N := by
      intro v hv
      set k : ℂ → ℂ := fun u => Gh (χ.symm u) with hk
      set T := χ.target ∩ χ.symm ⁻¹' S with hT
      have hTo : IsOpen T := χ.isOpen_inter_preimage_symm hSo
      have hvT : χ (h v) ∈ T := by
        refine ⟨χ.map_source hv, ?_⟩
        show χ.symm (χ (h v)) ∈ S
        rw [χ.left_inv hv]; exact hhS v
      have hkd : DifferentiableOn ℂ k T := fun u hu =>
        (differentiableAt_chart_symm (h w) hu.1 (hholo _ hu.2)).differentiableWithinAt
      have hki : InjOn k T := by
        intro u hu u' hu' e
        have := congrArg χ (hGinj hu.2 hu'.2 e)
        rwa [χ.right_inv hu.1, χ.right_inv hu'.1] at this
      have hk0 := deriv_ne_zero_of_injOn hTo hvT hkd hki
      have hkder := (hkd.differentiableAt (hTo.mem_nhds hvT)).hasDerivAt
      have hcv : ContinuousAt (fun y => χ (h y)) v :=
        (χ.continuousAt hv).comp (hcont.continuousAt)
      refine (HasDerivAt.of_local_left_inverse (f := k) (g := fun y => χ (h y)) hcv hkder hk0
        ?_).differentiableAt.differentiableWithinAt
      filter_upwards [hNo.mem_nhds hv] with y hy
      show Gh (χ.symm (χ (h y))) = y
      rw [χ.left_inv hy, hhG]
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun y => χ (h y)) w :=
      contMDiffAt_iff_contDiffAt.2 (hd.analyticAt (hNo.mem_nhds hwN)).contDiffAt
    have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω χ.symm (χ (h w)) :=
      contMDiffOn_chart_symm.contMDiffAt (χ.open_target.mem_nhds (mem_chart_target ℂ (h w)))
    refine (h2.comp w h1).congr_of_eventuallyEq ?_
    filter_upwards [hNo.mem_nhds hwN] with y hy
    exact (χ.left_inv hy).symm
  refine ⟨h, b₀, hsm, fun u v e => by rw [← hhG u, ← hhG v, e], fun w => (hhS w).1, ?_,
    fun ⟨w, hw⟩ => (hhS w).2 hw, ?_, ?_⟩
  · intro z hz
    have hzS : z ∈ S := ⟨hz.1, fun e => hz.2 (by rw [mem_singleton_iff] at e; rw [e]; exact hb₀B)⟩
    rw [← hGhG z hz.2, hleft z hzS]
  · intro x hx
    by_cases e : x = b₀
    · exact Or.inl e
    · exact Or.inr ⟨Gh x, hleft x ⟨hx, e⟩⟩
  · intro W hW
    obtain ⟨O, hOW, hOo, hbO⟩ := mem_nhds_iff.1 hW
    have hC : IsCompact (Gh '' (K \ O)) := by
      refine (hKc.diff hOo).image_of_continuousOn fun y hy => ?_
      have hyS : y ∈ S := ⟨hy.1, fun e => hy.2 (by rw [mem_singleton_iff] at e; rw [e]; exact hbO)⟩
      exact (hholo y hyS).continuousAt.continuousWithinAt
    refine mem_map.2 (mem_of_superset hC.compl_mem_cocompact fun w hw => hOW ?_)
    by_contra h1
    exact hw ⟨h w, ⟨(hhS w).1, h1⟩, hhG w⟩

end

/-- A stable curve has no sphere component carrying only two special points. -/
theorem no_two_special {g n : ℕ} (A : StableMarked g n) (h : ℂ → A.val.curve.N)
    (hh : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h) (hinj : Function.Injective h) (P : A.val.curve.N)
    (hP : P ∉ range h) (hKo : IsOpen (insert P (range h))) (hKc : IsClosed (insert P (range h)))
    (hlimN : Tendsto h (cocompact ℂ) (𝓝 P)) (hopen : IsOpenMap h) (z₀ : ℂ)
    (hbr : ∀ z, h z ∈ A.val.curve.branchPoints → z = z₀)
    (hmk : ∀ z i, A.val.curve.ν (h z) ≠ A.val.mark i) : False := by
  classical
  set g₀ : A.val.curve.N → ℂ := Function.invFun h with hg₀
  have hg : ∀ z, g₀ (h z) = z := Function.leftInverse_invFun hinj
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
    filter_upwards [nhdsWithin_le_nhds (hKo.mem_nhds (mem_insert P _)), self_mem_nhdsWithin]
      with x hx hne
    exact hx.resolve_left hne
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
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g₀ (h z) := contMDiffAt_of_holAt
      (ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Equicontinuity.Exclusion.holAt_inverse
        hh hinj g₀ hg z)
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
    · refine (contMDiffAt_id (x := x)).congr_of_eventuallyEq ?_
      have hxK : x ∉ insert P (range h) := fun h' => h'.elim hxP hx
      filter_upwards [hKc.isOpen_compl.mem_nhds hxK] with y hy
      exact Φout t y fun h' => hy (Or.inr h')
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
  set ν := A.val.curve.ν with hν
  set σ : A.val.curve.C → A.val.curve.N := Function.surjInv A.val.curve.ν_surjective with hσd
  have hσ : ∀ c, ν (σ c) = c := Function.surjInv_eq A.val.curve.ν_surjective
  have hfixb : ∀ t a, a ∈ A.val.curve.branchPoints → Φ t a = a := by
    intro t a ha
    by_cases hr : a ∈ range h
    · obtain ⟨z, rfl⟩ := hr
      rw [Φh, hbr z ha, sub_self, mul_zero, add_zero]
    · exact Φout t a hr
  have wd : ∀ t a b, ν a = ν b → ν (Φ t a) = ν (Φ t b) := by
    intro t a b hab
    by_cases e : a = b
    · rw [e]
    rw [hfixb t a ⟨b, e, hab⟩, hfixb t b ⟨a, Ne.symm e, hab.symm⟩, hab]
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
    have ha' : ν a = A.val.mark i := ha
    have hfix : Φ t a = a := by
      by_cases hr : a ∈ range h
      · obtain ⟨z, rfl⟩ := hr
        exact absurd ha' (hmk z i)
      · exact Φout t a hr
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
      have h3 := hbr (z₀ + t.val) ⟨_, hne, h1⟩
      exact t.2 (by simpa using h3)
    exact Subtype.ext (add_left_cancel (hinj h2))
  haveI : Finite (automorphismGroup (markedRelation g n) A.val) := A.property
  haveI : Infinite (({0} : Set ℂ)ᶜ : Set ℂ) :=
    (Set.finite_singleton (0 : ℂ)).infinite_compl.to_subtype
  haveI := Finite.of_injective f hf
  exact not_finite (({0} : Set ℂ)ᶜ : Set ℂ)

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Core

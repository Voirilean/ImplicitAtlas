import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Transport.Basic

/-! The variational equation of an orbit frame, read in a chart. -/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation

open Set Filter
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredFredholm.Asymptotic.Transport
open scoped ContDiff Manifold Topology RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type} [TopologicalSpace F]
  {I : ModelWithCorners ℝ E F} {M : Type} [TopologicalSpace M] [ChartedSpace F M]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {σ : SymplecticStructure I M} {J : AlmostComplexStructure I M} {H : ℝ → M → ℝ} {γ : ℝ → M}

set_option maxHeartbeats 800000 in
/-- The linearized flow read in the chart at `a` solves the linearized equation. -/
theorem variational [I.Boundaryless] [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    (G : OrbitFrame σ J H γ V) (a : M) (t0 : ℝ) (ht0 : γ t0 ∈ (extChartAt I a).source) (w : E) :
    HasDerivAt
      (fun t => (mfderiv I 𝓘(ℝ, E) (extChartAt I a) (γ t)
        (mfderiv I I (G.flow t) (γ 0) w : E) : E))
      (fderiv ℝ (fieldCoord σ H a t0) (extChartAt I a (γ t0))
        (mfderiv I 𝓘(ℝ, E) (extChartAt I a) (γ t0) (mfderiv I I (G.flow t0) (γ 0) w : E) : E))
      t0 := by
  set x0 := γ 0 with hx0
  set e0 := extChartAt I x0 with he0
  set y0 := e0 x0 with hy0
  have hy0t : y0 ∈ e0.target := mem_extChartAt_target x0
  have hψ0 : e0.symm y0 = x0 := e0.left_inv (mem_extChartAt_source x0)
  have htraj : ∀ t, G.flow t x0 = γ t := G.trajectory
  have hHs : ∀ s, ContMDiff I 𝓘(ℝ, ℝ) ∞ (H s) := fun s =>
    G.hSmooth.comp ((contMDiff_const (c := s)).prod_mk contMDiff_id)
  have hflow : ∀ b : ℝ × M, b ∈ G.region →
      ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry G.flow) b := fun b hb =>
    G.smooth.contMDiffAt (G.opened.mem_nhds hb)
  have hflowx : ∀ s : ℝ, ∀ x, (s, x) ∈ G.region → ContMDiffAt I I ∞ (G.flow s) x := by
    intro s x hx
    exact ContMDiffAt.comp (f := fun x' => (s, x')) x (hflow _ hx)
      (contMDiffAt_const.prod_mk contMDiffAt_id)
  set g := fun b : ℝ × E => extChartAt I a (G.flow b.1 (e0.symm b.2)) with hgdef
  set U := {b : ℝ × E | b.2 ∈ e0.target ∧ (b.1, e0.symm b.2) ∈ G.region ∧
    G.flow b.1 (e0.symm b.2) ∈ (extChartAt I a).source} with hUdef
  have hUo : IsOpen U := by
    have h1 : ContinuousOn (fun b : ℝ × E => (b.1, e0.symm b.2)) (univ ×ˢ e0.target) :=
      continuousOn_fst.prod ((continuousOn_extChartAt_symm x0).comp continuousOn_snd
        fun b hb => hb.2)
    have h2 := h1.isOpen_inter_preimage (isOpen_univ.prod (isOpen_extChartAt_target x0)) G.opened
    have h3 : ContinuousOn (fun b : ℝ × E => G.flow b.1 (e0.symm b.2))
        ((univ ×ˢ e0.target) ∩ (fun b : ℝ × E => (b.1, e0.symm b.2)) ⁻¹' G.region) :=
      ContinuousOn.comp (g := Function.uncurry G.flow) (t := G.region) G.smooth.continuousOn
        (h1.mono inter_subset_left) fun b hb => hb.2
    have h4 := h3.isOpen_inter_preimage h2 (isOpen_extChartAt_source (I := I) a)
    have heq : U =
        ((univ ×ˢ e0.target) ∩ (fun b : ℝ × E => (b.1, e0.symm b.2)) ⁻¹' G.region) ∩
          (fun b : ℝ × E => G.flow b.1 (e0.symm b.2)) ⁻¹' (extChartAt I a).source := by
      ext b
      simp only [hUdef, mem_setOf_eq, mem_inter_iff, mem_prod, mem_univ, true_and, mem_preimage,
        and_assoc]
    rw [heq]
    exact h4
  have h0U : (t0, y0) ∈ U :=
    ⟨hy0t, by rw [hψ0]; exact G.along t0, by rw [hψ0, htraj]; exact ht0⟩
  have hgU : ∀ b ∈ U, ContDiffAt ℝ ∞ g b := by
    intro b hb
    obtain ⟨hb1, hb2, hb3⟩ := hb
    have hm : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, ℝ).prod I) ∞
        (fun c : ℝ × E => (c.1, e0.symm c.2)) b :=
      contMDiffAt_fst.prod_mk (ContMDiffAt.comp (f := Prod.snd) b
        (contMDiffAt_chart_symm x0 hb1) contMDiffAt_snd)
    have hf : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) I ∞
        (fun c : ℝ × E => G.flow c.1 (e0.symm c.2)) b :=
      ContMDiffAt.comp (f := fun c : ℝ × E => (c.1, e0.symm c.2)) b (hflow _ hb2) hm
    have hc : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I a) (G.flow b.1 (e0.symm b.2)) := by
      have h : G.flow b.1 (e0.symm b.2) ∈ (chartAt F a).source := by
        rwa [extChartAt_source] at hb3
      exact (contMDiffOn_extChartAt (I := I) (n := ∞) (x := a)).contMDiffAt
        ((chartAt F a).open_source.mem_nhds h)
    have hcomp := ContMDiffAt.comp (f := fun c : ℝ × E => G.flow c.1 (e0.symm c.2)) b hc hf
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hcomp
    exact hcomp.contDiffAt
  have hode : ∀ b ∈ U, fderiv ℝ g b (1, 0) = fieldCoord σ H a b.1 (g b) := by
    rintro ⟨s, y⟩ hb
    have hb' := hb
    obtain ⟨_, hb2, hb3⟩ := hb
    set x := e0.symm y with hx
    set c := fun r => G.flow r x with hc
    have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) I c s :=
      (ContMDiffAt.comp (f := fun r : ℝ => (r, x)) s (hflow _ hb2)
        (contMDiffAt_id.prod_mk contMDiffAt_const)).mdifferentiableAt (by norm_num)
    have hed : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I a) (c s) :=
      mdifferentiableAt_chart a hb3
    have hcomp := mfderiv_comp s hed hcd
    have hdiff : DifferentiableAt ℝ (extChartAt I a ∘ c) s :=
      (MDifferentiableAt.comp s hed hcd).differentiableAt
    have h1 : HasDerivAt (extChartAt I a ∘ c)
        (fieldCoord σ H a s (extChartAt I a (c s))) s := by
      have h2 := hdiff.hasDerivAt
      have h3 : deriv (extChartAt I a ∘ c) s =
          fieldCoord σ H a s (extChartAt I a (c s)) := by
        rw [fieldCoord_eq σ H a hHs s hb3, ← fderiv_deriv, ← mfderiv_eq_fderiv, hcomp]
        have h4 := G.ode s x hb2
        exact congrArg (mfderiv I 𝓘(ℝ, E) (extChartAt I a) (c s)) h4
      rw [h3] at h2
      exact h2
    have h5 : HasDerivAt (extChartAt I a ∘ c) (fderiv ℝ g (s, y) (1, 0)) s := by
      have h6 := ((hgU (s, y) hb').differentiableAt (by norm_num)).hasFDerivAt
      have h7 : HasDerivAt (fun r : ℝ => (r, y)) ((1 : ℝ), (0 : E)) s :=
        (hasDerivAt_id s).prod (hasDerivAt_const s y)
      exact h6.comp_hasDerivAt s h7
    exact h5.unique h1
  set w' : E := (mfderiv I 𝓘(ℝ, E) e0 (e0.symm y0) w : E) with hw'
  set W := fun s : ℝ => fderiv ℝ g (s, y0) (0, w') with hW
  have hga := hgU _ h0U
  have hD : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (t0, y0)) (t0, y0) :=
    ((hga.fderiv_right (m := ∞) (by simp)).differentiableAt (by norm_num)).hasFDerivAt
  set D2 := fderiv ℝ (fderiv ℝ g) (t0, y0) with hD2
  have hev : ∀ᶠ b in 𝓝 (t0, y0), HasFDerivAt g (fderiv ℝ g b) b := by
    filter_upwards [hUo.mem_nhds h0U] with b hb
    exact ((hgU b hb).differentiableAt (by norm_num)).hasFDerivAt
  have hsymm : D2 (1, 0) (0, w') = D2 (0, w') (1, 0) :=
    second_derivative_symmetric_of_eventually hev hD _ _
  have h1 : HasDerivAt W (D2 (1, 0) (0, w')) t0 := by
    have h7 : HasDerivAt (fun r : ℝ => (r, y0)) ((1 : ℝ), (0 : E)) t0 :=
      (hasDerivAt_id t0).prod (hasDerivAt_const t0 y0)
    have h8 : HasDerivAt (fun r : ℝ => fderiv ℝ g (r, y0)) (D2 (1, 0)) t0 :=
      hD.comp_hasDerivAt t0 h7
    have h9 := h8.clm_apply (hasDerivAt_const t0 ((0 : ℝ), w'))
    simpa only [map_zero, add_zero] using h9
  have htarget : g (t0, y0) ∈ (extChartAt I a).target := (extChartAt I a).map_source h0U.2.2
  have hL : HasFDerivAt (fun b : ℝ × E => fieldCoord σ H a b.1 b.2)
      (fderiv ℝ (fun b : ℝ × E => fieldCoord σ H a b.1 b.2) (t0, g (t0, y0)))
      (t0, g (t0, y0)) :=
    ((contDiffAt_fieldCoord σ H a G.hSmooth t0 htarget).differentiableAt
      (by norm_num)).hasFDerivAt
  set L := fderiv ℝ (fun b : ℝ × E => fieldCoord σ H a b.1 b.2) (t0, g (t0, y0)) with hLdef
  have hBL : fderiv ℝ (fieldCoord σ H a t0) (g (t0, y0)) =
      L.comp (ContinuousLinearMap.inr ℝ ℝ E) := by
    have h := hL.comp (g (t0, y0)) (hasFDerivAt_prod_mk_right t0 (g (t0, y0)))
    exact h.fderiv
  have hK : HasFDerivAt (fun b : ℝ × E => fieldCoord σ H a b.1 (g b))
      (L.comp ((ContinuousLinearMap.fst ℝ ℝ E).prod (fderiv ℝ g (t0, y0)))) (t0, y0) := by
    have hinner : HasFDerivAt (fun b : ℝ × E => (b.1, g b))
        ((ContinuousLinearMap.fst ℝ ℝ E).prod (fderiv ℝ g (t0, y0))) (t0, y0) :=
      hasFDerivAt_fst.prod (hga.differentiableAt (by norm_num)).hasFDerivAt
    exact HasFDerivAt.comp (f := fun b : ℝ × E => (b.1, g b)) (t0, y0) hL hinner
  have hK' : HasFDerivAt (fun b : ℝ × E => fderiv ℝ g b (1, 0))
      (L.comp ((ContinuousLinearMap.fst ℝ ℝ E).prod (fderiv ℝ g (t0, y0)))) (t0, y0) := by
    refine hK.congr_of_eventuallyEq ?_
    filter_upwards [hUo.mem_nhds h0U] with b hb
    exact hode b hb
  have hD' := hD.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : E)) (t0, y0))
  have huniq := DFunLike.congr_fun (hD'.unique hK') ((0 : ℝ), w')
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst'] at huniq
  have hfin : D2 (1, 0) (0, w') = fderiv ℝ (fieldCoord σ H a t0) (g (t0, y0)) (W t0) := by
    rw [hsymm, huniq, hBL]
    rfl
  have hW2 : ∀ t, (t, y0) ∈ U → W t = (mfderiv I 𝓘(ℝ, E) (extChartAt I a) (γ t)
      (mfderiv I I (G.flow t) x0 w : E) : E) := by
    intro t ht
    have h2 := (((hgU _ ht).differentiableAt (by norm_num)).hasFDerivAt).comp y0
      (hasFDerivAt_prod_mk_right t y0)
    have h3 : fderiv ℝ (fun y => g (t, y)) y0 =
        (fderiv ℝ g (t, y0)).comp (ContinuousLinearMap.inr ℝ ℝ E) := h2.fderiv
    have hsym : MDifferentiableAt 𝓘(ℝ, E) I e0.symm y0 :=
      (contMDiffAt_chart_symm x0 hy0t).mdifferentiableAt (by norm_num)
    have hfd : MDifferentiableAt I I (G.flow t) (e0.symm y0) := by
      rw [hψ0]; exact (hflowx t x0 (G.along t)).mdifferentiableAt (by norm_num)
    have hed : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I a) (G.flow t (e0.symm y0)) :=
      mdifferentiableAt_chart a ht.2.2
    have hc2 := mfderiv_comp y0 hfd hsym
    have hc := mfderiv_comp (g := extChartAt I a) (f := G.flow t ∘ e0.symm) y0 hed
      (hfd.comp y0 hsym)
    have e1 : W t = fderiv ℝ (fun y => g (t, y)) y0 w' := by
      rw [h3]; rfl
    have e2 : fderiv ℝ (fun y => g (t, y)) y0 =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt I a ∘ (G.flow t ∘ e0.symm)) y0 := by
      rw [mfderiv_eq_fderiv]
      rfl
    have hw : (mfderiv 𝓘(ℝ, E) I e0.symm y0 w' : E) = w := dsymm_dchart x0 hy0t w
    have key1 : ∀ q q' : M, q = q' → ∀ Y : E,
        (mfderiv I I (G.flow t) q Y : E) = (mfderiv I I (G.flow t) q' Y : E) := by
      rintro q _ rfl Y
      rfl
    have key2 : ∀ q q' : M, q = q' → ∀ Y : E,
        (mfderiv I 𝓘(ℝ, E) (extChartAt I a) q Y : E) =
          (mfderiv I 𝓘(ℝ, E) (extChartAt I a) q' Y : E) := by
      rintro q _ rfl Y
      rfl
    rw [e1, e2, hc, hc2]
    show (mfderiv I 𝓘(ℝ, E) (extChartAt I a) (G.flow t (e0.symm y0))
      (mfderiv I I (G.flow t) (e0.symm y0) (mfderiv 𝓘(ℝ, E) I e0.symm y0 w' : E) : E) : E) = _
    rw [hw, key1 _ _ hψ0, key2 _ _ (show G.flow t (e0.symm y0) = γ t by rw [hψ0]; exact htraj t)]
  have hg0 : g (t0, y0) = extChartAt I a (γ t0) := by
    show extChartAt I a (G.flow t0 (e0.symm y0)) = _
    rw [hψ0, htraj]
  have hnear : ∀ᶠ t in 𝓝 t0, (t, y0) ∈ U :=
    (continuousAt_id.prod continuousAt_const : ContinuousAt (fun t : ℝ => (t, y0)) t0).preimage_mem_nhds
      (hUo.mem_nhds h0U)
  rw [hfin, hW2 t0 h0U, hg0] at h1
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hnear] with t ht
  exact (hW2 t ht).symm

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.FloerOperatorFredholm.Presentation
end

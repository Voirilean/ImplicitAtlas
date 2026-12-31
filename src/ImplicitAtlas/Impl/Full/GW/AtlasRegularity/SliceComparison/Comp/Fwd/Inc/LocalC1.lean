import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.LocalC1Est

/-! Local C¹ convergence around a central divisor intersection point. -/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.EL (BallModel)
open ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior (Chart exists_chart)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.LocalChart
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.LocalPerturbation
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.LocalPDE
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.LocalC1Est

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.LocalC1

set_option maxHeartbeats 2400000

variable {g n : ℕ} {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X] {M : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} (S : Slice a)

/-- Around each central divisor intersection point `x₀ = (S.center.pts (S.index ⟨i, j⟩)).1`,
there exist a target `J`-chart `c`, a smooth product fibre chart `(r₀, Vb, W₀, φ₀, ψ₀)`, a
rescaling radius `r₁` (`2 * r₁ < r₀`), and local chart maps `u t : ℂ → BallModel hm_dim`
converging uniformly in `C⁰` on `closedBall 0 1` and uniformly in `C¹` on `ball 0 (1 / 2)` as
`t → ⟨S.center, h⟩`. -/
theorem exists_local_c1 (hol : atlas.Holomorphic) (h : S.center.IsModuliPoint S.input)
    (i : ι) (j : Fin (α i).r) :
    let x₀ := (S.center.pts (S.index ⟨i, j⟩)).1
    let y₀ := S.center.map (S.center.pts (S.index ⟨i, j⟩))
    ∃ (hm_dim : ℕ) (c : Chart J hm_dim) (r₀ r₁ : ℝ) (Vb : Set S.P.B) (W₀ : Set S.P.T)
      (φ₀ : S.P.T → ℂ) (ψ₀ : ℂ → S.P.B → S.P.T) (u : S.Solutions → ℂ → BallModel hm_dim),
      y₀ ∈ c.W ∧ c.χ y₀ = 0 ∧
      0 < r₁ ∧ 2 * r₁ < r₀ ∧ IsOpen Vb ∧ S.s ∈ Vb ∧ IsOpen W₀ ∧ x₀ ∈ W₀ ∧
      ContinuousOn φ₀ W₀ ∧ φ₀ x₀ = 0 ∧ ψ₀ 0 S.s = x₀ ∧
      (∀ y ∈ W₀, S.P.F.proj y ∈ Vb ∧ φ₀ y ∈ ball (0 : ℂ) r₀ ∧
        ψ₀ (φ₀ y) (S.P.F.proj y) = y) ∧
      (∀ w ∈ ball (0 : ℂ) r₀, ∀ s ∈ Vb,
        ψ₀ w s ∈ W₀ ∧ S.P.F.proj (ψ₀ w s) = s ∧ φ₀ (ψ₀ w s) = w) ∧
      (∃ h0 : ℂ → (S.P.geom.norm S.s).surface.carrier, ∀ w ∈ ball (0 : ℂ) r₀,
        ((S.P.geom.norm S.s).ν (h0 w)).val = ψ₀ w S.s ∧
        ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h0 w ∧
        mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) h0 w (1 : ℂ) ≠ 0) ∧
      ContDiffOn ℝ ∞ (u ⟨S.center, h⟩) (ball (0 : ℂ) 1) ∧
      (∀ w ∈ closedBall (0 : ℂ) 1,
        ∃ hmem : ψ₀ (r₁ • w) S.s ∈ S.P.F.fibre S.s,
          S.center.map ⟨_, hmem⟩ ∈ c.W ∧
          u ⟨S.center, h⟩ w = c.χ (S.center.map ⟨_, hmem⟩) ∧
          ‖u ⟨S.center, h⟩ w‖ < 1 / 2) ∧
      (∀ᶠ t in 𝓝 (⟨S.center, h⟩ : S.Solutions),
        t.val.base ∈ Vb ∧
        ContDiffOn ℝ ∞ (u t) (ball (0 : ℂ) 1) ∧
        ∀ w ∈ closedBall (0 : ℂ) 1,
          ∃ hmem : ψ₀ (r₁ • w) t.val.base ∈ S.P.F.fibre t.val.base,
            t.val.map ⟨_, hmem⟩ ∈ c.W ∧ u t w = c.χ (t.val.map ⟨_, hmem⟩)) ∧
      (∀ δ : ℝ, 0 < δ → ∀ᶠ t in 𝓝 (⟨S.center, h⟩ : S.Solutions),
        ∀ w ∈ closedBall (0 : ℂ) 1, ‖u t w - u ⟨S.center, h⟩ w‖ < δ) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 (⟨S.center, h⟩ : S.Solutions),
        ∀ w ∈ ball (0 : ℂ) (1 / 2),
          ‖fderiv ℝ (u t) w - fderiv ℝ (u ⟨S.center, h⟩) w‖ < ε) := by
  classical
  intro x₀ y₀
  haveI := J.ac.manifold; haveI := J.ac.finite
  haveI := S.P.geom.base; haveI := S.P.geom.total
  haveI := S.input.perturbation.finite
  let Fdat : CurveFamilyData g (n + S.stab.ℓ) := S.P.toData (Persist.holomorphicPatch S hol)
  obtain ⟨hm_dim, hdim⟩ := Persist.exists_half_dim J y₀
  obtain ⟨c, hy₀W, hy₀χ⟩ := exists_chart J hm_dim hdim y₀
  obtain ⟨r₀, Vb₀, W₀', φ₀, ψ₀, hr₀, hVb₀, hsVb₀, hW₀', hx₀W₀', hψ₀, hφ₀_cont', hφ₀_0, hψ₀_0,
      hW₀_prop, hψ₀_prop, hlift₀⟩ :=
    exists_smooth_fibre_chart Fdat S.stab.range_ok S.s x₀
      (S.center.pts (S.index ⟨i, j⟩)).2 (h.1 (S.index ⟨i, j⟩))
  choose rk Vbk Wk φk ψk hrk hVbk hsVbk hWk hxkWk hψk hφk_cont hφk_0 _ hWk_prop hψk_prop _
    using fun k => exists_smooth_fibre_chart Fdat S.stab.range_ok S.s (S.center.pts k).1
      (S.center.pts k).2 (h.1 k)
  let Vb : Set S.P.B := Vb₀ ∩ ⋂ k, Vbk k
  have hVb : IsOpen Vb := hVb₀.inter (isOpen_iInter_of_finite hVbk)
  have hsVb : S.s ∈ Vb := ⟨hsVb₀, mem_iInter.2 hsVbk⟩
  let W₀ : Set S.P.T := W₀' ∩ S.P.F.proj ⁻¹' Vb
  have hW₀ : IsOpen W₀ := hW₀'.inter (hVb.preimage (S.P.geom.projection.continuous))
  have hx₀W₀ : x₀ ∈ W₀ := ⟨hx₀W₀', by
    show S.P.F.proj x₀ ∈ Vb
    change S.input.family.proj (S.center.pts (S.index ⟨i, j⟩)).1 ∈ Vb
    rw [(S.center.pts (S.index ⟨i, j⟩)).2]; exact hsVb⟩
  have hψ₀_Vb : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, BaseModel g (n + S.stab.ℓ)))
      𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) ∞
      (fun p : ℂ × S.P.B => ψ₀ p.1 p.2) (ball (0 : ℂ) r₀ ×ˢ Vb) :=
    hψ₀.mono (prod_mono Subset.rfl inter_subset_left)
  have hψ₀_mem : ∀ w ∈ ball (0 : ℂ) r₀, ∀ s ∈ Vb,
      ψ₀ w s ∈ S.P.F.smoothLocus 𝓘(ℝ, BaseModel g (n + S.stab.ℓ))
        𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) ∧ S.P.F.proj (ψ₀ w s) = s := fun w hw s hs =>
    ⟨(hW₀_prop _ (hψ₀_prop w hw s hs.1).1).1, (hψ₀_prop w hw s hs.1).2.1⟩
  have hψk_Vb : ∀ k, ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, BaseModel g (n + S.stab.ℓ)))
      𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) ∞
      (fun p : ℂ × S.P.B => ψk k p.1 p.2) (ball (0 : ℂ) (rk k) ×ˢ Vb) := fun k =>
    (hψk k).mono (prod_mono Subset.rfl (inter_subset_right.trans (iInter_subset _ k)))
  have hψk_mem : ∀ k, ∀ w ∈ ball (0 : ℂ) (rk k), ∀ s ∈ Vb,
      ψk k w s ∈ S.P.F.smoothLocus 𝓘(ℝ, BaseModel g (n + S.stab.ℓ))
        𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) ∧ S.P.F.proj (ψk k w s) = s := fun k w hw s hs =>
    ⟨(hWk_prop k _ (hψk_prop k w hw s (mem_iInter.1 hs.2 k)).1).1,
     (hψk_prop k w hw s (mem_iInter.1 hs.2 k)).2.1⟩
  obtain ⟨h0_lift, hh0_lift⟩ := hlift₀ S.s hsVb₀
  let f0 : ℂ → X := fun w => S.center.map ((S.P.geom.norm S.s).ν (h0_lift w))
  have hf0_0 : f0 0 = y₀ := by
    dsimp only [f0, y₀]; congr 1
    exact Subtype.ext ((hh0_lift 0 (mem_ball_self hr₀)).1.trans hψ₀_0)
  have hf0_cont : ContinuousAt f0 0 :=
    (h.choose_spec.1.continuous.continuousAt).comp (hh0_lift 0 (mem_ball_self hr₀)).2.1.continuousAt
  have hopen_small : IsOpen (c.W ∩ c.χ ⁻¹' ball (0 : BallModel hm_dim) (1 / 2)) :=
    c.χ_smooth.continuousOn.isOpen_inter_preimage c.W_open isOpen_ball
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.1 (hf0_cont.eventually (hopen_small.mem_nhds
    (by rw [hf0_0]; exact ⟨hy₀W, by simp [hy₀χ]⟩)))
  let r₁ : ℝ := min (r₀ / 4) (r₂ / 2)
  have hr₁ : 0 < r₁ := lt_min (by positivity) (by positivity)
  have h2r₁ : 2 * r₁ < r₀ := by linarith [min_le_left (r₀ / 4) (r₂ / 2)]
  have hrad_c : ∀ w ∈ closedBall (0 : ℂ) 1, r₁ • w ∈ ball (0 : ℂ) r₀ := fun w hw => by
    rw [mem_closedBall_zero_iff] at hw
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr₁.le]; nlinarith
  have hcent_in : ∀ w (hw : w ∈ closedBall (0 : ℂ) 1),
      let hmem := (hψ₀_mem (r₁ • w) (hrad_c w hw) S.s hsVb).2
      S.center.map ⟨ψ₀ (r₁ • w) S.s, hmem⟩ ∈ c.W ∧
        ‖c.χ (S.center.map ⟨ψ₀ (r₁ • w) S.s, hmem⟩)‖ < 1 / 2 := by
    intro w hw hmem
    have hpt : (S.P.geom.norm S.s).ν (h0_lift (r₁ • w)) = ⟨ψ₀ (r₁ • w) S.s, hmem⟩ :=
      Subtype.ext (hh0_lift (r₁ • w) (hrad_c w hw)).1
    have hpair := hr₂_sub (show r₁ • w ∈ ball (0 : ℂ) r₂ by
      rw [mem_closedBall_zero_iff] at hw
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr₁.le]
      nlinarith [min_le_right (r₀ / 4) (r₂ / 2)])
    change S.center.map ((S.P.geom.norm S.s).ν (h0_lift (r₁ • w))) ∈
      c.W ∩ c.χ ⁻¹' ball (0 : BallModel hm_dim) (1 / 2) at hpair
    rw [hpt] at hpair
    exact ⟨hpair.1, mem_ball_zero_iff.1 hpair.2⟩
  let u : S.Solutions → ℂ → BallModel hm_dim := fun t w =>
    if hm : ψ₀ (r₁ • w) t.val.base ∈ S.P.F.fibre t.val.base then
      c.χ (t.val.map ⟨_, hm⟩)
    else 0
  have hu0_in : ∀ w ∈ closedBall (0 : ℂ) 1,
      ∃ hmem : ψ₀ (r₁ • w) S.s ∈ S.P.F.fibre S.s, S.center.map ⟨_, hmem⟩ ∈ c.W ∧
        u ⟨S.center, h⟩ w = c.χ (S.center.map ⟨_, hmem⟩) ∧ ‖u ⟨S.center, h⟩ w‖ < 1 / 2 := by
    intro w hw
    have hmem : ψ₀ (r₁ • w) S.s ∈ S.P.F.fibre S.s := (hψ₀_mem (r₁ • w) (hrad_c w hw) S.s hsVb).2
    have hu0 : u ⟨S.center, h⟩ w = c.χ (S.center.map ⟨_, hmem⟩) := dif_pos hmem
    exact ⟨hmem, (hcent_in w hw).1, hu0, by rw [hu0]; exact (hcent_in w hw).2⟩
  have hunif_c0 : ∀ δ : ℝ, 0 < δ → ∀ᶠ t in 𝓝 (⟨S.center, h⟩ : S.Solutions),
      t.val.base ∈ Vb ∧ ∀ w ∈ closedBall (0 : ℂ) 1,
        ∃ hmem : ψ₀ (r₁ • w) t.val.base ∈ S.P.F.fibre t.val.base,
          t.val.map ⟨_, hmem⟩ ∈ c.W ∧ u t w = c.χ (t.val.map ⟨_, hmem⟩) ∧
          ‖u t w - u ⟨S.center, h⟩ w‖ < δ := by
    intro δ hδ
    filter_upwards [uniform_in_chart S h c hr₁ h2r₁ hVb hsVb hψ₀_Vb.continuousOn
      (fun w hw s hs => (hψ₀_mem w hw s hs).2) (fun w hw => (hcent_in w hw).1) hδ] with t ⟨htVb, htw⟩
    refine ⟨htVb, fun w hw => ?_⟩
    have ht_mem : ψ₀ (r₁ • w) t.val.base ∈ S.P.F.fibre t.val.base :=
      (hψ₀_mem (r₁ • w) (hrad_c w hw) t.val.base htVb).2
    have hc_mem : ψ₀ (r₁ • w) S.s ∈ S.P.F.fibre S.s :=
      (hψ₀_mem (r₁ • w) (hrad_c w hw) S.s hsVb).2
    obtain ⟨hW, hdist⟩ := htw w hw ht_mem hc_mem
    have hut : u t w = c.χ (t.val.map ⟨_, ht_mem⟩) := dif_pos ht_mem
    have huc : u ⟨S.center, h⟩ w = c.χ (S.center.map ⟨_, hc_mem⟩) := dif_pos hc_mem
    exact ⟨ht_mem, hW, hut, by rw [hut, huc]; exact hdist⟩
  have hvert : ∀ (bpt : S.P.B) (hb : bpt ∈ Vb) (w : ℂ) (hw : w ∈ ball (0 : ℂ) 2),
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) (fun w' => ψ₀ (r₁ • w') bpt) w (1 : ℂ) ∈
        S.P.F.vertical 𝓘(ℝ, BaseModel g (n + S.stab.ℓ))
          𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) (ψ₀ (r₁ • w) bpt) := fun bpt hb w hw =>
    vertical_tangent_mem Fdat hVb hψ₀_Vb (fun w' hw' s hs => (hψ₀_mem w' hw' s hs).2)
      hr₁ h2r₁ hb hw
  have hpde_ev : ∀ᶠ t in 𝓝 (⟨S.center, h⟩ : S.Solutions),
      t.val.base ∈ Vb ∧ ContDiffOn ℝ ∞ (u t) (ball (0 : ℂ) 1) ∧
      (∀ w ∈ closedBall (0 : ℂ) 1,
        ∃ hmem : ψ₀ (r₁ • w) t.val.base ∈ S.P.F.fibre t.val.base,
          t.val.map ⟨_, hmem⟩ ∈ c.W ∧ u t w = c.χ (t.val.map ⟨_, hmem⟩)) ∧
      (∀ (htVb : t.val.base ∈ Vb) (w : ℂ) (hw : w ∈ ball (0 : ℂ) 1),
        have hw₀ := hrad_c w (ball_subset_closedBall hw)
        fderiv ℝ (u t) w Complex.I - c.j (u t w) (fderiv ℝ (u t) w 1) =
          (2 : ℝ) • c.j (u t w) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, BallModel hm_dim) c.χ (c.ψ (u t w))
            (S.input.perturbation.value t.val.param
              ⟨(fun k => (t.val.pts k).1, ψ₀ (r₁ • w) t.val.base),
               ⟨(hψ₀_mem _ hw₀ _ htVb).1, fun k =>
                 ⟨t.property.1 k, (t.val.pts k).2.trans (hψ₀_mem _ hw₀ _ htVb).2.symm⟩⟩⟩
              (c.ψ (u t w)) ⟨_, hvert t.val.base htVb w (ball_subset_ball (by norm_num) hw)⟩))) := by
    filter_upwards [hunif_c0 (1 / 2) (by norm_num)] with t ⟨htVb, htw⟩
    obtain ⟨hl, hhl⟩ := hlift₀ t.val.base htVb.1
    have hp := pde_pointwise S t c hr₁ h2r₁ htVb hψ₀_mem
      ⟨hl, fun w hw => ⟨(hhl w hw).1, (hhl w hw).2.1⟩⟩
      (fun w hw => hvert t.val.base htVb w (ball_subset_ball (by norm_num) hw)) (u t)
      (fun w hw => let ⟨hm, hW, hu, _⟩ := htw w (ball_subset_closedBall hw); ⟨hm, hW, hu⟩)
    exact ⟨htVb, hp.1, fun w hw => let ⟨hm, hW, hu, _⟩ := htw w hw; ⟨hm, hW, hu⟩,
      fun _ w hw => hp.2 w hw⟩
  have hC1 := local_c1_estimate S hol h c hr₁ h2r₁ hVb hsVb hψ₀_Vb hψ₀_mem hrk hWk hxkWk
    hφk_cont hφk_0 (fun k y hy => (hWk_prop k y hy).2.2.2) hψk_Vb hψk_mem hrad_c hu0_in
    hunif_c0 hvert hpde_ev
  refine ⟨hm_dim, c, r₀, r₁, Vb, W₀, φ₀, ψ₀, u, hy₀W, hy₀χ, hr₁, h2r₁, hVb, hsVb, hW₀, hx₀W₀,
    hφ₀_cont'.mono inter_subset_left, hφ₀_0, hψ₀_0,
    fun y hy => ⟨hy.2, (hW₀_prop y hy.1).2.2.1, (hW₀_prop y hy.1).2.2.2⟩,
    fun w hw s hs => ⟨⟨(hψ₀_prop w hw s hs.1).1, by rw [mem_preimage, (hψ₀_mem w hw s hs).2]; exact hs⟩,
      (hψ₀_mem w hw s hs).2, (hψ₀_prop w hw s hs.1).2.2⟩,
    ⟨h0_lift, hh0_lift⟩, (hpde_ev.self_of_nhds).2.1, hu0_in,
    hpde_ev.mono fun t ⟨htVb, hsm, htw, _⟩ => ⟨htVb, hsm, htw⟩,
    fun δ hδ => (hunif_c0 δ hδ).mono fun t ⟨_, htw⟩ w hw => (htw w hw).2.2.2, hC1⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.LocalC1

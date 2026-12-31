import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.LocalChart

/-!
# Local Perturbed Cauchy–Riemann System Around a Central Divisor Point

Proves uniform `C⁰` convergence in the target chart `c` on `closedBall 0 1` (`uniform_in_chart`)
and the local `ContDiffOn ℝ ∞` smoothness + perturbed Cauchy–Riemann PDE (`pde_pointwise`) for
each slice solution `t : S.Solutions`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.EL (BallModel)
open ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior (Chart)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.LocalChart

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.LocalPDE

set_option maxHeartbeats 1600000

variable {g n : ℕ} {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X] {M : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} (S : Slice a)

/-- Uniform `C⁰` convergence of `c.χ (t.val.map (ψ₀ (r₁ • w) t.val.base))` on `closedBall 0 1`
together with eventual membership in `c.W`. -/
lemma uniform_in_chart (h : S.center.IsModuliPoint S.input) {hm_dim : ℕ} (c : Chart J hm_dim)
    {r₀ r₁ : ℝ} (hr₁ : 0 < r₁) (h2r₁ : 2 * r₁ < r₀)
    {Vb : Set S.P.B} (hVb : IsOpen Vb) (hsVb : S.s ∈ Vb)
    {ψ₀ : ℂ → S.P.B → S.P.T}
    (hψ₀_cont : ContinuousOn (fun p : ℂ × S.P.B => ψ₀ p.1 p.2) (ball (0 : ℂ) r₀ ×ˢ Vb))
    (hψ₀_proj : ∀ w ∈ ball (0 : ℂ) r₀, ∀ s ∈ Vb, S.P.F.proj (ψ₀ w s) = s)
    (h0_in : ∀ w (hw : w ∈ closedBall (0 : ℂ) 1),
      S.center.map ⟨ψ₀ (r₁ • w) S.s, hψ₀_proj (r₁ • w) (by
        rw [mem_closedBall_zero_iff] at hw; rw [mem_ball_zero_iff, norm_smul,
          Real.norm_of_nonneg hr₁.le]; nlinarith) S.s hsVb⟩ ∈ c.W)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝 (⟨S.center, h⟩ : S.Solutions), t.val.base ∈ Vb ∧
      ∀ w ∈ closedBall (0 : ℂ) 1,
        ∀ (ht : ψ₀ (r₁ • w) t.val.base ∈ S.P.F.fibre t.val.base)
          (hc0 : ψ₀ (r₁ • w) S.s ∈ S.P.F.fibre S.s),
          t.val.map ⟨_, ht⟩ ∈ c.W ∧
          ‖c.χ (t.val.map ⟨_, ht⟩) - c.χ (S.center.map ⟨_, hc0⟩)‖ < δ := by
  classical
  haveI : T2Space X := M.hausdorff
  haveI : T2Space S.P.T := S.P.geom.total_hausdorff
  haveI : T2Space S.P.B := S.P.geom.base_hausdorff
  have hVb_ev : ∀ᶠ t in 𝓝 (⟨S.center, h⟩ : S.Solutions), t.val.base ∈ Vb :=
    ((AN.GWTuple.continuous_base S.input).comp continuous_subtype_val).continuousAt.eventually
      (hVb.mem_nhds hsVb)
  have hrad : ∀ w ∈ closedBall (0 : ℂ) 1, r₁ • w ∈ ball (0 : ℂ) r₀ := fun w hw => by
    rw [mem_closedBall_zero_iff] at hw
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hr₁.le]; nlinarith
  suffices hmain : ∀ᶠ t in 𝓝 (⟨S.center, h⟩ : S.Solutions),
      ∀ w ∈ closedBall (0 : ℂ) 1,
        ∀ (ht : ψ₀ (r₁ • w) t.val.base ∈ S.P.F.fibre t.val.base)
          (hc0 : ψ₀ (r₁ • w) S.s ∈ S.P.F.fibre S.s),
          t.val.map ⟨_, ht⟩ ∈ c.W ∧
          ‖c.χ (t.val.map ⟨_, ht⟩) - c.χ (S.center.map ⟨_, hc0⟩)‖ < δ by
    filter_upwards [hVb_ev, hmain] with t h1 h2; exact ⟨h1, h2⟩
  by_contra hnot
  let bad : Set S.Solutions := {t | ¬ ∀ w ∈ closedBall (0 : ℂ) 1,
    ∀ (ht : ψ₀ (r₁ • w) t.val.base ∈ S.P.F.fibre t.val.base)
      (hc0 : ψ₀ (r₁ • w) S.s ∈ S.P.F.fibre S.s),
      t.val.map ⟨_, ht⟩ ∈ c.W ∧ ‖c.χ (t.val.map ⟨_, ht⟩) - c.χ (S.center.map ⟨_, hc0⟩)‖ < δ}
  have hne : (𝓝 (⟨S.center, h⟩ : S.Solutions) ⊓ 𝓟 bad).NeBot := by
    rw [Filter.inf_principal_neBot_iff]; intro U hU; by_contra hempty; apply hnot
    filter_upwards [hU] with t ht; by_contra hb; exact hempty ⟨t, ht, hb⟩
  let U : Ultrafilter S.Solutions := Ultrafilter.of (𝓝 ⟨S.center, h⟩ ⊓ 𝓟 bad)
  have hU_le : (U : Filter S.Solutions) ≤ 𝓝 ⟨S.center, h⟩ := (Ultrafilter.of_le _).trans inf_le_left
  have hU_bad : ∀ᶠ t in (U : Filter S.Solutions), t ∈ bad :=
    ((Ultrafilter.of_le _).trans inf_le_right) (mem_principal_self bad)
  have htv : Tendsto (fun t : S.Solutions => t.val) U (𝓝 S.center) :=
    (continuous_subtype_val.tendsto _).comp hU_le
  have hbase : Tendsto (fun t : S.Solutions => t.val.base) U (𝓝 S.s) :=
    ((AN.GWTuple.continuous_base S.input).tendsto S.center).comp htv
  have hch : ∀ t : S.Solutions, ∃ w : ℂ, t ∈ bad →
      w ∈ closedBall (0 : ℂ) 1 ∧
      ∃ (ht : ψ₀ (r₁ • w) t.val.base ∈ S.P.F.fibre t.val.base)
        (hc0 : ψ₀ (r₁ • w) S.s ∈ S.P.F.fibre S.s),
        ¬ (t.val.map ⟨_, ht⟩ ∈ c.W ∧
          ‖c.χ (t.val.map ⟨_, ht⟩) - c.χ (S.center.map ⟨_, hc0⟩)‖ < δ) := by
    intro t; by_cases ht : t ∈ bad
    · have ht' := ht; dsimp only [bad, mem_setOf_eq] at ht'; push_neg at ht'
      obtain ⟨w, hw, hmt, hmc, hfail⟩ := ht'
      exact ⟨w, fun _ => ⟨hw, hmt, hmc, fun hg => (not_lt.mpr (hfail hg.1)) hg.2⟩⟩
    · exact ⟨0, fun h' => (ht h').elim⟩
  choose w hw using hch
  have hw_bad : ∀ᶠ t in (U : Filter S.Solutions),
      w t ∈ closedBall (0 : ℂ) 1 ∧
      ∃ (ht : ψ₀ (r₁ • w t) t.val.base ∈ S.P.F.fibre t.val.base)
        (hc0 : ψ₀ (r₁ • w t) S.s ∈ S.P.F.fibre S.s),
        ¬ (t.val.map ⟨_, ht⟩ ∈ c.W ∧
          ‖c.χ (t.val.map ⟨_, ht⟩) - c.χ (S.center.map ⟨_, hc0⟩)‖ < δ) :=
    hU_bad.mono fun t ht => hw t ht
  obtain ⟨w₀, hw₀, hwt⟩ := (isCompact_closedBall (0 : ℂ) 1).ultrafilter_le_nhds (U.map w)
    (le_principal_iff.2 (hw_bad.mono fun t ht => ht.1))
  have hwt' : Tendsto w U (𝓝 w₀) := hwt
  have hψ_at : ContinuousAt (fun p : ℂ × S.P.B => ψ₀ p.1 p.2) (r₁ • w₀, S.s) :=
    hψ₀_cont.continuousAt ((isOpen_ball.prod hVb).mem_nhds ⟨hrad w₀ hw₀, hsVb⟩)
  have hψ_t : Tendsto (fun t : S.Solutions => ψ₀ (r₁ • w t) t.val.base) U (𝓝 (ψ₀ (r₁ • w₀) S.s)) :=
    hψ_at.tendsto.comp (((continuous_const_smul r₁).tendsto w₀ |>.comp hwt').prod_mk_nhds hbase)
  have hψ_c : Tendsto (fun t : S.Solutions => ψ₀ (r₁ • w t) S.s) U (𝓝 (ψ₀ (r₁ • w₀) S.s)) :=
    hψ_at.tendsto.comp
      (((continuous_const_smul r₁).tendsto w₀ |>.comp hwt').prod_mk_nhds tendsto_const_nhds)
  have hx_ch : ∀ t : S.Solutions, ∃ x : S.P.F.fibre t.val.base,
      ψ₀ (r₁ • w t) t.val.base ∈ S.P.F.fibre t.val.base → x.1 = ψ₀ (r₁ • w t) t.val.base := by
    intro t; by_cases hm : ψ₀ (r₁ • w t) t.val.base ∈ S.P.F.fibre t.val.base
    · exact ⟨⟨_, hm⟩, fun _ => rfl⟩
    · exact ⟨Classical.choice (Graph.nonempty_fibre (I := S.input) t.val.base), fun h' => (hm h').elim⟩
  choose xt hxt using hx_ch
  have hxt_ev : ∀ᶠ t in (U : Filter S.Solutions), (xt t).1 = ψ₀ (r₁ • w t) t.val.base :=
    hw_bad.mono fun t ⟨_, ht, _, _⟩ => hxt t ht
  have hcmap : Continuous S.center.map := Graph.continuous_map S.center h.2.1
  obtain ⟨hp0, hlim_t⟩ := Graph.tendsto_map U (fun t : S.Solutions => t.val) S.center hcmap htv xt
    (hψ_t.congr' (hxt_ev.mono fun _ h => h.symm))
  have hchc : ∀ t : S.Solutions, ∃ z : S.P.F.fibre S.s,
      ψ₀ (r₁ • w t) S.s ∈ S.P.F.fibre S.s → z.1 = ψ₀ (r₁ • w t) S.s := by
    intro t; by_cases hm : ψ₀ (r₁ • w t) S.s ∈ S.P.F.fibre S.s
    · exact ⟨⟨_, hm⟩, fun _ => rfl⟩
    · exact ⟨⟨ψ₀ (r₁ • w₀) S.s, hp0⟩, fun h' => (hm h').elim⟩
  choose zc hzc using hchc
  have hzc_ev : ∀ᶠ t in (U : Filter S.Solutions), (zc t).1 = ψ₀ (r₁ • w t) S.s :=
    hw_bad.mono fun t ⟨_, _, hc0, _⟩ => hzc t hc0
  have hlim_c : Tendsto (fun t : S.Solutions => S.center.map (zc t)) U
      (𝓝 (S.center.map ⟨ψ₀ (r₁ • w₀) S.s, hp0⟩)) :=
    (hcmap.tendsto _).comp (tendsto_subtype_rng.2 (hψ_c.congr' (hzc_ev.mono fun _ h => h.symm)))
  have hy0W : S.center.map ⟨ψ₀ (r₁ • w₀) S.s, hp0⟩ ∈ c.W := h0_in w₀ hw₀
  have hχ_at : ContinuousAt c.χ (S.center.map ⟨ψ₀ (r₁ • w₀) S.s, hp0⟩) :=
    c.χ_smooth.continuousOn.continuousAt (c.W_open.mem_nhds hy0W)
  have hsub := (hχ_at.tendsto.comp hlim_t).sub (hχ_at.tendsto.comp hlim_c)
  rw [sub_self] at hsub
  have hnorm_ev : ∀ᶠ t in (U : Filter S.Solutions),
      t.val.map (xt t) ∈ c.W ∧ ‖c.χ (t.val.map (xt t)) - c.χ (S.center.map (zc t))‖ < δ := by
    filter_upwards [hlim_t.eventually (c.W_open.mem_nhds hy0W),
      hsub.eventually (Metric.ball_mem_nhds (0 : BallModel hm_dim) hδ)] with t hW hbd
    exact ⟨hW, by simpa [dist_eq_norm] using hbd⟩
  obtain ⟨t, ⟨_, ht, hc0, hfail⟩, hxt_t, hzc_t, hnorm_t⟩ :=
    (hw_bad.and (hxt_ev.and (hzc_ev.and hnorm_ev))).exists
  rw [show xt t = ⟨_, ht⟩ from Subtype.ext hxt_t,
    show zc t = ⟨_, hc0⟩ from Subtype.ext hzc_t] at hnorm_t
  exact hfail hnorm_t

/-- Pointwise perturbed CR PDE and `ContDiffOn ℝ ∞` smoothness for a single solution `t` in the
local chart `c` and fibre chart `ψ₀`. -/
lemma pde_pointwise (t : S.Solutions) {hm_dim : ℕ} (c : Chart J hm_dim)
    {r₀ r₁ : ℝ} (hr₁ : 0 < r₁) (h2r₁ : 2 * r₁ < r₀)
    {Vb : Set S.P.B} (htVb : t.val.base ∈ Vb)
    {ψ₀ : ℂ → S.P.B → S.P.T}
    (hψ₀_mem : ∀ w ∈ ball (0 : ℂ) r₀, ∀ s ∈ Vb,
      ψ₀ w s ∈ S.P.F.smoothLocus 𝓘(ℝ, BaseModel g (n + S.stab.ℓ))
        𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) ∧ S.P.F.proj (ψ₀ w s) = s)
    (hlift : ∃ h : ℂ → (S.P.geom.norm t.val.base).surface.carrier, ∀ w ∈ ball (0 : ℂ) r₀,
      ((S.P.geom.norm t.val.base).ν (h w)).val = ψ₀ w t.val.base ∧
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h w)
    (hvert : ∀ w ∈ ball (0 : ℂ) 1,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + S.stab.ℓ))
        (fun w' => ψ₀ (r₁ • w') t.val.base) w (1 : ℂ) ∈
        S.P.F.vertical 𝓘(ℝ, BaseModel g (n + S.stab.ℓ))
          𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) (ψ₀ (r₁ • w) t.val.base))
    (u : ℂ → BallModel hm_dim)
    (hu_in : ∀ w ∈ ball (0 : ℂ) 1,
      ∃ hmem : ψ₀ (r₁ • w) t.val.base ∈ S.P.F.fibre t.val.base,
        t.val.map ⟨_, hmem⟩ ∈ c.W ∧ u w = c.χ (t.val.map ⟨_, hmem⟩)) :
    ContDiffOn ℝ ∞ u (ball (0 : ℂ) 1) ∧
    ∀ w (hw : w ∈ ball (0 : ℂ) 1),
      have hw₀ : r₁ • w ∈ ball (0 : ℂ) r₀ := by
        rw [mem_ball_zero_iff] at hw ⊢; rw [norm_smul, Real.norm_of_nonneg hr₁.le]; nlinarith
      let q := ψ₀ (r₁ • w) t.val.base
      let pts := fun k => (t.val.pts k).1
      let hfp : S.P.F.InFibreProduct 𝓘(ℝ, BaseModel g (n + S.stab.ℓ))
          𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) pts q :=
        ⟨(hψ₀_mem _ hw₀ _ htVb).1, fun k =>
          ⟨t.property.1 k, (t.val.pts k).2.trans (hψ₀_mem _ hw₀ _ htVb).2.symm⟩⟩
      let v_tan : S.P.F.vertical 𝓘(ℝ, BaseModel g (n + S.stab.ℓ))
          𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) q :=
        ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + S.stab.ℓ))
          (fun w' => ψ₀ (r₁ • w') t.val.base) w (1 : ℂ), hvert w hw⟩
      fderiv ℝ u w Complex.I - c.j (u w) (fderiv ℝ u w 1) =
        (2 : ℝ) • c.j (u w) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, BallModel hm_dim) c.χ (c.ψ (u w))
          (S.input.perturbation.value t.val.param ⟨(pts, q), hfp⟩ (c.ψ (u w)) v_tan)) := by
  haveI := J.ac.manifold
  haveI := S.P.geom.total
  obtain ⟨hl, hhl⟩ := hlift
  let N := S.P.geom.norm t.val.base
  let g_lift : ℂ → N.surface.carrier := fun w => hl (r₁ • w)
  have hrad : ∀ w ∈ ball (0 : ℂ) 1, r₁ • w ∈ ball (0 : ℂ) r₀ := fun w hw => by
    rw [mem_ball_zero_iff] at *; rw [norm_smul, Real.norm_of_nonneg hr₁.le]; nlinarith
  have hg_hol : ∀ w ∈ ball (0 : ℂ) 1, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g_lift w := fun w hw => by
    have hm : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w' : ℂ => (r₁ : ℂ) * w') w :=
      (contDiff_const.mul contDiff_id).contDiffAt.contMDiffAt
    exact (hhl _ (hrad w hw)).2.comp w
      (hm.congr_of_eventuallyEq (Eventually.of_forall fun w' => Complex.real_smul))
  have hg_sm : ∀ w ∈ ball (0 : ℂ) 1, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g_lift w := fun w hw => by
    have hC := hg_hol w hw; rw [contMDiffAt_iff] at hC ⊢; refine ⟨hC.1, ?_⟩
    have h2 := hC.2
    simp only [extChartAt, PartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h2 ⊢
    exact (h2.restrict_scalars ℝ).of_le le_top
  have hcomp_eq : ∀ w ∈ ball (0 : ℂ) 1, u w = c.χ (t.val.map (N.ν (g_lift w))) := by
    intro w hw; obtain ⟨hmem, _, huw⟩ := hu_in w hw; rw [huw]
    exact congrArg (fun p => c.χ (t.val.map p)) (Subtype.ext (hhl _ (hrad w hw)).1.symm)
  have hu_sm : ContDiffOn ℝ ∞ u (ball (0 : ℂ) 1) := by
    rw [← contMDiffOn_iff_contDiffOn]; intro w hw
    obtain ⟨hmem, hW, _⟩ := hu_in w hw
    have hW' : t.val.map (N.ν (g_lift w)) ∈ c.W := by
      rwa [show N.ν (g_lift w) = ⟨_, hmem⟩ from Subtype.ext (hhl _ (hrad w hw)).1]
    have htot := (c.χ_smooth.contMDiffAt (c.W_open.mem_nhds hW')).comp w
      (t.property.2.1.contMDiffAt.comp w (hg_sm w hw))
    exact (htot.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw)
      fun w' hw' => hcomp_eq w' hw')).contMDiffWithinAt
  refine ⟨hu_sm, fun w hw => ?_⟩
  have hw₀ := hrad w hw
  obtain ⟨hmem, hW, _⟩ := hu_in w hw
  have hW' : t.val.map (N.ν (g_lift w)) ∈ c.W := by
    rwa [show N.ν (g_lift w) = ⟨_, hmem⟩ from Subtype.ext (hhl _ hw₀).1]
  have hψu : c.ψ (u w) = t.val.map (N.ν (g_lift w)) := by rw [hcomp_eq w hw]; exact c.ψχ _ hW'
  let v : TangentSpace 𝓘(ℝ, ℂ) (g_lift w) := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g_lift w (1 : ℂ)
  have hv_I : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g_lift w Complex.I = N.surface.j (g_lift w) v := by
    have hhasC : HasMFDerivAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g_lift w (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g_lift w) :=
      ((hg_hol w hw).mdifferentiableAt (by simp)).hasMFDerivAt
    have hhasR : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g_lift w
        ((mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g_lift w).restrictScalars ℝ) := by
      refine ⟨hhasC.1, ?_⟩
      have hf : HasFDerivAt (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) w g_lift)
          (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g_lift w) (extChartAt 𝓘(ℂ, ℂ) w w) :=
        hasFDerivWithinAt_univ.mp (by simpa [modelWithCornersSelf_coe] using hhasC.2)
      simpa [modelWithCornersSelf_coe] using hasFDerivWithinAt_univ.mpr (hf.restrictScalars ℝ)
    dsimp only [v]
    rw [hhasR.mfderiv, AN.NormalizingSurface.j_apply]
    have hsm := (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) g_lift w).map_smul Complex.I (1 : ℂ)
    rw [smul_eq_mul, mul_one] at hsm
    exact hsm
  have hres := t.property.2.2.2.2.2.2 (g_lift w) v
  unfold AN.gwResidual AN.antilinearPart at hres; dsimp only at hres
  have hmap_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (fun z => t.val.map (N.ν z)) (g_lift w) :=
    t.property.2.1.contMDiffAt.mdifferentiableAt (by simp)
  have hχ_md := (c.χ_smooth.contMDiffAt (c.W_open.mem_nhds hW')).mdifferentiableAt (by simp)
  have hg_md := (hg_sm w hw).mdifferentiableAt (by simp)
  have hchain : ∀ ξ : ℂ, fderiv ℝ u w ξ =
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, BallModel hm_dim) c.χ (t.val.map (N.ν (g_lift w)))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (fun z => t.val.map (N.ν z)) (g_lift w)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g_lift w ξ)) := by
    intro ξ
    have hev : u =ᶠ[𝓝 w] ((c.χ ∘ fun z => t.val.map (N.ν z)) ∘ g_lift) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun w' hw' => hcomp_eq w' hw'
    rw [← mfderiv_eq_fderiv, hev.mfderiv_eq, mfderiv_comp w (hχ_md.comp (g_lift w) hmap_md) hg_md,
      mfderiv_comp (g_lift w) hχ_md hmap_md]; rfl
  have hχ_app := congrArg (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, BallModel hm_dim) c.χ
    (t.val.map (N.ν (g_lift w)))) hres
  rw [map_zero, map_add, map_smul, map_add] at hχ_app
  have h1 : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, BallModel hm_dim) c.χ (t.val.map (N.ν (g_lift w)))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (fun q => t.val.map ((S.input.geometry.norm t.val.base).ν q))
        (g_lift w) v) : BallModel hm_dim) = fderiv ℝ u w 1 := (hchain 1).symm
  have h2 : (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, BallModel hm_dim) c.χ (t.val.map (N.ν (g_lift w)))
      (S.input.J.endo (t.val.map ((S.input.geometry.norm t.val.base).ν (g_lift w)))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (fun q => t.val.map ((S.input.geometry.norm t.val.base).ν q))
          (g_lift w) ((S.input.geometry.norm t.val.base).surface.j (g_lift w) v))) :
      BallModel hm_dim) = c.j (u w) (fderiv ℝ u w Complex.I) := by
    calc _ = c.j (c.χ (t.val.map (N.ν (g_lift w))))
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, BallModel hm_dim) c.χ (t.val.map (N.ν (g_lift w)))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (fun q => t.val.map (N.ν q)) (g_lift w)
              (N.surface.j (g_lift w) v))) := c.j_χ _ hW' _
      _ = c.j (u w) (fderiv ℝ u w Complex.I) := by
        rw [← hcomp_eq w hw, ← hv_I]; exact congrArg (c.j (u w)) (hchain Complex.I).symm
  rw [h1, h2] at hχ_app
  refine (pde_of_cr_residual (c.j (u w)).toLinearMap
    (c.j_sq (u w) (by rw [hcomp_eq w hw]; exact c.χ_mem _ hW'))
    (fderiv ℝ u w 1) (fderiv ℝ u w Complex.I) _ hχ_app).trans ?_
  have hdν_eq : (N.dν (g_lift w) v).val =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + S.stab.ℓ))
        (fun w' => ψ₀ (r₁ • w') t.val.base) w (1 : ℂ) := by
    have hev : (fun w' => (N.ν (g_lift w')).val) =ᶠ[𝓝 w] (fun w' => ψ₀ (r₁ • w') t.val.base) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun w' hw' => (hhl _ (hrad w' hw')).1
    have hν_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + S.stab.ℓ))
        (fun z => (N.ν z).val) (g_lift w) := N.smooth.contMDiffAt.mdifferentiableAt (by simp)
    rw [← hev.mfderiv_eq]
    exact (DFunLike.congr_fun (mfderiv_comp w hν_md hg_md) (1 : ℂ)).symm
  have hpb : S.input.perturbation.pullback t.val.param t.val.base
      (fun k => (t.val.pts k).1) (fun k => ⟨t.property.1 k, (t.val.pts k).2⟩)
      (g_lift w) (t.val.map ((S.input.geometry.norm t.val.base).ν (g_lift w))) v =
      S.input.perturbation.value t.val.param
        ⟨(fun k => (t.val.pts k).1, ψ₀ (r₁ • w) t.val.base),
          ⟨(hψ₀_mem _ hw₀ _ htVb).1, fun k =>
            ⟨t.property.1 k, (t.val.pts k).2.trans (hψ₀_mem _ hw₀ _ htVb).2.symm⟩⟩⟩
        (t.val.map (N.ν (g_lift w)))
        ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + S.stab.ℓ))
          (fun w' => ψ₀ (r₁ • w') t.val.base) w (1 : ℂ),
          hvert w hw⟩ := by
    unfold AN.NodalPerturbation.pullback; dsimp only
    have hsm_q : ((S.input.geometry.norm t.val.base).ν (g_lift w)).val ∈
        S.input.family.smoothLocus 𝓘(ℝ, BaseModel g (n + S.stab.ℓ))
          𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) := by
      change (N.ν (g_lift w)).val ∈ _
      rw [(hhl _ hw₀).1]; exact (hψ₀_mem _ hw₀ _ htVb).1
    rw [dif_pos hsm_q]
    have hkey : ∀ (q₁ q₂ : S.P.T) (hq : q₁ = q₂)
        (hfp₁ : S.P.F.InFibreProduct 𝓘(ℝ, BaseModel g (n + S.stab.ℓ))
          𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) (fun k => (t.val.pts k).1) q₁)
        (hfp₂ : S.P.F.InFibreProduct 𝓘(ℝ, BaseModel g (n + S.stab.ℓ))
          𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) (fun k => (t.val.pts k).1) q₂)
        (v₁ : S.P.F.vertical 𝓘(ℝ, BaseModel g (n + S.stab.ℓ))
          𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) q₁)
        (v₂ : S.P.F.vertical 𝓘(ℝ, BaseModel g (n + S.stab.ℓ))
          𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) q₂), v₁.val = v₂.val →
        S.input.perturbation.value t.val.param ⟨(fun k => (t.val.pts k).1, q₁), hfp₁⟩
          (t.val.map (N.ν (g_lift w))) v₁ =
        S.input.perturbation.value t.val.param ⟨(fun k => (t.val.pts k).1, q₂), hfp₂⟩
          (t.val.map (N.ν (g_lift w))) v₂ := by
      intro q₁ q₂ hq _ _ v₁ v₂ hv; subst hq; have : v₁ = v₂ := Subtype.ext hv; subst this; rfl
    exact hkey _ _ (hhl _ hw₀).1 _ _ _ _ hdν_eq
  rw [hpb]
  let fp : { p : (Fin (∑ i : ι, (α i).r) → S.P.T) × S.P.T //
      S.input.family.InFibreProduct 𝓘(ℝ, BaseModel g (n + S.stab.ℓ))
        𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) p.1 p.2 } :=
    ⟨(fun k => (t.val.pts k).1, ψ₀ (r₁ • w) t.val.base),
      ⟨(hψ₀_mem _ hw₀ _ htVb).1, fun k =>
        ⟨t.property.1 k, (t.val.pts k).2.trans (hψ₀_mem _ hw₀ _ htVb).2.symm⟩⟩⟩
  let vt : S.P.F.vertical 𝓘(ℝ, BaseModel g (n + S.stab.ℓ))
      𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) (ψ₀ (r₁ • w) t.val.base) :=
    ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + S.stab.ℓ))
      (fun w' => ψ₀ (r₁ • w') t.val.base) w (1 : ℂ), hvert w hw⟩
  exact congrArg (fun x : X => (2 : ℝ) • c.j (u w)
    (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, BallModel hm_dim) c.χ x
      (S.input.perturbation.value t.val.param fp x vt))) hψu.symm

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.LocalPDE

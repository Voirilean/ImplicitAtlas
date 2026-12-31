import ImplicitAtlas.Specs.Full.GW.SliceFwdStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Persist
import ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior.Charts

/-!
# Local Perturbed Cauchy–Riemann Data in Target and Fibre Coordinates

Packages the local pullback of a slice solution `t : S.Solutions` around a central divisor
intersection point into `BallModel m` via `GromovLocal.Interior.exists_chart`, proves the
perturbed CR equation `∂_y u_t - A(u_t) ∂_x u_t = F_t(w, u_t)` on `ball 0 1`, and proves
uniform `C⁰` convergence of `u_t` and uniform `C¹` convergence of `F_t` as `t → S.center`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.EL (BallModel)
open ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior (Chart exists_chart)
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Persist
  (holomorphicPatch exists_half_dim)
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
  (exists_product_chart_at_smooth)

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.LocalChart

set_option maxHeartbeats 800000

/-- A smooth (`ContMDiffOn ∞`) product chart at a smooth point of a curve family, together with
the holomorphic lifts to the normalizations of all nearby fibres. -/
theorem exists_smooth_fibre_chart {g m : ℕ} (F : CurveFamilyData g m) (hg : stableRange g m)
    (b : F.B) (x : F.T) (hx : F.F.proj x = b)
    (hs : x ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, TotalModel g m)) :
    ∃ (r : ℝ) (V : Set F.B) (W : Set F.T) (φ : F.T → ℂ) (ψ : ℂ → F.B → F.T),
      0 < r ∧ IsOpen V ∧ b ∈ V ∧ IsOpen W ∧ x ∈ W ∧
      ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, BaseModel g m)) 𝓘(ℝ, TotalModel g m) ∞
        (fun p : ℂ × F.B => ψ p.1 p.2) (ball (0 : ℂ) r ×ˢ V) ∧
      ContinuousOn φ W ∧ φ x = 0 ∧ ψ 0 b = x ∧
      (∀ y ∈ W, y ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, TotalModel g m) ∧
        F.F.proj y ∈ V ∧ φ y ∈ ball (0 : ℂ) r ∧ ψ (φ y) (F.F.proj y) = y) ∧
      (∀ w ∈ ball (0 : ℂ) r, ∀ s ∈ V, ψ w s ∈ W ∧ F.F.proj (ψ w s) = s ∧ φ (ψ w s) = w) ∧
      ∀ s ∈ V, ∃ h : ℂ → (F.geom.norm s).surface.carrier, ∀ w ∈ ball (0 : ℂ) r,
        ((F.geom.norm s).ν (h w)).val = ψ w s ∧ ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h w ∧
        mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) h w (1 : ℂ) ≠ 0 := by
  obtain ⟨r, V, W, φ, ψ, hr, hV, hbV, hW, hxW, hWV, hφ, hψ, h1, h2, h3, -, -⟩ :=
    exists_product_chart_at_smooth g m hg F b x hx hs
  have hψR : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, BaseModel g m)) 𝓘(ℝ, TotalModel g m) ∞
      (fun p : ℂ × F.B => ψ p.1 p.2) (ball (0 : ℂ) r ×ˢ V) := by
    intro p hp
    have hC := hψ.contMDiffAt ((isOpen_ball.prod hV).mem_nhds hp)
    have h2' := contMDiffAt_iff.mp hC
    refine (contMDiffAt_iff.mpr ⟨h2'.1, ?_⟩).contMDiffWithinAt
    have h3' := h2'.2
    simp only [extChartAt, PartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl, modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] at h3' ⊢
    exact (h3'.restrict_scalars ℝ).of_le le_top
  have hsec : ∀ w ∈ ball (0 : ℂ) r, ∀ t ∈ V,
      ContMDiffAt 𝓘(ℂ, BaseModel g m) 𝓘(ℂ, TotalModel g m) ω (fun t => ψ w t) t := by
    intro w hw t ht
    have h4 := hψ.contMDiffAt ((isOpen_ball.prod hV).mem_nhds (show (w, t) ∈ _ from ⟨hw, ht⟩))
    exact ContMDiffAt.comp (g := fun p : ℂ × F.B => ψ p.1 p.2) t h4
      (contMDiffAt_const.prod_mk contMDiffAt_id)
  have hfib : ∀ w ∈ ball (0 : ℂ) r, ∀ t ∈ V,
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g m) ω (fun w => ψ w t) w := by
    intro w hw t ht
    have h4 := hψ.contMDiffAt ((isOpen_ball.prod hV).mem_nhds (show (w, t) ∈ _ from ⟨hw, ht⟩))
    exact ContMDiffAt.comp (g := fun p : ℂ × F.B => ψ p.1 p.2) w h4
      (contMDiffAt_id.prod_mk contMDiffAt_const)
  have hsm : ∀ y ∈ W, y ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, TotalModel g m) := by
    intro y hy
    have hyV : F.F.proj y ∈ V := hWV hy
    refine Lift.mem_smoothLocus_of_section F (σ := fun t => ψ (φ y) t) (s := F.F.proj y)
      ((hsec _ (h2 y hy).1 _ hyV).mdifferentiableAt le_top) (h2 y hy).2 ?_
    filter_upwards [hV.mem_nhds hyV] with t ht
    exact (h1 _ (h2 y hy).1 t ht).2.1
  have h0 : ψ 0 b = x := by
    have h4 := (h2 x hxW).2
    rwa [h3, hx] at h4
  refine ⟨r, V, W, φ, ψ, hr, hV, hbV, hW, hxW, hψR, hφ.continuousOn, h3, h0,
    fun y hy => ⟨hsm y hy, hWV hy, (h2 y hy).1, (h2 y hy).2⟩, h1, fun s hsV => ?_⟩
  have hcU : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g m) ω (fun w => ψ w s) (ball (0 : ℂ) r) :=
    fun w hw => (hfib w hw s hsV).contMDiffWithinAt
  obtain ⟨h, hh, hcont⟩ := Lift.exists_continuous_lift F s (fun w => ψ w s) isOpen_ball
    hcU.continuousOn (fun w hw => (h1 w hw s hsV).2.1) (fun w hw => hsm _ (h1 w hw s hsV).1)
  have hol : ∀ w ∈ ball (0 : ℂ) r, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h w :=
    fun w hw => Lift.lift_holomorphic F s (fun w => ψ w s) isOpen_ball hcU h hh hcont hw
  exact ⟨h, fun w hw => ⟨hh w hw, hol w hw, Lift.lift_deriv_ne_zero F s (fun w => ψ w s)
    isOpen_ball φ hW hφ (fun w hw => (h1 w hw s hsV).1) (fun w hw => (h1 w hw s hsV).2.2)
    h hh hw (hol w hw)⟩⟩

/-- Uniform `C¹` continuity on a compact subset `K` of a smooth family `G : P × Q → E`. -/
theorem uniform_c1_of_contDiffOn {P Q E : Type}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : P × Q → E} {U : Set P} {V K : Set Q}
    (hU : IsOpen U) (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ V)) {p₀ : P} (hp₀ : p₀ ∈ U) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p in 𝓝 p₀, ∀ q ∈ K,
      ‖G (p, q) - G (p₀, q)‖ < δ ∧
      ‖fderiv ℝ (fun x => G (p, x)) q - fderiv ℝ (fun x => G (p₀, x)) q‖ < δ := by
  have hcontG : ContinuousOn G (U ×ˢ V) := hG.continuousOn
  have hcontD : ContinuousOn (fderiv ℝ G) (U ×ˢ V) :=
    hG.continuousOn_fderiv_of_isOpen (hU.prod hV) (by simp)
  have hfderiv_eq : ∀ p ∈ U, ∀ q ∈ V,
      fderiv ℝ (fun x => G (p, x)) q =
        (fderiv ℝ G (p, q)).comp (ContinuousLinearMap.inr ℝ P Q) := by
    intro p hp q hq
    have hd : DifferentiableAt ℝ G (p, q) :=
      (hG.contDiffAt ((hU.prod hV).mem_nhds ⟨hp, hq⟩)).differentiableAt (by simp)
    have hcomp := hd.hasFDerivAt.comp q ((hasFDerivAt_const p q).prod (hasFDerivAt_id q))
    simpa [ContinuousLinearMap.inr] using hcomp.fderiv
  have hcont_inr : Continuous (fun L : (P × Q) →L[ℝ] E => L.comp (ContinuousLinearMap.inr ℝ P Q)) :=
    (ContinuousLinearMap.compL ℝ Q (P × Q) E).flip (ContinuousLinearMap.inr ℝ P Q) |>.continuous
  have htube : ∀ q ∈ K, ∃ (Uq : Set P) (Vq : Set Q), IsOpen Uq ∧ IsOpen Vq ∧ p₀ ∈ Uq ∧ q ∈ Vq ∧
      Uq ⊆ U ∧ Vq ⊆ V ∧ ∀ p ∈ Uq, ∀ x ∈ Vq,
        ‖G (p, x) - G (p₀, x)‖ < δ ∧
        ‖(fderiv ℝ G (p, x)).comp (ContinuousLinearMap.inr ℝ P Q) -
          (fderiv ℝ G (p₀, x)).comp (ContinuousLinearMap.inr ℝ P Q)‖ < δ := by
    intro q hq
    have hG_at : ContinuousAt G (p₀, q) :=
      hcontG.continuousAt ((hU.prod hV).mem_nhds ⟨hp₀, hKV hq⟩)
    have hD_at : ContinuousAt (fun z : P × Q => (fderiv ℝ G z).comp (ContinuousLinearMap.inr ℝ P Q))
        (p₀, q) :=
      hcont_inr.continuousAt.comp (hcontD.continuousAt ((hU.prod hV).mem_nhds ⟨hp₀, hKV hq⟩))
    have h1 : ∀ᶠ z in 𝓝 (p₀, q), ‖G z - G (p₀, q)‖ < δ / 2 := by
      have := hG_at.tendsto (Metric.ball_mem_nhds (G (p₀, q)) (half_pos hδ))
      filter_upwards [this] with z hz
      simpa [dist_eq_norm] using hz
    have h2 : ∀ᶠ z in 𝓝 (p₀, q),
        ‖(fderiv ℝ G z).comp (ContinuousLinearMap.inr ℝ P Q) -
          (fderiv ℝ G (p₀, q)).comp (ContinuousLinearMap.inr ℝ P Q)‖ < δ / 2 := by
      have := hD_at.tendsto (Metric.ball_mem_nhds _ (half_pos hδ))
      filter_upwards [this] with z hz
      simpa [dist_eq_norm] using hz
    have hmem : {z : P × Q | z ∈ U ×ˢ V ∧ ‖G z - G (p₀, q)‖ < δ / 2 ∧
        ‖(fderiv ℝ G z).comp (ContinuousLinearMap.inr ℝ P Q) -
          (fderiv ℝ G (p₀, q)).comp (ContinuousLinearMap.inr ℝ P Q)‖ < δ / 2} ∈ 𝓝 (p₀, q) := by
      filter_upwards [(hU.prod hV).mem_nhds ⟨hp₀, hKV hq⟩, h1, h2] with z a b c
      exact ⟨a, b, c⟩
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
    obtain ⟨U1, hU1, V1, hV1, hsub⟩ := hmem
    obtain ⟨Uq, hUqsub, hUqo, hpUq⟩ := _root_.mem_nhds_iff.1 hU1
    obtain ⟨Vq, hVqsub, hVqo, hqVq⟩ := _root_.mem_nhds_iff.1 hV1
    refine ⟨Uq, Vq, hUqo, hVqo, hpUq, hqVq,
      fun p hp => (hsub (show (p, q) ∈ U1 ×ˢ V1 from ⟨hUqsub hp, hVqsub hqVq⟩)).1.1,
      fun x hx => (hsub (show (p₀, x) ∈ U1 ×ˢ V1 from ⟨hUqsub hpUq, hVqsub hx⟩)).1.2,
      fun p hp x hx => ?_⟩
    have hpx := hsub (show (p, x) ∈ U1 ×ˢ V1 from ⟨hUqsub hp, hVqsub hx⟩)
    have hp0x := hsub (show (p₀, x) ∈ U1 ×ˢ V1 from ⟨hUqsub hpUq, hVqsub hx⟩)
    constructor
    · calc ‖G (p, x) - G (p₀, x)‖
          = ‖(G (p, x) - G (p₀, q)) - (G (p₀, x) - G (p₀, q))‖ := by abel_nf
        _ ≤ ‖G (p, x) - G (p₀, q)‖ + ‖G (p₀, x) - G (p₀, q)‖ := norm_sub_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add hpx.2.1 hp0x.2.1
        _ = δ := add_halves δ
    · calc ‖(fderiv ℝ G (p, x)).comp (ContinuousLinearMap.inr ℝ P Q) -
              (fderiv ℝ G (p₀, x)).comp (ContinuousLinearMap.inr ℝ P Q)‖
          = ‖((fderiv ℝ G (p, x)).comp (ContinuousLinearMap.inr ℝ P Q) -
                (fderiv ℝ G (p₀, q)).comp (ContinuousLinearMap.inr ℝ P Q)) -
              ((fderiv ℝ G (p₀, x)).comp (ContinuousLinearMap.inr ℝ P Q) -
                (fderiv ℝ G (p₀, q)).comp (ContinuousLinearMap.inr ℝ P Q))‖ := by abel_nf
        _ ≤ ‖(fderiv ℝ G (p, x)).comp (ContinuousLinearMap.inr ℝ P Q) -
              (fderiv ℝ G (p₀, q)).comp (ContinuousLinearMap.inr ℝ P Q)‖ +
            ‖(fderiv ℝ G (p₀, x)).comp (ContinuousLinearMap.inr ℝ P Q) -
              (fderiv ℝ G (p₀, q)).comp (ContinuousLinearMap.inr ℝ P Q)‖ := norm_sub_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add hpx.2.2 hp0x.2.2
        _ = δ := add_halves δ
  classical
  choose Uq Vq hUqo hVqo hpUq hqVq hUqU hVqV hbound using htube
  let Vq' : Q → Set Q := fun q => if hq : q ∈ K then Vq q hq else ∅
  obtain ⟨t, htK, htf, hcov⟩ := hK.elim_finite_subcover_image (c := Vq')
    (fun q hq => by simp only [Vq', dif_pos hq]; exact hVqo q hq)
    (fun q hq => mem_biUnion hq (by simp only [Vq', dif_pos hq]; exact hqVq q hq))
  let Uall : Set P := U ∩ ⋂ (q : t), Uq q.1 (htK q.2)
  haveI : Finite t := htf.to_subtype
  have hUall_o : IsOpen Uall :=
    hU.inter (isOpen_iInter_of_finite fun q => hUqo q.1 (htK q.2))
  have hpUall : p₀ ∈ Uall := ⟨hp₀, mem_iInter.2 fun q => hpUq q.1 (htK q.2)⟩
  refine Filter.eventually_of_mem (hUall_o.mem_nhds hpUall) fun p hp x hx => ?_
  obtain ⟨q, hqt, hxq⟩ := mem_iUnion₂.1 (hcov hx)
  simp only [Vq', dif_pos (htK hqt)] at hxq
  have hpq : p ∈ Uq q (htK hqt) := (mem_iInter.1 hp.2) ⟨q, hqt⟩
  have hbd := hbound q (htK hqt) p hpq x hxq
  rw [hfderiv_eq p hp.1 x (hKV hx), hfderiv_eq p₀ hp₀ x (hKV hx)]
  exact hbd

/-- A finite linear combination of `ContDiffOn` families converges uniformly in `C¹` on a compact
subset when both the scalar coefficients and parameters converge. -/
lemma uniform_c1_finset_sum {ι' P Q E T : Type} [Fintype ι']
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace T]
    {G : ι' → P × Q → E} {U : Set P} {V K : Set Q}
    (hU : IsOpen U) (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    (hG : ∀ α, ContDiffOn ℝ ∞ (G α) (U ×ˢ V))
    {t₀ : T} {p : T → P} {a : T → ι' → ℝ}
    (hp_cont : ContinuousAt p t₀) (hp₀ : p t₀ ∈ U)
    (ha_cont : ∀ α, ContinuousAt (fun t => a t α) t₀)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in 𝓝 t₀, ∀ q ∈ K,
      ‖(∑ α, a t α • G α (p t, q)) - (∑ α, a t₀ α • G α (p t₀, q))‖ < δ ∧
      ‖fderiv ℝ (fun x => ∑ α, a t α • G α (p t, x)) q -
        fderiv ℝ (fun x => ∑ α, a t₀ α • G α (p t₀, x)) q‖ < δ := by
  classical
  let N : ℝ := (Fintype.card ι' : ℝ) + 1
  have hN : 0 < N := by positivity
  have hterm : ∀ α : ι', ∀ᶠ t in 𝓝 t₀, ∀ q ∈ K,
      ‖a t α • G α (p t, q) - a t₀ α • G α (p t₀, q)‖ < δ / N ∧
      ‖a t α • fderiv ℝ (fun x => G α (p t, x)) q -
        a t₀ α • fderiv ℝ (fun x => G α (p t₀, x)) q‖ < δ / N := by
    intro α
    have hcontG : ContinuousOn (fun q => G α (p t₀, q)) K :=
      (hG α).continuousOn.comp (continuousOn_const.prod continuousOn_id)
        (fun q hq => ⟨hp₀, hKV hq⟩)
    have hcontD : ContinuousOn (fun q => fderiv ℝ (fun x => G α (p t₀, x)) q) K := by
      have hD0 : ContinuousOn (fderiv ℝ (G α)) (U ×ˢ V) :=
        (hG α).continuousOn_fderiv_of_isOpen (hU.prod hV) (by simp)
      have hcomp := ((ContinuousLinearMap.compL ℝ Q (P × Q) E).flip
        (ContinuousLinearMap.inr ℝ P Q)).continuous.comp_continuousOn
        (hD0.comp (continuousOn_const.prod continuousOn_id) (fun q hq => ⟨hp₀, hKV hq⟩))
      refine hcomp.congr fun q hq => ?_
      have hd : DifferentiableAt ℝ (G α) (p t₀, q) :=
        ((hG α).contDiffAt ((hU.prod hV).mem_nhds ⟨hp₀, hKV hq⟩)).differentiableAt (by simp)
      have h1 := hd.hasFDerivAt.comp q ((hasFDerivAt_const (p t₀) q).prod (hasFDerivAt_id q))
      simpa [ContinuousLinearMap.inr] using h1.fderiv
    obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn hcontG
    obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn hcontD
    let M : ℝ := max (max M₁ M₂) 0 + 1
    have hM0 : 0 < M := by positivity
    let η₁ : ℝ := (δ / (2 * N)) / (|a t₀ α| + 1)
    let η₂ : ℝ := min 1 ((δ / (2 * N)) / M)
    have hη₁ : 0 < η₁ := by positivity
    have hη₂ : 0 < η₂ := lt_min one_pos (by positivity)
    have hG_unif := hp_cont.eventually
      (uniform_c1_of_contDiffOn hU hV hK hKV (hG α) hp₀ (δ := η₁ / 2) (half_pos hη₁))
    have ha_ev : ∀ᶠ t in 𝓝 t₀, |a t α - a t₀ α| < η₂ := by
      have := (ha_cont α).tendsto (Metric.ball_mem_nhds (a t₀ α) hη₂)
      filter_upwards [this] with t ht
      simpa [Real.dist_eq] using ht
    filter_upwards [hG_unif, ha_ev] with t htG hta q hq
    have hMq1 : ‖G α (p t₀, q)‖ ≤ M := (hM₁ q hq).trans (by
      dsimp only [M]; linarith [le_max_left M₁ M₂, le_max_left (max M₁ M₂) 0])
    have hMq2 : ‖fderiv ℝ (fun x => G α (p t₀, x)) q‖ ≤ M :=
      (hM₂ q hq).trans (by dsimp only [M]; linarith [le_max_right M₁ M₂, le_max_left (max M₁ M₂) 0])
    have ha_bd : |a t α| ≤ |a t₀ α| + 1 := by
      have h1 : |a t α| - |a t₀ α| ≤ |a t α - a t₀ α| := abs_sub_abs_le_abs_sub _ _
      linarith [hta.le, min_le_left 1 ((δ / (2 * N)) / M)]
    have h1 : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (x y : F),
        ‖x - y‖ < η₁ / 2 → ‖y‖ ≤ M → ‖a t α • x - a t₀ α • y‖ < δ / N := by
      intro F _ _ x y hxy hy
      have heq : a t α • x - a t₀ α • y = a t α • (x - y) + (a t α - a t₀ α) • y := by
        rw [smul_sub, sub_smul]; abel
      rw [heq]
      have hb1 : ‖a t α • (x - y)‖ < δ / (2 * N) := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |a t α| * ‖x - y‖
            ≤ (|a t₀ α| + 1) * ‖x - y‖ := mul_le_mul_of_nonneg_right ha_bd (norm_nonneg _)
          _ < (|a t₀ α| + 1) * (η₁ / 2) := mul_lt_mul_of_pos_left hxy (by positivity)
          _ ≤ (|a t₀ α| + 1) * η₁ := by nlinarith [abs_nonneg (a t₀ α), hη₁]
          _ = δ / (2 * N) := by
            dsimp only [η₁]; field_simp; ring
      have hb2 : ‖(a t α - a t₀ α) • y‖ < δ / (2 * N) := by
        rw [norm_smul, Real.norm_eq_abs]
        calc |a t α - a t₀ α| * ‖y‖
            ≤ |a t α - a t₀ α| * M := mul_le_mul_of_nonneg_left hy (abs_nonneg _)
          _ < η₂ * M := mul_lt_mul_of_pos_right hta hM0
          _ ≤ ((δ / (2 * N)) / M) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM0.le
          _ = δ / (2 * N) := by field_simp; ring
      calc ‖a t α • (x - y) + (a t α - a t₀ α) • y‖
          ≤ ‖a t α • (x - y)‖ + ‖(a t α - a t₀ α) • y‖ := norm_add_le _ _
        _ < δ / (2 * N) + δ / (2 * N) := add_lt_add hb1 hb2
        _ = δ / N := by field_simp; ring
    exact ⟨h1 _ _ (htG q hq).1 hMq1, h1 _ _ (htG q hq).2 hMq2⟩
  filter_upwards [eventually_all.2 hterm, hp_cont.eventually (hU.mem_nhds hp₀)] with t ht hpU q hq
  have hfd_sum : ∀ (p' : P) (hp' : p' ∈ U) (c : ι' → ℝ),
      fderiv ℝ (fun x => ∑ α, c α • G α (p', x)) q =
        ∑ α, c α • fderiv ℝ (fun x => G α (p', x)) q := by
    intro p' hp' c
    have hd : ∀ α, DifferentiableAt ℝ (fun x => c α • G α (p', x)) q := fun α =>
      (((hG α).contDiffAt ((hU.prod hV).mem_nhds ⟨hp', hKV hq⟩)).differentiableAt (by simp)
        |>.comp q ((differentiableAt_const p').prod differentiableAt_id)).const_smul (c α)
    have h1 : HasFDerivAt (fun x => ∑ α, c α • G α (p', x))
        (∑ α, fderiv ℝ (fun x => c α • G α (p', x)) q) q :=
      HasFDerivAt.sum fun α _ => (hd α).hasFDerivAt
    rw [h1.fderiv]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hd0 : DifferentiableAt ℝ (fun x => G α (p', x)) q :=
      ((hG α).contDiffAt ((hU.prod hV).mem_nhds ⟨hp', hKV hq⟩)).differentiableAt (by simp)
        |>.comp q ((differentiableAt_const p').prod differentiableAt_id)
    exact (hd0.hasFDerivAt.const_smul (c α)).fderiv
  rw [hfd_sum (p t) hpU (a t), hfd_sum (p t₀) hp₀ (a t₀)]
  have hsum_lt : ∀ {F : Type} [NormedAddCommGroup F] (f g : ι' → F),
      (∀ α, ‖f α - g α‖ < δ / N) → ‖(∑ α, f α) - (∑ α, g α)‖ < δ := by
    intro F _ f g hfg
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ α : ι', (f α - g α)‖
        ≤ ∑ α : ι', ‖f α - g α‖ := norm_sum_le _ _
      _ ≤ ∑ _α : ι', (δ / N) := Finset.sum_le_sum fun α _ => (hfg α).le
      _ = (Fintype.card ι' : ℝ) * (δ / N) := by simp
      _ < N * (δ / N) := mul_lt_mul_of_pos_right (by dsimp only [N]; linarith) (by positivity)
      _ = δ := by field_simp
  exact ⟨hsum_lt _ _ fun α => (ht α q hq).1, hsum_lt _ _ fun α => (ht α q hq).2⟩

/-- Algebraic rearrangement of `gwResidual = 0` into `∂_y u - A(u) ∂_x u = 2 • A(u) (lam)`. -/
lemma pde_of_cr_residual {E : Type} [AddCommGroup E] [Module ℝ E]
    (A : E →ₗ[ℝ] E) (hA : ∀ v, A (A v) = -v) (dx dy lam : E)
    (h : (1 / 2 : ℝ) • (dx + A dy) + lam = 0) :
    dy - A dx = (2 : ℝ) • A lam := by
  have h1 : dx + A dy = (-2 : ℝ) • lam := by
    have h2 : (1 / 2 : ℝ) • (dx + A dy) = -lam := eq_neg_of_add_eq_zero_left h
    have h3 := congrArg (fun v => (2 : ℝ) • v) h2
    dsimp only at h3
    rw [smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul, smul_neg,
      ← neg_smul] at h3
    exact h3
  have h4 := congrArg A h1
  rw [map_add, hA, map_smul] at h4
  have h5 : A dx - dy = (-2 : ℝ) • A lam := by
    rwa [← sub_eq_add_neg] at h4
  have h6 := congrArg Neg.neg h5
  simpa [neg_sub, neg_smul] using h6

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Inc.LocalChart

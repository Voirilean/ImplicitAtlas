import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit.Chart
import ImplicitAtlas.Impl.Full.GW.StableMaps.Basic

/-!
# Holomorphic families of discs on the normalizations of nearby fibres
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality
  (exists_analytic_chart)

/-- Complex differentiability of a map of manifolds implies real differentiability. -/
theorem mdifferentiableAt_real {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    {f : M → N} {x : M} (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F) f x) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x := by
  have h := hf.hasMFDerivAt
  refine (show HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x
      ((show E →L[ℂ] F from mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) f x).restrictScalars ℝ) from
    ⟨h.1, ?_⟩).mdifferentiableAt
  have h2 := h.2
  simp only [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h2 ⊢
  exact h2.restrictScalars ℝ

variable {g m : ℕ} (P : CurvePatch g m)

theorem pt_holomorphic (hP : CurvePatchHolomorphic P) (b : P.B) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g m) ω (pt P b) := by
  have h : pt P b = (fun z => ((P.geom.norm b).ν z).val) ∘ (P.norm b) :=
    funext (pt_eq_norm P b)
  rw [h]
  exact (hP b).comp (P.norm b).contMDiff

theorem continuous_pt (b : P.B) : Continuous (pt P b) := by
  have h : Continuous fun w => P.realise b ((P.obj b).val.curve.ν w) :=
    (P.realise b).continuous.comp (P.obj b).val.curve.isQuotientMap.continuous
  exact continuous_subtype_val.comp h

theorem exists_pt_eq (b : P.B) (y : P.T) (hy : P.F.proj y = b) : ∃ w, pt P b w = y := by
  obtain ⟨w, hw⟩ := (P.obj b).val.curve.ν_surjective ((P.realise b).symm ⟨y, hy⟩)
  refine ⟨w, ?_⟩
  unfold pt
  rw [hw, Homeomorph.apply_symm_apply]

/-- A smooth point of the total space has a single point of the normalization above it. -/
theorem pt_inj_of_smooth (b : P.B) {w w' : (P.obj b).val.curve.N}
    (hs : pt P b w ∈ P.F.smoothLocus 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, TotalModel g m))
    (h : pt P b w = pt P b w') : w = w' := by
  rw [pt_eq_norm] at hs
  rw [pt_eq_norm, pt_eq_norm] at h
  exact (P.norm b).injective ((P.geom.norm b).unique_lift _ _ hs (Subtype.ext h))

theorem smooth_of_not_branch (b : P.B) {p : (P.obj b).val.curve.N}
    (hp : p ∉ (P.obj b).val.curve.branchPoints) :
    pt P b p ∈ P.F.smoothLocus 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, TotalModel g m) := by
  by_contra hns
  obtain ⟨z, w, hne, hz⟩ := (P.geom.norm b).two_lifts (P.realise b ((P.obj b).val.curve.ν p)) hns
  have hp' : (P.geom.norm b).ν (P.norm b p) = P.realise b ((P.obj b).val.curve.ν p) :=
    (P.descent b p).symm
  have other : ∀ q, (P.geom.norm b).ν q = P.realise b ((P.obj b).val.curve.ν p) →
      q ≠ P.norm b p → False := by
    intro q hq hne'
    refine hp ⟨(P.norm b).symm q, fun h => hne' ?_, ?_⟩
    · rw [h, Diffeomorph.apply_symm_apply]
    · apply (P.realise b).injective
      rw [P.descent b ((P.norm b).symm q), Diffeomorph.apply_symm_apply, hq]
  rcases (hz _).1 hp' with h | h
  · exact other w ((hz w).2 (Or.inr rfl)) (by rw [h]; exact hne.symm)
  · exact other z ((hz z).2 (Or.inl rfl)) (by rw [h]; exact hne)

/-- A family of holomorphic discs on the normalizations of the fibres near `b0`. -/
structure DiscChart (b0 : P.B) where
  r : ℝ
  pos : 0 < r
  V : Set P.B
  isOpen_V : IsOpen V
  mem_V : b0 ∈ V
  W : Set P.T
  isOpen_W : IsOpen W
  φ : P.T → ℂ
  ψ : ℂ → P.B → P.T
  cont : ContinuousOn (fun q : ℂ × P.B => ψ q.1 q.2) (Metric.ball (0 : ℂ) r ×ˢ V)
  proj_mem : ∀ y ∈ W, P.F.proj y ∈ V
  lam : (b : P.B) → ℂ → (P.obj b).val.curve.N
  pt_lam : ∀ b ∈ V, ∀ z ∈ Metric.ball (0 : ℂ) r, pt P b (lam b z) = ψ z b
  mem_W : ∀ b ∈ V, ∀ z ∈ Metric.ball (0 : ℂ) r, ψ z b ∈ W
  φ_ψ : ∀ b ∈ V, ∀ z ∈ Metric.ball (0 : ℂ) r, φ (ψ z b) = z
  eq_lam : ∀ b ∈ V, ∀ w, pt P b w ∈ W →
    φ (pt P b w) ∈ Metric.ball (0 : ℂ) r ∧ lam b (φ (pt P b w)) = w
  hol_lam : ∀ b ∈ V, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (lam b) (Metric.ball (0 : ℂ) r)
  hol_inv : ∀ b ∈ V, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w => φ (pt P b w)) (pt P b ⁻¹' W)
  cont_φ : ContinuousOn φ W

theorem exists_discChart (hP : CurvePatchHolomorphic P) (b0 : P.B)
    (p : (P.obj b0).val.curve.N) (hp : p ∉ (P.obj b0).val.curve.branchPoints)
    (V0 : Set P.B) (hV0 : IsOpen V0) (hb0 : b0 ∈ V0) :
    ∃ D : DiscChart P b0, D.V ⊆ V0 ∧ D.lam b0 0 = p := by
  classical
  have hx := smooth_of_not_branch P b0 hp
  have hxV : P.F.proj (pt P b0 p) ∈ V0 := by rw [proj_pt]; exact hb0
  obtain ⟨r, V, W, φ, ψ, hr, hVo, hVV0, hbV, hWo, hxW, hWV, hφ, hψ, hbox, hinv, hφx⟩ :=
    exists_total_chart P (pt P b0 p) hx V0 hV0 hxV
  rw [proj_pt] at hbV
  have hψat : ∀ z ∈ Metric.ball (0 : ℂ) r, ∀ s ∈ V,
      ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g m)) 𝓘(ℂ, TotalModel g m) ω
        (fun q : ℂ × P.B => ψ q.1 q.2) (z, s) := by
    intro z hz s hs
    exact hψ.contMDiffAt ((Metric.isOpen_ball.prod hVo).mem_nhds ⟨hz, hs⟩)
  have hψz : ∀ z ∈ Metric.ball (0 : ℂ) r, ∀ s ∈ V,
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g m) ω (fun z => ψ z s) z := by
    intro z hz s hs
    exact ContMDiffAt.comp (I' := 𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g m)) (g := fun q : ℂ × P.B => ψ q.1 q.2)
      (f := fun z : ℂ => (z, s)) z (hψat z hz s hs) (contMDiffAt_id.prod_mk contMDiffAt_const)
  have hψs : ∀ z ∈ Metric.ball (0 : ℂ) r, ∀ s ∈ V,
      ContMDiffAt 𝓘(ℂ, BaseModel g m) 𝓘(ℂ, TotalModel g m) ω (fun s => ψ z s) s := by
    intro z hz s hs
    exact ContMDiffAt.comp (I' := 𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g m)) (g := fun q : ℂ × P.B => ψ q.1 q.2)
      (f := fun s : P.B => (z, s)) s (hψat z hz s hs) (contMDiffAt_const.prod_mk contMDiffAt_id)
  -- every point of the box is a smooth point of the family
  have hsmooth : ∀ y ∈ W, y ∈ P.F.smoothLocus 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, TotalModel g m) := by
    intro y hy
    obtain ⟨hz, hyz⟩ := hinv y hy
    have hs : P.F.proj y ∈ V := hWV hy
    set z := φ y
    set s := P.F.proj y
    have hd1 : MDifferentiableAt 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, TotalModel g m) (fun s => ψ z s) s :=
      mdifferentiableAt_real ((hψs z hz s hs).mdifferentiableAt le_top)
    have hd2 : MDifferentiableAt 𝓘(ℝ, TotalModel g m) 𝓘(ℝ, BaseModel g m) P.F.proj (ψ z s) :=
      mdifferentiableAt_real ((P.hol (ψ z s)).mdifferentiableAt le_top)
    have hcomp := hd2.hasMFDerivAt.comp s hd1.hasMFDerivAt
    have hid : (P.F.proj ∘ fun s => ψ z s) =ᶠ[𝓝 s] id := by
      filter_upwards [hVo.mem_nhds hs] with t ht
      exact (hbox z hz t ht).2.1
    have h2 := (hcomp.congr_of_eventuallyEq hid.symm).mfderiv
    rw [mfderiv_id] at h2
    change Function.Surjective (mfderiv 𝓘(ℝ, TotalModel g m) 𝓘(ℝ, BaseModel g m) P.F.proj y)
    rw [show y = ψ z s from hyz.symm]
    intro v
    exact ⟨_, (DFunLike.congr_fun h2 v).symm⟩
  have hinj : ∀ b, ∀ w w', pt P b w ∈ W → pt P b w = pt P b w' → w = w' :=
    fun b w w' h1 h2 => pt_inj_of_smooth P b (hsmooth _ h1) h2
  have hne : ∀ b : P.B, Nonempty (P.obj b).val.curve.N := by
    intro b
    letI := (P.obj b).val.curve.connected
    obtain ⟨c⟩ := (inferInstance : Nonempty (P.obj b).val.curve.C)
    exact ⟨((P.obj b).val.curve.ν_surjective c).choose⟩
  let lam : (b : P.B) → ℂ → (P.obj b).val.curve.N := fun b z =>
    @Classical.epsilon _ (hne b) (fun w => pt P b w = ψ z b)
  have hlam : ∀ b ∈ V, ∀ z ∈ Metric.ball (0 : ℂ) r, pt P b (lam b z) = ψ z b := by
    intro b hb z hz
    exact Classical.epsilon_spec (p := fun w => pt P b w = ψ z b)
      (exists_pt_eq P b _ (hbox z hz b hb).2.1)
  have heq : ∀ b ∈ V, ∀ w, pt P b w ∈ W →
      φ (pt P b w) ∈ Metric.ball (0 : ℂ) r ∧ lam b (φ (pt P b w)) = w := by
    intro b hb w hw
    obtain ⟨h1, h2⟩ := hinv _ hw
    rw [proj_pt] at h2
    refine ⟨h1, ?_⟩
    have h3 := (hlam b hb _ h1).trans h2
    exact (hinj b w _ hw h3.symm).symm
  have hhol_inv : ∀ b, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w => φ (pt P b w)) (pt P b ⁻¹' W) :=
    fun b => hφ.comp (pt_holomorphic P hP b).contMDiffOn Subset.rfl
  have hhol : ∀ b ∈ V, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (lam b) (Metric.ball (0 : ℂ) r) := by
    intro b hb z1 hz1
    refine ContMDiffAt.contMDiffWithinAt ?_
    let ν' : (P.geom.norm b).surface.carrier → P.T := fun s => ((P.geom.norm b).ν s).val
    let s1 := P.norm b (lam b z1)
    have hν's1 : ν' s1 = ψ z1 b := by
      show ((P.geom.norm b).ν (P.norm b (lam b z1))).val = _
      rw [← pt_eq_norm]
      exact hlam b hb z1 hz1
    have hν'c : Continuous ν' := (hP b).continuous
    have hOo : IsOpen (ν' ⁻¹' W) := hWo.preimage hν'c
    have hs1O : s1 ∈ ν' ⁻¹' W := by
      show ν' s1 ∈ W
      rw [hν's1]
      exact (hbox z1 hz1 b hb).1
    let θ : (P.geom.norm b).surface.carrier → ℂ := fun s => φ (ν' s)
    have hθ : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω θ (ν' ⁻¹' W) :=
      hφ.comp (hP b).contMDiffOn Subset.rfl
    have hθ1 : θ s1 = z1 := by
      show φ (ν' s1) = z1
      rw [hν's1]
      exact (hbox z1 hz1 b hb).2.2
    let c := chartAt ℂ s1
    let c0 := c s1
    have hs1c : s1 ∈ c.source := mem_chart_source ℂ s1
    have hc0 : c.symm c0 = s1 := c.left_inv hs1c
    let G : ℂ → ℂ := fun w => θ (c.symm w)
    have hθat : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω θ s1 := hθ.contMDiffAt (hOo.mem_nhds hs1O)
    have hG : ContDiffAt ℂ ω G c0 := by
      have h := (contMDiffAt_iff.mp hθat).2
      simp only [extChartAt, PartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
        PartialEquiv.trans_refl, modelWithCornersSelf_coe, range_id, chartAt_self_eq] at h
      exact h.contDiffAt univ_mem
    have hGc0 : G c0 = z1 := by
      show θ (c.symm c0) = z1
      rw [hc0, hθ1]
    have hd : deriv G c0 ≠ 0 := by
      intro h0
      have hGd : HasDerivAt G 0 c0 := h0 ▸ (hG.differentiableAt le_top).hasDerivAt
      have hGR : HasFDerivAt G (0 : ℂ →L[ℝ] ℂ) c0 := by
        have h := (hGd.hasFDerivAt).restrictScalars ℝ
        have e : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (0 : ℂ)).restrictScalars ℝ = 0 := by
          refine ContinuousLinearMap.ext fun v => ?_
          simp
        rwa [e] at h
      have hθR : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) θ s1 (0 : ℂ →L[ℝ] ℂ) := by
        refine ⟨hθat.continuousAt, ?_⟩
        simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
          modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
          range_id, chartAt_self_eq, hasFDerivWithinAt_univ]
        exact hGR
      have hψR : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g m) (fun z => ψ z b) (θ s1) := by
        rw [hθ1]
        exact mdifferentiableAt_real ((hψz z1 hz1 b hb).mdifferentiableAt le_top)
      have hcomp := hψR.hasMFDerivAt.comp s1 hθR
      have hev : ((fun z => ψ z b) ∘ θ) =ᶠ[𝓝 s1] ν' := by
        filter_upwards [hOo.mem_nhds hs1O] with s hs
        have h := (hinv _ hs).2
        have hps : P.F.proj (ν' s) = b := ((P.geom.norm b).ν s).2
        rw [hps] at h
        exact h
      have h2 := (hcomp.congr_of_eventuallyEq hev.symm).mfderiv
      have himm := (P.geom.norm b).immersion s1
      change Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g m) ν' s1) at himm
      rw [h2] at himm
      have : (1 : ℂ) = 0 := himm (by
        show (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g m) (fun z => ψ z b) (θ s1)) ((0 : ℂ →L[ℝ] ℂ) 1)
          = (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g m) (fun z => ψ z b) (θ s1)) ((0 : ℂ →L[ℝ] ℂ) 0)
        rfl)
      exact one_ne_zero this
    have hGdd : HasDerivAt G (deriv G c0) c0 := (hG.differentiableAt le_top).hasDerivAt
    obtain ⟨Φ, hcΦ, hΦ, -, hΦsymm⟩ := exists_analytic_chart G c0 hG _
      (hGdd.hasFDerivAt_equiv hd)
    have hΦc0 : Φ c0 = z1 := by rw [hΦ, hGc0]
    have hz1t : z1 ∈ Φ.target := hΦc0 ▸ Φ.map_source hcΦ
    have hΦz1 : Φ.symm z1 = c0 := by rw [← hΦc0, Φ.left_inv hcΦ]
    have hc0t : c0 ∈ c.target := c.map_source hs1c
    have hev1 : ∀ᶠ z in 𝓝 z1, Φ.symm z ∈ c.target := by
      have h := Φ.continuousAt_symm hz1t
      exact h.preimage_mem_nhds (c.open_target.mem_nhds (by rw [hΦz1]; exact hc0t))
    have hμc : ContinuousAt (fun z => c.symm (Φ.symm z)) z1 :=
      ContinuousAt.comp (by rw [hΦz1]; exact c.continuousAt_symm hc0t) (Φ.continuousAt_symm hz1t)
    have hev2 : ∀ᶠ z in 𝓝 z1, c.symm (Φ.symm z) ∈ ν' ⁻¹' W := by
      refine hμc.preimage_mem_nhds (hOo.mem_nhds ?_)
      rw [hΦz1, hc0]
      exact hs1O
    have hev : lam b =ᶠ[𝓝 z1] fun z => (P.norm b).symm (c.symm (Φ.symm z)) := by
      filter_upwards [hev2, Φ.open_target.mem_nhds hz1t, Metric.isOpen_ball.mem_nhds hz1]
        with z hzO hzt hzb
      have hθμ : θ (c.symm (Φ.symm z)) = z := by
        show G (Φ.symm z) = z
        rw [← hΦ]
        exact Φ.right_inv hzt
      have hν'μ : ν' (c.symm (Φ.symm z)) = ψ z b := by
        have h := (hinv _ hzO).2
        have hps : P.F.proj (ν' (c.symm (Φ.symm z))) = b := ((P.geom.norm b).ν _).2
        rw [hps] at h
        rw [← h]
        exact congrArg (fun t => ψ t b) hθμ
      have hpt : pt P b ((P.norm b).symm (c.symm (Φ.symm z))) = ψ z b := by
        rw [pt_eq_norm, Diffeomorph.apply_symm_apply]
        exact hν'μ
      refine hinj b _ _ ?_ ((hlam b hb z hzb).trans hpt.symm)
      rw [hlam b hb z hzb]
      exact (hbox z hzb b hb).1
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Φ.symm z1 := (hΦsymm _ hz1t).contMDiffAt
    have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω c.symm (Φ.symm z1) := by
      rw [hΦz1]
      exact contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds hc0t)
    exact (P.norm b).symm.contMDiff.contMDiffAt.comp z1 (h2.comp z1 h1)
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr
  refine ⟨⟨r, hr, V, hVo, hbV, W, hWo, φ, ψ, hψ.continuousOn, fun y hy => hWV hy, lam, hlam,
    fun b hb z hz => (hbox z hz b hb).1, fun b hb z hz => (hbox z hz b hb).2.2, heq, hhol,
    fun b _ => hhol_inv b, hφ.continuousOn⟩, hVV0, ?_⟩
  show lam b0 0 = p
  have h := (heq b0 hbV p hxW).2
  rw [hφx] at h
  exact h

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.Limit

end

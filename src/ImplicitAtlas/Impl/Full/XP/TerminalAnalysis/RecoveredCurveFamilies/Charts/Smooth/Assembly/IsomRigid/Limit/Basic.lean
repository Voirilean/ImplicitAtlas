import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness.Cover
import ImplicitAtlas.Impl.Full.DM.Deformation.SchifferFamily.Openness.Neck.Montel

/-!
# Near-identity isomorphisms produce a holomorphic lift along the central fibre

Deligne–Mumford 1969, Theorem (1.11), the unramified part.  Suppose that arbitrarily close to
`b` there are two fibres with an isomorphism which is close to the identity but is not the
identity.  In the product charts around the central fibre the isomorphisms are holomorphic maps
`h_k` of discs.  Dividing `h_k - id` and the difference of the base points by their size `t_k`
and passing to a limit (Montel) gives a base vector `v` and holomorphic functions `g_i` which
glue to a holomorphic lift `ξ` of `v` along the central fibre, tangent to the marks, with
`(v, ξ) ≠ 0`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomRigid.Limit.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness
open ImplicitAtlas.Full.DM.Impl.Deformation.SchifferNeck (neckAnnulus montel_annuli)

/-! ## Montel on a disc, for finitely many sequences -/

theorem montel_disc (u : ℕ → ℂ → ℂ) (hu : ∀ k, DifferentiableOn ℂ (u k) (ball 0 2))
    (hb : ∀ k, ∀ x ∈ ball (0 : ℂ) 2, ‖u k x‖ ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ A : ℂ → ℂ, DifferentiableOn ℂ A (ball 0 2) ∧
      TendstoUniformlyOn (fun k => u (φ k)) A atTop (closedBall 0 (7/4)) := by
  have hann : neckAnnulus 2 0 ⊆ ball (0 : ℂ) 2 := fun x hx => mem_ball_zero_iff.2 hx.2
  obtain ⟨φ, hφ, A, hA, hlim⟩ := montel_annuli 2 1 (by norm_num) (fun _ => 0)
    tendsto_const_nhds u (fun k => (hu k).mono hann) (fun k x hx => hb k x (hann hx))
  refine ⟨φ, hφ, A, hA, ?_⟩
  have h74 : (7/4 : ℝ) ≠ 0 := by norm_num
  have hs : sphere (0 : ℂ) (7/4) ⊆ ball 0 2 \ {0} := by
    intro x hx
    have hx' : ‖x‖ = 7/4 := mem_sphere_zero_iff_norm.1 hx
    refine ⟨mem_ball_zero_iff.2 (by rw [hx']; norm_num), ?_⟩
    rw [mem_singleton_iff]
    intro h
    rw [h, norm_zero] at hx'
    exact h74 hx'.symm
  have hsu : TendstoUniformlyOn (fun k => u (φ k)) A atTop (sphere (0 : ℂ) (7/4)) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_sphere _ _)).1
      (hlim.mono hs)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hsu) (ε / 2) (half_pos hε)] with k hk x hx
  have hsub : closedBall (0 : ℂ) (7/4) ⊆ ball 0 2 := closedBall_subset_ball (by norm_num)
  have hd : DiffContOnCl ℂ (fun z => A z - u (φ k) z) (ball (0 : ℂ) (7/4)) :=
    (hA.sub (hu (φ k))).diffContOnCl_ball hsub
  have hfr : ∀ z ∈ frontier (ball (0 : ℂ) (7/4)), ‖A z - u (φ k) z‖ ≤ ε / 2 := by
    intro z hz
    rw [frontier_ball (0 : ℂ) h74] at hz
    rw [← dist_eq_norm]
    exact (hk z hz).le
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd hfr
    (z := x) (by rw [closure_ball (0 : ℂ) h74]; exact hx)
  rw [dist_eq_norm]
  exact h.trans_lt (half_lt_self hε)

theorem montel_finite {ι : Type*} [Finite ι] (u : ℕ → ι → ℂ → ℂ)
    (hu : ∀ k i, DifferentiableOn ℂ (u k i) (ball 0 2))
    (hb : ∀ k i, ∀ x ∈ ball (0 : ℂ) 2, ‖u k i x‖ ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ A : ι → ℂ → ℂ, ∀ i, DifferentiableOn ℂ (A i) (ball 0 2) ∧
      TendstoUniformlyOn (fun k => u (φ k) i) (A i) atTop (closedBall 0 (7/4)) := by
  classical
  haveI := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ A : ι → ℂ → ℂ, ∀ i ∈ s,
      DifferentiableOn ℂ (A i) (ball 0 2) ∧
        TendstoUniformlyOn (fun k => u (φ k) i) (A i) atTop (closedBall 0 (7/4)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, fun _ _ => 0, by simp⟩
    | @insert j s hj ih =>
      obtain ⟨φ, hφ, A, hA⟩ := ih
      obtain ⟨ψ, hψ, B, hB, hlim⟩ := montel_disc (fun k => u (φ k) j) (fun k => hu _ _)
        (fun k => hb _ _)
      refine ⟨φ ∘ ψ, hφ.comp hψ, Function.update A j B, fun i hi => ?_⟩
      rcases eq_or_ne i j with rfl | hij
      · rw [Function.update_same]
        exact ⟨hB, hlim⟩
      · rw [Function.update_noteq hij]
        have h := hA i ((Finset.mem_insert.1 hi).resolve_left hij)
        exact ⟨h.1, fun U hU => hψ.tendsto_atTop.eventually (h.2 U hU)⟩
  obtain ⟨φ, hφ, A, hA⟩ := key Finset.univ
  exact ⟨φ, hφ, A, fun i => hA i (Finset.mem_univ i)⟩

/-! ## Difference quotients of a strictly differentiable map -/

theorem tendsto_quotient {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {L : E →L[ℂ] F} {x0 : E}
    (hf : HasStrictFDerivAt f L x0) {x y : ℕ → E} {t : ℕ → ℝ} {X : E} (ht : ∀ᶠ k in atTop, 0 < t k)
    (hx : Tendsto x atTop (𝓝 x0)) (hy : Tendsto y atTop (𝓝 x0))
    (hX : Tendsto (fun k => (t k)⁻¹ • (y k - x k)) atTop (𝓝 X)) :
    Tendsto (fun k => (t k)⁻¹ • (f (y k) - f (x k))) atTop (𝓝 (L X)) := by
  have hO : (fun k => y k - x k) =O[atTop] t := by
    refine Asymptotics.IsBigO.of_bound (‖X‖ + 1) ?_
    filter_upwards [hX.norm.eventually_le_const (lt_add_one ‖X‖), ht] with k hk htk
    rw [norm_smul, norm_inv, Real.norm_of_nonneg htk.le, inv_mul_le_iff₀ htk] at hk
    rw [Real.norm_of_nonneg htk.le, mul_comm]
    exact hk
  have ho : (fun k => f (y k) - f (x k) - L (y k - x k)) =o[atTop] t :=
    (hf.isLittleO.comp_tendsto (hy.prod_mk_nhds hx)).trans_isBigO hO
  have h0 : Tendsto (fun k => (t k)⁻¹ • (f (y k) - f (x k) - L (y k - x k))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ho.norm_left.tendsto_div_nhds_zero
    filter_upwards [ht] with k htk
    rw [norm_smul, norm_inv, Real.norm_of_nonneg htk.le, inv_mul_eq_div]
  have h1 := h0.add ((L.continuous.tendsto X).comp hX)
  rw [zero_add] at h1
  refine h1.congr fun k => ?_
  simp only [Function.comp_apply, L.map_smul_of_tower, ← smul_add, sub_add_cancel]

/-! ## Holomorphy of the isomorphisms in the fibre coordinate -/

variable {g n : ℕ}

/-- In a product chart, an isomorphism of smooth fibres depends holomorphically on the fibre
coordinate. -/
theorem differentiableAt_transfer (F : CurveFamilyData g n)
    (hnodes : ∀ x : F.B, (F.obj x).val.curve.nodes = ∅) (a c : F.B)
    (e : MarkedCurve.Iso (F.obj a).val (F.obj c).val)
    (Φ : PartialHomeomorph F.T (BaseModel g n × ℂ))
    (hΦ : ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) ω Φ Φ.source)
    (hΦs : ContMDiffOn 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) ω Φ.symm Φ.target)
    (f : F.T → F.T) (hf : ∀ x, f (F.realise a x).val = (F.realise c (e.hom x)).val)
    (s : BaseModel g n) (hfst : ∀ x ∈ Φ.source, F.F.proj x = a → (Φ x).1 = s)
    (w0 : ℂ) (htgt : (s, w0) ∈ Φ.target) (hproj : F.F.proj (Φ.symm (s, w0)) = a)
    (hfs : f (Φ.symm (s, w0)) ∈ Φ.source) :
    DifferentiableAt ℂ (fun w => (Φ (f (Φ.symm (s, w)))).2) w0 := by
  haveI := F.geom.total_hausdorff
  set Na : (F.geom.norm a).surface.carrier → F.T := fun z => ((F.geom.norm a).ν z).val with hNa
  set Nc : (F.geom.norm c).surface.carrier → F.T := fun z => ((F.geom.norm c).ν z).val with hNc
  have hNaω : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω Na := F.holNorm a
  have hNcω : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω Nc := F.holNorm c
  set p0 : F.T := Φ.symm (s, w0) with hp0
  have hp0s : p0 ∈ Φ.source := Φ.map_target htgt
  obtain ⟨z0, hz0⟩ := (F.geom.norm a).onto ⟨p0, hproj⟩
  have hNz0 : Na z0 = p0 := congrArg Subtype.val hz0
  have hNprojz : ∀ z, F.F.proj (Na z) = a := fun z => ((F.geom.norm a).ν z).2
  set χ := chartAt ℂ z0 with hχ
  set ψ := chartAt (TotalModel g n) p0 with hψ
  set ζ0 : ℂ := χ z0 with hζ0
  have hχz : χ.symm ζ0 = z0 := χ.left_inv (mem_chart_source _ z0)
  -- the normalization in coordinates
  set κ : ℂ → TotalModel g n := fun ζ => ψ (Na (χ.symm ζ)) with hκ
  have hκω : ContDiffAt ℂ ω κ ζ0 := by
    have h := (contMDiffAt_iff.mp (hNaω z0)).2
    simp only [extChartAt, PartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
      PartialEquiv.trans_refl, modelWithCornersSelf_coe, range_id, hNz0] at h
    exact h.contDiffAt univ_mem
  have hκR : Function.Injective (fderiv ℝ κ ζ0) := by
    have h := (F.geom.norm a).immersion z0
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) Na z0 :=
      ((F.geom.norm a).smooth z0).mdifferentiableAt (by simp)
    change Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) Na z0) at h
    rw [hd.mfderiv] at h
    simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
      range_id, fderivWithin_univ, hNz0] at h
    exact h
  have hκd : DifferentiableAt ℂ κ ζ0 := hκω.differentiableAt le_top
  have hκC : Function.Injective (fderiv ℂ κ ζ0) := by
    rw [hκd.fderiv_restrictScalars ℝ] at hκR
    exact hκR
  -- the chart `Φ` in coordinates
  have hψp : p0 ∈ ψ.source := mem_chart_source _ p0
  have hκ0 : κ ζ0 = ψ p0 := by simp only [hκ, hχz, hNz0]
  set T : TotalModel g n → BaseModel g n × ℂ := fun y => Φ (ψ.symm y) with hT
  set R : BaseModel g n × ℂ → TotalModel g n := fun q => ψ (Φ.symm q) with hR
  have hψψ : ψ.symm (ψ p0) = p0 := ψ.left_inv hψp
  have hTω : ContDiffAt ℂ ω T (ψ p0) := by
    have h1 : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω ψ.symm (ψ p0) :=
      contMDiffOn_chart_symm.contMDiffAt (ψ.open_target.mem_nhds (ψ.map_source hψp))
    have h2 : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) ω Φ
        (ψ.symm (ψ p0)) := by
      rw [hψψ]
      exact hΦ.contMDiffAt (Φ.open_source.mem_nhds hp0s)
    exact contMDiffAt_iff_contDiffAt.mp (h2.comp (ψ p0) h1)
  have hTT : T (ψ p0) = (s, w0) := by
    simp only [hT, hψψ]
    exact Φ.right_inv htgt
  have hRω : ContDiffAt ℂ ω R (s, w0) := by
    have h1 : ContMDiffAt 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) ω Φ.symm (s, w0) :=
      hΦs.contMDiffAt (Φ.open_target.mem_nhds htgt)
    have h2 : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω ψ (Φ.symm (s, w0)) :=
      contMDiffOn_chart.contMDiffAt (ψ.open_source.mem_nhds hψp)
    exact contMDiffAt_iff_contDiffAt.mp (h2.comp (s, w0) h1)
  have hRT : (R ∘ T) =ᶠ[𝓝 (ψ p0)] id := by
    have h1 : ∀ᶠ y in 𝓝 (ψ p0), y ∈ ψ.target := ψ.open_target.mem_nhds (ψ.map_source hψp)
    have h2 : ∀ᶠ y in 𝓝 (ψ p0), ψ.symm y ∈ Φ.source := by
      refine (ψ.continuousAt_symm (ψ.map_source hψp)).preimage_mem_nhds
        (Φ.open_source.mem_nhds ?_)
      rwa [hψψ]
    filter_upwards [h1, h2] with y hy1 hy2
    show ψ (Φ.symm (Φ (ψ.symm y))) = y
    rw [Φ.left_inv hy2, ψ.right_inv hy1]
  have hTd : DifferentiableAt ℂ T (ψ p0) := hTω.differentiableAt le_top
  have hTinj : Function.Injective (fderiv ℂ T (ψ p0)) := by
    have hRd : DifferentiableAt ℂ R (T (ψ p0)) := by
      rw [hTT]
      exact hRω.differentiableAt le_top
    have h := fderiv_comp (ψ p0) hRd hTd
    rw [hRT.fderiv_eq, fderiv_id] at h
    intro u1 u2 hu
    have h1 := congrArg (fun L : TotalModel g n →L[ℂ] TotalModel g n => L u1) h
    have h2 := congrArg (fun L : TotalModel g n →L[ℂ] TotalModel g n => L u2) h
    simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] at h1 h2
    rw [h1, h2, hu]
  -- the composite is `(s, g ζ)`
  set K : ℂ → BaseModel g n × ℂ := fun ζ => Φ (Na (χ.symm ζ)) with hK
  set G : ℂ → ℂ := fun ζ => (K ζ).2 with hG
  have hnear : ∀ᶠ ζ in 𝓝 ζ0, Na (χ.symm ζ) ∈ Φ.source ∧ Na (χ.symm ζ) ∈ ψ.source := by
    have hc : ContinuousAt (fun ζ => Na (χ.symm ζ)) ζ0 :=
      hNaω.continuous.continuousAt.comp (χ.continuousAt_symm (χ.map_source (mem_chart_source _ z0)))
    have h0 : Na (χ.symm ζ0) = p0 := by rw [hχz, hNz0]
    refine Filter.Eventually.and (hc.preimage_mem_nhds (Φ.open_source.mem_nhds ?_))
      (hc.preimage_mem_nhds (ψ.open_source.mem_nhds ?_))
    · rw [h0]; exact hp0s
    · rw [h0]; exact hψp
  have hKT : K =ᶠ[𝓝 ζ0] T ∘ κ := by
    filter_upwards [hnear] with ζ hζ
    show Φ (Na (χ.symm ζ)) = Φ (ψ.symm (ψ (Na (χ.symm ζ))))
    rw [ψ.left_inv hζ.2]
  have hKs : K =ᶠ[𝓝 ζ0] fun ζ => (s, G ζ) := by
    filter_upwards [hnear] with ζ hζ
    exact Prod.ext (hfst _ hζ.1 (hNprojz _)) rfl
  have hKω : ContDiffAt ℂ ω K ζ0 := by
    refine ContDiffAt.congr_of_eventuallyEq ?_ hKT
    refine ContDiffAt.comp ζ0 ?_ hκω
    rw [hκ0]
    exact hTω
  have hGω : ContDiffAt ℂ ω G ζ0 := hKω.snd
  have hGd : DifferentiableAt ℂ G ζ0 := hGω.differentiableAt le_top
  have hKinj : Function.Injective (fderiv ℂ K ζ0) := by
    have hTd' : DifferentiableAt ℂ T (κ ζ0) := by rw [hκ0]; exact hTd
    rw [hKT.fderiv_eq, fderiv_comp ζ0 hTd' hκd, hκ0]
    exact hTinj.comp hκC
  have hG' : deriv G ζ0 ≠ 0 := by
    intro h0
    have hfG : HasFDerivAt G (0 : ℂ →L[ℂ] ℂ) ζ0 := by
      have h := hGd.hasDerivAt.hasFDerivAt
      rw [h0] at h
      have hz : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (0 : ℂ)) = 0 := by
        ext
        simp
      rwa [hz] at h
    have hfK : HasFDerivAt K (0 : ℂ →L[ℂ] BaseModel g n × ℂ) ζ0 := by
      have h := (hasFDerivAt_const s ζ0 : HasFDerivAt (fun _ : ℂ => s)
        (0 : ℂ →L[ℂ] BaseModel g n) ζ0).prod hfG
      have hz : ContinuousLinearMap.prod (0 : ℂ →L[ℂ] BaseModel g n) (0 : ℂ →L[ℂ] ℂ) = 0 := by
        ext <;> rfl
      rw [hz] at h
      exact h.congr_of_eventuallyEq hKs
    rw [hfK.fderiv] at hKinj
    exact one_ne_zero (hKinj (show (0 : ℂ →L[ℂ] BaseModel g n × ℂ) 1 =
      (0 : ℂ →L[ℂ] BaseModel g n × ℂ) 0 from rfl))
  -- local inverse
  have hstrict : HasStrictDerivAt G (deriv G ζ0) ζ0 := hGω.hasStrictDerivAt le_top
  have hfe := hstrict.hasStrictFDerivAt_equiv hG'
  have hGζ0 : G ζ0 = w0 := by
    show (Φ (Na (χ.symm ζ0))).2 = w0
    rw [hχz, hNz0, Φ.right_inv htgt]
  set zinv := hfe.localInverse G _ ζ0 with hzinv
  have hz1 : zinv w0 = ζ0 := by rw [← hGζ0]; exact hfe.localInverse_apply_image
  have hz2 : DifferentiableAt ℂ zinv w0 := by
    rw [← hGζ0]
    exact hfe.to_localInverse.hasFDerivAt.differentiableAt
  have hz3 : ∀ᶠ w in 𝓝 w0, G (zinv w) = w := by
    rw [← hGζ0]; exact hfe.eventually_right_inverse
  have hz4 : Tendsto zinv (𝓝 w0) (𝓝 ζ0) := by
    have := hz2.continuousAt.tendsto
    rwa [hz1] at this
  -- the isomorphism on the normalizations
  set σ : (F.geom.norm a).surface.carrier → (F.geom.norm c).surface.carrier :=
    fun z => F.norm c (e.lift ((F.norm a).symm z)) with hσ
  have hσω : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω σ :=
    (F.norm c).contMDiff.comp (e.lift.contMDiff.comp (F.norm a).symm.contMDiff)
  have hfN : ∀ z, f (Na z) = Nc (σ z) := by
    intro z
    have h1 : Na z = (F.realise a ((F.obj a).val.curve.ν ((F.norm a).symm z))).val := by
      rw [F.descent a, Diffeomorph.apply_symm_apply]
    rw [h1, hf, e.hom_ν, F.descent c]
  set H : ℂ → ℂ := fun ζ => (Φ (Nc (σ (χ.symm ζ)))).2 with hH
  have hHd : DifferentiableAt ℂ H ζ0 := by
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω χ.symm ζ0 :=
      contMDiffOn_chart_symm.contMDiffAt
        (χ.open_target.mem_nhds (χ.map_source (mem_chart_source _ z0)))
    have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun ζ => Nc (σ (χ.symm ζ))) ζ0 :=
      ((hNcω.comp hσω) (χ.symm ζ0)).comp ζ0 h1
    have h3 : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) ω Φ
        (Nc (σ (χ.symm ζ0))) := by
      rw [hχz, ← hfN, hNz0]
      exact hΦ.contMDiffAt (Φ.open_source.mem_nhds hfs)
    have h4 := contMDiffAt_iff_contDiffAt.mp (h3.comp ζ0 h2)
    exact (h4.differentiableAt le_top).snd
  have hev : (fun w => (Φ (f (Φ.symm (s, w)))).2) =ᶠ[𝓝 w0] H ∘ zinv := by
    filter_upwards [hz3, hz4.eventually hnear] with w hw hw'
    have h1 : Φ (Na (χ.symm (zinv w))) = (s, w) :=
      Prod.ext (hfst _ hw'.1 (hNprojz _)) hw
    have h2 : Na (χ.symm (zinv w)) = Φ.symm (s, w) := by
      rw [← h1, Φ.left_inv hw'.1]
    show (Φ (f (Φ.symm (s, w)))).2 = (Φ (Nc (σ (χ.symm (zinv w))))).2
    rw [← h2, hfN]
  have hHz : DifferentiableAt ℂ H (zinv w0) := by rw [hz1]; exact hHd
  exact (hHz.comp w0 hz2).congr_of_eventuallyEq hev

/-! ## The limit -/

set_option maxHeartbeats 1600000 in
/-- Near-identity, non-identity isomorphisms arbitrarily close to `b` give a nonzero
holomorphic lift along the central fibre. -/
theorem isom_rigid_limit :
  ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    (∀ x : F.B, (F.obj x).val.curve.nodes = ∅) →
    (∀ V : Set F.B, IsOpen V → b ∈ V → ∀ W : Set (F.T × F.T), IsOpen W →
      (∀ x : (F.obj b).val.curve.C, ((F.realise b x).val, (F.realise b x).val) ∈ W) →
      ∃ a ∈ V, ∃ c ∈ V, ∃ e : MarkedCurve.Iso (F.obj a).val (F.obj c).val,
        (∀ x, ((F.realise a x).val, (F.realise c (e.hom x)).val) ∈ W) ∧
        ¬(a = c ∧ ∀ x, (F.realise c (e.hom x)).val = (F.realise a x).val)) →
    ∃ (v : BaseModel g n) (ξ : (F.geom.norm b).surface.carrier → TotalModel g n),
      ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, TotalModel g n)).tangent ω
        (fun z => (⟨((F.geom.norm b).ν z).val, ξ z⟩ :
          TangentBundle 𝓘(ℂ, TotalModel g n) F.T)) ∧
      (∀ z z', (F.geom.norm b).ν z = (F.geom.norm b).ν z' → ξ z = ξ z') ∧
      (∀ z, (show BaseModel g n from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj
        ((F.geom.norm b).ν z).val (ξ z)) = v) ∧
      (∀ i z, ((F.geom.norm b).ν z).val = F.F.mark i b →
        ξ z = (show TotalModel g n from
          mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (F.F.mark i) b v)) ∧
      (v ≠ 0 ∨ ∃ z, ξ z ≠ 0) := by
  intro g n hg F b hnodes hbad
  classical
  haveI := F.geom.total_hausdorff
  obtain ⟨D⟩ := exists_product_cover g n hg F hnodes b
  set cb := chartAt (BaseModel g n) b with hcb
  set s0 : BaseModel g n := cb b with hs0
  have hbs : b ∈ cb.source := mem_chart_source _ b
  have himg : IsOpen (cb '' D.U) := cb.isOpen_image_of_subset_source D.isOpen D.subset_source
  obtain ⟨ρ, hρ, hρs⟩ : ∃ ρ > 0, closedBall s0 ρ ⊆ cb '' D.U :=
    nhds_basis_closedBall.mem_iff.1 (himg.mem_nhds ⟨b, D.mem, rfl⟩)
  have htgt : ∀ i, ∀ s ∈ closedBall s0 ρ, ∀ w ∈ ball (0 : ℂ) 3, (s, w) ∈ (D.chart i).target := by
    intro i s hs w hw
    obtain ⟨a, ha, rfl⟩ := hρs hs
    exact D.mem_target i a ha w hw
  have hbase : ∀ i, ∀ x ∈ (D.chart i).source, ∀ a ∈ cb.source,
      (D.chart i x).1 = cb a → F.F.proj x = a := by
    intro i x hx a ha h
    have h' := D.base i x hx
    exact cb.injOn h'.1 ha (h'.2.symm.trans h)
  have h52 : closedBall (0 : ℂ) (5/2) ⊆ ball 0 3 := closedBall_subset_ball (by norm_num)
  set K : D.ι → Set F.T := fun i =>
    (D.chart i).symm '' (closedBall s0 ρ ×ˢ closedBall (0 : ℂ) (5/2)) with hK
  have hKc : ∀ i, IsCompact (K i) := fun i =>
    ((isCompact_closedBall s0 ρ).prod (isCompact_closedBall (0 : ℂ) (5/2))).image_of_continuousOn
      ((D.chart i).continuousOn_symm.mono fun q hq => htgt i q.1 hq.1 q.2 (h52 hq.2))
  set W : ℝ → Set (F.T × F.T) := fun ε => ⋂ i, ((K i)ᶜ ×ˢ univ) ∪
    (((D.chart i).source ×ˢ (D.chart i).source) ∩
      (fun q : F.T × F.T => ‖D.chart i q.2 - D.chart i q.1‖) ⁻¹' Iio ε) with hW
  have hWo : ∀ ε, IsOpen (W ε) := by
    intro ε
    refine isOpen_iInter_of_finite fun i => ((hKc i).isClosed.isOpen_compl.prod isOpen_univ).union ?_
    have hc : ContinuousOn (fun q : F.T × F.T => ‖D.chart i q.2 - D.chart i q.1‖)
        ((D.chart i).source ×ˢ (D.chart i).source) :=
      (((D.chart i).continuousOn.comp continuous_snd.continuousOn fun q hq => hq.2).sub
        ((D.chart i).continuousOn.comp continuous_fst.continuousOn fun q hq => hq.1)).norm
    exact hc.isOpen_inter_preimage ((D.chart i).open_source.prod (D.chart i).open_source)
      isOpen_Iio
  have hWd : ∀ ε, 0 < ε → ∀ x : (F.obj b).val.curve.C,
      ((F.realise b x).val, (F.realise b x).val) ∈ W ε := by
    intro ε hε x
    refine mem_iInter.2 fun i => ?_
    by_cases h : (F.realise b x).val ∈ K i
    · right
      obtain ⟨q, hq, hqe⟩ := h
      have hs : (F.realise b x).val ∈ (D.chart i).source := by
        rw [← hqe]
        exact (D.chart i).map_target (htgt i q.1 hq.1 q.2 (h52 hq.2))
      refine ⟨⟨hs, hs⟩, ?_⟩
      show ‖_ - _‖ < ε
      rw [sub_self, norm_zero]
      exact hε
    · exact Or.inl ⟨h, mem_univ _⟩
  set δ : ℕ → ℝ := fun k => ρ / (k + 1) with hδ
  have hδ0 : ∀ k, 0 < δ k := fun k => div_pos hρ (by positivity)
  have hδρ : ∀ k, δ k ≤ ρ := fun k =>
    div_le_self hρ.le (by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith)
  have hδt : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h := h1.const_mul ρ
    rw [mul_zero] at h
    exact h.congr fun k => by simp only [hδ, mul_one_div]
  set V : ℕ → Set F.B := fun k => D.U ∩ (cb.source ∩ cb ⁻¹' ball s0 (δ k)) with hV
  have H : ∀ k : ℕ, ∃ a ∈ V k, ∃ c ∈ V k, ∃ e : MarkedCurve.Iso (F.obj a).val (F.obj c).val,
      (∀ x, ((F.realise a x).val, (F.realise c (e.hom x)).val) ∈ W (δ k)) ∧
      ¬(a = c ∧ ∀ x, (F.realise c (e.hom x)).val = (F.realise a x).val) := fun k =>
    hbad (V k) (D.isOpen.inter (cb.isOpen_inter_preimage isOpen_ball))
      ⟨D.mem, hbs, mem_ball_self (hδ0 k)⟩ (W (δ k)) (hWo _) (hWd _ (hδ0 k))
  choose a ha c hc e he hne using H
  set s : ℕ → BaseModel g n := fun k => cb (a k) with hs
  set s' : ℕ → BaseModel g n := fun k => cb (c k) with hs'
  have hsn : ∀ k, ‖s k - s0‖ < δ k := fun k => by
    rw [← dist_eq_norm]; exact (ha k).2.2
  have hs'n : ∀ k, ‖s' k - s0‖ < δ k := fun k => by
    rw [← dist_eq_norm]; exact (hc k).2.2
  have hsρ : ∀ k, s k ∈ closedBall s0 ρ := fun k => by
    rw [mem_closedBall, dist_eq_norm]; exact (hsn k).le.trans (hδρ k)
  have hsymm : ∀ k, cb.symm (s k) = a k := fun k => cb.left_inv (ha k).2.1
  set f : ℕ → F.T → F.T := fun k p =>
    if h : p ∈ F.F.fibre (a k) then
      (F.realise (c k) ((e k).hom ((F.realise (a k)).symm ⟨p, h⟩))).val else p with hf
  have hfr : ∀ k x, f k (F.realise (a k) x).val = (F.realise (c k) ((e k).hom x)).val := by
    intro k x
    have h : (F.realise (a k) x).val ∈ F.F.fibre (a k) := (F.realise (a k) x).2
    simp only [hf, dif_pos h, Subtype.coe_eta, Homeomorph.symm_apply_apply]
  have hfib : ∀ k p, F.F.proj p = a k → ∃ x, (F.realise (a k) x).val = p := by
    intro k p hp
    exact ⟨(F.realise (a k)).symm ⟨p, hp⟩, by rw [Homeomorph.apply_symm_apply]⟩
  have hfproj : ∀ k p, F.F.proj p = a k → F.F.proj (f k p) = c k := by
    intro k p hp
    obtain ⟨x, rfl⟩ := hfib k p hp
    rw [hfr]
    exact (F.realise (c k) _).2
  have hfmark : ∀ k m, f k (F.F.mark m (a k)) = F.F.mark m (c k) := by
    intro k m
    rw [← F.mark (a k) m, hfr, (e k).hom_mark, F.mark]
  have hnear : ∀ k i p, p ∈ K i → F.F.proj p = a k →
      f k p ∈ (D.chart i).source ∧ ‖D.chart i (f k p) - D.chart i p‖ < δ k := by
    intro k i p hpK hp
    obtain ⟨x, hx⟩ := hfib k p hp
    have h := mem_iInter.1 (he k x) i
    rw [hx, ← hfr, hx] at h
    rcases h with h | h
    · exact absurd hpK h.1
    · exact ⟨h.1.2, h.2⟩
  set h : ℕ → D.ι → ℂ → ℂ := fun k i w => (D.chart i (f k ((D.chart i).symm (s k, w)))).2 with hh
  have hP : ∀ k i, ∀ w ∈ closedBall (0 : ℂ) (5/2),
      (D.chart i).symm (s k, w) ∈ (D.chart i).source ∧
      D.chart i ((D.chart i).symm (s k, w)) = (s k, w) ∧
      F.F.proj ((D.chart i).symm (s k, w)) = a k ∧ (D.chart i).symm (s k, w) ∈ K i := by
    intro k i w hw
    have ht := htgt i (s k) (hsρ k) w (h52 hw)
    have h1 := (D.chart i).map_target ht
    have h2 := (D.chart i).right_inv ht
    exact ⟨h1, h2, hbase i _ h1 (a k) (ha k).2.1 (by rw [h2]), ⟨(s k, w), ⟨hsρ k, hw⟩, rfl⟩⟩
  have hQ : ∀ k i, ∀ w ∈ closedBall (0 : ℂ) (5/2),
      f k ((D.chart i).symm (s k, w)) ∈ (D.chart i).source ∧
      D.chart i (f k ((D.chart i).symm (s k, w))) = (s' k, h k i w) ∧
      ‖h k i w - w‖ < δ k ∧ ‖s' k - s k‖ < δ k := by
    intro k i w hw
    obtain ⟨h1, h2, h3, h4⟩ := hP k i w hw
    obtain ⟨h5, h6⟩ := hnear k i _ h4 h3
    have h7 : (D.chart i (f k ((D.chart i).symm (s k, w)))).1 = s' k := by
      rw [(D.base i _ h5).2, hfproj k _ h3]
    have h8 : D.chart i (f k ((D.chart i).symm (s k, w))) = (s' k, h k i w) := Prod.ext h7 rfl
    rw [h8, h2, Prod.mk_sub_mk] at h6
    exact ⟨h5, h8, (norm_snd_le (s' k - s k, h k i w - w)).trans_lt h6,
      (norm_fst_le (s' k - s k, h k i w - w)).trans_lt h6⟩
  have hdiff : ∀ k i, DifferentiableOn ℂ (h k i) (ball 0 (5/2)) := by
    intro k i w hw
    have hw' : w ∈ closedBall (0 : ℂ) (5/2) := ball_subset_closedBall hw
    obtain ⟨h1, h2, h3, h4⟩ := hP k i w hw'
    refine (differentiableAt_transfer F hnodes (a k) (c k) (e k) (D.chart i) (D.holo i)
      (D.holo_symm i) (f k) (hfr k) (s k) ?_ w (htgt i (s k) (hsρ k) w (h52 hw')) h3
      (hQ k i w hw').1).differentiableWithinAt
    intro x hx hpx
    rw [(D.base i x hx).2, hpx]
  -- the size of the isomorphism
  have h2 : closedBall (0 : ℂ) 2 ⊆ closedBall 0 (5/2) := closedBall_subset_closedBall (by norm_num)
  set S : ℕ → Set ℝ := fun k =>
    (fun x : D.ι × ℂ => ‖h k x.1 x.2 - x.2‖) '' (univ ×ˢ closedBall (0 : ℂ) 2) with hS
  set M : ℕ → ℝ := fun k => sSup (S k) with hM
  have hSb : ∀ k, ∀ y ∈ S k, y ≤ δ k := by
    rintro k y ⟨x, hx, rfl⟩
    exact (hQ k x.1 x.2 (h2 hx.2)).2.2.1.le
  have hMle : ∀ k i, ∀ w ∈ closedBall (0 : ℂ) 2, ‖h k i w - w‖ ≤ M k := fun k i w hw =>
    le_csSup ⟨δ k, hSb k⟩ ⟨(i, w), ⟨mem_univ _, hw⟩, rfl⟩
  have hMδ : ∀ k, M k ≤ δ k := fun k => Real.sSup_le (hSb k) (hδ0 k).le
  have hM0 : ∀ k, 0 ≤ M k := fun k => Real.sSup_nonneg fun y hy => by
    obtain ⟨x, _, rfl⟩ := hy
    exact norm_nonneg _
  set t : ℕ → ℝ := fun k => ‖s' k - s k‖ + M k with ht
  have htpos : ∀ k, 0 < t k := by
    intro k
    refine lt_of_le_of_ne (add_nonneg (norm_nonneg _) (hM0 k)) fun h0 => ?_
    have h00 : ‖s' k - s k‖ + M k = 0 := h0.symm
    have hn0 : ‖s' k - s k‖ = 0 := by linarith [hM0 k, norm_nonneg (s' k - s k)]
    have hm0 : M k = 0 := by linarith [hM0 k, norm_nonneg (s' k - s k)]
    have hss : s' k = s k := sub_eq_zero.1 (norm_eq_zero.1 hn0)
    have hca : a k = c k := cb.injOn (ha k).2.1 (hc k).2.1 hss.symm
    refine hne k ⟨hca, fun x => ?_⟩
    rw [← hfr]
    set p : F.T := (F.realise (a k) x).val with hp
    have hpa : F.F.proj p = a k := (F.realise (a k) x).2
    obtain ⟨i, hi, hw⟩ := D.cover p (by rw [hpa]; exact (ha k).1)
    set w : ℂ := (D.chart i p).2 with hwdef
    have hw2 : w ∈ closedBall (0 : ℂ) 2 := by
      rw [mem_closedBall_zero_iff]; linarith
    have hΦp : D.chart i p = (s k, w) := Prod.ext (by rw [(D.base i p hi).2, hpa]) rfl
    have hPp : (D.chart i).symm (s k, w) = p := by rw [← hΦp, (D.chart i).left_inv hi]
    have hhw : h k i w = w := by
      have := hMle k i w hw2
      rw [hm0] at this
      exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
    obtain ⟨h5, h6, _, _⟩ := hQ k i w (h2 hw2)
    rw [hPp] at h5 h6
    exact (D.chart i).injOn h5 hi (by rw [h6, hhw, hss, hΦp])
  have htδ : ∀ k, t k ≤ 3 * δ k := fun k => by
    have h1 : ‖s' k - s k‖ ≤ ‖s' k - s0‖ + ‖s k - s0‖ := by
      have := norm_sub_le (s' k - s0) (s k - s0)
      rwa [sub_sub_sub_cancel_right] at this
    have h3 : t k = ‖s' k - s k‖ + M k := rfl
    rw [h3]
    linarith [(hsn k).le, (hs'n k).le, hMδ k]
  have htt : Tendsto t atTop (𝓝 0) := by
    have h := hδt.const_mul 3
    rw [mul_zero] at h
    exact squeeze_zero (fun k => (htpos k).le) htδ h
  have hst : Tendsto s atTop (𝓝 s0) :=
    tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun k => norm_nonneg _) (fun k => (hsn k).le) hδt)
  -- extraction of the limit
  set u : ℕ → BaseModel g n := fun k => (t k)⁻¹ • (s' k - s k) with hu
  have hule : ∀ k, u k ∈ closedBall (0 : BaseModel g n) 1 := fun k => by
    rw [mem_closedBall_zero_iff]
    show ‖(t k)⁻¹ • (s' k - s k)‖ ≤ 1
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (htpos k).le, inv_mul_le_iff₀ (htpos k), mul_one]
    exact le_add_of_nonneg_right (hM0 k)
  obtain ⟨v, -, φ1, hφ1, hv1⟩ := (isCompact_closedBall (0 : BaseModel g n) 1).tendsto_subseq hule
  set q : ℕ → D.ι → ℂ → ℂ := fun k i w => (t k)⁻¹ • (h k i w - w) with hq
  have hqd : ∀ k i, DifferentiableOn ℂ (q k i) (ball 0 2) := fun k i =>
    (((hdiff k i).mono (ball_subset_ball (by norm_num))).sub differentiableOn_id).const_smul
      ((t k)⁻¹)
  have hqb : ∀ k i, ∀ w ∈ ball (0 : ℂ) 2, ‖q k i w‖ ≤ 1 := by
    intro k i w hw
    show ‖(t k)⁻¹ • (h k i w - w)‖ ≤ 1
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (htpos k).le, inv_mul_le_iff₀ (htpos k), mul_one]
    exact (hMle k i w (ball_subset_closedBall hw)).trans (le_add_of_nonneg_left (norm_nonneg _))
  obtain ⟨φ2, hφ2, A, hA⟩ := montel_finite (fun k => q (φ1 k)) (fun k i => hqd _ _)
    (fun k i => hqb _ _)
  set φ : ℕ → ℕ := fun k => φ1 (φ2 k) with hφdef
  have hφ : StrictMono φ := hφ1.comp hφ2
  have hv : Tendsto (fun k => u (φ k)) atTop (𝓝 v) := hv1.comp hφ2.tendsto_atTop
  have hlimA : ∀ (ψ : ℕ → ℕ), Tendsto ψ atTop atTop → ∀ i (p : ℕ → F.T) (p0 : F.T),
      (∀ n, F.F.proj (p n) = a (φ (ψ n))) → Tendsto p atTop (𝓝 p0) → p0 ∈ (D.chart i).source →
      ‖(D.chart i p0).2‖ < 7/4 →
      (∀ᶠ n in atTop, p n ∈ (D.chart i).source ∧ p n ∈ K i) ∧
      Tendsto (fun n => (t (φ (ψ n)))⁻¹ •
        (D.chart i (f (φ (ψ n)) (p n)) - D.chart i (p n))) atTop
        (𝓝 (v, A i (D.chart i p0).2)) := by
    intro ψ hψ i p p0 hpa hp hp0 hw0
    have hΦ : Tendsto (fun n => D.chart i (p n)) atTop (𝓝 (D.chart i p0)) :=
      ((D.chart i).continuousAt hp0).tendsto.comp hp
    have hws : Tendsto (fun n => (D.chart i (p n)).2) atTop (𝓝 (D.chart i p0).2) := hΦ.snd_nhds
    have hev : ∀ᶠ n in atTop, p n ∈ (D.chart i).source ∧ ‖(D.chart i (p n)).2‖ < 7/4 :=
      (hp.eventually ((D.chart i).open_source.mem_nhds hp0)).and
        (hws.norm.eventually_lt_const hw0)
    have hid : ∀ n, p n ∈ (D.chart i).source → ‖(D.chart i (p n)).2‖ < 7/4 →
        (D.chart i (p n)).2 ∈ closedBall (0 : ℂ) (5/2) ∧
        (D.chart i).symm (s (φ (ψ n)), (D.chart i (p n)).2) = p n := by
      intro n hn hw
      refine ⟨by rw [mem_closedBall_zero_iff]; linarith, ?_⟩
      have h1 : D.chart i (p n) = (s (φ (ψ n)), (D.chart i (p n)).2) :=
        Prod.ext (by rw [(D.base i (p n) hn).2, hpa]) rfl
      rw [← h1, (D.chart i).left_inv hn]
    refine ⟨hev.mono fun n hn => ⟨hn.1, ?_⟩, ?_⟩
    · obtain ⟨h1, h3⟩ := hid n hn.1 hn.2
      exact ⟨(s (φ (ψ n)), (D.chart i (p n)).2), ⟨hsρ _, h1⟩, h3⟩
    have hqlim : Tendsto (fun n => q (φ (ψ n)) i (D.chart i (p n)).2) atTop
        (𝓝 (A i (D.chart i p0).2)) := by
      have hu0 : TendstoUniformlyOn (fun k => q (φ k) i) (A i) atTop (closedBall 0 (7/4)) :=
        (hA i).2
      have hu' : TendstoUniformlyOn (fun n => q (φ (ψ n)) i) (A i) atTop (closedBall 0 (7/4)) :=
        fun U hU => hψ.eventually (hu0 U hU)
      refine hu'.tendsto_comp ((hA i).1.continuousOn.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (by linarith)))).continuousWithinAt
        (tendsto_nhdsWithin_iff.2 ⟨hws, hev.mono fun n hn => ?_⟩)
      exact mem_closedBall_zero_iff.2 hn.2.le
    refine ((hv.comp hψ).prod_mk_nhds hqlim).congr' ?_
    filter_upwards [hev] with n hn
    obtain ⟨h1, h3⟩ := hid n hn.1 hn.2
    obtain ⟨-, h5, -, -⟩ := hQ (φ (ψ n)) i _ h1
    rw [h3] at h5
    have h6 : D.chart i (p n) = (s (φ (ψ n)), (D.chart i (p n)).2) :=
      Prod.ext (by rw [(D.base i (p n) hn.1).2, hpa]) rfl
    have h7 : D.chart i (f (φ (ψ n)) (p n)) - D.chart i (p n) =
        (s' (φ (ψ n)) - s (φ (ψ n)),
          h (φ (ψ n)) i (D.chart i (p n)).2 - (D.chart i (p n)).2) := by
      rw [h5]
      exact congrArg (fun y => (s' (φ (ψ n)), h (φ (ψ n)) i (D.chart i (p n)).2) - y) h6
    rw [h7]
    rfl
  have htrans : ∀ i j (p : F.T), p ∈ (D.chart i).source → p ∈ (D.chart j).source →
      ContDiffAt ℂ ω (fun y => D.chart j ((D.chart i).symm y)) (D.chart i p) := by
    intro i j p hi hj
    have h1 : ContMDiffAt 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) ω (D.chart i).symm
        (D.chart i p) :=
      (D.holo_symm i).contMDiffAt ((D.chart i).open_target.mem_nhds ((D.chart i).map_source hi))
    have h3 : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) ω (D.chart j)
        ((D.chart i).symm (D.chart i p)) := by
      rw [(D.chart i).left_inv hi]
      exact (D.holo j).contMDiffAt ((D.chart j).open_source.mem_nhds hj)
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp _ h1)
  have hlimB : ∀ (ψ : ℕ → ℕ), Tendsto ψ atTop atTop → ∀ i j (p : ℕ → F.T) (p0 : F.T)
      (X : BaseModel g n × ℂ), (∀ n, F.F.proj (p n) = a (φ (ψ n))) → Tendsto p atTop (𝓝 p0) →
      p0 ∈ (D.chart i).source → p0 ∈ (D.chart j).source → ‖(D.chart i p0).2‖ < 7/4 →
      Tendsto (fun n => (t (φ (ψ n)))⁻¹ •
        (D.chart i (f (φ (ψ n)) (p n)) - D.chart i (p n))) atTop (𝓝 X) →
      Tendsto (fun n => (t (φ (ψ n)))⁻¹ •
        (D.chart j (f (φ (ψ n)) (p n)) - D.chart j (p n))) atTop
        (𝓝 (fderiv ℂ (fun y => D.chart j ((D.chart i).symm y)) (D.chart i p0) X)) := by
    intro ψ hψ i j p p0 X hpa hp hi hj hw hX
    have hKn := (hlimA ψ hψ i p p0 hpa hp hi hw).1
    have hx : Tendsto (fun n => D.chart i (p n)) atTop (𝓝 (D.chart i p0)) :=
      ((D.chart i).continuousAt hi).tendsto.comp hp
    have htn : Tendsto (fun n => t (φ (ψ n))) atTop (𝓝 0) :=
      htt.comp (hφ.tendsto_atTop.comp hψ)
    have hy : Tendsto (fun n => D.chart i (f (φ (ψ n)) (p n))) atTop (𝓝 (D.chart i p0)) := by
      have h1 := hx.add (htn.smul hX)
      rw [zero_smul, add_zero] at h1
      refine h1.congr fun n => ?_
      rw [smul_inv_smul₀ (htpos _).ne', add_sub_cancel]
    have hfs : ∀ᶠ n in atTop, f (φ (ψ n)) (p n) ∈ (D.chart i).source :=
      hKn.mono fun n hn => (hnear _ i _ hn.2 (hpa n)).1
    have hfp : Tendsto (fun n => f (φ (ψ n)) (p n)) atTop (𝓝 p0) := by
      have h1 := ((D.chart i).continuousAt_symm ((D.chart i).map_source hi)).tendsto.comp hy
      rw [(D.chart i).left_inv hi] at h1
      exact h1.congr' (hfs.mono fun n hn => (D.chart i).left_inv hn)
    have hfsj : ∀ᶠ n in atTop, f (φ (ψ n)) (p n) ∈ (D.chart j).source :=
      hfp.eventually ((D.chart j).open_source.mem_nhds hj)
    have hpj : ∀ᶠ n in atTop, p n ∈ (D.chart j).source :=
      hp.eventually ((D.chart j).open_source.mem_nhds hj)
    refine (tendsto_quotient ((htrans i j p0 hi hj).hasStrictFDerivAt le_top)
      (Eventually.of_forall fun n => htpos _) hx hy hX).congr' ?_
    filter_upwards [hKn, hfs] with n hn hn'
    show (t (φ (ψ n)))⁻¹ • (D.chart j ((D.chart i).symm (D.chart i (f (φ (ψ n)) (p n)))) -
      D.chart j ((D.chart i).symm (D.chart i (p n)))) = _
    rw [(D.chart i).left_inv hn', (D.chart i).left_inv hn.1]
  have hseq : ∀ i (p0 : F.T), F.F.proj p0 = b → p0 ∈ (D.chart i).source →
      ‖(D.chart i p0).2‖ < 7/4 →
      ∃ p : ℕ → F.T, (∀ n, F.F.proj (p n) = a (φ n)) ∧ Tendsto p atTop (𝓝 p0) := by
    intro i p0 hb0 hp0 hw0
    have hΦ0 : D.chart i p0 = (s0, (D.chart i p0).2) :=
      Prod.ext (by rw [(D.base i p0 hp0).2, hb0]) rfl
    have hw5 : (D.chart i p0).2 ∈ closedBall (0 : ℂ) (5/2) := by
      rw [mem_closedBall_zero_iff]; linarith
    refine ⟨fun n => (D.chart i).symm (s (φ n), (D.chart i p0).2),
      fun n => (hP _ i _ hw5).2.2.1, ?_⟩
    have h1 := ((D.chart i).continuousAt_symm ((D.chart i).map_source hp0)).tendsto
    rw [(D.chart i).left_inv hp0] at h1
    have h3 : Tendsto (fun n => (s (φ n), (D.chart i p0).2)) atTop (𝓝 (D.chart i p0)) := by
      have h4 := (hst.comp hφ.tendsto_atTop).prod_mk_nhds
        (tendsto_const_nhds (x := (D.chart i p0).2) (f := atTop (α := ℕ)))
      rw [← hΦ0] at h4
      exact h4
    exact h1.comp h3
  set V' : D.ι → F.T → BaseModel g n × ℂ := fun i p => (v, A i (D.chart i p).2) with hV'
  have hover : ∀ i j (p0 : F.T), F.F.proj p0 = b → p0 ∈ (D.chart i).source →
      ‖(D.chart i p0).2‖ < 7/4 → p0 ∈ (D.chart j).source → ‖(D.chart j p0).2‖ < 7/4 →
      V' j p0 = fderiv ℂ (fun y => D.chart j ((D.chart i).symm y)) (D.chart i p0) (V' i p0) := by
    intro i j p0 hb0 hi hwi hj hwj
    obtain ⟨p, hpa, hp⟩ := hseq i p0 hb0 hi hwi
    have h1 := (hlimA id tendsto_id i p p0 hpa hp hi hwi).2
    have h3 := hlimB id tendsto_id i j p p0 _ hpa hp hi hj hwi h1
    have h4 := (hlimA id tendsto_id j p p0 hpa hp hj hwj).2
    exact tendsto_nhds_unique h4 h3
  set dS : D.ι → F.T → BaseModel g n × ℂ → TotalModel g n := fun i p X =>
    mfderiv 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) (D.chart i).symm (D.chart i p) X
    with hdSdef
  have hdS : ∀ i (p : F.T), p ∈ (D.chart i).source →
      HasMFDerivAt 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) (D.chart i).symm (D.chart i p)
        (mfderiv 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) (D.chart i).symm
          (D.chart i p)) := fun i p hp =>
    (((D.holo_symm i).contMDiffAt ((D.chart i).open_target.mem_nhds
      ((D.chart i).map_source hp))).mdifferentiableAt le_top).hasMFDerivAt
  have hind : ∀ i j (p : F.T), F.F.proj p = b → p ∈ (D.chart i).source →
      ‖(D.chart i p).2‖ < 7/4 → p ∈ (D.chart j).source → ‖(D.chart j p).2‖ < 7/4 →
      dS j p (V' j p) = dS i p (V' i p) := by
    intro i j p hb0 hi hwi hj hwj
    rw [hover i j p hb0 hi hwi hj hwj]
    set τ : BaseModel g n × ℂ → BaseModel g n × ℂ := fun y => D.chart j ((D.chart i).symm y)
      with hτ
    set x0 := D.chart i p with hx0
    have hτd : DifferentiableAt ℂ τ x0 := (htrans i j p hi hj).differentiableAt le_top
    have hτ0 : τ x0 = D.chart j p := by
      show D.chart j ((D.chart i).symm (D.chart i p)) = _
      rw [(D.chart i).left_inv hi]
    have hj' : HasMFDerivAt 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) (D.chart j).symm (τ x0)
        (mfderiv 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) (D.chart j).symm
          (D.chart j p)) := by
      rw [hτ0]; exact hdS j p hj
    have hc := hj'.comp x0 hτd.hasFDerivAt.hasMFDerivAt
    have heq : ((D.chart j).symm ∘ τ) =ᶠ[𝓝 x0] (D.chart i).symm := by
      have h1 : ∀ᶠ y in 𝓝 x0, (D.chart i).symm y ∈ (D.chart j).source := by
        refine ((D.chart i).continuousAt_symm ((D.chart i).map_source hi)).preimage_mem_nhds
          ((D.chart j).open_source.mem_nhds ?_)
        rw [(D.chart i).left_inv hi]; exact hj
      filter_upwards [h1] with y hy
      exact (D.chart j).left_inv hy
    have huu := hasMFDerivAt_unique (hc.congr_of_eventuallyEq heq.symm) (hdS i p hi)
    exact congrArg (fun L : BaseModel g n × ℂ →L[ℂ] TotalModel g n => L (V' i p)) huu
  have hcov' : ∀ p, F.F.proj p = b → ∃ i, p ∈ (D.chart i).source ∧ ‖(D.chart i p).2‖ < 1 :=
    fun p hp => D.cover p (by rw [hp]; exact D.mem)
  have hcov := hcov'
  choose ch hch using hcov
  set Ξ : F.T → TotalModel g n := fun p =>
    if hp : F.F.proj p = b then dS (ch p hp) p (V' (ch p hp) p) else 0 with hΞ
  have hXi : ∀ j (p : F.T), F.F.proj p = b → p ∈ (D.chart j).source →
      ‖(D.chart j p).2‖ < 7/4 → Ξ p = dS j p (V' j p) := by
    intro j p hp hj hwj
    simp only [hΞ, dif_pos hp]
    exact hind j (ch p hp) p hp hj hwj (hch p hp).1 (by linarith [(hch p hp).2])
  set N : (F.geom.norm b).surface.carrier → F.T := fun z => ((F.geom.norm b).ν z).val with hN
  have hNb : ∀ z, F.F.proj (N z) = b := fun z => ((F.geom.norm b).ν z).2
  have hNω : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω N := F.holNorm b
  refine ⟨v, fun z => Ξ (N z), ?_, ?_, ?_, ?_, ?_⟩
  · intro z0
    set i := ch (N z0) (hNb z0) with hi_def
    obtain ⟨hi, hw⟩ := hch (N z0) (hNb z0)
    have hO : ∀ᶠ z in 𝓝 z0, N z ∈ (D.chart i).source ∧ ‖(D.chart i (N z)).2‖ < 1 := by
      have h1 : ∀ᶠ z in 𝓝 z0, N z ∈ (D.chart i).source :=
        hNω.continuous.continuousAt.preimage_mem_nhds ((D.chart i).open_source.mem_nhds hi)
      have hc : ContinuousAt (fun z => (D.chart i (N z)).2) z0 :=
        (((D.chart i).continuousAt hi).comp hNω.continuous.continuousAt).snd
      exact h1.and (hc.norm.eventually_lt_const hw)
    set G : (F.geom.norm b).surface.carrier → BaseModel g n × ℂ := fun z => D.chart i (N z) with hG
    have hGω : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, BaseModel g n × ℂ) ω G z0 :=
      ((D.holo i).contMDiffAt ((D.chart i).open_source.mem_nhds hi)).comp z0 (hNω z0)
    have hwω : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z => (G z).2) z0 :=
      ((contDiff_snd (𝕜 := ℂ) (E := BaseModel g n) (F := ℂ) (n := ω)).contMDiff.contMDiffAt).comp
        z0 hGω
    have hAω : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (A i) (G z0).2 := by
      have hwm : (G z0).2 ∈ ball (0 : ℂ) 2 := mem_ball_zero_iff.2 (lt_trans hw (by norm_num))
      exact (((hA i).1.analyticAt (isOpen_ball.mem_nhds hwm)).contDiffAt).contMDiffAt
    have hXω : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, BaseModel g n × ℂ) ω (fun z => (v, A i (G z).2)) z0 :=
      contMDiffAt_const.prod_mk_space (hAω.comp z0 hwω)
    have hTB : ContMDiffAt 𝓘(ℂ, ℂ) (𝓘(ℂ, BaseModel g n × ℂ)).tangent ω
        (fun z => (⟨G z, (v, A i (G z).2)⟩ :
          TangentBundle 𝓘(ℂ, BaseModel g n × ℂ) (BaseModel g n × ℂ))) z0 := by
      rw [Bundle.contMDiffAt_totalSpace]
      refine ⟨hGω, ?_⟩
      simp only [trivializationAt_model_space_apply]
      exact hXω
    have hT := (D.holo_symm i).contMDiffOn_tangentMapWithin (m := ω) le_top
      (D.chart i).open_target.uniqueMDiffOn
    have hmem : (⟨G z0, (v, A i (G z0).2)⟩ :
        TangentBundle 𝓘(ℂ, BaseModel g n × ℂ) (BaseModel g n × ℂ)) ∈
        Bundle.TotalSpace.proj ⁻¹' (D.chart i).target := (D.chart i).map_source hi
    have hTat := hT.contMDiffAt
      (((D.chart i).open_target.preimage (FiberBundle.continuous_proj _ _)).mem_nhds hmem)
    refine (hTat.comp z0 hTB).congr_of_eventuallyEq ?_
    filter_upwards [hO] with z hz
    show (⟨N z, Ξ (N z)⟩ : TangentBundle 𝓘(ℂ, TotalModel g n) F.T) =
      tangentMapWithin 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) (D.chart i).symm
        (D.chart i).target ⟨G z, (v, A i (G z).2)⟩
    unfold tangentMapWithin
    rw [mfderivWithin_of_isOpen (D.chart i).open_target ((D.chart i).map_source hz.1)]
    refine Bundle.TotalSpace.ext ((D.chart i).left_inv hz.1).symm (heq_of_eq ?_)
    exact hXi i (N z) (hNb z) hz.1 (lt_trans hz.2 (by norm_num))
  · intro z z' hz
    show Ξ (N z) = Ξ (N z')
    have : N z = N z' := congrArg Subtype.val hz
    rw [this]
  · intro z
    set p := N z with hp
    have hpb : F.F.proj p = b := hNb z
    set i := ch p hpb with hi_def
    obtain ⟨hi, hw⟩ := hch p hpb
    have hXip : Ξ p = dS i p (V' i p) := hXi i p hpb hi (lt_trans hw (by norm_num))
    set x0 := D.chart i p with hx0
    have hx0s : x0.1 = s0 := by rw [hx0, (D.base i p hi).2, hpb]
    have hx0t : x0 ∈ (D.chart i).target := (D.chart i).map_source hi
    have hcs : HasMFDerivAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) cb.symm s0
        (ContinuousLinearMap.id ℂ (BaseModel g n)) := by
      have hs0t : s0 ∈ cb.target := cb.map_source hbs
      refine ⟨cb.continuousAt_symm hs0t, ?_⟩
      have hbb : cb.symm s0 = b := cb.left_inv hbs
      simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
        modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
        range_id, hasFDerivWithinAt_univ, chartAt_self_eq, PartialHomeomorph.refl_partialEquiv,
        PartialEquiv.refl_source, PartialHomeomorph.singletonChartedSpace_chartAt_eq,
        PartialHomeomorph.refl_apply, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
        CompTriple.comp_eq, Function.comp_id, id_eq, hbb]
      refine (hasFDerivAt_id s0).congr_of_eventuallyEq ?_
      filter_upwards [cb.open_target.mem_nhds hs0t] with y hy
      exact cb.right_inv hy
    have heq : (F.F.proj ∘ (D.chart i).symm) =ᶠ[𝓝 x0] (cb.symm ∘ Prod.fst) := by
      filter_upwards [(D.chart i).open_target.mem_nhds hx0t] with y hy
      have h1 := D.base i _ ((D.chart i).map_target hy)
      rw [(D.chart i).right_inv hy] at h1
      show F.F.proj ((D.chart i).symm y) = cb.symm y.1
      rw [h1.2, cb.left_inv h1.1]
    have hdp : HasMFDerivAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj
        ((D.chart i).symm x0)
        (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj p) := by
      rw [(D.chart i).left_inv hi]
      exact ((F.hol p).mdifferentiableAt le_top).hasMFDerivAt
    have h1 := hdp.comp x0 (hdS i p hi)
    have h3 : HasMFDerivAt 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, BaseModel g n) (cb.symm ∘ Prod.fst) x0
        ((ContinuousLinearMap.id ℂ (BaseModel g n)).comp
          (ContinuousLinearMap.fst ℂ (BaseModel g n) ℂ)) := by
      have h4 : HasMFDerivAt 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, BaseModel g n) Prod.fst x0
          (ContinuousLinearMap.fst ℂ (BaseModel g n) ℂ) :=
        (hasFDerivAt_fst (𝕜 := ℂ) (p := x0)).hasMFDerivAt
      refine HasMFDerivAt.comp x0 ?_ h4
      rw [hx0s]; exact hcs
    have huu := hasMFDerivAt_unique (h1.congr_of_eventuallyEq heq.symm) h3
    have h5 := congrArg (fun L : BaseModel g n × ℂ →L[ℂ] BaseModel g n => L (V' i p)) huu
    show (show BaseModel g n from
      mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj p (Ξ p)) = v
    rw [hXip]
    exact h5
  · intro m z hz
    set p := N z with hp
    have hpb : F.F.proj p = b := hNb z
    have hpm : p = F.F.mark m b := hz
    set i := ch p hpb with hi_def
    obtain ⟨hi, hw⟩ := hch p hpb
    have hw' : ‖(D.chart i p).2‖ < 7/4 := lt_trans hw (by norm_num)
    have hXip : Ξ p = dS i p (V' i p) := hXi i p hpb hi hw'
    set ρm : BaseModel g n → BaseModel g n × ℂ := fun y => D.chart i (F.F.mark m (cb.symm y))
      with hρm
    have hbb : cb.symm s0 = b := cb.left_inv hbs
    have hs0t : s0 ∈ cb.target := cb.map_source hbs
    have hmarkb : F.F.mark m (cb.symm s0) = p := by rw [hbb, hpm]
    have hcsω : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω cb.symm s0 :=
      contMDiffOn_chart_symm.contMDiffAt (cb.open_target.mem_nhds hs0t)
    have hmω : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) ω
        (fun y => F.F.mark m (cb.symm y)) s0 :=
      ((F.sections m) (cb.symm s0)).comp s0 hcsω
    have hρω : ContDiffAt ℂ ω ρm s0 := by
      have h1 : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) ω (D.chart i)
          (F.F.mark m (cb.symm s0)) := by
        rw [hmarkb]
        exact (D.holo i).contMDiffAt ((D.chart i).open_source.mem_nhds hi)
      exact contMDiffAt_iff_contDiffAt.mp (h1.comp s0 hmω)
    have hρ0 : ρm s0 = D.chart i p := by
      show D.chart i (F.F.mark m (cb.symm s0)) = _
      rw [hmarkb]
    -- the limit along the marks
    have hmk : ∀ n, F.F.proj (F.F.mark m (a (φ n))) = a (φ n) := fun n => F.F.mark_section _ _
    have hmp : Tendsto (fun n => F.F.mark m (a (φ n))) atTop (𝓝 p) := by
      have h1 := hmω.continuousAt.tendsto.comp (hst.comp hφ.tendsto_atTop)
      rw [hmarkb] at h1
      refine h1.congr fun n => ?_
      show F.F.mark m (cb.symm (s (φ n))) = _
      rw [hsymm]
    have h1 := (hlimA id tendsto_id i _ p hmk hmp hi hw').2
    have h3 : Tendsto (fun n => (t (φ n))⁻¹ • (ρm (s' (φ n)) - ρm (s (φ n)))) atTop
        (𝓝 (fderiv ℂ ρm s0 v)) := by
      have hs's : Tendsto s' atTop (𝓝 s0) :=
        tendsto_iff_norm_sub_tendsto_zero.2
          (squeeze_zero (fun k => norm_nonneg _) (fun k => (hs'n k).le) hδt)
      exact tendsto_quotient (hρω.hasStrictFDerivAt le_top) (Eventually.of_forall fun n => htpos _)
        (hst.comp hφ.tendsto_atTop) (hs's.comp hφ.tendsto_atTop) hv
    have h4 : V' i p = fderiv ℂ ρm s0 v := by
      refine tendsto_nhds_unique (h1.congr fun n => ?_) h3
      show (t (φ n))⁻¹ • (D.chart i (f (φ n) (F.F.mark m (a (φ n)))) -
        D.chart i (F.F.mark m (a (φ n)))) = _
      rw [hfmark]
      have h5 : cb.symm (s' (φ n)) = c (φ n) := cb.left_inv (hc _).2.1
      simp only [hρm, h5, hsymm]
    have hρd : DifferentiableAt ℂ ρm s0 := hρω.differentiableAt le_top
    have hcomp : HasMFDerivAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n)
        ((D.chart i).symm ∘ ρm) s0
        ((mfderiv 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) (D.chart i).symm
          (D.chart i p)).comp (fderiv ℂ ρm s0)) := by
      have h5 : HasMFDerivAt 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) (D.chart i).symm
          (ρm s0) (mfderiv 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) (D.chart i).symm
            (D.chart i p)) := by
        rw [hρ0]; exact hdS i p hi
      exact h5.comp s0 hρd.hasFDerivAt.hasMFDerivAt
    have hcs : HasMFDerivAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) cb.symm s0
        (ContinuousLinearMap.id ℂ (BaseModel g n)) := by
      refine ⟨cb.continuousAt_symm hs0t, ?_⟩
      simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
        modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
        range_id, hasFDerivWithinAt_univ, chartAt_self_eq, PartialHomeomorph.refl_partialEquiv,
        PartialEquiv.refl_source, PartialHomeomorph.singletonChartedSpace_chartAt_eq,
        PartialHomeomorph.refl_apply, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
        CompTriple.comp_eq, Function.comp_id, id_eq, hbb]
      refine (hasFDerivAt_id s0).congr_of_eventuallyEq ?_
      filter_upwards [cb.open_target.mem_nhds hs0t] with y hy
      exact cb.right_inv hy
    have hmd : HasMFDerivAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (F.F.mark m) (cb.symm s0)
        (mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (F.F.mark m) b) := by
      rw [hbb]
      exact ((F.sections m b).mdifferentiableAt le_top).hasMFDerivAt
    have hcomp' := hmd.comp s0 hcs
    have heq : ((D.chart i).symm ∘ ρm) =ᶠ[𝓝 s0] (F.F.mark m ∘ cb.symm) := by
      have h5 : ∀ᶠ y in 𝓝 s0, F.F.mark m (cb.symm y) ∈ (D.chart i).source := by
        refine hmω.continuousAt.preimage_mem_nhds ((D.chart i).open_source.mem_nhds ?_)
        rw [hmarkb]; exact hi
      filter_upwards [h5] with y hy
      exact (D.chart i).left_inv hy
    have huu := hasMFDerivAt_unique (hcomp.congr_of_eventuallyEq heq.symm) hcomp'
    have h6 := congrArg (fun L : BaseModel g n →L[ℂ] TotalModel g n => L v) huu
    show Ξ p = _
    rw [hXip, h4]
    exact h6
  · by_contra hcon
    push_neg at hcon
    obtain ⟨hv0, hξ0⟩ := hcon
    have hV0 : ∀ i (p : F.T), F.F.proj p = b → p ∈ (D.chart i).source →
        ‖(D.chart i p).2‖ < 7/4 → V' i p = 0 := by
      intro i p hp hi hw
      obtain ⟨z, hz⟩ := (F.geom.norm b).onto ⟨p, hp⟩
      have hNz : N z = p := congrArg Subtype.val hz
      have h0 : dS i p (V' i p) = 0 := by
        rw [← hXi i p hp hi hw, ← hNz]
        exact hξ0 z
      have hsymm' := (((D.holo_symm i).contMDiffAt ((D.chart i).open_target.mem_nhds
        ((D.chart i).map_source hi))).mdifferentiableAt le_top).hasMFDerivAt
      have hΦd : HasMFDerivAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) (D.chart i)
          ((D.chart i).symm (D.chart i p))
          (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) (D.chart i) p) := by
        rw [(D.chart i).left_inv hi]
        exact (((D.holo i).contMDiffAt ((D.chart i).open_source.mem_nhds hi)).mdifferentiableAt
          le_top).hasMFDerivAt
      have h1 := hΦd.comp (D.chart i p) hsymm'
      have heq : (D.chart i ∘ (D.chart i).symm) =ᶠ[𝓝 (D.chart i p)] id := by
        filter_upwards [(D.chart i).open_target.mem_nhds ((D.chart i).map_source hi)] with y hy
        exact (D.chart i).right_inv hy
      have huu := hasMFDerivAt_unique (h1.congr_of_eventuallyEq heq.symm)
        (hasMFDerivAt_id (I := 𝓘(ℂ, BaseModel g n × ℂ)) (D.chart i p))
      have h3 := congrArg (fun L : BaseModel g n × ℂ →L[ℂ] BaseModel g n × ℂ => L (V' i p)) huu
      have h4 : mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) (D.chart i) p
          (dS i p (V' i p)) = V' i p := h3
      rw [h0] at h4
      rw [← h4]
      exact map_zero (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) (D.chart i) p)
    -- the rescaled base displacement tends to zero, so the maps carry the whole size
    have hv00 : v = 0 := by
      by_contra h
      exact h hv0
    have hev : ∀ᶠ k in atTop, ∃ x : D.ι × ℂ, x.2 ∈ closedBall (0 : ℂ) 2 ∧
        t (φ k) / 2 < ‖h (φ k) x.1 x.2 - x.2‖ := by
      have h1 : ∀ᶠ k in atTop, ‖u (φ k)‖ < 1 / 2 := by
        have h3 := hv.norm
        rw [hv00, norm_zero] at h3
        exact h3.eventually_lt_const (by norm_num)
      filter_upwards [h1] with k hk
      have h3 : ‖s' (φ k) - s (φ k)‖ < t (φ k) / 2 := by
        have h4 : ‖u (φ k)‖ = (t (φ k))⁻¹ * ‖s' (φ k) - s (φ k)‖ := by
          show ‖(t (φ k))⁻¹ • (s' (φ k) - s (φ k))‖ = _
          rw [norm_smul, norm_inv, Real.norm_of_nonneg (htpos _).le]
        rw [h4, inv_mul_lt_iff₀ (htpos _)] at hk
        linarith
      have h5 : t (φ k) / 2 < M (φ k) := by
        have h6 : t (φ k) = ‖s' (φ k) - s (φ k)‖ + M (φ k) := rfl
        linarith
      have h7 : (S (φ k)).Nonempty := by
        rcases (S (φ k)).eq_empty_or_nonempty with h8 | h8
        · have : M (φ k) = 0 := by simp only [hM, h8, Real.sSup_empty]
          rw [this] at h5
          exact absurd h5 (not_lt.2 (div_nonneg (htpos (φ k)).le zero_le_two))
        · exact h8
      obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ := exists_lt_of_lt_csSup h7 h5
      exact ⟨x, hx.2, hy⟩
    have hj : ∃ j : D.ι, ∃ᶠ k in atTop, ∃ w ∈ closedBall (0 : ℂ) 2,
        t (φ k) / 2 < ‖h (φ k) j w - w‖ := by
      by_contra hcon
      have hcon' : ∀ j : D.ι, ∀ᶠ k in atTop, ¬∃ w ∈ closedBall (0 : ℂ) 2,
          t (φ k) / 2 < ‖h (φ k) j w - w‖ := fun j =>
        not_frequently.1 fun hf => hcon ⟨j, hf⟩
      have hall : ∀ᶠ k in atTop, ∀ j : D.ι, ∀ w ∈ closedBall (0 : ℂ) 2,
          ‖h (φ k) j w - w‖ ≤ t (φ k) / 2 := eventually_all.2 fun j =>
        (hcon' j).mono fun k hk w hw => le_of_not_lt fun hlt => hk ⟨w, hw, hlt⟩
      obtain ⟨k, hk, x, hx, hlt⟩ := (hall.and hev).exists
      exact absurd (hk x.1 x.2 hx) (not_le.2 hlt)
    obtain ⟨j, hj⟩ := hj
    obtain ⟨ψ, hψ, hψw⟩ := extraction_of_frequently_atTop hj
    choose w hw hwt using hψw
    obtain ⟨ws, hws, χ, hχ, hwlim⟩ := (isCompact_closedBall (0 : ℂ) 2).tendsto_subseq hw
    set κ : ℕ → ℕ := fun n => ψ (χ n) with hκ
    have hκt : Tendsto κ atTop atTop := hψ.tendsto_atTop.comp hχ.tendsto_atTop
    set p : ℕ → F.T := fun n => (D.chart j).symm (s (φ (κ n)), w (χ n)) with hp
    have hw5 : ∀ n, w (χ n) ∈ closedBall (0 : ℂ) (5/2) := fun n => h2 (hw _)
    have hws5 : ws ∈ closedBall (0 : ℂ) (5/2) := h2 hws
    have hws3 : ws ∈ ball (0 : ℂ) 3 := h52 hws5
    have hs0ρ : s0 ∈ closedBall s0 ρ := mem_closedBall_self hρ.le
    set ps : F.T := (D.chart j).symm (s0, ws) with hps
    have hpst := htgt j s0 hs0ρ ws hws3
    have hpsj : ps ∈ (D.chart j).source := (D.chart j).map_target hpst
    have hpsΦ : D.chart j ps = (s0, ws) := (D.chart j).right_inv hpst
    have hpsb : F.F.proj ps = b := hbase j ps hpsj b hbs (by rw [hpsΦ])
    have hpa : ∀ n, F.F.proj (p n) = a (φ (κ n)) := fun n => (hP _ j _ (hw5 n)).2.2.1
    have hpt : Tendsto p atTop (𝓝 ps) := by
      have h1 := ((D.chart j).continuousAt_symm hpst).tendsto
      exact h1.comp ((hst.comp (hφ.tendsto_atTop.comp hκt)).prod_mk_nhds hwlim)
    obtain ⟨i, hi, hwi⟩ := hcov' ps hpsb
    have hwi' : ‖(D.chart i ps).2‖ < 7/4 := lt_trans hwi (by norm_num)
    have h1 := (hlimA κ hκt i p ps hpa hpt hi hwi').2
    rw [show (v, A i (D.chart i ps).2) = (0 : BaseModel g n × ℂ) from
      hV0 i ps hpsb hi hwi'] at h1
    have h3 := hlimB κ hκt i j p ps 0 hpa hpt hi hpsj hwi' h1
    rw [map_zero] at h3
    have h4 := h3.norm
    rw [norm_zero] at h4
    obtain ⟨n, hn⟩ := (h4.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)).exists
    obtain ⟨-, h5, -, -⟩ := hP (φ (κ n)) j _ (hw5 n)
    obtain ⟨-, h6, -, -⟩ := hQ (φ (κ n)) j _ (hw5 n)
    have h7 : D.chart j (f (φ (κ n)) (p n)) - D.chart j (p n) =
        (s' (φ (κ n)) - s (φ (κ n)), h (φ (κ n)) j (w (χ n)) - w (χ n)) := by
      show D.chart j (f (φ (κ n)) ((D.chart j).symm (s (φ (κ n)), w (χ n)))) -
        D.chart j ((D.chart j).symm (s (φ (κ n)), w (χ n))) = _
      rw [h5, h6, Prod.mk_sub_mk]
    rw [h7, norm_smul, norm_inv, Real.norm_of_nonneg (htpos _).le, inv_mul_lt_iff₀ (htpos _)] at hn
    have h8 := (norm_snd_le (s' (φ (κ n)) - s (φ (κ n)),
      h (φ (κ n)) j (w (χ n)) - w (χ n))).trans_lt hn
    have h9 := hwt (χ n)
    dsimp only at h8
    linarith

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomRigid.Limit.Basic

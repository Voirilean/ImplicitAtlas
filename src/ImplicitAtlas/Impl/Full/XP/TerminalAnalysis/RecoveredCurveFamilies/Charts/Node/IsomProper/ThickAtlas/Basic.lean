import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Openness.Cover

/-!
# A thick atlas of holomorphic discs near a compact part of the smooth locus of a fibre

Deligne–Mumford 1969, §1.  Around each smooth point of the fibre over `b` the projection is a
holomorphic submersion, so there is a product chart `(base, fibre coordinate)`
(`exists_point_chart`).  Compactness of `K` gives finitely many families of discs
`Ψ j w a`, `‖w‖ < 4`, depending continuously on the base point `a`, such that the unit discs
already cover `K` and its neighbourhood in nearby fibres.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.ThickAtlas

/-- For a complex differentiable map the real derivative is surjective exactly when the complex
one is. -/
private lemma surjective_real_iff {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace M] [ChartedSpace E M]
    [TopologicalSpace N] [ChartedSpace F N] (f : M → N) (x : M)
    (h : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F) f x) :
    Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x) ↔
      Function.Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) f x) := by
  have hc := h.hasMFDerivAt
  set L : E →L[ℂ] F := mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) f x with hL
  have hr : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x (L.restrictScalars ℝ) := by
    refine ⟨hc.1, ?_⟩
    have h2 := hc.2
    simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
      modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
      Set.range_id] at h2 ⊢
    exact h2.restrictScalars ℝ
  rw [hr.mfderiv]
  rfl

/-- The product chart at a smooth point of the fibre over `b`. -/
private lemma chart_at_smooth (g n : ℕ) (F : CurveFamilyData g n) (b : F.B) (z : F.T)
    (hz : F.F.proj z = b)
    (hs : z ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)) :
    ∃ (Φ : PartialHomeomorph F.T (BaseModel g n × ℂ)) (δ : ℝ), 0 < δ ∧ z ∈ Φ.source ∧
      (Φ z).2 = 0 ∧
      ContMDiffOn 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) ω Φ.symm Φ.target ∧
      (∀ x ∈ Φ.source, F.F.proj x ∈ (chartAt (BaseModel g n) b).source ∧
        (Φ x).1 = chartAt (BaseModel g n) b (F.F.proj x)) ∧
      ball (chartAt (BaseModel g n) b b) δ ×ˢ ball (0 : ℂ) 3 ⊆ Φ.target := by
  letI : IsManifold 𝓘(ℂ, TotalModel g n) ω F.T := F.analyticT
  letI : IsManifold 𝓘(ℂ, BaseModel g n) ω F.B := F.analyticB
  have hsurj : Function.Surjective
      (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj z) :=
    (surjective_real_iff (E := TotalModel g n) (F := BaseModel g n) F.F.proj z
      (F.hol.mdifferentiableAt le_top)).1 hs
  obtain ⟨Φ, δ, hδ, h1, h2, -, h4, h5, h6⟩ :=
    Smooth.KSFamily.Openness.exists_point_chart F b z hz hsurj
  exact ⟨Φ, δ, hδ, h1, h2, h4, h5, h6⟩

/-- **Thick atlas of holomorphic discs near a compact part of the smooth locus.** -/
theorem exists_thick_atlas : ∀ (g n : ℕ) (F : CurveFamilyData g n) (b : F.B) (K : Set F.T),
    IsCompact K →
    (∀ z ∈ K, F.F.proj z = b ∧ z ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)) →
    ∃ (V : Set F.B) (O : Set F.T) (m : ℕ) (Ψ : Fin m → ℂ → F.B → F.T),
      IsOpen V ∧ b ∈ V ∧ IsOpen O ∧ K ⊆ O ∧
      (∀ j, ContinuousOn (fun q : ℂ × F.B => Ψ j q.1 q.2) (ball (0 : ℂ) 4 ×ˢ V)) ∧
      (∀ j, ∀ a ∈ V, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun w => Ψ j w a)
        (ball (0 : ℂ) 4)) ∧
      (∀ j, ∀ a ∈ V, InjOn (fun w => Ψ j w a) (ball (0 : ℂ) 4)) ∧
      (∀ j, ∀ a ∈ V, ∀ w ∈ ball (0 : ℂ) 4, F.F.proj (Ψ j w a) = a ∧
        Ψ j w a ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)) ∧
      (∀ z ∈ O, F.F.proj z ∈ V → ∃ j, ∃ w ∈ ball (0 : ℂ) 1, Ψ j w (F.F.proj z) = z) := by
  intro g n F b K hK hsm
  letI : IsManifold 𝓘(ℂ, TotalModel g n) ω F.T := F.analyticT
  letI : IsManifold 𝓘(ℂ, BaseModel g n) ω F.B := F.analyticB
  set e := chartAt (BaseModel g n) b with he
  have hbsrc : b ∈ e.source := mem_chart_source _ b
  have hpoint : ∀ z : K, ∃ (Φ : PartialHomeomorph F.T (BaseModel g n × ℂ)) (δ : ℝ), 0 < δ ∧
      z.1 ∈ Φ.source ∧ (Φ z.1).2 = 0 ∧
      ContMDiffOn 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) ω Φ.symm Φ.target ∧
      (∀ x ∈ Φ.source, F.F.proj x ∈ e.source ∧ (Φ x).1 = e (F.F.proj x)) ∧
      ball (e b) δ ×ˢ ball (0 : ℂ) 3 ⊆ Φ.target :=
    fun z => chart_at_smooth g n F b z.1 (hsm z.1 z.2).1 (hsm z.1 z.2).2
  choose Φ δ hδ hmem hzero hsymm hover hbox using hpoint
  set U : K → Set F.T := fun z => (Φ z).source ∩ (Φ z) ⁻¹' {q | ‖q.2‖ < 1 / 2} with hU
  have hUo : ∀ z, IsOpen (U z) := fun z =>
    (Φ z).isOpen_inter_preimage (isOpen_lt continuous_snd.norm continuous_const)
  have hcover : K ⊆ ⋃ z, U z := by
    intro x hx
    refine mem_iUnion.2 ⟨⟨x, hx⟩, hmem ⟨x, hx⟩, ?_⟩
    change ‖(Φ ⟨x, hx⟩ x).2‖ < 1 / 2
    rw [hzero ⟨x, hx⟩, norm_zero]
    norm_num
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hUo hcover
  set ι : Fin t.card → K := fun j => (t.equivFin.symm j).1 with hι
  set V : Set F.B := e.source ∩ e ⁻¹' (⋂ z ∈ t, ball (e b) (δ z)) with hV
  have hVo : IsOpen V :=
    e.isOpen_inter_preimage (isOpen_biInter_finset fun _ _ => isOpen_ball)
  have hbV : b ∈ V := by
    refine ⟨hbsrc, ?_⟩
    simp only [mem_preimage, mem_iInter]
    exact fun z _ => mem_ball_self (hδ z)
  set Ψ : Fin t.card → ℂ → F.B → F.T := fun j w a => (Φ (ι j)).symm (e a, w / 2) with hΨ
  have htarget : ∀ j, ∀ a ∈ V, ∀ w ∈ ball (0 : ℂ) 4, (e a, w / 2) ∈ (Φ (ι j)).target := by
    intro j a ha w hw
    refine hbox (ι j) ⟨?_, ?_⟩
    · have h1 := ha.2
      simp only [mem_preimage, mem_iInter] at h1
      exact h1 _ (t.equivFin.symm j).2
    · rw [mem_ball_zero_iff] at hw ⊢
      rw [norm_div, RCLike.norm_ofNat]
      linarith
  have hhalf : ContDiff ℂ ω fun w : ℂ => w / 2 := by
    simp only [div_eq_mul_inv]
    exact contDiff_id.mul contDiff_const
  refine ⟨V, ⋃ z ∈ t, U z, t.card, Ψ, hVo, hbV, isOpen_biUnion fun z _ => hUo z, ht,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have h1 : ContinuousOn (fun q : ℂ × F.B => (e q.2, q.1 / 2)) (ball (0 : ℂ) 4 ×ˢ V) := by
      refine ContinuousOn.prod ?_ ?_
      · exact e.continuousOn.comp continuous_snd.continuousOn fun q hq => hq.2.1
      · exact (continuous_fst.div_const 2).continuousOn
    exact (Φ (ι j)).continuousOn_symm.comp h1 fun q hq => htarget j q.2 hq.2 q.1 hq.1
  · intro j a ha
    have h1 : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, BaseModel g n × ℂ) ω (fun w : ℂ => (e a, w / 2)) :=
      (contDiff_const.prod hhalf).contMDiff
    exact (hsymm (ι j)).comp h1.contMDiffOn fun w hw => htarget j a ha w hw
  · intro j a ha w hw w' hw' hww
    have h1 := (Φ (ι j)).symm.injOn (by simpa using htarget j a ha w hw)
      (by simpa using htarget j a ha w' hw') hww
    have h2 := (Prod.ext_iff.1 h1).2
    linear_combination (2 : ℂ) * h2
  · intro j a ha w hw
    have hq := htarget j a ha w hw
    set x := (Φ (ι j)).symm (e a, w / 2) with hx
    have hxs : x ∈ (Φ (ι j)).source := (Φ (ι j)).map_target hq
    have hΦx : (Φ (ι j)) x = (e a, w / 2) := (Φ (ι j)).right_inv hq
    have hpa : F.F.proj x = a := by
      have h1 := hover (ι j) x hxs
      refine e.injOn h1.1 ha.1 ?_
      rw [← h1.2, hΦx]
    refine ⟨hpa, ?_⟩
    change Function.Surjective
      (mfderiv 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, BaseModel g n) F.F.proj x)
    rw [surjective_real_iff (E := TotalModel g n) (F := BaseModel g n) F.F.proj x
      (F.hol.mdifferentiableAt le_top)]
    -- a holomorphic section of the projection through `x`
    set σ : F.B → F.T := fun s => (Φ (ι j)).symm (e s, w / 2) with hσ
    have hσa : σ a = x := rfl
    have hbase : ∀ᶠ s in 𝓝 a, s ∈ e.source ∧ (e s, w / 2) ∈ (Φ (ι j)).target := by
      have h1 : ContinuousAt (fun s => (e s, w / 2)) a :=
        (e.continuousAt ha.1).prod continuousAt_const
      exact Filter.Eventually.and (e.open_source.mem_nhds ha.1)
        (h1.preimage_mem_nhds ((Φ (ι j)).open_target.mem_nhds hq))
    have hsec : F.F.proj ∘ σ =ᶠ[𝓝 a] id := by
      filter_upwards [hbase] with s hs
      have hys : σ s ∈ (Φ (ι j)).source := (Φ (ι j)).map_target hs.2
      have h1 := hover (ι j) (σ s) hys
      refine e.injOn h1.1 hs.1 ?_
      rw [← h1.2]
      change ((Φ (ι j)) ((Φ (ι j)).symm (e s, w / 2))).1 = e (id s)
      rw [(Φ (ι j)).right_inv hs.2]
      rfl
    have hσd : MDifferentiableAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) σ a := by
      have h1 : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n × ℂ) ω
          (fun s => (e s, w / 2)) a := by
        have h2 : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω e a :=
          contMDiffAt_of_mem_maximalAtlas
            (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, BaseModel g n)) (n := ω) b) ha.1
        exact h2.prod_mk_space contMDiffAt_const
      have h3 := (hsymm (ι j)).contMDiffAt ((Φ (ι j)).open_target.mem_nhds hq)
      exact (h3.comp a h1).mdifferentiableAt le_top
    have hpd : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj (σ a) :=
      F.hol.mdifferentiableAt le_top
    have hid : mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) (F.F.proj ∘ σ) a =
        ContinuousLinearMap.id ℂ (BaseModel g n) := by
      rw [hsec.mfderiv_eq, mfderiv_id]
      rfl
    rw [mfderiv_comp a hpd hσd] at hid
    intro v
    refine ⟨mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) σ a v, ?_⟩
    exact DFunLike.congr_fun hid v
  · intro z hz hzV
    simp only [mem_iUnion] at hz
    obtain ⟨k, hk, hzk⟩ := hz
    set j : Fin t.card := t.equivFin ⟨k, hk⟩ with hj
    have hιj : ι j = k := by
      simp only [hι, hj, Equiv.symm_apply_apply]
    refine ⟨j, 2 * (Φ k z).2, ?_, ?_⟩
    · have h1 : ‖(Φ k z).2‖ < 1 / 2 := hzk.2
      rw [mem_ball_zero_iff, norm_mul, RCLike.norm_ofNat]
      linarith
    · change (Φ (ι j)).symm (e (F.F.proj z), 2 * (Φ k z).2 / 2) = z
      rw [hιj, mul_div_cancel_left₀ _ (two_ne_zero' ℂ), ← (hover k z hzk.1).2]
      exact (Φ k).left_inv hzk.1

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.ThickAtlas

end
